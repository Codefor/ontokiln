//! Caller-selected metadata over frozen RDF IDs; no rule or business vocabulary.
use super::PreparedSources;
use anyhow::{Result, ensure};
use ontokiln_pack::v4::Document;
use oxrdf::{NamedNode, Term};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Predicates are raw IRIs; object filters use RDF term lexical syntax.
/// Related predicates retain every value for selected subjects, and one actual
/// value per predicate for other named members, sufficient for existence checks.
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SourceSelection {
    pub predicates: BTreeMap<String, Option<BTreeSet<String>>>,
    pub subject_predicates: BTreeSet<String>,
    pub relation_predicates: BTreeSet<String>,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SourceTerm {
    NamedNode {
        value: String,
    },
    BlankNode {
        value: String,
    },
    Literal {
        value: String,
        language: Option<String>,
        datatype: String,
    },
}

#[derive(Debug, Serialize)]
pub struct ProjectionDocument {
    pub document: Document,
    pub members: Vec<u32>,
    /// SPO union within this document. Named graphs stay in the frozen snapshot.
    pub metadata: Vec<[u32; 3]>,
}

#[derive(Debug, Serialize)]
pub struct ProjectionStatement {
    pub document: u32,
    pub triple: [u32; 3],
}

#[derive(Debug, Serialize)]
pub struct SourceProjection {
    pub terms: Vec<SourceTerm>,
    pub documents: Vec<ProjectionDocument>,
    pub selected_subjects: Vec<u32>,
    pub direct: Vec<ProjectionStatement>,
}

impl PreparedSources {
    /// Select bounded metadata without reparsing RDF or constructing Pack indexes.
    /// The limit bounds unique metadata, members per document and in total, and
    /// related subject/predicate pairs; duplicate input quads do not consume it.
    pub fn project(
        &self,
        selection: &SourceSelection,
        max_items: usize,
    ) -> Result<SourceProjection> {
        ensure!(max_items > 0, "source projection budget must be positive");
        let predicates = selection
            .predicates
            .iter()
            .map(|(predicate, objects)| {
                Ok((
                    Term::NamedNode(NamedNode::new(predicate)?),
                    objects
                        .as_ref()
                        .map(|objects| {
                            objects
                                .iter()
                                .map(|value| Ok(value.parse::<Term>()?))
                                .collect::<Result<HashSet<_>>>()
                        })
                        .transpose()?,
                ))
            })
            .collect::<Result<HashMap<_, _>>>()?;
        let parse_predicates = |values: &BTreeSet<String>| {
            values
                .iter()
                .map(|value| Ok(Term::NamedNode(NamedNode::new(value)?)))
                .collect::<Result<HashSet<_>>>()
        };
        let subject_predicates = parse_predicates(&selection.subject_predicates)?;
        let relation_predicates = parse_predicates(&selection.relation_predicates)?;
        let reverse = self
            .parsed_sources
            .iter()
            .map(|source| {
                let mut terms = vec![None; source.terms.len()];
                for (term, id) in &source.terms {
                    terms[*id as usize] = Some(term);
                }
                terms.into_iter().map(Option::unwrap).collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let mut documents = Vec::new();
        let mut selected_subjects = HashSet::new();
        let mut all_members = HashSet::new();
        let mut metadata_union = HashSet::new();
        let mut member_count = 0usize;
        for (document, source) in self.parsed_sources.iter().enumerate() {
            let terms = &reverse[document];
            let mut members = HashSet::new();
            let mut metadata = HashSet::new();
            for [_, s, p, o] in &source.quads {
                let (subject, predicate, object) =
                    (terms[*s as usize], terms[*p as usize], terms[*o as usize]);
                if subject_predicates.contains(predicate) && matches!(subject, Term::NamedNode(_)) {
                    members.insert(*s);
                    all_members.insert(subject);
                }
                if predicates.get(predicate).is_some_and(|objects| {
                    objects
                        .as_ref()
                        .is_none_or(|values| values.contains(object))
                }) {
                    metadata.insert([*s, *p, *o]);
                    metadata_union.insert([subject, predicate, object]);
                    selected_subjects.insert(subject);
                }
                ensure!(
                    members.len() <= max_items
                        && metadata.len() <= max_items
                        && metadata_union.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
            member_count = member_count
                .checked_add(members.len())
                .ok_or_else(|| anyhow::anyhow!("SOURCE_PROJECTION_BUDGET_EXCEEDED"))?;
            ensure!(
                member_count <= max_items,
                "SOURCE_PROJECTION_BUDGET_EXCEEDED"
            );
            documents.push((members, metadata));
        }
        let mut first_relations = HashMap::new();
        for (document, source) in self.parsed_sources.iter().enumerate() {
            let terms = &reverse[document];
            for [_, s, p, o] in &source.quads {
                let (subject, predicate, object) =
                    (terms[*s as usize], terms[*p as usize], terms[*o as usize]);
                if !relation_predicates.contains(predicate) {
                    continue;
                }
                first_relations
                    .entry((subject, predicate))
                    .or_insert((document, [*s, *p, *o]));
                if selected_subjects.contains(subject) {
                    documents[document].1.insert([*s, *p, *o]);
                    metadata_union.insert([subject, predicate, object]);
                }
                ensure!(
                    first_relations.len() <= max_items && metadata_union.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
        }
        first_relations.retain(|(subject, _), _| {
            all_members.contains(subject) && !selected_subjects.contains(subject)
        });
        let mut used = HashSet::new();
        for (document, (members, metadata)) in documents.iter().enumerate() {
            used.extend(members.iter().map(|id| reverse[document][*id as usize]));
            for triple in metadata {
                used.extend(triple.map(|id| reverse[document][id as usize]));
            }
        }
        for (document, triple) in first_relations.values() {
            used.extend(triple.map(|id| reverse[*document][id as usize]));
        }
        let mut words = used
            .into_iter()
            .map(|term| (term.to_string(), term))
            .collect::<Vec<_>>();
        words.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        ensure!(
            words.len() < u32::MAX as usize,
            "source projection term ID space exhausted"
        );
        let ids = words
            .iter()
            .enumerate()
            .map(|(id, (_, term))| (*term, id as u32))
            .collect::<HashMap<_, _>>();
        let triple = |document: usize, triple: [u32; 3]| {
            triple.map(|id| ids[reverse[document][id as usize]])
        };
        let documents = documents
            .into_iter()
            .enumerate()
            .map(|(index, (members, metadata))| {
                let mut members = members
                    .into_iter()
                    .map(|id| ids[reverse[index][id as usize]])
                    .collect::<Vec<_>>();
                members.sort_unstable();
                let mut metadata = metadata
                    .into_iter()
                    .map(|row| triple(index, row))
                    .collect::<Vec<_>>();
                metadata.sort_unstable();
                ProjectionDocument {
                    document: self.parsed_sources[index].document.clone(),
                    members,
                    metadata,
                }
            })
            .collect();
        let mut direct = first_relations
            .into_values()
            .map(|(document, row)| ProjectionStatement {
                document: document as u32,
                triple: triple(document, row),
            })
            .collect::<Vec<_>>();
        direct.sort_unstable_by_key(|row| (row.document, row.triple));
        let mut selected_subjects = selected_subjects
            .into_iter()
            .map(|term| ids[term])
            .collect::<Vec<_>>();
        selected_subjects.sort_unstable();
        let terms = words
            .into_iter()
            .map(|(_, term)| {
                #[allow(unreachable_patterns)]
                // RDF-star is enabled only by some workspace consumers.
                Ok(match term {
                    Term::NamedNode(value) => SourceTerm::NamedNode {
                        value: value.as_str().into(),
                    },
                    Term::BlankNode(value) => SourceTerm::BlankNode {
                        value: value.as_str().into(),
                    },
                    Term::Literal(value) => SourceTerm::Literal {
                        value: value.value().into(),
                        language: value.language().map(str::to_owned),
                        datatype: value.datatype().as_str().into(),
                    },
                    _ => anyhow::bail!("quoted triples are not supported in source projection"),
                })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(SourceProjection {
            terms,
            documents,
            selected_subjects,
            direct,
        })
    }
}
