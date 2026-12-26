//! Caller-selected metadata over frozen RDF IDs; no rule or business vocabulary.
use super::{LocalTermRef, PreparedSources, source_ids::Local};
use anyhow::{Result, ensure};
use ontokiln_pack::v4::Document;
use oxrdf::{NamedNode, Term, TermRef};
use rayon::prelude::*;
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
    /// Optional raw predicate IRI -> allowed raw RDF class IRIs. Types are
    /// resolved over all documents before selecting any metadata.
    #[serde(default)]
    pub subject_types: BTreeMap<String, BTreeSet<String>>,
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
        #[serde(skip_serializing_if = "Option::is_none")]
        direction: Option<String>,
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

const METADATA: u8 = 1;
const MEMBER: u8 = 2;
const RELATION: u8 = 4;

struct LocalRule {
    objects: Option<HashSet<u32>>,
    types: Option<Vec<usize>>,
}
struct DocumentRules {
    flags: Vec<u8>,
    metadata: HashMap<u32, LocalRule>,
    type_ids: HashMap<u32, usize>,
    rdf_type: Option<u32>,
}
#[derive(Default)]
struct LocalProjection {
    members: HashSet<u32>,
    metadata: HashSet<[u32; 3]>,
    relations: HashMap<[u32; 2], [u32; 3]>,
}

impl PreparedSources {
    /// Select bounded metadata without reparsing RDF or constructing Pack indexes.
    /// Limits apply to unique metadata, document/member totals and retained
    /// related subject/predicate pairs. Unselected relations allocate no index.
    pub fn project(
        &self,
        selection: &SourceSelection,
        max_items: usize,
    ) -> Result<SourceProjection> {
        ensure!(max_items > 0, "source projection budget must be positive");
        let predicates = selection
            .predicates
            .iter()
            .map(|(p, objects)| {
                Ok((
                    Term::NamedNode(NamedNode::new(p)?),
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
        let named = |values: &BTreeSet<String>| {
            values
                .iter()
                .map(|v| Ok(Term::NamedNode(NamedNode::new(v)?)))
                .collect::<Result<HashSet<_>>>()
        };
        let member_predicates = named(&selection.subject_predicates)?;
        let relation_predicates = named(&selection.relation_predicates)?;
        let mut type_constraints = HashMap::new();
        let mut classes = HashSet::new();
        for (predicate, types) in &selection.subject_types {
            ensure!(
                selection.predicates.contains_key(predicate),
                "subject type constraint requires a selected predicate"
            );
            ensure!(
                !types.is_empty(),
                "subject type constraint requires at least one class"
            );
            let types = named(types)?;
            classes.extend(types.iter().cloned());
            type_constraints.insert(Term::NamedNode(NamedNode::new(predicate)?), types);
        }
        let classes = classes
            .into_iter()
            .enumerate()
            .map(|(id, term)| (term, id))
            .collect::<HashMap<_, _>>();
        let rdf_type = Term::NamedNode(NamedNode::new_unchecked(
            "http://www.w3.org/1999/02/22-rdf-syntax-ns#type",
        ));
        let reverse = self
            .parsed_sources
            .iter()
            .map(|source| {
                let mut terms = vec![None; source.terms.len()];
                for (term, id) in source.terms.iter() {
                    terms[id as usize] = Some(term);
                }
                terms.into_iter().map(Option::unwrap).collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let rules = self
            .parsed_sources
            .iter()
            .map(|source| {
                let mut flags = vec![0u8; source.terms.len()];
                let mut metadata = HashMap::new();
                for (predicate, objects) in &predicates {
                    if let Some(id) = source.terms.get(predicate) {
                        flags[id as usize] |= METADATA;
                        metadata.insert(
                            id,
                            LocalRule {
                                objects: objects.as_ref().map(|objects| {
                                    objects
                                        .iter()
                                        .filter_map(|term| source.terms.get(term))
                                        .collect()
                                }),
                                types: type_constraints
                                    .get(predicate)
                                    .map(|types| types.iter().map(|term| classes[term]).collect()),
                            },
                        );
                    }
                }
                for p in &member_predicates {
                    if let Some(id) = source.terms.get(p) {
                        flags[id as usize] |= MEMBER;
                    }
                }
                for p in &relation_predicates {
                    if let Some(id) = source.terms.get(p) {
                        flags[id as usize] |= RELATION;
                    }
                }
                DocumentRules {
                    flags,
                    metadata,
                    type_ids: classes
                        .iter()
                        .filter_map(|(term, class)| source.terms.get(term).map(|id| (id, *class)))
                        .collect(),
                    rdf_type: source.terms.get(&rdf_type),
                }
            })
            .collect::<Vec<_>>();
        // Sparse maps are sized by observed RDF, not by caller-declared class count.
        let collect_types = |(doc, source): (usize, &super::ParsedSource)| {
            let mut result = HashMap::<usize, HashSet<&LocalTermRef<'_>>>::new();
            for [_, s, p, o] in &source.quads {
                if Some(*p) == rules[doc].rdf_type
                    && let Some(class) = rules[doc].type_ids.get(o)
                {
                    result
                        .entry(*class)
                        .or_default()
                        .insert(&reverse[doc][*s as usize]);
                }
            }
            result
        };
        let type_rows = if classes.is_empty() {
            Vec::new()
        } else if self.parsed_sources.len() == 1 {
            self.parsed_sources
                .iter()
                .enumerate()
                .map(collect_types)
                .collect::<Vec<_>>()
        } else {
            self.parsed_sources
                .par_iter()
                .enumerate()
                .map(collect_types)
                .collect::<Vec<_>>()
        };
        let mut subjects_by_type = HashMap::<usize, HashSet<&LocalTermRef<'_>>>::new();
        for row in type_rows {
            for (class, subjects) in row {
                subjects_by_type.entry(class).or_default().extend(subjects);
            }
        }
        let select = |(doc, source): (usize, &super::ParsedSource)| -> Result<LocalProjection> {
            let mut result = LocalProjection::default();
            let terms = &reverse[doc];
            let rules = &rules[doc];
            for [_, s, p, o] in &source.quads {
                let flags = rules.flags[*p as usize];
                if flags & MEMBER != 0 && matches!(terms[*s as usize], LocalTermRef::Named(_)) {
                    result.members.insert(*s);
                }
                if flags & METADATA != 0 {
                    let rule = &rules.metadata[p];
                    if rule
                        .objects
                        .as_ref()
                        .is_none_or(|values| values.contains(o))
                        && rule.types.as_ref().is_none_or(|classes| {
                            classes.iter().any(|class| {
                                subjects_by_type
                                    .get(class)
                                    .is_some_and(|subjects| subjects.contains(&terms[*s as usize]))
                            })
                        })
                    {
                        result.metadata.insert([*s, *p, *o]);
                    }
                }
                ensure!(
                    result.members.len() <= max_items && result.metadata.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
            Ok(result)
        };
        let selected = if self.parsed_sources.len() == 1 {
            self.parsed_sources
                .iter()
                .enumerate()
                .map(select)
                .collect::<Vec<_>>()
        } else {
            self.parsed_sources
                .par_iter()
                .enumerate()
                .map(select)
                .collect::<Vec<_>>()
        };
        let mut documents = selected.into_iter().collect::<Result<Vec<_>>>()?;
        let mut selected_subjects = HashSet::new();
        let mut all_members = HashSet::<&LocalTermRef<'_>>::new();
        let mut metadata_union = HashSet::new();
        let mut member_count = 0usize;
        for (doc, projection) in documents.iter().enumerate() {
            let terms = &reverse[doc];
            member_count = member_count
                .checked_add(projection.members.len())
                .ok_or_else(|| anyhow::anyhow!("SOURCE_PROJECTION_BUDGET_EXCEEDED"))?;
            ensure!(
                member_count <= max_items,
                "SOURCE_PROJECTION_BUDGET_EXCEEDED"
            );
            all_members.extend(projection.members.iter().map(|id| &terms[*id as usize]));
            for row in &projection.metadata {
                metadata_union.insert(row.map(|id| &terms[id as usize]));
                selected_subjects.insert(&terms[row[0] as usize]);
                ensure!(
                    metadata_union.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
        }
        let relate = |(doc, projection): (usize, &mut LocalProjection)| -> Result<()> {
            let terms = &reverse[doc];
            for [_, s, p, o] in &self.parsed_sources[doc].quads {
                if rules[doc].flags[*p as usize] & RELATION == 0 {
                    continue;
                }
                let subject = &terms[*s as usize];
                let selected = selected_subjects.contains(subject);
                if !selected && !all_members.contains(subject) {
                    continue;
                }
                projection.relations.entry([*s, *p]).or_insert([*s, *p, *o]);
                if selected {
                    projection.metadata.insert([*s, *p, *o]);
                }
                ensure!(
                    projection.relations.len() <= max_items
                        && projection.metadata.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
            Ok(())
        };
        let related = if documents.len() == 1 {
            documents
                .iter_mut()
                .enumerate()
                .map(relate)
                .collect::<Vec<_>>()
        } else {
            documents
                .par_iter_mut()
                .enumerate()
                .map(relate)
                .collect::<Vec<_>>()
        };
        related.into_iter().collect::<Result<Vec<_>>>()?;
        let mut first_relations = HashMap::new();
        for (doc, projection) in documents.iter_mut().enumerate() {
            let terms = &reverse[doc];
            for row in &projection.metadata {
                metadata_union.insert(row.map(|id| &terms[id as usize]));
                ensure!(
                    metadata_union.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
            for (pair, row) in std::mem::take(&mut projection.relations) {
                first_relations
                    .entry(pair.map(|id| &terms[id as usize]))
                    .or_insert((doc, row));
                ensure!(
                    first_relations.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
        }
        first_relations.retain(|pair, _| !selected_subjects.contains(pair[0]));
        let mut used = all_members;
        for (doc, projection) in documents.iter().enumerate() {
            for row in &projection.metadata {
                used.extend(row.map(|id| &reverse[doc][id as usize]));
            }
        }
        for (doc, row) in first_relations.values() {
            used.extend(row.map(|id| &reverse[*doc][id as usize]));
        }
        let mut words = used
            .into_iter()
            .map(|term| (term.as_term().to_string(), term))
            .collect::<Vec<_>>();
        if self.parsed_sources.len() == 1 {
            words.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        } else {
            words.par_sort_unstable_by(|a, b| a.0.cmp(&b.0));
        }
        ensure!(
            words.len() < u32::MAX as usize,
            "source projection term ID space exhausted"
        );
        let ids = words
            .iter()
            .enumerate()
            .map(|(id, (_, term))| (*term, id as u32))
            .collect::<HashMap<_, _>>();
        let triple = |doc: usize, row: [u32; 3]| row.map(|id| ids[&reverse[doc][id as usize]]);
        let documents = documents
            .into_iter()
            .enumerate()
            .map(|(doc, projection)| {
                let mut members = projection
                    .members
                    .into_iter()
                    .map(|id| ids[&reverse[doc][id as usize]])
                    .collect::<Vec<_>>();
                members.sort_unstable();
                let mut metadata = projection
                    .metadata
                    .into_iter()
                    .map(|row| triple(doc, row))
                    .collect::<Vec<_>>();
                metadata.sort_unstable();
                ProjectionDocument {
                    document: self.parsed_sources[doc].document.clone(),
                    members,
                    metadata,
                }
            })
            .collect();
        let mut direct = first_relations
            .into_values()
            .map(|(doc, row)| ProjectionStatement {
                document: doc as u32,
                triple: triple(doc, row),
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
                Ok(match term.as_term() {
                    TermRef::NamedNode(value) => SourceTerm::NamedNode {
                        value: value.as_str().into(),
                    },
                    TermRef::BlankNode(value) => SourceTerm::BlankNode {
                        value: value.as_str().into(),
                    },
                    TermRef::Literal(value) => SourceTerm::Literal {
                        value: value.value().into(),
                        language: value.language().map(str::to_owned),
                        datatype: value.datatype().as_str().into(),
                        direction: value.direction().map(|direction| direction.to_string()),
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
