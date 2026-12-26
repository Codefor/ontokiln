//! Read external Shapes or the distinct, Pack-backed Shapes closure.
use super::targets;
use crate::rdf_graph::{Graph, IndexedGraph, RDF, RDFS, SH, iri};
use anyhow::{Result, ensure};
use ontokiln_pack::v4::PackV4;
use ontokiln_reasoner::v4::controlled::Execution;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

const OBJECT_WINDOW: usize = 4;
const OBJECT_KEYS: usize = 128;
const OBJECT_KEY_BYTES: usize = 256;
type SmallObjects<'a> = [Option<&'a str>; OBJECT_WINDOW];

#[derive(Default)]
pub(super) struct ObjectCache<'a> {
    subjects: HashMap<String, HashMap<String, SmallObjects<'a>>>,
    count: usize,
}

pub(super) enum ShapeGraph<'a> {
    Memory(IndexedGraph<'a>),
    Pack {
        pack: &'a PackV4,
        scope: Option<&'a Execution<'a>>,
        objects: Option<RefCell<ObjectCache<'a>>>,
    },
}

impl ShapeGraph<'_> {
    pub(super) fn pack<'a>(pack: &'a PackV4, scope: Option<&'a Execution<'a>>) -> ShapeGraph<'a> {
        ShapeGraph::Pack {
            pack,
            scope,
            objects: None,
        }
    }

    pub(super) fn reuse_small_objects(&mut self) {
        if let Self::Pack { objects, .. } = self {
            *objects = Some(RefCell::new(ObjectCache::default()));
        }
    }

    pub(super) fn external(&self) -> Option<&Graph> {
        match self {
            Self::Memory(graph) => Some(graph),
            Self::Pack { .. } => None,
        }
    }

    fn pack_rows<'a>(
        pack: &'a PackV4,
        scope: Option<&'a Execution<'a>>,
        [s, p, o]: [Option<u32>; 3],
    ) -> impl Iterator<Item = [u32; 3]> + 'a {
        let view = targets::data_view();
        let mut checked = scope.map(|scope| {
            // A rejected physical window latches the stop in the request.
            // The caller checks the scope before compiling or delivering.
            pack.checked_union_triples(s, p, o, view, move || scope.check())
                .map_while(std::result::Result::ok)
        });
        let mut ordinary = scope.is_none().then(|| pack.union_triples(s, p, o, view));
        std::iter::from_fn(move || match &mut checked {
            Some(rows) => rows.next(),
            None => ordinary.as_mut()?.next(),
        })
    }

    fn term(pack: &PackV4, id: u32) -> &str {
        pack.term(id).expect("validated Pack shape term")
    }

    pub(super) fn outgoing<'a>(&'a self, s: &'a str) -> impl Iterator<Item = [&'a str; 3]> {
        let (mut memory, mut packed) = match self {
            Self::Memory(graph) => (Some(graph.outgoing(s)), None),
            Self::Pack { pack, scope, .. } => (
                None,
                pack.term_id(s).map(|s| {
                    Self::pack_rows(pack, *scope, [Some(s), None, None])
                        .map(|ids| ids.map(|id| Self::term(pack, id)))
                }),
            ),
        };
        std::iter::from_fn(move || match memory.as_mut() {
            Some(rows) => rows
                .next()
                .map(|[s, p, o]| [s.as_str(), p.as_str(), o.as_str()]),
            None => packed.as_mut()?.next(),
        })
    }

    pub(super) fn object_terms<'a>(
        &'a self,
        s: &'a str,
        p: &'a str,
    ) -> impl Iterator<Item = &'a str> {
        let (mut memory, mut packed, mut cached) = match self {
            Self::Memory(graph) => (Some(graph.object_terms(s, p)), None, None),
            Self::Pack {
                pack,
                scope,
                objects,
            } => {
                let (values, stream) = Self::pack_objects(pack, *scope, objects.as_ref(), s, p);
                (None, stream, values.map(|rows| rows.into_iter().flatten()))
            }
        };
        std::iter::from_fn(move || match memory.as_mut() {
            Some(rows) => rows.next(),
            None => match cached.as_mut() {
                Some(rows) => rows.next(),
                None => packed.as_mut()?.next(),
            },
        })
    }

    fn pack_objects<'a>(
        pack: &'a PackV4,
        scope: Option<&'a Execution<'a>>,
        objects: Option<&RefCell<ObjectCache<'a>>>,
        subject: &str,
        predicate: &str,
    ) -> (
        Option<SmallObjects<'a>>,
        Option<impl Iterator<Item = &'a str>>,
    ) {
        let empty = [None; OBJECT_WINDOW];
        let mut may_cache = false;
        if let Some(objects) = objects {
            if scope.is_some_and(|scope| scope.check().is_err()) {
                return (Some(empty), None);
            }
            let cache = objects.borrow();
            if let Some(values) = cache
                .subjects
                .get(subject)
                .and_then(|predicates| predicates.get(predicate))
            {
                return (Some(*values), None);
            }
            may_cache = cache.count < OBJECT_KEYS
                && subject.len() <= OBJECT_KEY_BYTES
                && predicate.len() <= OBJECT_KEY_BYTES;
        }
        let ids = pack
            .term_id(predicate)
            .and_then(|p| pack.term_id(subject).map(|s| [Some(s), Some(p), None]));
        let mut values = empty;
        if let Some([s, p, o]) = ids {
            let rows = Self::pack_rows(pack, scope, [s, p, o]).map(|[_, _, o]| Self::term(pack, o));
            // Limit eager reads by the physical range, including duplicates.
            if !may_cache
                || pack
                    .matching(s, p, o, None, targets::data_view())
                    .size_hint()
                    .1
                    .is_none_or(|upper| upper > OBJECT_WINDOW)
            {
                return (None, Some(rows));
            }
            for (slot, value) in values.iter_mut().zip(rows) {
                *slot = Some(value);
            }
        }
        if let Some(objects) = objects.filter(|_| may_cache) {
            if scope.is_some_and(|scope| scope.check().is_err()) {
                return (Some(empty), None);
            }
            let mut cache = objects.borrow_mut();
            cache
                .subjects
                .entry(subject.to_owned())
                .or_default()
                .insert(predicate.to_owned(), values);
            cache.count += 1;
        }
        (Some(values), None)
    }

    pub(super) fn objects(&self, s: &str, p: &str) -> BTreeSet<String> {
        self.object_terms(s, p).map(str::to_owned).collect()
    }

    pub(super) fn one(&self, s: &str, p: &str) -> Result<String> {
        Ok(self.one_term(s, p)?.to_owned())
    }

    pub(super) fn one_term<'a>(&'a self, s: &'a str, p: &'a str) -> Result<&'a str> {
        let mut terms = self.object_terms(s, p);
        let first = terms.next();
        ensure!(
            first.is_some() && terms.next().is_none(),
            "Expected one value for {p}"
        );
        Ok(first.expect("one value"))
    }

    pub(super) fn subjects(&self, p: &str, o: &str) -> BTreeSet<String> {
        self.subject_terms(p, Some(o))
    }

    fn subject_terms(&self, p: &str, o: Option<&str>) -> BTreeSet<String> {
        match self {
            Self::Memory(graph) => match o {
                Some(o) => graph.subjects(p, o),
                None => graph.with_predicate(p).map(|row| row[0].clone()).collect(),
            },
            Self::Pack { pack, scope, .. } => {
                let Some(p) = pack.term_id(p) else {
                    return BTreeSet::new();
                };
                let o = match o {
                    Some(o) => {
                        let Some(id) = pack.term_id(o) else {
                            return BTreeSet::new();
                        };
                        Some(id)
                    }
                    None => None,
                };
                Self::pack_rows(pack, *scope, [None, Some(p), o])
                    .map(|[s, _, _]| Self::term(pack, s).to_owned())
                    .collect()
            }
        }
    }

    pub(super) fn has_type(&self, s: &str, class: &str) -> bool {
        let rdf_type = iri(&format!("{RDF}type"));
        let subclass = iri(&format!("{RDFS}subClassOf"));
        let mut pending: Vec<_> = self.object_terms(s, &rdf_type).collect();
        let mut seen = HashSet::new();
        while let Some(current) = pending.pop() {
            if current == class {
                return true;
            }
            if seen.insert(current) {
                pending.extend(self.object_terms(current, &subclass));
            }
        }
        false
    }
}

impl targets::Inventory<BTreeSet<String>> for ShapeGraph<'_> {
    fn typed(&self, class: &str) -> BTreeSet<String> {
        let rdf_type = iri(&format!("{RDF}type"));
        let subclass = iri(&format!("{RDFS}subClassOf"));
        let mut pending = vec![iri(&format!("{SH}{class}"))];
        let mut seen = HashSet::new();
        let mut instances = BTreeSet::new();
        while let Some(class) = pending.pop() {
            if seen.insert(class.clone()) {
                instances.extend(self.subjects(&rdf_type, &class));
                pending.extend(self.subjects(&subclass, &class));
            }
        }
        instances
    }

    fn subjects_of(&self, predicate: &str) -> BTreeSet<String> {
        self.subject_terms(&iri(&format!("{SH}{predicate}")), None)
    }

    fn merge(selected: &mut BTreeSet<String>, more: BTreeSet<String>) {
        selected.extend(more);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ontokiln_pack::v4::{Metadata, Statement};
    use ontokiln_reasoner::v4::controlled::{Options, Status};

    #[test]
    fn embedded_shape_reads_poll_while_skipping_physical_duplicates() {
        let values = ["<urn:a>", "<urn:b>", "<urn:c>", "<urn:d>", "<urn:e>"];
        let mut terms: Vec<_> = (0..600).map(|i| format!("<urn:g{i:03}>")).collect();
        terms.extend(
            ["<urn:shape>", "<urn:p>"]
                .into_iter()
                .chain(values)
                .map(str::to_owned),
        );
        terms.sort_unstable();
        let id = |term: &str| terms.binary_search_by(|x| x.as_str().cmp(term)).unwrap() as u32;
        let (s, p, a) = (id("<urn:shape>"), id("<urn:p>"), id(values[0]));
        let row = |g, o| Statement {
            quad: [g, s, p, o],
            asserted: true,
            sources: Vec::new(),
        };
        let mut rows: Vec<_> = (0..600)
            .map(|i| row(id(&format!("<urn:g{i:03}>")), a))
            .collect();
        rows.extend(
            values[1..]
                .iter()
                .map(|value| row(id("<urn:g000>"), id(value))),
        );
        let pack =
            PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true)).unwrap();
        let options = Options::default();
        let reply = Execution::run(&options, |scope| {
            let mut shapes = ShapeGraph::pack(&pack, Some(scope));
            shapes.reuse_small_objects();
            let mut values = shapes.object_terms("<urn:shape>", "<urn:p>");
            assert_eq!(values.next(), Some("<urn:a>"));
            options.cancellation.cancel();
            assert_eq!(values.next(), None);
            Ok(Vec::new())
        });
        assert_eq!(reply.report.status, Status::Cancelled);
        assert!(reply.answer.is_none());
        let mut retry = ShapeGraph::pack(&pack, None);
        retry.reuse_small_objects();
        assert_eq!(
            retry
                .object_terms("<urn:shape>", "<urn:p>")
                .collect::<Vec<_>>(),
            values
        );
    }
}
