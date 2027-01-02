//! SHACL Core plus local SELECT constraints from the pinned shapes graph.
//! Evaluates immutable in-memory Pack data; no SQLite or worker process.
#[path = "shacl/budget.rs"]
mod budget;
mod constraints;
mod evaluation;
mod native_meter;
mod pairs;
mod path;
mod profile;
mod report;
mod shapes;
pub use profile::measure;
pub(crate) mod targets;
mod wire;
pub(crate) use wire::WireViolation;

use crate::engine::isolation;
use crate::rdf_graph::{
    Graph, GraphSource, PreparedQueries, RDF, SH, ShaclBudgetExceeded, ValidationData, iri, sh_iri,
    value,
};
use anyhow::{Result, ensure};
use constraints::Logical;
use native_meter::NativeMeter;
use ontokiln_pack::v4::PackV4;
use ontokiln_reasoner::v4::controlled::{Execution, NativeShaclStage};
use rudof_rdf::rdf_core::SHACLPath;
use rudof_rdf::rdf_impl::InMemoryGraph;
use rudof_rdf::{rdf_core::RDFFormat, rdf_impl::ReaderMode};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use shacl_ir::compiled::{schema_ir::SchemaIR, shape::ShapeIR, shape_label_idx::ShapeLabelIdx};
use shacl_validation::focus_nodes::FocusNodes;
use shacl_validation::shacl_engine::engine::Engine;
use shacl_validation::shacl_engine::native::NativeEngine;
use shacl_validation::shape_validation::{Validate, ValueNodesOps};
use shacl_validation::validation_report::result::ValidationResult;
use shacl_validation::value_nodes::ValueNodes;
use shapes::ShapeGraph;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, TryLockError};
use std::time::Duration;

type SchemaSlot = Arc<Mutex<Option<Arc<SchemaIR>>>>;
type Schemas = BTreeMap<String, SchemaSlot>;
type CachedSchemas = isolation::Cache<String, Schemas>;

impl isolation::Map<String, SchemaSlot> for Schemas {
    fn same(left: &String, right: &String) -> bool {
        left == right
    }
    fn empty() -> Self {
        Self::new()
    }
    fn get(&self, key: &String) -> Option<SchemaSlot> {
        self.get(key).cloned()
    }
    fn store(&mut self, key: String, value: &SchemaSlot) {
        self.insert(key, Arc::clone(value));
    }
}

#[derive(Default)]
pub(crate) struct SchemaCache {
    configuration: Mutex<CachedSchemas>,
    embedded_admission: NativeCache<std::result::Result<(), String>>,
}
impl SchemaCache {
    fn lock<'a, T>(
        mutex: &'a Mutex<T>,
        scope: Option<&Execution<'_>>,
    ) -> Result<MutexGuard<'a, T>> {
        let locked = match scope {
            None => mutex.lock(),
            Some(scope) => loop {
                scope.check()?;
                match mutex.try_lock() {
                    Ok(guard) => break Ok(guard),
                    Err(TryLockError::Poisoned(error)) => break Err(error),
                    Err(TryLockError::WouldBlock) => {}
                }
                std::thread::sleep(Duration::from_millis(1));
            },
        };
        locked.map_err(|_| anyhow::anyhow!("SHACL schema cache poisoned"))
    }

    fn get_or_compile(
        &self,
        key: &str,
        shape: &str,
        scope: Option<&Execution<'_>>,
        compile: impl FnOnce() -> Result<SchemaIR>,
    ) -> Result<Arc<SchemaIR>> {
        let slot = {
            let mut directory = Self::lock(&self.configuration, scope)?;
            isolation::fetch(&mut *directory, key.to_owned(), shape.to_owned(), || {
                Ok::<_, anyhow::Error>(SchemaSlot::default())
            })?
        };
        // A configuration change can drop this slot from the directory.
        // The request still owns it and publishes only to this allocation.
        let mut cached = Self::lock(&slot, scope)?;
        if let Some(schema) = &*cached {
            return Ok(Arc::clone(schema));
        }
        let built = compile();
        crate::rdf_graph::check_scope(scope)?;
        let schema = Arc::new(built?);
        *cached = Some(Arc::clone(&schema));
        Ok(schema)
    }
}

/// An immutable input shared by ordinary and controlled validation.
pub(crate) struct NativeCache<T = InMemoryGraph> {
    ready: OnceLock<std::result::Result<T, String>>,
    building: Mutex<()>,
}

impl<T> Default for NativeCache<T> {
    fn default() -> Self {
        Self {
            ready: OnceLock::new(),
            building: Mutex::new(()),
        }
    }
}

impl<T> NativeCache<T> {
    pub(crate) fn get(&self) -> Option<&std::result::Result<T, String>> {
        self.ready.get()
    }

    fn lock(&self, scope: Option<&Execution<'_>>) -> Result<MutexGuard<'_, ()>> {
        let Some(scope) = scope else {
            return Ok(self.building.lock().unwrap_or_else(PoisonError::into_inner));
        };
        loop {
            scope.check()?;
            match self.building.try_lock() {
                Ok(guard) => return Ok(guard),
                Err(TryLockError::Poisoned(error)) => return Ok(error.into_inner()),
                Err(TryLockError::WouldBlock) => std::thread::sleep(Duration::from_millis(1)),
            }
        }
    }

    pub(crate) fn get_or_build(
        &self,
        scope: Option<&Execution<'_>>,
        build: impl FnOnce() -> Result<T>,
    ) -> Result<&T> {
        crate::rdf_graph::check_scope(scope)?;
        if let Some(ready) = self.get() {
            return Self::graph(ready);
        }
        let _builder = self.lock(scope)?;
        crate::rdf_graph::check_scope(scope)?;
        if let Some(ready) = self.get() {
            return Self::graph(ready);
        }
        let built = build();
        // A request stop is local. The next reader can start a fresh build.
        crate::rdf_graph::check_scope(scope)?;
        Self::graph(self.ready.get_or_init(|| built.map_err(|e| e.to_string())))
    }

    fn graph(ready: &std::result::Result<T, String>) -> Result<&T> {
        ready
            .as_ref()
            .map_err(|message| anyhow::anyhow!("SHACL input failed: {message}"))
    }
}

#[cfg(test)]
mod native_cache_tests {
    use super::*;
    use ontokiln_reasoner::v4::controlled::{Options, Status};

    #[test]
    fn cancelled_build_can_be_retried_in_the_same_cache() {
        for transient_error in [false, true] {
            let cache = NativeCache::default();
            let options = Options::default();
            let reply = Execution::run(&options, |scope| {
                let result = cache.get_or_build(Some(scope), || {
                    options.cancellation.cancel();
                    if transient_error {
                        anyhow::bail!("build interrupted")
                    }
                    Ok(InMemoryGraph::new())
                });
                assert!(result.is_err());
                result?;
                Ok(vec![])
            });
            assert_eq!(reply.report.status, Status::Cancelled);
            assert!(reply.answer.is_none());
            assert!(cache.get().is_none());

            let graph = cache
                .get_or_build(None, || Ok(InMemoryGraph::new()))
                .unwrap();
            let again = cache
                .get_or_build(None, || panic!("ready graph rebuilt"))
                .unwrap();
            assert!(std::ptr::eq(graph, again));
        }
        let cache: NativeCache = NativeCache::default();
        assert!(
            cache
                .get_or_build(None, || anyhow::bail!("invalid RDF"))
                .is_err()
        );
        assert!(
            cache
                .get_or_build(None, || panic!("stable error retried"))
                .err()
                .unwrap()
                .to_string()
                .contains("invalid RDF")
        );
    }

    #[test]
    fn waiting_for_native_graph_obeys_the_readers_deadline() {
        let cache: NativeCache = NativeCache::default();
        let guard = cache.building.lock().unwrap();
        let (sent, received) = std::sync::mpsc::sync_channel(1);
        std::thread::scope(|threads| {
            threads.spawn(|| {
                let reply = Execution::run(
                    &Options {
                        timeout: Some(Duration::from_millis(5)),
                        ..Options::default()
                    },
                    |scope| {
                        cache.get_or_build(Some(scope), || panic!("competing builder"))?;
                        Ok(vec![])
                    },
                );
                sent.send(reply).unwrap();
            });
            let reply = received.recv_timeout(Duration::from_secs(2));
            drop(guard);
            let reply = reply.expect("reader stayed blocked behind the builder");
            assert_eq!(reply.report.status, Status::TimedOut);
            assert!(reply.answer.is_none());
        });
        assert!(cache.get().is_none());
    }

    #[test]
    fn packed_native_build_stops_inside_duplicates_and_before_handoff() {
        use ontokiln_pack::v4::{Metadata, Statement};

        let mut terms: Vec<_> = (0..600).map(|i| format!("<urn:g{i:03}>")).collect();
        terms.extend(["<urn:s>", "<urn:p>", "<urn:a>", "<urn:b>"].map(str::to_owned));
        terms.sort_unstable();
        let id = |term: &str| terms.binary_search_by(|x| x.as_str().cmp(term)).unwrap() as u32;
        let (s, p, a) = (id("<urn:s>"), id("<urn:p>"), id("<urn:a>"));
        let row = |g, o| Statement {
            quad: [g, s, p, o],
            asserted: true,
            sources: Vec::new(),
        };
        let mut rows: Vec<_> = (0..600)
            .map(|i| row(id(&format!("<urn:g{i:03}>")), a))
            .collect();
        rows.push(row(id("<urn:g000>"), id("<urn:b>")));
        let pack =
            PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true)).unwrap();
        let cache = NativeCache::default();
        let sparse = || PackNativeTerms::Sparse(HashMap::new());
        for stop_at in [2, 4] {
            let options = Options::default();
            let reply = Execution::run(&options, |scope| {
                cache.get_or_build(Some(scope), || {
                    let mut checks = 0;
                    build_pack_native(
                        &pack,
                        sparse(),
                        Some(|| {
                            checks += 1;
                            if checks == stop_at {
                                options.cancellation.cancel();
                            }
                            scope.check()
                        }),
                    )
                })?;
                Ok(Vec::new())
            });
            assert_eq!(reply.report.status, Status::Cancelled);
            assert!(reply.answer.is_none());
            assert!(cache.get().is_none());
        }
        let graph = cache
            .get_or_build(None, || {
                build_pack_native(&pack, sparse(), None::<fn() -> std::io::Result<()>>)
            })
            .unwrap();
        assert_eq!(graph.len(), 2);
    }

    #[test]
    fn value_projection_stops_in_the_second_window_and_before_return() {
        let schema = native_schema(
            SchemaIR::from_str(
                &format!(
                    r#"<urn:S> a <{SH}PropertyShape> ;
                        <{SH}path> <urn:p> ; <{SH}minCount> 1 ."#
                ),
                &RDFFormat::Turtle,
                None,
                &ReaderMode::default(),
            )
            .unwrap(),
        )
        .unwrap();
        let (_, shape) = schema.iter().next().unwrap();
        let focus = native_term("<urn:s>").unwrap();
        let values = (0..257).map(|i| format!("<urn:o:{i}>")).collect();
        for stop_at in [2, 3] {
            let options = Options::default();
            let reply = Execution::run(&options, |scope| {
                let mut checks = 0;
                let projected =
                    value_graph(shape, &focus, Some("<urn:p>"), &values, None, None, || {
                        checks += 1;
                        if checks == stop_at {
                            options.cancellation.cancel();
                        }
                        scope.check()?;
                        Ok(())
                    });
                assert!(
                    projected.is_err(),
                    "projection returned before check {stop_at}"
                );
                projected?;
                Ok(vec![])
            });
            assert_eq!(reply.report.status, Status::Cancelled);
            assert!(reply.answer.is_none());
        }
        assert!(
            value_graph(shape, &focus, Some("<urn:p>"), &values, None, None, || Ok(
                ()
            ))
            .unwrap()
            .is_some()
        );
    }

    #[test]
    fn cancelled_schema_wait_does_not_compile_or_wait_for_unlock() {
        let cache = SchemaCache::default();
        let options = Options::default();
        let stopped = std::thread::scope(|threads| {
            let (locked, ready) = std::sync::mpsc::channel();
            let (done, release) = std::sync::mpsc::channel();
            let cache_ref = &cache;
            threads.spawn(move || {
                let _guard = cache_ref.configuration.lock().unwrap();
                locked.send(()).unwrap();
                let _ = release.recv_timeout(Duration::from_secs(1));
            });
            ready.recv().unwrap();
            let response = Execution::run(&options, |scope| {
                options.cancellation.cancel();
                let result =
                    cache.get_or_compile("shape input", "<urn:Shape>", Some(scope), || {
                        panic!("cancelled request ran compilation")
                    });
                assert!(result.is_err());
                result?;
                Ok(vec![])
            });
            let _ = done.send(());
            response
        });
        assert_eq!(stopped.report.status, Status::Cancelled);
        assert!(stopped.answer.is_none());
    }

    fn test_schema() -> Result<SchemaIR> {
        SchemaIR::from_str(
            "<urn:S> a <http://www.w3.org/ns/shacl#NodeShape> .",
            &RDFFormat::Turtle,
            None,
            &ReaderMode::default(),
        )
        .map_err(|error| anyhow::anyhow!("{error}"))
    }

    #[test]
    fn schema_compilation_only_blocks_the_same_slot() {
        let cache = SchemaCache::default();
        std::thread::scope(|threads| {
            let (started, compiling) = std::sync::mpsc::channel();
            let (done, finish) = std::sync::mpsc::channel();
            let cache_ref = &cache;
            let first = threads.spawn(move || {
                cache_ref.get_or_compile("configuration", "first", None, || {
                    started.send(()).unwrap();
                    finish.recv_timeout(Duration::from_secs(3)).unwrap();
                    test_schema()
                })
            });
            compiling.recv().unwrap();
            let options = Options {
                timeout: Some(Duration::from_millis(10)),
                ..Options::default()
            };
            let waiting = Execution::run(&options, |scope| {
                cache.get_or_compile("configuration", "first", Some(scope), || {
                    panic!("a competing request started compiling the same shape")
                })?;
                Ok(vec![])
            });
            let options = Options {
                timeout: Some(Duration::from_secs(1)),
                ..Options::default()
            };
            let other = Execution::run(&options, |scope| {
                cache.get_or_compile("configuration", "second", Some(scope), test_schema)?;
                Ok(vec![])
            });
            done.send(()).unwrap();
            let first = first.join().unwrap().unwrap();
            assert_eq!(waiting.report.status, Status::TimedOut);
            assert!(waiting.answer.is_none());
            assert_eq!(other.report.status, Status::Complete);
            let hit = cache
                .get_or_compile("configuration", "first", None, || {
                    panic!("completed schema rebuilt")
                })
                .unwrap();
            assert!(Arc::ptr_eq(&first, &hit));
        });
    }

    #[test]
    fn stale_schema_completion_cannot_replace_the_current_slot() {
        let cache = SchemaCache::default();
        std::thread::scope(|threads| {
            let (started, compiling) = std::sync::mpsc::channel();
            let (done, finish) = std::sync::mpsc::channel();
            let cache_ref = &cache;
            let old = threads.spawn(move || {
                cache_ref.get_or_compile("original", "shape", None, || {
                    started.send(()).unwrap();
                    finish.recv_timeout(Duration::from_secs(3)).unwrap();
                    test_schema()
                })
            });
            compiling.recv().unwrap();
            let other = cache
                .get_or_compile("other", "shape", None, test_schema)
                .unwrap();
            let current = cache
                .get_or_compile("original", "shape", None, test_schema)
                .unwrap();
            done.send(()).unwrap();
            let old = old.join().unwrap().unwrap();
            assert!(!Arc::ptr_eq(&old, &current));
            assert!(!Arc::ptr_eq(&other, &current));
            let hit = cache
                .get_or_compile("original", "shape", None, || {
                    panic!("active schema rebuilt")
                })
                .unwrap();
            assert!(Arc::ptr_eq(&current, &hit));
        });
    }

    #[test]
    fn failed_and_cancelled_schema_builds_are_retried() {
        let cache = SchemaCache::default();
        let failed = cache.get_or_compile("cfg", "shape", None, || anyhow::bail!("try again"));
        assert_eq!(failed.err().unwrap().to_string(), "try again");
        let options = Options::default();
        let stopped = Execution::run(&options, |scope| {
            cache.get_or_compile("cfg", "shape", Some(scope), || {
                let result = test_schema();
                options.cancellation.cancel();
                result
            })?;
            Ok(vec![])
        });
        assert_eq!(stopped.report.status, Status::Cancelled);
        assert!(stopped.answer.is_none());
        let mut retried = false;
        cache
            .get_or_compile("cfg", "shape", None, || {
                retried = true;
                test_schema()
            })
            .unwrap();
        assert!(retried);
    }

    #[test]
    fn projected_native_checks_between_components() {
        let schema = SchemaIR::from_str(
            r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
               <urn:S> a sh:PropertyShape; sh:path <urn:p>;
                   sh:minLength 2; sh:pattern "^Z" ."#,
            &RDFFormat::Turtle,
            None,
            &ReaderMode::default(),
        )
        .unwrap();
        let (_, shape) = schema.iter().next().unwrap();
        let focus = native_term("<urn:focus>").unwrap();
        let values = BTreeSet::from([r#""a""#.into()]);
        let project = || {
            value_graph(shape, &focus, Some("<urn:p>"), &values, None, None, || {
                Ok(())
            })
            .unwrap()
            .unwrap()
        };
        let options = Options::default();
        let mut checks = 0;
        let stopped = Execution::run(&options, |scope| {
            let report = validate_projected(
                shape,
                project(),
                focus.clone(),
                &schema,
                Some(scope),
                || {
                    checks += 1;
                    if checks == 2 {
                        options.cancellation.cancel();
                    }
                    scope.check()?;
                    Ok(())
                },
            );
            assert!(report.is_err(), "projected evaluation returned a report");
            report?;
            Ok(vec![])
        });
        assert_eq!(checks, 2);
        assert_eq!(stopped.report.status, Status::Cancelled);
        assert!(stopped.answer.is_none());
        let report = validate_projected(shape, project(), focus, &schema, None, || Ok(())).unwrap();
        assert_eq!(report.len(), 2);
    }

    #[test]
    fn native_report_stops_inside_lexical_scan_and_alias_expansion() {
        use rudof_rdf::rdf_core::term::Object;
        use shacl_ir::severity::CompiledSeverity;
        use std::cell::Cell;

        let typed_zero = |width| {
            format!(
                r#""{}"^^<http://www.w3.org/2001/XMLSchema#integer>"#,
                "0".repeat(width)
            )
        };
        let native = |text: &str| Object::try_from(native_term(text).unwrap()).unwrap();
        let result = ValidationResult::new(
            native("<urn:s>"),
            native(sh_iri!("class")),
            CompiledSeverity::Violation,
        )
        .with_value(Some(native(&typed_zero(1))));
        for (stop_at, invalid_tail) in [(3, true), (6, false)] {
            let mut values: BTreeSet<_> = (1..=256).map(typed_zero).collect();
            if invalid_tail {
                // This spelling follows the first 256 legal ones. A late
                // check would see the decoding failure instead of cancellation.
                values.insert("\"z".to_owned());
            } else {
                values.insert(typed_zero(257));
            }
            let options = Options::default();
            let reply = Execution::run(&options, |scope| {
                let checks = Cell::new(0);
                native_rows(
                    "<urn:S>",
                    "<urn:s>",
                    Some("<urn:p>"),
                    &values,
                    std::slice::from_ref(&result),
                    None,
                    || {
                        checks.set(checks.get() + 1);
                        if checks.get() == stop_at {
                            options.cancellation.cancel();
                        }
                        scope.check()?;
                        Ok(())
                    },
                )?;
                Ok(vec![])
            });
            assert_eq!(
                reply.report.status,
                Status::Cancelled,
                "checkpoint {stop_at}"
            );
            assert!(reply.answer.is_none());
            if !invalid_tail {
                let rows = native_rows(
                    "<urn:S>",
                    "<urn:s>",
                    Some("<urn:p>"),
                    &values,
                    std::slice::from_ref(&result),
                    None,
                    || Ok(()),
                )
                .unwrap();
                assert!(
                    rows.iter()
                        .map(|row| row["value_term"].as_str().unwrap())
                        .eq(values.iter().map(String::as_str))
                );
            }
        }
    }

    #[test]
    fn native_report_coalesces_small_passes_but_checks_both_boundaries() {
        use rudof_rdf::rdf_core::term::Object;
        use shacl_ir::severity::CompiledSeverity;
        use std::cell::Cell;

        let native = |text| Object::try_from(native_term(text).unwrap()).unwrap();
        let result = ValidationResult::new(
            native("<urn:s>"),
            native(sh_iri!("class")),
            CompiledSeverity::Violation,
        )
        .with_value(Some(native("<urn:o:0>")));
        for (result_count, value_count, expected) in
            [(0, 1, 1), (1, 0, 2), (10, 10, 2), (11, 1, 4), (1, 11, 4)]
        {
            let values = (0..value_count).map(|i| format!("<urn:o:{i}>")).collect();
            let report = vec![result.clone(); result_count];
            let checks = Cell::new(0);
            let rows = native_rows("<urn:S>", "<urn:s>", None, &values, &report, None, || {
                checks.set(checks.get() + 1);
                Ok(())
            })
            .unwrap();
            assert_eq!(
                checks.get(),
                expected,
                "{result_count} results, {value_count} values"
            );
            assert_eq!(rows.len(), result_count);
        }
        let values = BTreeSet::from(["<urn:o:0>".to_owned()]);
        for stop_at in [1, 2] {
            let options = Options::default();
            let response = Execution::run(&options, |scope| {
                let checks = Cell::new(0);
                let rows = native_rows(
                    "<urn:S>",
                    "<urn:s>",
                    None,
                    &values,
                    std::slice::from_ref(&result),
                    None,
                    || {
                        checks.set(checks.get() + 1);
                        if checks.get() == stop_at {
                            options.cancellation.cancel();
                        }
                        scope.check()?;
                        Ok(())
                    },
                )?;
                Ok(serde_json::to_vec(&rows)?)
            });
            assert_eq!(response.report.status, Status::Cancelled);
            assert!(response.answer.is_none());
        }
    }

    #[test]
    fn original_value_reports_poll_across_components_and_before_return() {
        use std::cell::Cell;

        let schema = native_schema(
            SchemaIR::from_str(
                r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
                    <urn:S> a sh:PropertyShape ;
                        sh:path <urn:p> ;
                        sh:pattern "^Z" ;
                        sh:minLength 99 ."#,
                &RDFFormat::Turtle,
                None,
                &ReaderMode::default(),
            )
            .unwrap(),
        )
        .unwrap();
        let (_, shape) = schema.iter().next().unwrap();
        let graph = Graph::default();
        let data = ValidationData::Memory(graph.indexed());
        for (count, signal) in [(130, 1), (128, 256)] {
            let values = (0..count).map(|i| format!("\"{i:04}\"")).collect();
            let rows = original_values(
                &data,
                shape,
                &values,
                None,
                |component| json!({"source_constraint_component": component}),
            )
            .unwrap();
            assert_eq!(rows.len(), count * 2);
            for row in rows {
                let raw = row["value_term"].as_str().unwrap();
                assert_eq!(row["value"], raw.trim_matches('"'));
            }

            let options = Options::default();
            let visited = Cell::new(0);
            let response = Execution::run(&options, |scope| {
                let stopped = original_values(&data, shape, &values, Some(scope), |component| {
                    visited.set(visited.get() + 1);
                    if visited.get() == signal {
                        options.cancellation.cancel();
                    }
                    json!({"source_constraint_component": component})
                });
                assert!(
                    stopped.is_err(),
                    "lexical scan returned an assembled report"
                );
                stopped?;
                Ok(vec![])
            });
            assert_eq!(response.report.status, Status::Cancelled);
            assert!(response.answer.is_none());
            assert_eq!(visited.get(), 256);
        }
    }

    fn language_shape(ranges: &[String]) -> Graph {
        let nil = iri(&format!("{RDF}nil"));
        let head = if ranges.is_empty() {
            nil.clone()
        } else {
            "_:r0".into()
        };
        let mut triples =
            BTreeSet::from([["<urn:language>".into(), sh_iri!("languageIn").into(), head]]);
        for (i, range) in ranges.iter().enumerate() {
            let node = format!("_:r{i}");
            let next = if i + 1 == ranges.len() {
                nil.clone()
            } else {
                format!("_:r{}", i + 1)
            };
            triples.insert([
                node.clone(),
                iri(&format!("{RDF}first")),
                json!(range).to_string(),
            ]);
            triples.insert([node, iri(&format!("{RDF}rest")), next]);
        }
        Graph { triples }
    }

    #[test]
    fn language_ranges_poll_by_width_and_before_return() {
        use std::cell::Cell;

        for (width, count, signal, expected) in [
            (0, 257, 1, 256),
            (1, 257, 1, 256),
            (100, 5, 1, 2),
            (256, 3, 1, 1),
            (128, 2, 2, 2),
        ] {
            let ranges: Vec<_> = (0..width).map(|i| format!("qaa-x-{i}")).collect();
            let graph = language_shape(&ranges);
            let shapes = ShapeGraph::Memory(graph.indexed().with_spo());
            let values = (0..count).map(|i| format!(r#""{i:04}"@en-us"#)).collect();
            let options = Options::default();
            let visited = Cell::new(0);
            let response = Execution::run(&options, |scope| {
                let stopped = language_values(
                    &shapes,
                    "<urn:language>",
                    &values,
                    Some(scope),
                    |component| {
                        visited.set(visited.get() + 1);
                        if visited.get() == signal {
                            options.cancellation.cancel();
                        }
                        json!({"component": component})
                    },
                );
                assert!(
                    stopped.is_err(),
                    "partially evaluated language rows returned"
                );
                stopped?;
                Ok(vec![])
            });
            assert_eq!(response.report.status, Status::Cancelled);
            assert!(response.answer.is_none());
            assert_eq!(visited.get(), expected);
        }
    }

    #[test]
    fn language_ranges_keep_wildcard_prefix_and_rdf_value_semantics() {
        let tagged = [
            r#""exact"@en-US"#,
            r#""subtag"@en-US-x-foo"#,
            r#""sibling"@en-usa"#,
            r#""other"@fr"#,
        ];
        let untagged = [r#""plain""#, "<urn:value>", "_:node"];
        let values = tagged
            .into_iter()
            .chain(untagged)
            .map(str::to_owned)
            .collect();
        for (ranges, rejected) in [
            (vec!["EN-us".into(), "fr".into()], vec![tagged[2]]),
            (vec!["bad".into(), "*".into()], vec![]),
        ] {
            let graph = language_shape(&ranges);
            let shapes = ShapeGraph::Memory(graph.indexed().with_spo());
            let rows = language_values(
                &shapes,
                "<urn:language>",
                &values,
                None,
                |component| json!({"component": component}),
            )
            .unwrap();
            for row in &rows {
                let raw = row["value_term"].as_str().unwrap();
                let display = match raw {
                    r#""sibling"@en-usa"# => "sibling",
                    r#""plain""# => "plain",
                    "<urn:value>" => "urn:value",
                    "_:node" => "_:node",
                    _ => panic!("unexpected language violation {raw}"),
                };
                assert_eq!(row["value"], display);
            }
            assert_eq!(
                rows.iter()
                    .map(|row| row["value_term"].as_str().unwrap())
                    .collect::<BTreeSet<_>>(),
                rejected.into_iter().chain(untagged).collect(),
            );
        }
    }

    #[test]
    fn class_projection_counts_physical_rows_and_checks_duplicate_windows() {
        use ontokiln_pack::v4::{Metadata, Statement};

        let graphs = 300;
        let mut terms = ["<urn:p>", "<urn:s>", "<urn:type>"]
            .map(str::to_owned)
            .to_vec();
        terms.extend((0..graphs).map(|i| format!("<urn:unit:g{i:03}>")));
        let rows = (0..graphs)
            .map(|i| Statement {
                quad: [i + 3, 1, 0, 2],
                asserted: i % 2 == 0,
                sources: Vec::new(),
            })
            .collect();
        let pack =
            PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true)).unwrap();
        let mut options = ontokiln_reasoner::v4::controlled::RuntimeOptions::default();
        options.max_native_shacl_work = Some(0);
        let fallback = Execution::run_with_limits(&options, |scope| {
            let mut left = graphs as usize - 1;
            assert!(!visit_class_rows(
                &pack,
                1,
                0,
                &mut left,
                Some(scope),
                || Ok(()),
                |_| panic!("overwide range read"),
            )?);
            assert_eq!(left, graphs as usize - 1);
            Ok(Vec::new())
        });
        assert_eq!(fallback.response.report.status, Status::Complete);
        assert_eq!(fallback.runtime.shacl_graph_work, 0);
        assert!(fallback.runtime.exhausted.is_none());
        let options = Options::default();
        let reply = Execution::run(&options, |scope| {
            let mut checks = 0;
            let mut left = graphs as usize;
            visit_class_rows(
                &pack,
                1,
                0,
                &mut left,
                Some(scope),
                || {
                    checks += 1;
                    if checks == 3 {
                        options.cancellation.cancel();
                    }
                    scope.check()?;
                    Ok(())
                },
                |row| {
                    assert_eq!(row, [1, 0, 2]);
                    Ok(())
                },
            )?;
            Ok(Vec::new())
        });
        assert_eq!(reply.report.status, Status::Cancelled);
        assert!(reply.answer.is_none());
        let mut left = graphs as usize;
        let mut found = Vec::new();
        assert!(
            visit_class_rows(
                &pack,
                1,
                0,
                &mut left,
                None,
                || Ok(()),
                |row| {
                    found.push(row);
                    Ok(())
                }
            )
            .unwrap()
        );
        assert_eq!(found, vec![[1, 0, 2]]);
        assert_eq!(left, 0);
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ValidationCaches<'a> {
    pub native: &'a NativeCache,
    pub schemas: &'a SchemaCache,
    pub pack: &'a ontokiln_pack::v4::PackV4,
}

pub fn validate_with_depth(
    data: &Graph,
    shapes: &Graph,
    selected: &BTreeSet<String>,
    focus: Option<&str>,
    max_depth: usize,
) -> Result<Value> {
    let validation = validate_data::<Value>(
        ValidationData::Memory(data.indexed()),
        Some(shapes),
        Some(selected),
        focus,
        max_depth,
        None,
        None,
    )?;
    Ok(ValidationReport::into_value(validation.report))
}

/// Reuse the immutable native SHACL graph across validations on one Engine.
pub(crate) fn validate_with_native_cache<R: ValidationRow>(
    data: GraphSource<'_>,
    shapes: Option<&Graph>,
    selected: Option<&BTreeSet<String>>,
    focus: Option<&str>,
    max_depth: usize,
    caches: ValidationCaches<'_>,
    scope: Option<&ontokiln_reasoner::v4::controlled::Execution<'_>>,
) -> Result<Validation<R>> {
    validate_data(
        ValidationData::Pack {
            pack: caches.pack,
            graph: data,
        },
        shapes,
        selected,
        focus,
        max_depth,
        Some(caches),
        scope,
    )
}

const TARGETS: [&str; 5] = [
    "targetClass",
    "targetNode",
    "targetObjectsOf",
    "targetSubjectsOf",
    "target",
];

struct TargetGraph<'a, 's, 'd> {
    shapes: &'a ShapeGraph<'s>,
    data: &'a ValidationData<'d>,
    queries: &'a PreparedQueries<'a>,
}

impl targets::Graph<String, BTreeSet<String>, anyhow::Error> for TargetGraph<'_, '_, '_> {
    fn node_shape(&self, s: &String) -> bool {
        self.shapes.has_type(s, &iri(&format!("{SH}NodeShape")))
    }
    fn property_shape(&self, s: &String) -> bool {
        self.shapes.has_type(s, &iri(&format!("{SH}PropertyShape")))
    }
    fn targeted(&self, s: &String) -> bool {
        TARGETS.iter().any(|local| {
            self.shapes
                .object_terms(s, &iri(&format!("{SH}{local}")))
                .next()
                .is_some()
        })
    }
    fn is_class(&self, s: &String) -> bool {
        self.shapes
            .has_type(s, &iri("http://www.w3.org/2000/01/rdf-schema#Class"))
    }
    fn nodes(&self, s: &String) -> BTreeSet<String> {
        self.shapes.objects(s, &iri(&format!("{SH}targetNode")))
    }
    fn keys(&self, s: &String, kind: targets::Kind) -> Vec<String> {
        let predicate = match kind {
            targets::Kind::Class => "targetClass",
            targets::Kind::Subjects => "targetSubjectsOf",
            targets::Kind::Objects => "targetObjectsOf",
            targets::Kind::Custom => "target",
        };
        self.shapes
            .objects(s, &iri(&format!("{SH}{predicate}")))
            .into_iter()
            .collect()
    }
    fn instances(&self, k: &String) -> Result<BTreeSet<String>> {
        self.data.instances_of(k)
    }
    fn subjects(&self, k: &String) -> Result<BTreeSet<String>> {
        self.data.predicate_subjects(k)
    }
    fn objects(&self, k: &String) -> Result<BTreeSet<String>> {
        self.data.predicate_objects(k)
    }
    fn custom(&self, target: &String) -> Result<BTreeSet<String>> {
        let (shapes, queries) = (self.shapes, self.queries);
        let mut nodes = BTreeSet::new();
        let mut declarations = BTreeSet::new();
        if shapes.has_type(target, &iri(&format!("{SH}SPARQLTarget"))) {
            declarations.insert(target.clone());
        }
        declarations.extend(
            shapes
                .objects(target, &iri(&format!("{RDF}type")))
                .into_iter()
                .filter(|kind| shapes.has_type(kind, &iri(&format!("{SH}SPARQLTargetType")))),
        );
        ensure!(!declarations.is_empty(), "unsupported SHACL custom target");
        for declaration in declarations {
            let text = value(&shapes.one(&declaration, &iri(&format!("{SH}select")))?);
            let text = prefixed_query(shapes, &declaration, &text)?;
            crate::query::local_select(&text)?;
            let bindings = if &declaration == target {
                vec![BTreeMap::new()]
            } else {
                parameter_bindings(shapes, &declaration, target, true)?
            };
            for bindings in bindings {
                for row in queries.query_bindings(&text, &bindings)?.1 {
                    nodes.insert(
                        row.get("this")
                            .ok_or_else(|| anyhow::anyhow!("SPARQL target must return this"))?
                            .to_string(),
                    );
                }
            }
        }
        Ok(nodes)
    }
    fn union(nodes: &mut BTreeSet<String>, more: BTreeSet<String>) {
        nodes.extend(more);
    }
    fn single(node: &String) -> BTreeSet<String> {
        BTreeSet::from([node.clone()])
    }
    fn missing() -> anyhow::Error {
        anyhow::anyhow!("selected SHACL shape is unavailable")
    }
}

fn validate_data<R: ValidationRow>(
    data: ValidationData<'_>,
    shapes: Option<&Graph>,
    selected: Option<&BTreeSet<String>>,
    focus: Option<&str>,
    max_depth: usize,
    caches: Option<ValidationCaches<'_>>,
    scope: Option<&ontokiln_reasoner::v4::controlled::Execution<'_>>,
) -> Result<Validation<R>> {
    let work_budget = usize::MAX;
    ensure!(max_depth > 0, "invalid SHACL validation depth");
    let mut shapes = match (shapes, &data, caches) {
        (Some(graph), _, _) => {
            admit_shapes(graph, scope)?;
            ShapeGraph::Memory(graph.indexed().with_spo())
        }
        (None, ValidationData::Pack { pack, graph }, Some(cache)) => {
            cache
                .schemas
                .embedded_admission
                .get_or_build(scope, || {
                    Ok(admit_embedded_shapes(pack, *graph, scope).map_err(|e| e.to_string()))
                })?
                .as_ref()
                .map_err(|error| anyhow::anyhow!("{error}"))?;
            ShapeGraph::pack(pack, scope)
        }
        _ => unreachable!("embedded shapes require a Pack"),
    };
    let queries = data.prepare_queries()?.with_scope(scope);
    let selected = selected
        .cloned()
        .unwrap_or_else(|| targets::discover(&shapes));
    queries.check()?;
    let graph = TargetGraph {
        shapes: &shapes,
        data: &data,
        queries: &queries,
    };
    let focus = focus.map(str::to_owned);
    let mut foci = Vec::with_capacity(selected.len());
    for shape in &selected {
        queries.check()?;
        let nodes = targets::choose(&graph, shape, focus.as_ref())?;
        queries.check()?;
        ensure!(
            nodes.len() <= work_budget,
            ShaclBudgetExceeded("SHACL focus budget exceeded")
        );
        foci.push(report::Group {
            shape: shape.clone(),
            nodes: nodes.into_iter().collect(),
        });
    }
    if foci.iter().flat_map(|group| &group.nodes).nth(1).is_some() {
        shapes.reuse_small_objects();
    }
    // Remove unrelated targets while retaining the selected shape dependency
    // closure. Rudof executes Core; published sh:sparql SELECTs execute below.
    let mut reachable = selected.clone();
    let mut pending = selected.iter().cloned().collect::<Vec<_>>();
    let links = [
        "property",
        "target",
        "node",
        "not",
        "and",
        "or",
        "xone",
        "qualifiedValueShape",
        "path",
        "inversePath",
        "alternativePath",
        "zeroOrMorePath",
        "oneOrMorePath",
        "zeroOrOnePath",
        "in",
        "languageIn",
        "ignoredProperties",
        "sparql",
        "prefixes",
        "declare",
        "targetType",
        "parameter",
        "validator",
    ];
    let link_iris = links.map(|p| iri(&format!("{SH}{p}")));
    // Only these lists contain shape references. In particular, named
    // values of sh:in are data, even when they have outgoing triples.
    let logical_lists = ["and", "or", "xone"].map(|p| iri(&format!("{SH}{p}")));
    let disjoint = iri(&format!("{SH}qualifiedValueShapesDisjoint"));
    let property_link = iri(&format!("{SH}property"));
    let qualified = iri(&format!("{SH}qualifiedValueShape"));
    let mut scanned = BTreeSet::new();
    while let Some(node) = pending.pop() {
        queries.check()?;
        for t in shapes.outgoing(&node) {
            // A selected property may be reachable without its parent. Compile
            // sibling value shapes, without scheduling their parents as roots.
            #[expect(
                clippy::needless_borrow,
                reason = "retain the approved disjoint sibling counterexample"
            )]
            if t[1] == disjoint && value(&t[2]) == "true" {
                for parent in shapes.subjects(&property_link, &node) {
                    for prop in shapes.object_terms(&parent, &property_link) {
                        for child in shapes.object_terms(prop, &qualified) {
                            if reachable.insert(child.to_owned()) {
                                pending.push(child.to_owned());
                            }
                        }
                    }
                }
            }
            // Discover every member of a valid list, including IRIs and
            // members behind named tails. Invalid lists are diagnosed only
            // when actually evaluated (e.g. skip deactivated constraints).
            if logical_lists.iter().any(|p| p == t[1])
                && scanned.insert(t[2].to_owned())
                && let Ok(members) = rdf_list(&shapes, t[2])
            {
                for member in members {
                    if (member.starts_with('<') || member.starts_with("_:"))
                        && !reachable.contains(member)
                    {
                        reachable.insert(member.to_owned());
                        pending.push(member.to_owned());
                    }
                }
            }
            if (t[2].starts_with("_:") || link_iris.iter().any(|p| t[1] == p.as_str()))
                && (t[2].starts_with("_:") || t[2].starts_with('<'))
                && reachable.insert(t[2].to_owned())
            {
                pending.push(t[2].to_owned());
            }
        }
    }
    // Parameter predicates link custom constraints implicitly to their shapes.
    for component in shapes.subjects(
        &iri(&format!("{RDF}type")),
        &iri(&format!("{SH}ConstraintComponent")),
    ) {
        let mut pending = vec![component];
        while let Some(node) = pending.pop() {
            queries.check()?;
            if reachable.insert(node.clone()) {
                pending.extend(
                    shapes
                        .outgoing(&node)
                        .filter(|t| {
                            t[2].starts_with("_:") || link_iris.iter().any(|p| t[1] == p.as_str())
                        })
                        .map(|t| t[2].to_owned()),
                );
            }
        }
    }
    visit_shape_rows(
        &shapes,
        &reachable,
        || queries.check(),
        |t| {
            ensure!(
                t[1] != sh_iri!("js") && t[1] != sh_iri!("rule"),
                "SHACL JS/rules are outside inference=none, advanced=false validation"
            );
            Ok(())
        },
    )?;
    validate_composed(
        &data,
        &queries,
        &shapes,
        &reachable,
        &foci,
        ValidationLimits {
            max_depth,
            work_budget,
        },
        caches,
    )
}

fn visit_shape_rows(
    shapes: &ShapeGraph<'_>,
    reachable: &BTreeSet<String>,
    mut check: impl FnMut() -> Result<()>,
    mut visit: impl FnMut([&str; 3]) -> Result<()>,
) -> Result<()> {
    check()?;
    // Sparse selections can seek directly to their subject ranges. Keep the
    // sequential walk when many distinct subjects could require seeks.
    if let Some(graph) = shapes.external()
        && reachable.len().saturating_mul(8) >= graph.triples.len()
    {
        for row in &graph.triples {
            check()?;
            if reachable.contains(&row[0]) {
                visit([row[0].as_str(), row[1].as_str(), row[2].as_str()])?;
            }
        }
        return check();
    }
    for subject in reachable {
        check()?;
        for row in shapes.outgoing(subject) {
            check()?;
            visit(row)?;
        }
    }
    check()
}

const SHAPES_IRI_PREFIX: &str = concat!("<", sh_iri!());
const OWL_IMPORTS: &str = "<http://www.w3.org/2002/07/owl#imports>";
const MAX_ADMISSION_PROBES: usize = 128;

fn supported_shapes_predicate(local: &str) -> bool {
    let supported = "targetClass targetNode targetSubjectsOf targetObjectsOf target targetType path inversePath alternativePath zeroOrMorePath oneOrMorePath zeroOrOnePath property node class datatype nodeKind minCount maxCount minExclusive minInclusive maxExclusive maxInclusive minLength maxLength pattern flags languageIn uniqueLang equals disjoint lessThan lessThanOrEquals not and or xone in hasValue closed ignoredProperties qualifiedValueShape qualifiedMinCount qualifiedMaxCount qualifiedValueShapesDisjoint deactivated severity message name description order group defaultValue select ask prefixes declare prefix namespace parameter optional returnType validator sparql labelTemplate";
    supported.split_whitespace().any(|p| p == local)
}

fn admit_embedded_shapes(
    pack: &PackV4,
    shapes: GraphSource<'_>,
    scope: Option<&Execution<'_>>,
) -> Result<()> {
    let has_predicate = |predicate| {
        pack.matching(None, Some(predicate), None, None, targets::data_view())
            .next()
            .is_some()
    };
    if pack.term_id(OWL_IMPORTS).is_some_and(has_predicate) {
        return admit_shapes(shapes.in_scope(scope)?, scope);
    }
    // The canonical dictionary is sorted, so the SHACL IRI prefix is one
    // interval. Only terms used as predicates can fail admission.
    let terms = pack.terms();
    let first = terms.partition_point(|term| term.as_str() < SHAPES_IRI_PREFIX);
    for (offset, term) in terms[first..].iter().enumerate() {
        let Some(local) = term.strip_prefix(SHAPES_IRI_PREFIX) else {
            break;
        };
        crate::rdf_graph::check_scope(scope)?;
        let local = local.strip_suffix('>').expect("validated Pack IRI");
        if offset == MAX_ADMISSION_PROBES
            || (!supported_shapes_predicate(local) && has_predicate((first + offset) as u32))
        {
            // Bound index probes for unusually wide vocabularies and preserve
            // the first diagnostic in the graph's SPO order.
            return admit_shapes(shapes.in_scope(scope)?, scope);
        }
    }
    Ok(())
}

fn admit_shapes(
    shapes: &Graph,
    scope: Option<&ontokiln_reasoner::v4::controlled::Execution<'_>>,
) -> Result<()> {
    for t in &shapes.triples {
        crate::rdf_graph::check_scope(scope)?;
        if let Some(local) = value(&t[1]).strip_prefix(SH) {
            ensure!(
                supported_shapes_predicate(local),
                "unsupported Shapes predicate: {}",
                t[1]
            );
        }
        ensure!(t[1] != OWL_IMPORTS, "remote Shapes imports are unsupported");
    }
    Ok(())
}

fn prefixed_query(shapes: &ShapeGraph<'_>, constraint: &str, query: &str) -> Result<String> {
    let mut prefixes = BTreeMap::new();
    for source in shapes.objects(constraint, &iri(&format!("{SH}prefixes"))) {
        for declaration in shapes.objects(&source, &iri(&format!("{SH}declare"))) {
            let prefix = value(&shapes.one(&declaration, &iri(&format!("{SH}prefix")))?);
            let namespace = value(&shapes.one(&declaration, &iri(&format!("{SH}namespace")))?);
            ensure!(
                prefix
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
                    && !prefix.chars().next().is_some_and(|c| c.is_ascii_digit()),
                "invalid SHACL prefix"
            );
            ensure!(
                !namespace.chars().any(|c| c.is_control()
                    || matches!(c, '<' | '>' | '"' | '{' | '}' | '|' | '^' | '`' | '\\')),
                "invalid SHACL namespace"
            );
            if let Some(previous) = prefixes.insert(prefix.clone(), namespace.clone()) {
                ensure!(
                    previous == namespace,
                    "conflicting SHACL prefix declaration"
                );
            }
        }
    }
    Ok(prefixes
        .iter()
        .map(|(p, n)| format!("PREFIX {p}: <{n}>\n"))
        .collect::<String>()
        + query)
}

impl evaluation::Parameter<String, anyhow::Error> for BTreeMap<String, String> {
    fn with_term(&self, name: &str, term: &String) -> Result<Self> {
        let mut next = self.clone();
        ensure!(
            next.insert(name.to_owned(), term.clone()).is_none(),
            "duplicate SHACL parameter name"
        );
        Ok(next)
    }
    fn overflow() -> anyhow::Error {
        ShaclBudgetExceeded("SHACL parameter binding budget exceeded").into()
    }
}

fn parameter_bindings(
    shapes: &ShapeGraph<'_>,
    declaration: &str,
    instance: &str,
    required: bool,
) -> Result<Vec<BTreeMap<String, String>>> {
    let mut combinations = vec![BTreeMap::new()];
    let parameters = shapes.objects(declaration, &iri(&format!("{SH}parameter")));
    ensure!(
        !parameters.is_empty(),
        "SHACL declaration requires parameters"
    );
    let mut present = false;
    for parameter in parameters {
        let path = shapes.one(&parameter, &iri(&format!("{SH}path")))?;
        ensure!(path.starts_with('<'), "SHACL parameter path must be an IRI");
        let expanded = value(&path);
        let name = expanded.rsplit(['#', '/']).next().unwrap_or(&expanded);
        ensure!(
            ![
                "this",
                "value",
                "path",
                "PATH",
                "currentShape",
                "shapesGraph"
            ]
            .contains(&name),
            "reserved SHACL parameter name"
        );
        oxigraph::model::Variable::new(name)?;
        let values = shapes.objects(instance, &path);
        let optional = shapes
            .objects(&parameter, &iri(&format!("{SH}optional")))
            .iter()
            .any(|v| value(v) == "true");
        if values.is_empty() {
            if optional {
                continue;
            }
            ensure!(!required, "SHACL target parameter is missing");
            return Ok(vec![]);
        }
        present = true;
        let terms = values.into_iter().collect::<Vec<_>>();
        combinations = evaluation::product(&combinations, name, &terms, 4096)?;
    }
    Ok(if present || required {
        combinations
    } else {
        vec![]
    })
}

fn list_room(items: usize) -> bool {
    items < 256
}

fn rdf_list<'a>(shapes: &'a ShapeGraph<'_>, head: &'a str) -> Result<Vec<&'a str>> {
    const NIL: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>";
    const FIRST: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>";
    const REST: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>";
    let mut node = head;
    let mut result = vec![];
    let mut seen = BTreeSet::new();
    while node != NIL {
        ensure!(
            seen.insert(node) && list_room(result.len()),
            "invalid or oversized SHACL list"
        );
        result.push(shapes.one_term(node, FIRST)?);
        node = shapes.one_term(node, REST)?;
    }
    Ok(result)
}

impl path::Graph<String, anyhow::Error> for ShapeGraph<'_> {
    fn iri(key: &String) -> bool {
        key.starts_with('<')
    }

    fn first(&self, key: &String, local: &str) -> Option<String> {
        self.objects(key, &iri(&format!("{SH}{local}")))
            .into_iter()
            .next()
    }

    fn list(&self, head: &String) -> Result<Vec<String>> {
        Ok(rdf_list(self, head)?
            .into_iter()
            .map(str::to_owned)
            .collect())
    }

    fn single(child: String) -> Vec<String> {
        vec![child]
    }

    fn copy(key: &String) -> String {
        key.clone()
    }

    fn limit() -> anyhow::Error {
        ShaclBudgetExceeded("SHACL path depth budget exceeded").into()
    }

    fn join(before: &str, between: &str, after: &str, children: Vec<String>) -> String {
        format!("{before}{}{after}", children.join(between))
    }
}

// The SELECT evaluator enumerates graph nodes even for a pre-bound
// variable. SHACL has a fixed focus. A focus absent from the data can
// still reach itself without consuming an edge (SPARQL 18.5).
fn allows_empty_path(graph: &ShapeGraph<'_>, key: &String, fuel: usize) -> Result<bool> {
    use path::{Node, Op};
    ensure!(
        fuel > 0,
        ShaclBudgetExceeded("SHACL path depth budget exceeded")
    );
    let Node::Apply(op, children) = path::resolve(graph, key)? else {
        return Ok(false);
    };
    match op {
        Op::Star | Op::Optional => Ok(true),
        Op::Plus | Op::Inverse | Op::Sequence | Op::Alternative => {
            let any = matches!(op, Op::Alternative);
            for child in &children {
                if allows_empty_path(graph, child, fuel - 1)? == any {
                    return Ok(any);
                }
            }
            Ok(!any)
        }
    }
}

// The native graph API requires a predicate immediately below Inverse.
// Push reversal to the leaves once, before publishing the cached schema.
// The original shapes still drive SPARQL rendering and delegated checks.
fn native_path(path: &SHACLPath, reversed: bool) -> SHACLPath {
    use SHACLPath::*;
    match path {
        Predicate { .. } => {
            if reversed {
                SHACLPath::inverse(path.clone())
            } else {
                path.clone()
            }
        }
        Inverse { path } => native_path(path, !reversed),
        Sequence { paths } => {
            let mut steps: Vec<_> = paths.iter().map(|p| native_path(p, reversed)).collect();
            if reversed {
                steps.reverse();
            }
            SHACLPath::sequence(steps)
        }
        Alternative { paths } => {
            SHACLPath::alternative(paths.iter().map(|p| native_path(p, reversed)).collect())
        }
        ZeroOrMore { path } => SHACLPath::zero_or_more(native_path(path, reversed)),
        OneOrMore { path } => SHACLPath::one_or_more(native_path(path, reversed)),
        ZeroOrOne { path } => SHACLPath::zero_or_one(native_path(path, reversed)),
    }
}

fn native_schema(mut schema: SchemaIR) -> Result<SchemaIR> {
    use shacl_ir::compiled::{
        closed_info::ClosedInfo, property_shape::PropertyShapeIR, shape::ShapeIR,
    };
    let mut replacements = Vec::new();
    for (id, shape) in schema.iter() {
        let ShapeIR::PropertyShape(property) = shape else {
            continue;
        };
        let path = native_path(property.path(), false);
        if &path == property.path() {
            continue;
        }
        // The IR exposes the union used for closed validation, not its
        // original partition into ignored and declared predicates.
        let closed = if shape.closed() {
            ClosedInfo::Yes {
                ignored_properties: Default::default(),
                defined_properties: shape.allowed_properties(),
                allowed_properties: shape.allowed_properties(),
            }
        } else {
            ClosedInfo::No
        };
        let replacement = PropertyShapeIR::new(
            id.clone(),
            path,
            shape.components().clone(),
            shape.targets().clone(),
            shape.property_shapes().clone(),
            closed,
            shape.deactivated(),
            Some(shape.severity()),
            shape.reifier_info(),
        );
        let idx = schema
            .get_shape_idx(id)
            .ok_or_else(|| anyhow::anyhow!("missing SHACL shape index"))?;
        replacements.push((idx, ShapeIR::PropertyShape(Box::new(replacement))));
    }
    for (idx, replacement) in replacements {
        schema
            .add_shape(idx, replacement)
            .map_err(|e| anyhow::anyhow!("invalid SHACL shape: {e}"))?;
    }
    Ok(schema)
}

impl evaluation::Bindings for BTreeMap<String, String> {
    fn set(&mut self, key: &str, value: &str) {
        self.insert(key.into(), value.into());
    }
}

struct Validators<'a, F> {
    queries: &'a PreparedQueries<'a>,
    violation: F,
    shape: &'a str,
}

type SolutionRow = BTreeMap<String, oxrdf::Term>;

impl<F> Validators<'_, F> {
    fn select_rows(&self, text: &str, focus: &str) -> Result<Vec<SolutionRow>> {
        let mut bindings = BTreeMap::new();
        evaluation::scope(&mut bindings, focus, self.shape);
        let (answer, rows) = self.queries.constraint_bindings(text, &bindings)?;
        ensure!(answer.is_none(), "SHACL constraint requires SELECT");
        Ok(rows)
    }
}

impl<F: Fn(&str) -> Value> evaluation::Solution<SolutionRow, Value, anyhow::Error>
    for Validators<'_, F>
{
    fn failed(row: &SolutionRow) -> bool {
        matches!(row.get("failure"), Some(oxrdf::Term::Literal(l))
            if l.datatype() == oxrdf::vocab::xsd::BOOLEAN && matches!(l.value(), "true" | "1"))
    }
    fn failure() -> anyhow::Error {
        anyhow::anyhow!("SHACL SPARQL constraint returned failure=true")
    }
    fn render(&self, row: &SolutionRow) -> Value {
        let mut report = (self.violation)("SPARQLConstraintComponent");
        if let Some(oxrdf::Term::NamedNode(path)) = row.get("path") {
            report["path"] = json!(path.to_string());
        }
        if let Some(term) = row.get("value") {
            let spelling = term.to_string();
            report["value"] = json!(value(&spelling));
            // Keep RDF identity across final report deduplication.
            report["value_term"] = json!(spelling);
        }
        if let Some(oxrdf::Term::Literal(message)) = row.get("message") {
            report["message"] = json!(message.value());
        }
        report
    }
}

impl<F: Fn(&str) -> Value> evaluation::Queries<BTreeMap<String, String>, Value, anyhow::Error>
    for Validators<'_, F>
{
    fn select(&self, query: &str, focus: &str) -> Result<usize> {
        Ok(self.select_rows(query, focus)?.len())
    }
    fn direct_report(&self) -> Value {
        (self.violation)("SPARQLConstraintComponent")
    }
    fn query(
        &self,
        text: &str,
        bindings: &BTreeMap<String, String>,
    ) -> Result<(Option<bool>, usize)> {
        let (boolean, rows) = self.queries.constraint_bindings(text, bindings)?;
        use evaluation::Solution;
        if rows.iter().any(Self::failed) {
            return Err(Self::failure());
        }
        Ok((boolean, rows.len()))
    }
    fn invalid(form: constraints::Form) -> anyhow::Error {
        match form {
            constraints::Form::Ask => anyhow::anyhow!("SHACL ASK validator requires ASK"),
            constraints::Form::Select => anyhow::anyhow!("SHACL SELECT validator requires SELECT"),
        }
    }
    fn report(&self, component: &str, node: &str) -> Value {
        let mut report = self.direct_report();
        report["source_constraint_component"] = json!(value(component));
        report["value"] = json!(value(node));
        report["value_term"] = json!(node);
        report
    }
}

struct Composed<'a, 'data, 'shapes> {
    data: &'a ValidationData<'data>,
    queries: &'a PreparedQueries<'a>,
    shapes: &'a ShapeGraph<'shapes>,
    reachable: &'a BTreeSet<String>,
    native: Option<InMemoryGraph>,
    native_cache: Option<&'a NativeCache>,
    schemas: BTreeMap<String, (Arc<SchemaIR>, ShapeLabelIdx, Option<NativeEngine>)>,
    schema_cache: Option<&'a SchemaCache>,
    schema_configuration: String,
    paths: BTreeMap<String, Option<Rc<PreparedPath>>>,
    // Per validation, never persisted. Only successful singleton native
    // property checks on a graph-independent projection enter this set.
    singleton_passes: BTreeMap<String, BTreeSet<String>>,
    singleton_count: usize,
    without_custom_constraints: BTreeSet<String>,
    cache: BTreeMap<String, FocusCache>,
    unique_visits: bool,
    active: BTreeSet<VisitKey>,
    visits: usize,
    max_depth: usize,
    work_budget: usize,
}
type VisitKey = (String, String);

struct PreparedPath {
    key: String,
    rendered: String,
    query: Option<String>,
    nullable: Cell<Option<bool>>,
}

impl PreparedPath {
    fn allows_empty(&self, shapes: &ShapeGraph<'_>, queries: &PreparedQueries<'_>) -> Result<bool> {
        if let Some(nullable) = self.nullable.get() {
            return Ok(nullable);
        }
        let nullable = allows_empty_path(shapes, &self.key, 32)?;
        queries.check()?;
        self.nullable.set(Some(nullable));
        Ok(nullable)
    }
}

impl budget::Session<VisitKey, Vec<Value>, anyhow::Error> for Composed<'_, '_, '_> {
    fn cached(&self, key: &VisitKey) -> Option<Vec<Value>> {
        self.cached_rows(&key.0, &key.1).cloned()
    }

    fn enter(&mut self, key: &VisitKey) -> Option<usize> {
        self.active.insert(key.clone()).then_some(self.active.len())
    }

    fn charge(&mut self, next: usize) {
        self.visits = next;
    }

    fn inner(&mut self, key: &VisitKey) -> Result<Vec<Value>> {
        self.evaluate_inner(&key.0, &key.1)
    }

    fn leave(&mut self, key: &VisitKey) {
        self.active.remove(key);
    }

    fn save(&mut self, key: VisitKey, result: &Vec<Value>) {
        if !self.unique_visits {
            let (shape, key) = key;
            self.cache.entry(shape).or_default().save(key, result);
        }
    }

    fn reject(reason: budget::Stop) -> anyhow::Error {
        match reason {
            budget::Stop::Cycle => {
                anyhow::anyhow!("recursive SHACL shape evaluation is unsupported")
            }
            budget::Stop::Depth => {
                ShaclBudgetExceeded("SHACL validation depth budget exceeded").into()
            }
            budget::Stop::Work => ShaclBudgetExceeded("SHACL evaluation budget exceeded").into(),
        }
    }
}

#[derive(Default)]
struct FocusCache {
    cache: BTreeMap<String, Vec<Value>>,
}

impl FocusCache {
    #[expect(clippy::ptr_arg, reason = "preserve the verified cached-report copy")]
    fn save(&mut self, key: String, result: &Vec<Value>) {
        self.cache.insert(key, result.clone());
    }
}

impl Composed<'_, '_, '_> {
    fn cached_rows(&self, shape: &str, focus: &str) -> Option<&Vec<Value>> {
        self.cache.get(shape)?.cache.get(focus)
    }

    fn evaluate(&mut self, shape: &str, focus: &str) -> Result<Vec<Value>> {
        self.queries.check()?;
        if let Some(rows) = self.cached_rows(shape, focus) {
            return Ok(rows.clone());
        }
        self.evaluate_key(Self::visit_key(shape, focus))
    }

    fn conforms(&mut self, shape: &str, focus: &str) -> Result<bool> {
        self.queries.check()?;
        if let Some(rows) = self.cached_rows(shape, focus) {
            return Ok(rows.is_empty());
        }
        self.evaluate_key(Self::visit_key(shape, focus))
            .map(|rows| rows.is_empty())
    }

    fn visit_key(shape: &str, focus: &str) -> VisitKey {
        (shape.to_owned(), focus.to_owned())
    }

    fn evaluate_key(&mut self, key: VisitKey) -> Result<Vec<Value>> {
        budget::evaluate(self, key, self.max_depth, self.visits, self.work_budget)
    }

    fn prepare_path(&mut self, shape: &str) -> Result<Option<Rc<PreparedPath>>> {
        if let Some(path) = self.paths.get(shape) {
            return Ok(path.clone());
        }
        let key = self
            .shapes
            .objects(shape, sh_iri!("path"))
            .into_iter()
            .next();
        let plan = if let Some(key) = key {
            let rendered = path::render(self.shapes, &key, 32)?;
            let query = (!rendered.starts_with('<'))
                .then(|| format!("SELECT ?this ?v WHERE {{ ?this {rendered} ?v }}"));
            Some(Rc::new(PreparedPath {
                key,
                rendered,
                query,
                nullable: Cell::new(None),
            }))
        } else {
            None
        };
        self.queries.check()?;
        self.paths.insert(shape.to_owned(), plan.clone());
        Ok(plan)
    }

    fn evaluate_inner(&mut self, shape: &str, focus: &str) -> Result<Vec<Value>> {
        if self
            .shapes
            .objects(shape, sh_iri!("deactivated"))
            .iter()
            .any(|t| value(t) == "true")
        {
            return Ok(vec![]);
        }
        let prepared_path = self.prepare_path(shape)?;
        let path = prepared_path.as_ref().map(|plan| plan.rendered.as_str());
        let mut values = if let Some(plan) = &prepared_path {
            if let Some(query) = &plan.query {
                self.queries
                    .select_focus(query, focus)?
                    .into_iter()
                    .filter_map(|row| row.get("v").map(ToString::to_string))
                    .collect::<BTreeSet<_>>()
            } else {
                // Preserve the SELECT ?this ?v budget of the general path
                // evaluator when taking this indexed IRI-path fast path.
                let mut values = BTreeSet::new();
                let mut bytes = 0usize;
                self.data
                    .visit_objects(focus, &plan.rendered, self.queries.scope(), |value| {
                        bytes = bytes.saturating_add(focus.len().saturating_add(value.len()));
                        ensure!(
                            values.len() < 4096 && bytes <= 1024 * 1024,
                            ShaclBudgetExceeded("SHACL SELECT result budget exceeded")
                        );
                        values.insert(value.to_owned());
                        Ok(())
                    })?;
                values
            }
        } else {
            BTreeSet::from([focus.to_owned()])
        };
        if values.is_empty()
            && let Some(plan) = &prepared_path
            && !plan.key.starts_with('<')
            && plan.allows_empty(self.shapes, self.queries)?
        {
            ensure!(
                focus.len().saturating_mul(2) <= 1024 * 1024,
                ShaclBudgetExceeded("SHACL SELECT result budget exceeded")
            );
            values.insert(focus.to_owned());
        }
        if !self.schemas.contains_key(shape) {
            let delegated = [
                "property",
                "hasValue",
                "languageIn",
                "equals",
                "disjoint",
                "lessThan",
                "lessThanOrEquals",
                "node",
                "not",
                "or",
                "and",
                "xone",
                "sparql",
                "qualifiedValueShape",
                "qualifiedMinCount",
                "qualifiedMaxCount",
                "qualifiedValueShapesDisjoint",
            ];
            let compile = || {
                let targets = TARGETS.map(|p| iri(&format!("{SH}{p}")));
                let delegated = delegated.map(|p| iri(&format!("{SH}{p}")));
                let mut rows = Vec::new();
                visit_shape_rows(
                    self.shapes,
                    self.reachable,
                    || self.queries.check(),
                    |t| {
                        if !targets.iter().chain(&delegated).any(|p| t[1] == p.as_str()) {
                            charge_native(self.queries.scope(), NativeShaclStage::Graph, 1)?;
                            rows.push(t.map(str::to_owned));
                        }
                        Ok(())
                    },
                )?;
                let mut graph = Graph {
                    triples: rows.into_iter().collect(),
                };
                graph.triples.insert([
                    shape.into(),
                    iri(&format!("{RDF}type")),
                    iri(&format!(
                        "{SH}{}",
                        if path.is_some() {
                            "PropertyShape"
                        } else {
                            "NodeShape"
                        }
                    )),
                ]);
                // Closed constraints need the allowed property paths, without their delegated constraints.
                if self
                    .shapes
                    .objects(shape, sh_iri!("closed"))
                    .iter()
                    .any(|v| value(v) == "true")
                {
                    for child in self.shapes.objects(shape, sh_iri!("property")) {
                        graph
                            .triples
                            .retain(|t| t[0] != child || t[1] == iri(&format!("{SH}path")));
                        graph
                            .triples
                            .insert([shape.into(), iri(&format!("{SH}property")), child]);
                    }
                }
                self.queries.check()?;
                charge_native(
                    self.queries.scope(),
                    NativeShaclStage::Graph,
                    graph.triples.len(),
                )?;
                let schema = SchemaIR::from_str(
                    &graph.nt(),
                    &RDFFormat::NTriples,
                    None,
                    &ReaderMode::default(),
                )
                .map_err(|e| anyhow::anyhow!("SHACL compilation failed: {e}"))
                .and_then(native_schema)?;
                self.queries.check()?;
                Ok(schema)
            };
            let schema = if let Some(cache) = self.schema_cache {
                cache.get_or_compile(
                    &self.schema_configuration,
                    shape,
                    self.queries.scope(),
                    compile,
                )?
            } else {
                Arc::new(compile()?)
            };
            let label = schema
                .iter()
                .find(|(id, _)| {
                    let text = id.to_string();
                    text == shape || text == value(shape)
                })
                .map(|(id, _)| id)
                .ok_or_else(|| anyhow::anyhow!("compiled SHACL shape unavailable"))?;
            let index = schema.get_shape_idx(label).expect("enumerated shape label");
            // Both the index and the runner belong to this immutable schema.
            self.schemas.insert(shape.to_owned(), (schema, index, None));
        }
        let (schema, index, runner) = self.schemas.get_mut(shape).expect("prepared shape");
        let compiled = schema
            .get_shape_from_idx(index)
            .expect("prepared shape index");
        // Delegated-only shapes avoid building a second representation of the graph.
        let mut violations = evaluation::native(
            compiled.closed(),
            !compiled.components().is_empty(),
            !compiled.property_shapes().is_empty(),
            focus,
            |focus: &str| -> Result<Vec<Value>> {
                let term = native_term(focus)?;
                let scope = self.queries.scope();
                // Same shape and lexical singleton imply the same value-local
                // outcome. Never cache a violation (it names a focus), a
                // class check, a node shape, or a metered call. The path,
                // visit budget and delegated checks still run per focus.
                let singleton = values.first().filter(|v| {
                    scope.is_none()
                        && path.is_some()
                        && values.len() == 1
                        && matches!(term, oxrdf::Term::NamedNode(_) | oxrdf::Term::BlankNode(_))
                        && shape.len() <= 256
                        && v.len() <= 256
                });
                if let Some(v) = singleton
                    && self
                        .singleton_passes
                        .get(shape)
                        .is_some_and(|set| set.contains(v))
                {
                    return Ok(Vec::new());
                }
                let local = if self.native_cache.is_some_and(|cache| cache.get().is_none())
                    && matches!(self.data, ValidationData::Pack { .. })
                {
                    let embedded = match self.data {
                        ValidationData::Pack {
                            pack,
                            graph: GraphSource::Embedded(_),
                        } => Some(*pack),
                        _ => None,
                    };
                    charge_native(scope, NativeShaclStage::Graph, values.len())?;
                    value_graph(compiled, &term, path, &values, embedded, scope, || {
                        crate::rdf_graph::check_scope(scope)
                    })?
                } else {
                    None
                };
                let report = if let Some(projection) = local {
                    let rows =
                        validate_projected(compiled, projection, term, schema, scope, || {
                            crate::rdf_graph::check_scope(scope)
                        })?;
                    if rows.is_empty()
                        && self.singleton_count < 2048
                        && let Some(v) = singleton
                        && !compiled.components().iter().any(|c| {
                            matches!(c, shacl_ir::compiled::component_ir::ComponentIR::Class(_))
                        })
                    {
                        self.singleton_passes
                            .entry(shape.to_owned())
                            .or_default()
                            .insert(v.clone());
                        self.singleton_count += 1;
                    }
                    rows
                } else {
                    let native = if let Some(cache) = self.native_cache {
                        cache.get_or_build(scope, || native_graph(self.data, scope))?
                    } else {
                        if self.native.is_none() {
                            self.native = Some(native_graph(self.data, scope)?);
                        }
                        self.native.as_ref().expect("prepared native graph")
                    };
                    let targets = FocusNodes::single(term);
                    let runner = runner.get_or_insert_with(NativeEngine::new);
                    if let Some(scope) = scope {
                        if compiled.closed() {
                            charge_native(Some(scope), NativeShaclStage::Constraint, 1)?;
                        }
                        let mut metered = NativeMeter { runner, scope };
                        compiled.validate(
                            native,
                            &mut metered,
                            Some(&targets),
                            Some(compiled),
                            schema,
                        )
                    } else {
                        compiled.validate(native, runner, Some(&targets), Some(compiled), schema)
                    }
                    .map_err(|e| anyhow::anyhow!("SHACL execution failed: {e}"))?
                };
                native_rows(shape, focus, path, &values, &report, scope, || {
                    crate::rdf_graph::check_scope(scope)
                })
            },
        )?;
        let message = self
            .shapes
            .objects(shape, sh_iri!("message"))
            .iter()
            .next()
            .map(|s| value(s))
            .unwrap_or_else(|| "SHACL nested constraint violation".into());
        // Equal display strings can denote distinct RDF terms. Keep the
        // original spelling through the final JSON sort and deduplication.
        let violation = |component: &str| {
            json!({
                "focus_node": value(focus),
                "focus_term": focus,
                "path": path,
                "message": message,
                "source_shape": value(shape),
                "source_constraint_component": format!("{SH}{component}"),
                "shape_ref": value(shape)
            })
        };
        violations.extend(original_values(
            self.data,
            compiled,
            &values,
            self.queries.scope(),
            violation,
        )?);
        violations.extend(self.pairs(shape, focus, &values, violation)?);
        violations.extend(language_values(
            self.shapes,
            shape,
            &values,
            self.queries.scope(),
            violation,
        )?);
        for required in self.shapes.objects(shape, sh_iri!("hasValue")) {
            if !values.contains(&required) {
                violations.push(violation("HasValueConstraintComponent"));
            }
        }
        let api = Validators {
            queries: self.queries,
            violation: &violation,
            shape,
        };
        for constraint in self.shapes.objects(shape, sh_iri!("sparql")) {
            if self
                .shapes
                .objects(&constraint, sh_iri!("deactivated"))
                .iter()
                .any(|t| value(t) == "true")
            {
                continue;
            }
            let query = value(&self.shapes.one(&constraint, sh_iri!("select"))?);
            let query = prefixed_query(self.shapes, &constraint, &query)?;
            let query = crate::query::shacl_path(&query, path)?;
            let declared = self
                .shapes
                .object_terms(&constraint, sh_iri!("message"))
                .next()
                .map(value);
            let source = value(&constraint);
            let direct = Validators {
                queries: self.queries,
                shape,
                violation: |component: &str| {
                    let mut report = violation(component);
                    report["source_constraint"] = json!(source);
                    if let Some(message) = &declared {
                        report["message"] = json!(message);
                    }
                    report
                },
            };
            if self.queries.has_result_fields(&query)? {
                let rows = direct.select_rows(&query, focus)?;
                violations.extend(evaluation::solutions(&direct, &rows)?);
            } else {
                violations.extend(evaluation::direct(&direct, &query, focus)?);
            }
        }
        if !self.without_custom_constraints.contains(shape) {
            let mut applies = false;
            for component in self
                .shapes
                .subjects(&iri(&format!("{RDF}type")), sh_iri!("ConstraintComponent"))
            {
                for mut bindings in parameter_bindings(self.shapes, &component, shape, false)? {
                    applies = true;
                    evaluation::scope(&mut bindings, focus, shape);
                    let validators = self.shapes.objects(&component, sh_iri!("validator"));
                    ensure!(
                        !validators.is_empty(),
                        "SHACL custom constraint validator is missing"
                    );
                    for validator in &validators {
                        let ask = self.shapes.objects(validator, sh_iri!("ask"));
                        let select = self.shapes.objects(validator, sh_iri!("select"));
                        let form =
                            constraints::declaration(ask.len(), select.len()).ok_or_else(|| {
                                anyhow::anyhow!("SHACL validator must declare one ASK or SELECT")
                            })?;
                        let text =
                            value(ask.iter().chain(select.iter()).next().expect("one query"));
                        let text = prefixed_query(self.shapes, validator, &text)?;
                        let text = crate::query::shacl_path(&text, path)?;
                        for node in &values {
                            if let Some(report) = evaluation::check(
                                &api,
                                &mut bindings,
                                form,
                                &text,
                                &component,
                                node,
                            )? {
                                violations.push(report);
                            }
                        }
                    }
                }
            }
            if !applies {
                self.queries.check()?;
                self.without_custom_constraints.insert(shape.to_owned());
            }
        }
        for child in self.shapes.objects(shape, sh_iri!("property")) {
            for node in &values {
                let start = violations.len();
                violations.extend(self.evaluate(&child, node)?);
                // A cached child can be reached from different target nodes.
                // Annotate this visit only, leaving the cached result reusable.
                if node != focus {
                    for row in &mut violations[start..] {
                        let via = row
                            .as_object_mut()
                            .expect("violation object")
                            .entry("via")
                            .or_insert_with(|| json!([]));
                        via.as_array_mut().expect("parent visits").push(json!({
                            "shape_term": shape, "focus_term": focus
                        }));
                    }
                }
            }
        }
        // Keep the parent focus and the actual value separate through report deduplication.
        let value_violation = |component: &str, node: &str| {
            let mut row = violation(component);
            row["value"] = json!(value(node));
            row["value_term"] = json!(node);
            row
        };
        for child in self.shapes.objects(shape, sh_iri!("node")) {
            for node in &values {
                if !self.conforms(&child, node)? {
                    violations.push(value_violation("NodeConstraintComponent", node));
                }
            }
        }
        for child in self.shapes.objects(shape, sh_iri!("not")) {
            for node in &values {
                if self.conforms(&child, node)? {
                    violations.push(value_violation("NotConstraintComponent", node));
                }
            }
        }
        for (local, component, kind) in [
            ("or", "OrConstraintComponent", Logical::Any),
            ("and", "AndConstraintComponent", Logical::All),
            ("xone", "XoneConstraintComponent", Logical::ExactlyOne),
        ] {
            let predicate = iri(&format!("{SH}{local}"));
            for head in self.shapes.object_terms(shape, &predicate) {
                let children = rdf_list(self.shapes, head)?;
                for node in &values {
                    if !constraints::combine(kind, &children, &mut |child: &&str| {
                        self.conforms(child, node)
                    })? {
                        violations.push(value_violation(component, node));
                    }
                }
            }
        }
        for child in self.shapes.objects(shape, sh_iri!("qualifiedValueShape")) {
            let mut siblings = BTreeSet::new();
            if self
                .shapes
                .objects(shape, sh_iri!("qualifiedValueShapesDisjoint"))
                .iter()
                .any(|t| value(t) == "true")
            {
                for parent in self.shapes.subjects(&iri(&format!("{SH}property")), shape) {
                    for property in self.shapes.objects(&parent, &iri(&format!("{SH}property"))) {
                        siblings.extend(
                            self.shapes
                                .objects(&property, &iri(&format!("{SH}qualifiedValueShape"))),
                        );
                    }
                }
                // SHACL §4.7.3 excludes the value shape itself, even if another
                // property of the same parent also references that value shape.
                siblings.remove(&child);
            }
            let siblings: Vec<_> = siblings.into_iter().collect();
            let mut count = 0;
            for node in &values {
                let passed = self.conforms(&child, node)?;
                if constraints::qualifies(passed, &siblings, |sibling: &String| {
                    self.conforms(sibling, node)
                })? {
                    count += 1u64;
                }
            }
            for (local, component) in [
                ("qualifiedMinCount", "QualifiedMinCountConstraintComponent"),
                ("qualifiedMaxCount", "QualifiedMaxCountConstraintComponent"),
            ] {
                for bound in self.shapes.objects(shape, &iri(&format!("{SH}{local}"))) {
                    let bound = value(&bound).parse::<u64>()?;
                    if constraints::outside(local == "qualifiedMinCount", count, bound) {
                        violations.push(violation(component));
                    }
                }
            }
        }
        ensure!(
            violations.len() <= self.work_budget,
            ShaclBudgetExceeded("SHACL report budget exceeded")
        );
        Ok(violations)
    }
}

fn charge_native(
    scope: Option<&Execution<'_>>,
    stage: NativeShaclStage,
    amount: usize,
) -> Result<()> {
    if let Some(scope) = scope {
        scope.charge_native_shacl(stage, amount)?;
    }
    Ok(())
}

/// Each native invocation has exactly one explicitly supplied focus. Rudof
/// 0.2.12 sometimes puts the shape there and omits the source (e.g. closed,
/// uniqueLang). Keep the invocation keys and original path spelling instead.
fn native_rows(
    shape: &str,
    focus_term: &str,
    path: Option<&str>,
    values: &BTreeSet<String>,
    report: &[shacl_validation::validation_report::result::ValidationResult],
    scope: Option<&Execution<'_>>,
    check: impl Fn() -> Result<()>,
) -> Result<Vec<Value>> {
    use rudof_rdf::rdf_core::term::Object;
    let window = 256;
    // The two counts bound the total across passes, including spelling
    // expansion and language diagnostics, to 250 items in a short report.
    let short = values.len() <= 10 && report.len() <= 10;
    if short && !report.is_empty() {
        check()?;
    }
    let periodic = || if short { Ok(()) } else { check() };
    let charge = |amount| charge_native(scope, NativeShaclStage::Report, amount);
    let mut literal_results = false;
    let mut language_results = false;
    for candidates in report.chunks(window) {
        periodic()?;
        charge(candidates.len())?;
        literal_results = literal_results
            || candidates
                .iter()
                .any(|r| matches!(r.value(), Some(Object::Literal(_))));
        language_results = language_results
            || candidates.iter().any(|r| {
                r.message()
                    .is_some_and(|m| m.starts_with("Unique lang failed for lang "))
            });
        if literal_results && language_results {
            break;
        }
    }
    // Reversing a Rudof literal conversion can change its datatype (decimal
    // becomes double) or normalize lexical spelling. Join native values back
    // to their original terms using both datatype and native representation.
    let mut originals = HashMap::new();
    if literal_results {
        for (lexical_index, spelling) in values.iter().enumerate() {
            if lexical_index.is_multiple_of(window) {
                periodic()?;
                charge((values.len() - lexical_index).min(window))?;
            }
            if !spelling.starts_with('"') {
                continue;
            }
            let Object::Literal(lit) = Object::try_from(native_term(spelling)?)? else {
                anyhow::bail!("expected native literal")
            };
            originals
                .entry((lit.datatype(), lit))
                .or_insert_with(Vec::new)
                .push(spelling);
        }
    }
    let mut rows = Vec::new();
    let mut recovered = HashMap::new();
    let mut labels = None;
    let mut row = |component: &str, message: &str| {
        let (focus, source) = labels.get_or_insert_with(|| (value(focus_term), value(shape)));
        json!({
            "focus_node": focus.as_str(), "focus_term": focus_term, "path": path,
            "message": message,
            "source_shape": source.as_str(), "shape_ref": source.as_str(),
            "source_constraint_component": component
        })
    };
    let mut emit = |component: &str, message: &str, spelling: Option<&str>| -> Result<()> {
        if rows.len().is_multiple_of(window) {
            periodic()?;
        }
        charge(1)?;
        let row = row(component, message);
        rows.push(match spelling {
            Some(spelling) => with_value(row, spelling),
            None => row,
        });
        Ok(())
    };
    // Rudof 0.2.12 formats duplicate languages from an unordered set.
    // Use the original sorted terms solely to render an existing failure.
    // Do not split a human message on commas inside RDF literals.
    let mut languages: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    if language_results {
        for (language_index, text) in values.iter().enumerate() {
            if language_index.is_multiple_of(window) {
                periodic()?;
                charge((values.len() - language_index).min(window))?;
            }
            if text.starts_with('"')
                && let oxrdf::Term::Literal(lit) = native_term(text)?
                && let Some(lang) = lit.language()
            {
                languages
                    .entry(lang.to_ascii_lowercase())
                    .or_default()
                    .push(text);
            }
        }
    }
    for (result_index, result) in report.iter().enumerate() {
        if result_index.is_multiple_of(window) {
            periodic()?;
            charge((report.len() - result_index).min(window))?;
        }
        let Object::Iri(component) = result.component() else {
            anyhow::bail!("SHACL component must be an IRI")
        };
        // shacl_ir 0.2.9 returns parameter IRIs (e.g. sh:class)
        // for Core components but a component IRI for sh:closed.
        let mut component = component.as_str().to_owned();
        let Some(local) = component.strip_prefix(SH) else {
            anyhow::bail!("unknown SHACL component")
        };
        // These need the original lexical form or the outgoing value triples.
        // They are checked by original_values against the same compiled IR.
        if matches!(
            local,
            "ClosedConstraintComponent" | "pattern" | "minLength" | "maxLength"
        ) {
            continue;
        }
        if !component.ends_with("ConstraintComponent") {
            let Some(first) = component.get_mut(SH.len()..SH.len() + 1) else {
                anyhow::bail!("unknown SHACL component")
            };
            first.make_ascii_uppercase();
            component.push_str("ConstraintComponent");
        }
        let mut message = result.message().unwrap_or("SHACL violation");
        let rendered;
        if component.ends_with("#UniqueLangConstraintComponent")
            && let Some((tag, _)) = message
                .strip_prefix("Unique lang failed for lang ")
                .and_then(|m| m.split_once(" with values: "))
            && let Some(terms) = languages.get(&tag.to_ascii_lowercase())
            && terms.len() > 1
        {
            charge(terms.len())?;
            rendered = format!(
                "Unique lang failed for lang {tag} with values: {}",
                terms.join(", ")
            );
            message = &rendered;
        }
        if let Some(Object::Literal(lit)) = result.value() {
            // Several lexical forms can normalize to the same native value.
            // Expand that bucket just once per component and diagnostic.
            let std::collections::hash_map::Entry::Vacant(entry) =
                recovered.entry((component, result.message(), lit.datatype(), lit))
            else {
                continue;
            };
            let spellings = originals
                .get(&(lit.datatype(), lit.clone()))
                .ok_or_else(|| anyhow::anyhow!("cannot recover original SHACL literal"))?;
            for spelling in spellings {
                emit(&entry.key().0, message, Some(spelling))?;
            }
            entry.insert(());
        } else if let Some(object) = result.value() {
            ensure!(
                !matches!(object, Object::Triple { .. }),
                "unsupported SHACL triple value"
            );
            let term = oxrdf::Term::from(object.clone());
            emit(&component, message, Some(&term.to_string()))?;
        } else {
            emit(&component, message, None)?;
        }
    }
    check()?;
    Ok(rows)
}

/// Use the compiled Rudof regex and allowed predicates, but keep the
/// original RDF lexical form and each offending triple (SHACL §§4.4, 4.8).
fn original_values(
    data: &ValidationData<'_>,
    compiled: &shacl_ir::compiled::shape::ShapeIR,
    values: &BTreeSet<String>,
    scope: Option<&ontokiln_reasoner::v4::controlled::Execution<'_>>,
    violation: impl Fn(&str) -> Value,
) -> Result<Vec<Value>> {
    use shacl_ir::compiled::component_ir::ComponentIR;
    let mut rows = Vec::new();
    if compiled.closed() {
        let allowed: BTreeSet<_> = compiled
            .allowed_properties()
            .iter()
            .map(|p| iri(p.as_str()))
            .collect();
        for node in values {
            data.visit_outgoing(node, scope, |predicate, object| {
                charge_native(scope, NativeShaclStage::Constraint, 1)?;
                if !allowed.contains(predicate) {
                    ensure!(
                        rows.len() < 4096,
                        ShaclBudgetExceeded("SHACL closed report budget exceeded")
                    );
                    charge_native(scope, NativeShaclStage::Report, 1)?;
                    let mut row = with_value(violation("ClosedConstraintComponent"), object);
                    row["path"] = json!(predicate);
                    row["subject_term"] = json!(node);
                    rows.push(row);
                }
                Ok(())
            })?;
        }
    }
    let mut lexical_offset = 0usize;
    let mut checked_lexical = false;
    for check in compiled.components() {
        let component = match check {
            ComponentIR::Pattern(_) => "PatternConstraintComponent",
            ComponentIR::MinLength(_) => "MinLengthConstraintComponent",
            ComponentIR::MaxLength(_) => "MaxLengthConstraintComponent",
            _ => continue,
        };
        charge_native(scope, NativeShaclStage::Constraint, values.len())?;
        for node in values {
            if lexical_offset == 0 {
                crate::rdf_graph::check_scope(scope)?;
                checked_lexical = true;
            }
            lexical_offset = (lexical_offset + 1) % 256;
            let text = value(node);
            let pass = !node.starts_with("_:")
                && match check {
                    ComponentIR::Pattern(pattern) => pattern.match_str(&text),
                    ComponentIR::MinLength(limit) => {
                        text.chars().count() as isize >= limit.min_length()
                    }
                    ComponentIR::MaxLength(limit) => {
                        text.chars().count() as isize <= limit.max_length()
                    }
                    _ => unreachable!(),
                };
            if !pass {
                charge_native(scope, NativeShaclStage::Report, 1)?;
                let mut result = violation(component);
                result["value"] = Value::String(text);
                result["value_term"] = json!(node);
                rows.push(result);
            }
        }
    }
    if checked_lexical {
        crate::rdf_graph::check_scope(scope)?;
    }
    Ok(rows)
}

fn with_value(mut result: Value, node: &str) -> Value {
    result["value"] = json!(value(node));
    result["value_term"] = json!(node);
    result
}

// W3C SHACL §4.4.4 uses basic language ranges, not exact tag membership.
fn language_values(
    shapes: &ShapeGraph<'_>,
    shape: &str,
    values: &BTreeSet<String>,
    scope: Option<&Execution<'_>>,
    violation: impl Fn(&str) -> Value,
) -> Result<Vec<Value>> {
    let mut rows = Vec::new();
    for head in shapes.object_terms(shape, sh_iri!("languageIn")) {
        crate::rdf_graph::check_scope(scope)?;
        let ranges = rdf_list(shapes, head)?
            .into_iter()
            .map(|term| {
                let oxrdf::Term::Literal(range) = native_term(term)? else {
                    anyhow::bail!("sh:languageIn requires string ranges")
                };
                ensure!(
                    range.datatype() == oxrdf::vocab::xsd::STRING,
                    "sh:languageIn requires string ranges"
                );
                Ok(range.value().to_ascii_lowercase())
            })
            .collect::<Result<Vec<_>>>()?;
        // The RDF list cap is 256. A window covers at most 256 range
        // comparisons and uses the same cap on values for an empty list.
        let values_per_window = 256 / ranges.len().max(1);
        for (index, node) in values.iter().enumerate() {
            if index.is_multiple_of(values_per_window) {
                crate::rdf_graph::check_scope(scope)?;
            }
            let matches = match native_term(node)? {
                // OxRDF normalizes language tags to ASCII lowercase when parsing.
                oxrdf::Term::Literal(literal) => literal.language().is_some_and(|tag| {
                    ranges.iter().any(|r| {
                        r == "*"
                            || tag == r
                            || tag
                                .strip_prefix(r)
                                .is_some_and(|suffix| suffix.starts_with('-'))
                    })
                }),
                _ => false,
            };
            if !matches {
                rows.push(with_value(violation("LanguageInConstraintComponent"), node));
            }
        }
        // No partially assembled language report escapes on stop.
        crate::rdf_graph::check_scope(scope)?;
    }
    Ok(rows)
}

fn native_term(term: &str) -> Result<oxrdf::Term> {
    if let Some(label) = term.strip_prefix("_:") {
        // Preserve the N-Triples boundary. Term parsing can truncate internal
        // consecutive dots, while the blank node constructor permits colons.
        ensure!(
            !label.contains(':'),
            "SHACL input failed: invalid blank node label"
        );
        oxrdf::BlankNode::new(label)
            .map(oxrdf::Term::BlankNode)
            .map_err(|e| anyhow::anyhow!("SHACL input failed: {e}"))
    } else {
        term.parse::<oxrdf::Term>()
            .map_err(|e| anyhow::anyhow!("SHACL input failed: {e}"))
    }
}

fn add_native(
    graph: &mut InMemoryGraph,
    s: &oxrdf::Term,
    p: &oxrdf::Term,
    o: &oxrdf::Term,
) -> Result<()> {
    let subject: oxrdf::NamedOrBlankNodeRef<'_> = match s {
        oxrdf::Term::NamedNode(node) => node.as_ref().into(),
        oxrdf::Term::BlankNode(node) => node.as_ref().into(),
        _ => anyhow::bail!("SHACL input failed: subject must be an IRI or blank node"),
    };
    let predicate = match p {
        oxrdf::Term::NamedNode(node) => node.as_ref(),
        _ => anyhow::bail!("SHACL input failed: predicate must be an IRI"),
    };
    graph.add_triple_ref(subject, predicate, o.as_ref())?;
    Ok(())
}

struct ValueProjection {
    graph: InMemoryGraph,
    // An overlapping Class path still reads its graph.
    values: Option<ValueNodes<InMemoryGraph>>,
}

// value_graph admitted a leaf and this runner lives for one focus.
fn validate_projected(
    shape: &ShapeIR,
    projection: ValueProjection,
    focus: oxrdf::Term,
    schema: &SchemaIR,
    scope: Option<&Execution<'_>>,
    mut check: impl FnMut() -> Result<()>,
) -> Result<Vec<ValidationResult>> {
    if shape.deactivated() {
        return Ok(Vec::new());
    }
    let ValueProjection { graph, values } = projection;
    let mut native = NativeEngine::new();
    let mut metered;
    let runner: &mut dyn Engine<InMemoryGraph> = match scope {
        Some(scope) => {
            metered = NativeMeter {
                runner: &mut native,
                scope,
            };
            &mut metered
        }
        None => &mut native,
    };
    let values = match values {
        Some(values) => values,
        None => {
            check()?;
            shape
                .value_nodes(&graph, &FocusNodes::single(focus), runner)
                .map_err(|e| anyhow::anyhow!("SHACL execution failed: {e}"))?
        }
    };
    let mut rows = Vec::new();
    for component in shape.components() {
        check()?;
        rows.extend(
            runner
                .evaluate(
                    &graph,
                    shape,
                    component,
                    &values,
                    Some(shape),
                    shape.path(),
                    schema,
                )
                .map_err(|e| anyhow::anyhow!("SHACL execution failed: {e}"))?,
        );
    }
    Ok(rows)
}

// A node shape sees the explicit singleton focus, even a literal. Its
// value-local components require no triples. For a direct predicate,
// the indexed path already read all distinct closure values with the usual
// budgets. Embedded classes can add a bounded type neighborhood.
// Closed shapes, reification and unknown components use the original graph.
// Delegated constraints continue to receive the original ValidationData.
fn value_graph(
    shape: &shacl_ir::compiled::shape::ShapeIR,
    focus: &oxrdf::Term,
    path: Option<&str>,
    values: &BTreeSet<String>,
    embedded: Option<&PackV4>,
    scope: Option<&Execution<'_>>,
    mut check: impl FnMut() -> Result<()>,
) -> Result<Option<ValueProjection>> {
    use shacl_ir::compiled::component_ir::ComponentIR;
    let wrong_path = match (shape.path(), path) {
        (None, None) => false,
        (Some(SHACLPath::Predicate { pred }), Some(path)) => path != iri(pred.as_str()),
        _ => true,
    };
    let value_local = |component: &ComponentIR| {
        matches!(
            component,
            ComponentIR::MinCount(_)
                | ComponentIR::MaxCount(_)
                | ComponentIR::NodeKind(_)
                | ComponentIR::Datatype(_)
                | ComponentIR::MinInclusive(_)
                | ComponentIR::MaxInclusive(_)
                | ComponentIR::MinExclusive(_)
                | ComponentIR::MaxExclusive(_)
                | ComponentIR::MinLength(_)
                | ComponentIR::MaxLength(_)
                | ComponentIR::Pattern(_)
                | ComponentIR::UniqueLang(_)
                | ComponentIR::In(_)
        )
    };
    if wrong_path
        || shape.closed()
        || shape.reifier_info().is_some()
        || !shape.property_shapes().is_empty()
        || shape.components().is_empty()
        || !shape
            .components()
            .iter()
            .all(|component| value_local(component) || matches!(component, ComponentIR::Class(_)))
    {
        return Ok(None);
    }
    // Class is the only eligible component that needs graph context.
    let has_class = shape
        .components()
        .iter()
        .any(|component| !value_local(component));
    if has_class && embedded.is_none() {
        return Ok(None);
    }
    let mut graph = InMemoryGraph::new();
    let projected = if let Some(path) = path {
        let predicate = native_term(path)?;
        let overlap = has_class
            && matches!(
                path,
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>"
                    | "<http://www.w3.org/2000/01/rdf-schema#subClassOf>"
            );
        let subject = matches!(focus, oxrdf::Term::NamedNode(_) | oxrdf::Term::BlankNode(_));
        let mut objects = HashSet::new();
        for (index, object) in values.iter().enumerate() {
            if index % 256 == 0 {
                check()?;
            }
            if overlap {
                add_native(&mut graph, focus, &predicate, &native_term(object)?)?;
            } else {
                let object = native_term(object)?;
                ensure!(
                    subject,
                    "SHACL input failed: subject must be an IRI or blank node"
                );
                ensure!(
                    matches!(predicate, oxrdf::Term::NamedNode(_)),
                    "SHACL input failed: predicate must be an IRI"
                );
                objects.insert(object);
            }
        }
        if overlap {
            None
        } else {
            // Rudof skips invalid path subjects and keeps valid empty sets.
            let entry = subject.then(|| (focus.clone(), FocusNodes::new(objects)));
            Some(ValueNodes::new(entry.into_iter()))
        }
    } else {
        Some(ValueNodes::new(std::iter::once((
            focus.clone(),
            FocusNodes::single(focus.clone()),
        ))))
    };
    if has_class
        && let Some(pack) = embedded
        && !add_class_context(pack, &mut graph, values, scope, &mut check)?
    {
        return Ok(None);
    }
    let graph = ValueProjection {
        graph,
        values: projected,
    };
    check()?;
    Ok(Some(graph))
}

fn add_class_context(
    pack: &PackV4,
    graph: &mut InMemoryGraph,
    values: &BTreeSet<String>,
    scope: Option<&Execution<'_>>,
    mut check: impl FnMut() -> Result<()>,
) -> Result<bool> {
    let Some(rdf_type) = pack.term_id("<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>") else {
        return Ok(true);
    };
    // A wider visit can reuse the complete native graph across focus nodes.
    let mut remaining = 4096;
    let mut types = BTreeSet::new();
    let decode = |id| native_term(pack.term(id).expect("validated Pack term"));
    let mut insert = |[s, p, o]: [u32; 3]| add_native(graph, &decode(s)?, &decode(p)?, &decode(o)?);
    for value in values {
        check()?;
        let Some(subject) = pack.term_id(value) else {
            continue;
        };
        if !visit_class_rows(
            pack,
            subject,
            rdf_type,
            &mut remaining,
            scope,
            &mut check,
            |row| {
                types.insert(row[2]);
                insert(row)
            },
        )? {
            return Ok(false);
        }
    }
    // The pinned native Class validator reads one subclass step from each type.
    if let Some(subclass) = pack.term_id("<http://www.w3.org/2000/01/rdf-schema#subClassOf>") {
        for subject in types {
            if !visit_class_rows(
                pack,
                subject,
                subclass,
                &mut remaining,
                scope,
                &mut check,
                &mut insert,
            )? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn visit_class_rows(
    pack: &PackV4,
    subject: u32,
    predicate: u32,
    remaining: &mut usize,
    scope: Option<&Execution<'_>>,
    mut check: impl FnMut() -> Result<()>,
    mut visit: impl FnMut([u32; 3]) -> Result<()>,
) -> Result<bool> {
    check()?;
    let view = targets::data_view();
    let width = pack
        .matching(Some(subject), Some(predicate), None, None, view)
        .size_hint()
        .1
        .expect("bounded physical Pack range");
    let Some(left) = remaining.checked_sub(width) else {
        return Ok(false);
    };
    // Charge the physical range before deduplication or any native inserts.
    charge_native(scope, NativeShaclStage::Graph, width)?;
    *remaining = left;
    for row in pack.checked_union_triples(Some(subject), Some(predicate), None, view, check) {
        visit(row?)?;
    }
    Ok(true)
}

enum PackNativeTerms {
    Dense(Vec<Option<oxrdf::Term>>),
    Sparse(HashMap<u32, oxrdf::Term>),
}

fn build_pack_native(
    pack: &PackV4,
    mut terms: PackNativeTerms,
    check: Option<impl FnMut() -> std::io::Result<()>>,
) -> Result<InMemoryGraph> {
    let mut graph = InMemoryGraph::new();
    let decode = |id| native_term(pack.term(id).expect("validated Pack term"));
    let mut add = |ids: [u32; 3]| -> Result<()> {
        let [s, p, o] = match &mut terms {
            PackNativeTerms::Dense(terms) => {
                for id in ids {
                    let slot = &mut terms[id as usize];
                    if slot.is_none() {
                        *slot = Some(decode(id)?);
                    }
                }
                ids.map(|id| terms[id as usize].as_ref().expect("decoded Pack term"))
            }
            PackNativeTerms::Sparse(terms) => {
                for id in ids {
                    if let std::collections::hash_map::Entry::Vacant(entry) = terms.entry(id) {
                        entry.insert(decode(id)?);
                    }
                }
                ids.map(|id| &terms[&id])
            }
        };
        add_native(&mut graph, s, p, o)?;
        Ok(())
    };
    if let Some(mut check) = check {
        for ids in pack.checked_union_triples(None, None, None, targets::data_view(), &mut check) {
            add(ids?)?;
        }
        check()?;
    } else {
        for ids in pack.union_triples(None, None, None, targets::data_view()) {
            add(ids)?;
        }
    }
    Ok(graph)
}

fn native_graph(data: &ValidationData<'_>, scope: Option<&Execution<'_>>) -> Result<InMemoryGraph> {
    crate::rdf_graph::check_scope(scope)?;
    let _build = profile::native_build();
    let packed = match data {
        ValidationData::Pack {
            pack,
            graph: crate::rdf_graph::GraphSource::Resident(_),
        } => {
            charge_native(scope, NativeShaclStage::Graph, pack.quad_count())?;
            charge_native(scope, NativeShaclStage::Graph, pack.term_count())?;
            Some((*pack, PackNativeTerms::Dense(vec![None; pack.term_count()])))
        }
        // Graph names can occupy most of the dictionary while contributing no
        // terms to the native union. Allocate sparse entries only for used IDs.
        ValidationData::Pack {
            pack,
            graph: crate::rdf_graph::GraphSource::Embedded(_),
        } => {
            charge_native(scope, NativeShaclStage::Graph, pack.quad_count())?;
            Some((*pack, PackNativeTerms::Sparse(HashMap::new())))
        }
        _ => None,
    };
    if let Some((pack, terms)) = packed {
        return build_pack_native(pack, terms, scope.map(|scope| move || scope.check()));
    }

    let mut graph = InMemoryGraph::new();
    let triples = &data.graph(scope)?.triples;
    charge_native(scope, NativeShaclStage::Graph, triples.len())?;
    let mut terms = HashMap::new();
    for (index, term) in triples.iter().flatten().enumerate() {
        if index % 256 == 0 {
            crate::rdf_graph::check_scope(scope)?;
        }
        if !terms.contains_key(term.as_str()) {
            terms.insert(term.as_str(), native_term(term)?);
        }
    }
    for (index, [s, p, o]) in triples.iter().enumerate() {
        if index % 256 == 0 {
            crate::rdf_graph::check_scope(scope)?;
        }
        add_native(
            &mut graph,
            &terms[s.as_str()],
            &terms[p.as_str()],
            &terms[o.as_str()],
        )?;
    }
    crate::rdf_graph::check_scope(scope)?;
    Ok(graph)
}

struct ValidationLimits {
    max_depth: usize,
    work_budget: usize,
}

// Field order matches the ordinary JSON object on the wire.
#[derive(serde::Serialize)]
pub(crate) struct Validation<R> {
    #[serde(rename = "checked_shapes")]
    pub(crate) checked: usize,
    pub(crate) conforms: bool,
    pub(crate) report: ValidationReport<R>,
    #[serde(rename = "violations")]
    pub(crate) count: usize,
}

#[derive(serde::Serialize)]
pub(crate) struct ValidationReport<R> {
    conforms: bool,
    coverage: Vec<Value>,
    engine: Value,
    kernel: Value,
    target_count: usize,
    violations: Vec<R>,
}

impl ValidationReport<Value> {
    pub(crate) fn into_value(result: Self) -> Value {
        let coverage = result.coverage;
        let violations = Value::Array(result.violations);
        Value::Object(
            [
                ("conforms".into(), Value::Bool(result.conforms)),
                ("violations".into(), violations),
                ("coverage".into(), Value::Array(coverage)),
                ("target_count".into(), Value::from(result.target_count)),
                ("kernel".into(), result.kernel),
                ("engine".into(), result.engine),
            ]
            .into_iter()
            .collect(),
        )
    }
}

pub(crate) trait ValidationRow: report::Row {
    fn prepare(rows: Vec<Value>, scope: Option<&Execution<'_>>) -> Result<Vec<Self>>;
}

impl ValidationRow for Value {
    fn prepare(rows: Vec<Value>, _scope: Option<&Execution<'_>>) -> Result<Vec<Self>> {
        Ok(rows)
    }
}

fn first_report_focus(row: &Value) -> Option<&Value> {
    let (key, focus) = row.as_object()?.iter().next()?;
    (key == "focus_node" && focus.is_string()).then_some(focus)
}

fn encode_report_keys(
    left: &Value,
    right: &Value,
    left_key: &mut Vec<u8>,
    right_key: &mut Vec<u8>,
) {
    left_key.clear();
    right_key.clear();
    serde_json::to_writer(left_key, left).expect("JSON value written to a vector");
    serde_json::to_writer(right_key, right).expect("JSON value written to a vector");
}

fn compare_report_rows() -> impl FnMut(&Value, &Value) -> std::cmp::Ordering {
    let mut left_key = Vec::new();
    let mut right_key = Vec::new();
    move |left, right| {
        let have_focus_order = if let (Some(a), Some(b)) =
            (first_report_focus(left), first_report_focus(right))
            && a != b
        {
            encode_report_keys(a, b, &mut left_key, &mut right_key);
            // A differing byte before either focus ends decides the row order.
            !left_key.starts_with(&right_key) && !right_key.starts_with(&left_key)
        } else {
            false
        };
        if !have_focus_order {
            encode_report_keys(left, right, &mut left_key, &mut right_key);
        }
        left_key.cmp(&right_key)
    }
}

impl report::Row for Value {
    fn extend(rows: &mut Vec<Self>, more: Vec<Self>) {
        rows.extend(more);
    }
    fn sort(rows: &mut Vec<Self>) {
        profile::begin_report();
        rows.sort_by(compare_report_rows());
    }
    fn dedup(rows: &mut Vec<Self>) {
        rows.dedup();
    }
}

impl<R: ValidationRow> report::Evaluation<String, R, anyhow::Error> for Composed<'_, '_, '_> {
    fn visit(&mut self, shape: &String, node: &String) -> Result<Vec<R>> {
        let rows = self.evaluate(shape, node)?;
        let scope = self.queries.scope();
        charge_native(scope, NativeShaclStage::Report, rows.len())?;
        R::prepare(rows, scope)
    }
    fn check(&self) -> Result<()> {
        self.queries.check()?;
        self.data.check_error()
    }
}

impl report::Checkpoint<anyhow::Error> for Option<&Execution<'_>> {
    fn poll(&mut self) -> Result<()> {
        crate::rdf_graph::check_scope(*self)
    }
}

// A single group schedules distinct foci. Its pathless root passes that
// same focus to each distinct property shape, and those children never
// call back into Composed. In this case no later visit can use a saved row.
fn distinct_report_visits(
    groups: &[report::Group<String>],
    shapes: &ShapeGraph<'_>,
    mut check: impl FnMut() -> Result<()>,
) -> Result<bool> {
    let [group] = groups else {
        return Ok(false);
    };
    let simple = |shape: &str| {
        [
            sh_iri!("node"),
            sh_iri!("not"),
            sh_iri!("and"),
            sh_iri!("or"),
            sh_iri!("xone"),
            sh_iri!("qualifiedValueShape"),
        ]
        .into_iter()
        .all(|predicate| shapes.object_terms(shape, predicate).next().is_none())
    };
    if group.nodes.len() < 2
        || shapes
            .object_terms(&group.shape, sh_iri!("path"))
            .next()
            .is_some()
        || !simple(&group.shape)
    {
        return Ok(false);
    }
    for child in shapes.object_terms(&group.shape, sh_iri!("property")) {
        check()?;
        if shapes
            .object_terms(child, sh_iri!("property"))
            .next()
            .is_some()
            || !simple(child)
        {
            return Ok(false);
        }
    }
    check()?;
    Ok(true)
}

fn validate_composed<R: ValidationRow>(
    data: &ValidationData<'_>,
    queries: &PreparedQueries<'_>,
    shapes: &ShapeGraph<'_>,
    reachable: &BTreeSet<String>,
    foci: &[report::Group<String>],
    limits: ValidationLimits,
    caches: Option<ValidationCaches<'_>>,
) -> Result<Validation<R>> {
    let schema_configuration = if caches.is_some() {
        let mut hash = Sha256::new();
        if let Some(shapes) = shapes.external() {
            hash.update((shapes.triples.len() as u64).to_le_bytes());
            for term in shapes.triples.iter().flatten() {
                hash.update((term.len() as u64).to_le_bytes());
                hash.update(term.as_bytes());
            }
        } else {
            hash.update(b"embedded");
        }
        hash.update((reachable.len() as u64).to_le_bytes());
        for term in reachable {
            hash.update((term.len() as u64).to_le_bytes());
            hash.update(term.as_bytes());
        }
        format!("{:x}", hash.finalize())
    } else {
        String::new()
    };
    let (schemas, cache, active, visits) = isolation::validation();
    let unique_visits = distinct_report_visits(foci, shapes, || queries.check())?;
    let context = Composed {
        data,
        queries,
        shapes,
        reachable,
        native: None,
        native_cache: caches.map(|c| c.native),
        schema_cache: caches.map(|c| c.schemas),
        schema_configuration,
        schemas,
        paths: BTreeMap::new(),
        singleton_passes: BTreeMap::new(),
        singleton_count: 0,
        without_custom_constraints: BTreeSet::new(),
        cache,
        unique_visits,
        active,
        visits,
        max_depth: limits.max_depth,
        work_budget: limits.work_budget,
    };
    let result = match queries.scope() {
        Some(scope) => report::aggregate_checked(foci, context, Some(scope))?,
        None => report::aggregate(foci, context)?,
    };
    let coverage = result
        .coverage
        .iter()
        .map(|group| {
            json!({
                "shape": value(&group.shape),
                "target_count": group.nodes.len(),
                "focus_nodes": group.nodes
            })
        })
        .collect::<Vec<_>>();
    Ok(Validation {
        checked: result.checked,
        count: result.count,
        conforms: result.conforms,
        report: ValidationReport {
            conforms: result.conforms,
            coverage,
            engine: json!({"name": "ontokiln-rust-shacl", "version": env!("CARGO_PKG_VERSION")}),
            kernel: crate::identity::kernel(),
            target_count: result.targets,
            violations: result.violations,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_property_child_preserves_the_exact_visit_budget() {
        let data = Graph {
            triples: BTreeSet::from([
                ["<urn:a>", "<urn:edge>", "<urn:shared>"].map(str::to_owned),
                ["<urn:b>", "<urn:edge>", "<urn:shared>"].map(str::to_owned),
            ]),
        };
        let data = ValidationData::Memory(data.indexed().with_spo());
        let queries = data.prepare_queries().unwrap();
        let groups = [report::Group {
            shape: "<urn:S>".into(),
            nodes: vec!["<urn:a>".into(), "<urn:b>".into()],
        }];
        let simple = Graph {
            triples: BTreeSet::from([
                ["<urn:S>", sh_iri!("property"), "<urn:P>"].map(str::to_owned),
                ["<urn:P>", sh_iri!("path"), "<urn:edge>"].map(str::to_owned),
            ]),
        };
        let shape = ShapeGraph::Memory(simple.indexed().with_spo());
        assert!(distinct_report_visits(&groups, &shape, || Ok(())).unwrap());
        let error =
            distinct_report_visits(&groups, &shape, || anyhow::bail!("cancelled")).unwrap_err();
        assert_eq!(error.to_string(), "cancelled");

        let mut nested = simple;
        nested.triples.extend(
            [
                ["<urn:P>", sh_iri!("and"), "_:first"],
                [
                    "_:first",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>",
                    "<urn:child>",
                ],
                [
                    "_:first",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>",
                    "_:second",
                ],
                [
                    "_:second",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>",
                    "<urn:child>",
                ],
                [
                    "_:second",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>",
                ],
                ["<urn:child>", sh_iri!("hasValue"), "<urn:shared>"],
            ]
            .map(|row| row.map(str::to_owned)),
        );
        let shape = ShapeGraph::Memory(nested.indexed().with_spo());
        let reachable = ["<urn:S>", "<urn:P>", "<urn:child>", "_:first", "_:second"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        let run = |work_budget| {
            validate_composed::<Value>(
                &data,
                &queries,
                &shape,
                &reachable,
                &groups,
                ValidationLimits {
                    max_depth: 3,
                    work_budget,
                },
                None,
            )
        };
        let complete = run(5).expect("four root and property visits, one shared child visit");
        assert!(complete.conforms);
        let too_small = run(4).err().expect("one visit below the actual work");
        assert_eq!(too_small.to_string(), "SHACL evaluation budget exceeded");
    }

    #[test]
    fn report_rows_keep_compact_json_order_with_reused_keys() {
        let ordered = [
            json!({"message": ""}),
            json!({"message": "A", "nested": [1, 10]}),
            json!({"message": "A", "nested": [1, 2]}),
            json!({"message": "\""}),
            json!({"message": "\""}),
            json!({"message": "\\a"}),
            json!({"message": "字"}),
        ];
        let mut rows: Vec<_> = [6, 2, 4, 1, 3, 5, 0]
            .into_iter()
            .map(|index| ordered[index].clone())
            .collect();
        <Value as report::Row>::sort(&mut rows);
        assert_eq!(rows, ordered);
    }

    #[test]
    fn report_focus_preview_matches_the_full_json_order() {
        let mut rows = vec![
            json!({"focus_node": "ex:focus", "message": "z"}),
            json!({"focus_node": "ex:focus", "message": "a"}),
            json!({"focus_node": "ex:focus space", "message": "other"}),
            json!({"focus_node": "ex:focus\"", "value": "quoted"}),
            json!({"focus_node": "字", "message": "unicode"}),
            json!({"focus_node": "", "message": "empty"}),
            json!({"before_focus": "key", "focus_node": "ex:focus"}),
            json!({"focus_node": 32, "message": "non-string"}),
            json!({"message": "no focus"}),
        ];
        // Every input ordering gives the same reference order. Focus ties
        // compare suffixes, including when the input arrives in reverse.
        let mut expected = rows.clone();
        expected.sort_by_key(Value::to_string);
        for _ in 0..rows.len() {
            let mut actual = rows.clone();
            <Value as report::Row>::sort(&mut actual);
            assert_eq!(actual, expected);
            rows.rotate_left(1);
        }
    }
}
