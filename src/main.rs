//! OntoKiln: one Pack v4 compiler and immutable in-memory reasoner.
//!
//! The public CLI only builds, queries, validates and inspects Pack v4.
//! Applications embed OntologyEngine directly and own its lifecycle.
use anyhow::{Context, Result, bail, ensure};
use clap::{Parser, Subcommand, ValueEnum};
use ontokiln::engine::{OntologyEngine, controlled, explain};
use ontokiln::{
    delivery::{self, Measurement, Recipe},
    diff, scenario,
};
use ontokiln_compiler::v4::Source;
use ontokiln_compiler::v4_materialize::Rule;
use ontokiln_pack::v4::{PackV4, View};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::{fs, io};

#[derive(Parser)]
#[command(
    version,
    about = "Compile and query an immutable in-memory RDF Pack v4"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Build a complete materialized Pack v4 and persist it.
    Build {
        /// Directory containing .ttl/.nt/.trig/.nq, or an explicit JSON Source array.
        #[arg(long)]
        sources: PathBuf,
        #[arg(long)]
        pack: PathBuf,
        #[arg(long, default_value = "rdfs-supported-v1")]
        profile: String,
        /// Optional ontology-rule-ir/v1 JSON file or JSON Rule array.
        #[arg(long)]
        rules: Option<PathBuf>,
        /// Emit stage measurements on stderr.
        #[arg(long)]
        analyze: bool,
        /// Include the ordered user rules in the JSON build receipt.
        #[arg(long)]
        include_recipe: bool,
        /// Trusted complete baseline. --sources must still contain every current document.
        #[arg(long)]
        previous_pack: Option<PathBuf>,
        /// Verify the previous Pack against a separately trusted manifest.
        #[arg(long, requires = "previous_pack")]
        previous_manifest: Option<PathBuf>,
        /// Before saving, compare with an independent full build.
        #[arg(long, requires = "previous_pack")]
        verify_full: bool,
    },
    /// Execute local SELECT / ASK against an immutable Pack v4.
    Query {
        #[arg(long)]
        pack: PathBuf,
        #[arg(
            long,
            required_unless_present_any = ["scenario","infer"],
            conflicts_with_all = ["scenario","infer"]
        )]
        query: Option<PathBuf>,
        /// Evaluate Rule IR against this view and return just the new physical quads.
        #[arg(long, conflicts_with = "scenario")]
        infer: Option<PathBuf>,
        /// Report candidate plans without execution.
        #[arg(long)]
        estimate: bool,
        /// Admit only plans within this work budget. Recheck on every charge.
        #[arg(long)]
        max_work: Option<u64>,
        /// Bytes for the fixed-capacity execution arena, including output IDs.
        #[arg(long)]
        max_memory_bytes: Option<u64>,
        /// Evaluate a finite RDF input program with ordered temporary facts.
        #[arg(long,conflicts_with_all=["derived","allow_truncation"])]
        scenario: Option<PathBuf>,
        /// Re-run and check the complete scenario report.
        #[arg(long, requires = "scenario")]
        verify_scenario: Option<PathBuf>,
        /// Maximum number of complete input assignments (default 256).
        #[arg(long, requires = "scenario")]
        max_worlds: Option<usize>,
        #[arg(long, value_enum, default_value_t = ViewMode::Closure)]
        view: ViewMode,
        /// Ordered request-local CONSTRUCT or SELECT s/p/o file. Repeat up to 32 times.
        #[arg(long)]
        derived: Vec<PathBuf>,
        /// Limit distinct temporary facts across all derived queries (default 100000).
        #[arg(long)]
        max_derived_facts: Option<u64>,
        /// Limit accepted intermediate triples including duplicates (default 1000000).
        #[arg(long)]
        max_intermediate_rows: Option<u64>,
        /// Execute with operator statistics. Diagnostic JSON goes to stderr.
        #[arg(long)]
        analyze: bool,
        /// Cooperative query deadline, excluding Pack loading.
        #[arg(long)]
        timeout_ms: Option<u64>,
        /// Cap Dataset rows consumed by the evaluator.
        #[arg(long)]
        max_scan_rows: Option<u64>,
        /// Cap successful tuples across all plan nodes, including the root.
        #[arg(long)]
        max_plan_rows: Option<u64>,
        /// Cap join candidate pairs and correlated probes.
        #[arg(long)]
        max_join_candidates: Option<u64>,
        /// Cap initial and successor items in transitive property paths.
        #[arg(long)]
        max_path_steps: Option<u64>,
        /// Cap ORDER BY comparisons between rows.
        #[arg(long)]
        max_sort_comparisons: Option<u64>,
        /// Limit simultaneous join, sort, group and distinct buffer entries.
        #[arg(long)]
        max_buffered_rows: Option<u64>,
        /// Reject SELECT answers larger than this limit.
        #[arg(long)]
        max_rows: Option<u64>,
        /// Allow a partial SELECT on the output limit only.
        #[arg(long, requires = "max_rows")]
        allow_truncation: bool,
    },
    /// Validate a Pack v4 using its own Shapes or one or more external Shapes documents.
    Validate {
        #[arg(long)]
        pack: PathBuf,
        #[arg(long)]
        shapes: Vec<PathBuf>,
        /// Root shape RDF term, e.g. <urn:Shape>. Repeat for multiple roots.
        #[arg(long)]
        shape: Vec<String>,
        /// Restrict validation to one RDF term, e.g. <urn:node>.
        #[arg(long)]
        focus: Option<String>,
        /// Link violations to Shape definitions and exact physical Pack matches.
        #[arg(long)]
        provenance: bool,
        /// Emit validation time and process memory sample on stderr.
        #[arg(long)]
        analyze: bool,
    },
    /// Verify a Pack v4 and print its semantic metadata.
    Inspect {
        #[arg(long)]
        pack: PathBuf,
        #[command(flatten)]
        evidence: EvidenceArgs,
        /// Compare this Pack to a second trusted Pack.
        #[arg(long, conflicts_with = "explain")]
        compare: Option<PathBuf>,
        #[command(flatten)]
        files: diff::Files,
    },
}

#[derive(clap::Args)]
struct EvidenceArgs {
    /// Explain a physical [graph-or-null, subject, predicate, object] JSON fact.
    #[arg(long)]
    explain: Option<PathBuf>,
    /// Original ordered user Rule IR, as supplied to build.
    #[arg(long, requires = "explain")]
    rules: Option<PathBuf>,
    /// Build response or recipe matching the current Pack.
    #[arg(long, requires = "explain", conflicts_with = "rules")]
    recipe: Option<PathBuf>,
    /// Check the Pack against a trusted manifest before explanation or replay.
    #[arg(long, requires = "explain")]
    manifest: Option<PathBuf>,
    /// Check a saved explanation against the supplied goal instead of searching.
    #[arg(long, requires = "explain")]
    verify: Option<PathBuf>,
    /// Maximum proof steps (default 64).
    #[arg(long, requires = "explain")]
    max_steps: Option<usize>,
    /// Maximum candidate rows in proof search (default 65536).
    #[arg(long, requires = "explain", conflicts_with = "verify")]
    max_visits: Option<usize>,
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    pack_sha256: String,
    proof: explain::Proof,
}

const MAX_EVIDENCE: usize = 16 * 1024 * 1024;

fn bounded_json<T: serde::de::DeserializeOwned>(path: &Path, max: usize) -> Result<T> {
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take((max + 1) as u64)
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= max, explain::Error::Exhausted);
    Ok(serde_json::from_slice(&bytes)?)
}

fn explain_pack(path: &Path, goal: &Path, args: &EvidenceArgs) -> Result<()> {
    let target = bounded_json(goal, 1024 * 1024)?;
    let limits = explain::Limits::default();
    let max_steps = args.max_steps.unwrap_or(limits.max_steps);
    let rules = rules(args.rules.as_deref())?;
    // Bind the digest and the decoder to one read, including on replacement.
    let (pack, pack_sha256) = if let Some(path_manifest) = &args.manifest {
        let manifest: Value = serde_json::from_slice(&fs::read(path_manifest)?)?;
        let pack = ontokiln::artifact::load_pack(path, &manifest)?;
        let digest = manifest["pack"]["sha256"]
            .as_str()
            .context("missing verified Pack digest")?;
        (pack, digest.to_owned())
    } else {
        PackV4::load_with_digest(path)?
    };
    let engine = if let Some(path) = &args.recipe {
        Recipe::read(path)?.explainer(&pack)?
    } else {
        explain::Explainer::new(&pack, &rules)?
    };
    if let Some(input) = &args.verify {
        let saved: Evidence = bounded_json(input, MAX_EVIDENCE)?;
        ensure!(
            saved.pack_sha256 == pack_sha256,
            explain::Error::SnapshotMismatch
        );
        engine.verify(&target, &saved.proof, max_steps)?;
        println!(
            "{}",
            json!({"status":"verified","steps":saved.proof.steps.len(),"pack_sha256":pack_sha256})
        );
    } else {
        let proof = engine.explain(
            &target,
            explain::Limits {
                max_steps,
                max_visits: args.max_visits.unwrap_or(limits.max_visits),
            },
        )?;
        let mut bytes = serde_json::to_vec(&Evidence { pack_sha256, proof })?;
        bytes.push(b'\n');
        ensure!(bytes.len() <= MAX_EVIDENCE, explain::Error::Exhausted);
        io::stdout().lock().write_all(&bytes)?;
    }
    Ok(())
}

#[derive(Clone, Copy, ValueEnum)]
enum ViewMode {
    Asserted,
    Inferred,
    Closure,
}
impl From<ViewMode> for View {
    fn from(view: ViewMode) -> Self {
        match view {
            ViewMode::Asserted => Self::Asserted,
            ViewMode::Inferred => Self::Inferred,
            ViewMode::Closure => Self::Closure,
        }
    }
}

fn format_for(path: &Path) -> Result<&'static str> {
    Ok(match path.extension().and_then(|v| v.to_str()) {
        Some("ttl") => "turtle",
        Some("nt") => "ntriples",
        Some("trig") => "trig",
        Some("nq") => "nquads",
        _ => bail!("unsupported RDF input extension: {}", path.display()),
    })
}

fn source(path: PathBuf, document_id: String) -> Result<Source> {
    let file_type = fs::symlink_metadata(&path)?.file_type();
    ensure!(file_type.is_file(), "RDF source must be a regular file");
    let bytes = fs::read(&path)?;
    Ok(Source {
        format: format_for(&path)?.to_owned(),
        expected_sha256: format!("{:x}", Sha256::digest(bytes)),
        document_id,
        path,
        base_iri: None,
    })
}

fn sources(input: &Path) -> Result<Vec<Source>> {
    if input.is_dir() {
        let mut files = Vec::new();
        for file in walkdir::WalkDir::new(input).follow_links(false) {
            let file = file?;
            if !file.file_type().is_file() || format_for(file.path()).is_err() {
                continue;
            }
            let path = file.path().to_path_buf();
            let relative = path.strip_prefix(input)?.to_string_lossy().into_owned();
            files.push(source(path, relative)?);
        }
        files.sort_by(|a, b| a.document_id.cmp(&b.document_id));
        ensure!(!files.is_empty(), "no RDF source documents");
        Ok(files)
    } else {
        let sources: Vec<Source> = serde_json::from_slice(
            &fs::read(input).with_context(|| format!("read {}", input.display()))?,
        )?;
        ensure!(!sources.is_empty(), "source manifest is empty");
        Ok(sources)
    }
}

fn rules(path: Option<&Path>) -> Result<Vec<Rule>> {
    let Some(path) = path else {
        return Ok(Vec::new());
    };
    let document: Value = serde_json::from_slice(&fs::read(path)?)?;
    let entries = if let Some(rows) = document.as_array() {
        rows.clone()
    } else {
        ensure!(
            document["schema_version"] == "ontology-rule-ir/v1",
            "unsupported rule IR schema"
        );
        document["rules"]
            .as_array()
            .context("ontology-rule-ir/v1 requires rules array")?
            .clone()
    };
    Ok(serde_json::from_value(Value::Array(entries))?)
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Build {
            sources: input,
            pack,
            profile,
            rules: rules_file,
            analyze,
            include_recipe,
            previous_pack,
            previous_manifest,
            verify_full,
        } => {
            ensure!(
                !pack.exists(),
                "Pack output already exists: {}",
                pack.display()
            );
            let sources = sources(&input)?;
            let rules = rules(rules_file.as_deref())?;
            let mut reuse = None;
            let (engine, stats, mut phases) = if let Some(path) = previous_pack {
                let load = analyze.then(Measurement::start);
                let base = if let Some(manifest) = previous_manifest {
                    OntologyEngine::load_pack_with_manifest(
                        &path,
                        &serde_json::from_slice(&fs::read(manifest)?)?,
                    )?
                } else {
                    OntologyEngine::load_pack(&path)?
                };
                let mut phases: Vec<_> = load
                    .map(|m| m.finish("load_previous"))
                    .into_iter()
                    .collect();
                let (engine, stats, report) = if analyze {
                    let (engine, stats, report, measured) =
                        delivery::rebuild_observed(&base, &sources, &profile, &rules)?;
                    phases.extend(measured);
                    (engine, stats, report)
                } else {
                    delivery::rebuild(&base, &sources, &profile, &rules)?
                };
                drop(base);
                if verify_full {
                    let check = analyze.then(Measurement::start);
                    delivery::verify_rebuild(&engine, &sources, &profile, &rules)?;
                    if let Some(m) = check {
                        phases.push(m.finish("verify_full"));
                    }
                }
                reuse = Some(report);
                (engine, stats, phases)
            } else if analyze {
                delivery::build(&sources, &profile, &rules)?
            } else {
                let (engine, stats) = OntologyEngine::build(&sources, &profile, &rules)?;
                (engine, stats, vec![])
            };
            let mut response = json!({
                "pack":pack,"format":"ontokiln-pack/v4","profile":profile,
                "fixpoint_reached":engine.pack().metadata().fixpoint_reached,
                "explicit_facts":stats.explicit_facts,"inferred_facts":stats.inferred_facts,
                "quads":engine.pack().quad_count()
            });
            if let Some(report) = reuse {
                response["incremental"] = serde_json::to_value(report)?;
                response["incremental"]["verified_full"] = json!(verify_full);
            }
            if include_recipe {
                response["recipe"] = serde_json::to_value(Recipe::new(engine.pack(), &rules)?)?;
            }
            let start = analyze.then(Measurement::start);
            engine.save_pack(&pack)?;
            if let Some(m) = start {
                phases.push(m.finish("save"));
                eprintln!(
                    "{}",
                    json!({"phases":phases,"fixpoint_iterations":stats.fixpoint_iterations,
                    "rule_evaluations":stats.executed_rule_evaluations})
                );
            }
            println!("{response}");
        }
        Command::Query {
            pack,
            query,
            infer,
            estimate,
            max_work,
            max_memory_bytes,
            scenario,
            verify_scenario,
            max_worlds,
            view,
            derived,
            max_derived_facts,
            max_intermediate_rows,
            analyze,
            timeout_ms,
            max_scan_rows,
            max_plan_rows,
            max_join_candidates,
            max_path_steps,
            max_sort_comparisons,
            max_buffered_rows,
            max_rows,
            allow_truncation,
        } => {
            let engine = OntologyEngine::load_pack(&pack)?;
            if estimate || infer.is_some() || max_work.is_some() || max_memory_bytes.is_some() {
                use ontokiln::engine::governed;
                ensure!(
                    scenario.is_none()
                        && derived.is_empty()
                        && !allow_truncation
                        && [
                            timeout_ms,
                            max_scan_rows,
                            max_plan_rows,
                            max_join_candidates,
                            max_path_steps,
                            max_sort_comparisons,
                            max_buffered_rows,
                            max_rows,
                            max_worlds.map(|n| n as u64),
                            max_derived_facts,
                            max_intermediate_rows
                        ]
                        .iter()
                        .all(Option::is_none),
                    "cannot mix governed and classic controls"
                );
                let request = if let Some(path) = infer {
                    governed::rules(&engine, view.into(), &rules(Some(&path))?)?
                } else {
                    let text = fs::read_to_string(query.context("missing query")?)?;
                    governed::query(&engine, &text, view.into())?
                };
                let limits = governed::Limits {
                    work: max_work.unwrap_or(u64::MAX),
                    bytes: max_memory_bytes.unwrap_or(64 * 1024 * 1024),
                };
                let costs = request.estimate();
                if estimate {
                    let choice = costs.choose(limits);
                    println!(
                        "{}",
                        json!({"limits":limits,"forecast":costs,"selected":choice.ok(),
                        "envelope":request.envelope(limits).ok(),"rejection":choice.err()})
                    );
                    return Ok(());
                }
                ensure!(
                    max_memory_bytes.is_some() && max_work.is_some(),
                    "governed execution needs --max-work and --max-memory-bytes"
                );
                let pool = governed::Governor::new(limits.bytes);
                match request.execute(&pool, limits) {
                    Ok(answer) => {
                        eprintln!(
                            "{}",
                            json!({"status":"complete","limits":limits,"selected":answer.choice(),
                            "retried_from":answer.retried_from(),
                            "usage":answer.usage(),"reduction":answer.reduction(),"forecast":analyze.then_some(costs)})
                        );
                        let mut out = io::stdout().lock();
                        governed::write_answer(&answer, &mut out)?;
                        writeln!(out)?;
                    }
                    Err(error) => {
                        eprintln!(
                            "{}",
                            json!({"status":"rejected","limits":limits,"error":error})
                        );
                        std::process::exit(2);
                    }
                }
                return Ok(());
            }
            ensure!(
                scenario.is_some()
                    || !derived.is_empty()
                    || (max_intermediate_rows.is_none() && max_derived_facts.is_none()),
                "derived limits require --derived or --scenario"
            );
            let options = controlled::Options {
                timeout: timeout_ms.map(std::time::Duration::from_millis),
                max_scan_rows,
                max_plan_rows,
                max_join_candidates,
                max_path_steps,
                max_sort_comparisons,
                max_buffered_rows,
                max_rows,
                allow_truncation,
                analyze,
                ..Default::default()
            };
            if let Some(path) = scenario {
                let req: scenario::Request = serde_json::from_slice(&fs::read(path)?)?;
                let limits = scenario::Limits {
                    max_worlds: max_worlds.unwrap_or(256),
                    query: controlled::Options {
                        max_rows: Some(max_rows.unwrap_or(100_000)),
                        ..options
                    },
                    max_derived_facts: max_derived_facts.unwrap_or(100_000),
                    max_intermediate_rows: max_intermediate_rows.unwrap_or(1_000_000),
                };
                if let Some(saved) = verify_scenario {
                    let previous = serde_json::from_slice(&fs::read(saved)?)?;
                    scenario::verify(&engine, &req, view.into(), &limits, &previous)?;
                    println!(
                        "{}",
                        json!({"status":"verified","version":previous["version"]})
                    );
                } else {
                    println!(
                        "{}",
                        scenario::evaluate(&engine, &req, view.into(), &limits)?
                    );
                }
                return Ok(());
            }
            let text = fs::read_to_string(query.context("missing query")?)?;
            let answer = if !derived.is_empty()
                || analyze
                || timeout_ms.is_some()
                || max_scan_rows.is_some()
                || max_plan_rows.is_some()
                || max_join_candidates.is_some()
                || max_path_steps.is_some()
                || max_sort_comparisons.is_some()
                || max_buffered_rows.is_some()
                || max_rows.is_some()
            {
                let answer = if derived.is_empty() {
                    let response = controlled::query(&engine, &text, view.into(), &options);
                    eprintln!("{}", serde_json::to_string(&response.report)?);
                    response.answer
                } else {
                    ensure!(
                        derived.len() <= 32,
                        "INVALID_REQUEST|at most 32 derived queries are allowed"
                    );
                    let queries = derived
                        .iter()
                        .map(fs::read_to_string)
                        .collect::<io::Result<Vec<_>>>()?;
                    let response = controlled::query_with_derived(
                        &engine,
                        controlled::DerivedRequest {
                            query: &text,
                            view: view.into(),
                            parameters: &Default::default(),
                            rdf_bindings: &Default::default(),
                            values: &[],
                            derived: ontokiln::engine::DerivedOptions {
                                queries: &queries,
                                max_derived_facts: max_derived_facts.unwrap_or(100_000),
                                max_intermediate_rows: max_intermediate_rows.unwrap_or(1_000_000),
                            },
                        },
                        &options,
                    );
                    eprintln!("{}", serde_json::to_string(&response.report)?);
                    response.answer
                };
                let Some(answer) = answer else {
                    std::process::exit(2);
                };
                answer
            } else {
                engine.query(&text, view.into())?
            };
            io::stdout().write_all(&answer)?;
            io::stdout().write_all(b"\n")?;
        }
        Command::Validate {
            pack,
            shapes,
            shape,
            focus,
            provenance,
            analyze,
        } => {
            let begin = analyze.then(Measurement::start);
            let engine = OntologyEngine::load_pack(&pack)?;
            let load = begin.map(|m| m.finish("load"));
            let selected = (!shape.is_empty()).then(|| shape.into_iter().collect());
            let sources = shapes
                .into_iter()
                .enumerate()
                .map(|(i, path)| source(path, format!("shapes-{i}")))
                .collect::<Result<Vec<_>>>()?;
            let start = analyze.then(Measurement::start);
            let validate = || {
                if provenance {
                    ontokiln::engine::provenance::validate(
                        &engine,
                        (!sources.is_empty()).then_some(sources.as_slice()),
                        selected.as_ref(),
                        focus.as_deref(),
                        64,
                    )
                } else if sources.is_empty() {
                    engine.validate(None, selected.as_ref(), focus.as_deref(), 64)
                } else {
                    engine.validate_shape_sources(&sources, selected.as_ref(), focus.as_deref(), 64)
                }
            };
            let (result, stages) = if analyze {
                ontokiln::shacl::measure(validate)
            } else {
                (validate(), serde_json::Value::Null)
            };
            let report = result?;
            if let Some(m) = start {
                eprintln!(
                    "{}",
                    json!({"load":load,"phase":m.finish("validate"),"focus":focus, "stages":stages,
                "targets":report["report"]["target_count"],"violations":report["violations"]})
                );
            }
            println!("{}", serde_json::to_string(&report)?);
        }
        Command::Inspect {
            pack,
            evidence,
            compare,
            files,
        } => {
            if let Some(after) = compare {
                println!("{}", diff::compare_files(&pack, &after, &files)?);
                return Ok(());
            }
            ensure!(
                files.query.is_empty()
                    && files.before_shapes.is_empty()
                    && files.after_shapes.is_empty()
                    && !files.embedded
                    && files.before_recipe.is_none()
                    && files.after_recipe.is_none()
                    && files.samples == 20
                    && files.max_rows == 100_000,
                "comparison options require --compare"
            );
            if let Some(goal) = &evidence.explain {
                return explain_pack(&pack, goal, &evidence);
            }
            let pack = PackV4::load(&pack)?;
            println!(
                "{}",
                json!({
                    "format":"ontokiln-pack/v4", "version":4,
                    "quads":pack.quad_count(), "terms":pack.term_count(),
                    "metadata":pack.metadata()
                })
            );
        }
    }
    Ok(())
}
