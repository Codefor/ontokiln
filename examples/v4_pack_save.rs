//! Measure Pack v4 encoding and publication with a frozen payload.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use ontokiln::engine::{OntologyEngine, controlled};
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io::{self, ErrorKind},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

const NODES: u32 = 1_500;

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long, conflicts_with_all = ["file_limit", "checked", "timeout_ms"])]
    build: bool,
    #[arg(long)]
    file_limit: bool,
    #[arg(long, conflicts_with_all = ["file_limit", "timeout_ms"])]
    checked: bool,
    #[arg(long, conflicts_with = "file_limit")]
    timeout_ms: Option<u64>,
}

fn file_digest(path: &Path) -> Result<String> {
    let mut hash = Sha256::new();
    io::copy(&mut File::open(path)?, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}

fn main() -> Result<()> {
    let args = Args::parse();
    if args.build {
        let mut terms = vec!["<urn:edge>".into()];
        terms.extend((1..=NODES).map(|node| format!("<urn:n{node:04}>")));
        let rows = (1..=NODES)
            .flat_map(|s| {
                (1..=NODES).map(move |o| Statement {
                    quad: [DEFAULT_GRAPH, s, 0, o],
                    asserted: true,
                    sources: vec![],
                })
            })
            .collect();
        return PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true))?
            .save(&args.pack);
    }

    let (pack, digest) = PackV4::load_with_digest(&args.pack)?;
    ensure!(pack.quad_count() == (NODES * NODES) as usize);
    let directory = tempfile::tempdir_in(
        args.pack
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
    )?;
    let output = directory.path().join("out.pack");
    if args.checked || args.timeout_ms.is_some() {
        let engine = OntologyEngine::from_pack(pack)?;
        let report = controlled::save_pack(
            &engine,
            &output,
            &controlled::Options {
                timeout: args.timeout_ms.map(Duration::from_millis),
                max_output_bytes: Some(usize::try_from(fs::metadata(&args.pack)?.len())?),
                ..controlled::Options::default()
            },
        );
        if args.timeout_ms.is_some() {
            ensure!(report.status == controlled::Status::TimedOut && !report.installed);
            ensure!(fs::read_dir(directory.path())?.count() == 0);
        } else {
            ensure!(report.status == controlled::Status::Complete && report.installed);
            ensure!(file_digest(&output)? == digest);
            ensure!(fs::read_dir(directory.path())?.count() == 1);
        }
        println!(
            "{}",
            serde_json::json!({"save_ms": report.elapsed_ms, "sha256": digest, "report": report})
        );
        return Ok(());
    }
    if args.file_limit {
        fs::hard_link(&args.pack, &output)?;
    }

    let start = Instant::now();
    let result = pack.save(&output);
    let save_ms = start.elapsed().as_secs_f64() * 1_000.0;
    if args.file_limit {
        let error = result.err().context("expected a file size limit failure")?;
        ensure!(
            error.downcast_ref::<io::Error>().map(io::Error::kind) == Some(ErrorKind::FileTooLarge),
            "unexpected write error: {error:#}"
        );
    } else {
        result?;
    }
    ensure!(file_digest(&output)? == digest);
    ensure!(
        fs::read_dir(directory.path())?.count() == 1,
        "temporary file leaked"
    );
    println!(
        "{}",
        serde_json::json!({"save_ms": save_ms, "file_limit": args.file_limit, "sha256": digest})
    );
    Ok(())
}
