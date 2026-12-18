//! Compatibility entry point for the original offline comparison example.
use anyhow::Result;
use clap::Parser;
use ontokiln::diff::{Files, compare_files};
use std::path::PathBuf;

#[derive(Parser)]
struct Args {
    #[arg(long)]
    before: PathBuf,
    #[arg(long)]
    after: PathBuf,
    #[command(flatten)]
    files: Files,
}

fn compare(args: &Args) -> Result<serde_json::Value> {
    compare_files(&args.before, &args.after, &args.files)
}

fn main() -> Result<()> {
    println!("{}", compare(&Args::parse())?);
    Ok(())
}

#[cfg(test)]
#[path = "pack_diff/tests.rs"]
mod tests;
