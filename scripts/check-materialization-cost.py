"""Count production DFS work and posting writes in temporary compiler copies.

Set COST_CHAINS=100000 for the relevant seed of v4_capacity --facts 100000000.
The default small run executes in the production Lean job. No test hooks or
counters are linked into the shipped compiler.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import tomllib

SOURCE = Path("crates/compiler/src/v4_materialize")
MODULES = ("binding bucket_key buckets candidates filters frontier head index_plan join "
           "relation rule_contract saturation").split()

DRIVER = r"""
use binding::Cell::{self, Fixed, Var};
use filters::Check;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
use v4::{Quad, DEFAULT_GRAPH as G};

static WRITES: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];
fn writes() -> [usize;4] {
    std::array::from_fn(|i| WRITES[i].swap(0,Relaxed))
}
static VISITS: AtomicUsize = AtomicUsize::new(0);
static PREFIXES: AtomicUsize = AtomicUsize::new(0);
static LEAVES: AtomicUsize = AtomicUsize::new(0);
static ROUNDS: Mutex<Vec<[usize;4]>> = Mutex::new(Vec::new());
fn finish(fresh: usize) {
    ROUNDS.lock().unwrap().push([VISITS.swap(0,Relaxed), PREFIXES.swap(0,Relaxed),
                                 LEAVES.swap(0,Relaxed), fresh]);
}

fn run(rules: &[Program], data: &[Quad], kinds: &[u8]) -> saturation::Completed {
    let (result,_) = saturation::checked::<_,HashSet<Quad>,HashMap<_,_>,HashMap<_,_>>(
        rules,kinds,data).unwrap();
    assert!(matches!(result.status,join::Status::Done));
    result
}

fn main() {
    let chains: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let next = (10 * chains) as u32;
    let reach = next + 1;
    let kinds = vec![b'I'; reach as usize + 1];
    let atom = |s,p,o| [Fixed(G), Var(s), Fixed(p), Var(o)];
    let rules = [
        Program { head:atom(0,reach,1), body:vec![atom(0,next,1)], filters:vec![], variables:2 },
        Program { head:atom(0,reach,2), body:vec![atom(0,reach,1),atom(1,next,2)],
                  filters:vec![], variables:3 },
    ];
    let mut seed:Vec<_> = (0..next).filter(|i| i%10 != 9).map(|i| [G,i,next,i+1]).collect();
    seed.push(seed[0]); // duplicates must not widen the first delta
    assert_eq!(run(&[],&seed,&kinds).rounds,0);
    assert_eq!(writes(), [9*chains,0,0,0]); // unique seed, predicate only
    let result = run(&rules,&seed,&kinds);
    let posted = writes(); // P, S, SP, PO
    let inserts = (9+2*45)*chains;
    assert_eq!(posted, [inserts,0,inserts,0]);
    println!("posting_writes={posted:?} total={} dense={}",posted.iter().sum::<usize>(),4*inserts);
    assert_eq!((result.rounds,result.evaluations,result.inferred.len()),(10,30,45*chains));
    // Each length-d path is generated exactly once. The disabled guard
    // additionally scans all previously known reach rows as first prefixes.
    let mut expected = Vec::new();
    let mut known = 0;
    for d in 1..=10 {
        let fresh = (10-d)*chains;
        let extra = if GUARDED { 0 } else { known };
        let seen = fresh + if d == 1 {0} else {fresh + chains} + extra;
        expected.push([seen,seen,fresh,fresh]);
        known += fresh;
    }
    let observed = std::mem::take(&mut *ROUNDS.lock().unwrap());
    assert_eq!(observed, expected, "chain round profile");
    for (q,d) in result.inferred.iter().zip((1..10).flat_map(|d|std::iter::repeat_n(d,(10-d)*chains))) {
        assert_eq!((q[0],q[2],q[3]-q[1],q[1]/10),(G,reach,d as u32,q[3]/10));
    }
    println!("guard={GUARDED} chains={chains} visits={} leaves={} rounds={}",
             observed.iter().map(|row|row[0]).sum::<usize>(),result.inferred.len(),result.rounds);

    // Variable predicate, repeated variable, and an already-known head.
    // Two cursor visits, one compatible binding and zero new facts.
    let repeated = [Fixed(G),Var(0),Var(1),Var(0)];
    let identity = Program { head:repeated,body:vec![repeated],filters:vec![],variables:2 };
    let same = run(&[identity],&[[G,0,next,0],[G,0,next,1]],&kinds);
    assert!(same.inferred.is_empty());
    assert_eq!(writes(), [2,0,0,0]);
    assert_eq!(*ROUNDS.lock().unwrap(), [[2,1,1,0]]);
}
"""


def extract(path, pattern):
    (text,) = re.findall(pattern, Path(path).read_text(), re.MULTILINE)
    return text


def instrument(root, module, site, counter):
    path = root / (module + ".rs")
    code = path.read_text()
    if code.count(site) != 1:
        raise ValueError(f"Review {module} counter at {site}")
    path.write_text(code.replace(site, site + counter))


def hashbrown_library(target, rustc):
    packages = tomllib.loads(Path("Cargo.lock").read_text())["package"]
    compiler, = (p for p in packages if p["name"] == "ontokiln-compiler")
    dependency, = (dep for dep in compiler["dependencies"] if dep.split()[0] == "hashbrown")
    package = "@".join(dependency.split()[:2])
    # The copied frontier module also compiles the checked implementation.
    result = subprocess.run(
        ["cargo", "build", "--locked", "--release", "--lib", "-p", package,
         "--target-dir", target, "--message-format=json"],
        check=True, stdout=subprocess.PIPE, text=True, env={**os.environ, "RUSTC": rustc},
    )
    library, = (
        Path(name).resolve()
        for artifact in map(json.loads, result.stdout.splitlines())
        if artifact["reason"] == "compiler-artifact" and artifact["target"]["name"] == "hashbrown"
        for name in artifact["filenames"] if name.endswith(".rlib")
    )
    return library


def check(guarded, chains, hashbrown, rustc):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for module in MODULES:
            shutil.copy(SOURCE / (module + ".rs"), root)
        keys = [("p", "predicate"), ("s", "subject"),
                ("sp", "subject_predicate"), ("po", "predicate_object")]
        for i, (store, key) in enumerate(keys):
            instrument(root, "relation", f"self.by_{store}.append(keys.{key}, row);",
                       f" crate::WRITES[{i}].fetch_add(1,crate::Relaxed);")
        for site, counter in (("for &quad in relation.candidates(bound) {", "VISITS"),
                              ("let status = if compatible {", "PREFIXES"),
                              ("if index == body.len() {", "LEAVES")):
            instrument(root, "join", site, f" crate::{counter}.fetch_add(1,crate::Relaxed);")
        instrument(root, "frontier", "let new = novel(known, emitted);", " crate::finish(new.len());")
        instrument(root, "join", "if active(body[pivot][2], delta)", " || !crate::GUARDED")
        quad = extract("crates/pack/src/v4/matching_kernel.rs", r"^pub type Quad = .*;$")
        graph = extract("crates/pack/src/v4.rs", r"^pub const DEFAULT_GRAPH: .*;$")
        prepare_check = extract("crates/compiler/src/v4.rs", r"^pub\(crate\) type PrepareCheck.*;$")
        program = extract(SOURCE.with_suffix(".rs"), r"^struct Program \{[^}]*\}")
        modules = "".join(f"mod {m};\n" for m in MODULES)
        (root / "main.rs").write_text(
            "extern crate self as anyhow; extern crate self as ontokiln_pack;\n"
            "pub type Result<T> = std::result::Result<T, ()>;\n"
            f"pub mod v4 {{ use crate::Result; {quad} {graph} {prepare_check} }}\n"
            f"const GUARDED: bool = {str(guarded).lower()};\n{modules}{program}\n{DRIVER}")
        # Keep the repository cwd so the rustup toolchain selection is
        # identical to the Cargo invocation that produced the dependency.
        subprocess.run(
            [rustc, "--edition=2024", "-Adead_code", "-O", root / "main.rs",
             "--extern", f"hashbrown={hashbrown}", "-L", f"dependency={hashbrown.parent / 'deps'}",
             "-o", root / "main"],
            check=True,
        )
        subprocess.run([root / "main", str(chains)], check=True)


if __name__ == "__main__":
    count = int(os.getenv("COST_CHAINS", "11"))
    if not 1 <= count <= 1_000_000:
        raise ValueError("Use 1..1000000 ten-node chains")
    rustc = os.environ.get("RUSTC", "rustc")
    with TemporaryDirectory() as target:
        hashbrown = hashbrown_library(target, rustc)
        check(False, count, hashbrown, rustc)
        check(True, count, hashbrown, rustc)
