"""Run Pack search, layout, Rows, controlled sorting and IRI slots in isolated Rust copies.

Only add counters at the two access sites. The meter control uses the full
SDK test in check-api-regressions.py. A compile failure never counts.
"""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import spec_matrix

PACK = Path("crates/pack/src/v4")
ROWS = Path("vendor/spareval/src/rows.rs")
KERNEL = PACK / "matching_kernel.rs"
SOURCES = [KERNEL, PACK / "matching_bounds.rs", PACK / "index_selection.rs",
           PACK / "wire_layout.rs", ROWS]

SEARCH = r"""
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static PROBES: AtomicUsize = AtomicUsize::new(0);
static VISITS: AtomicUsize = AtomicUsize::new(0);

pub fn verify() {
    for n in (0..=257usize).chain([511,512,513,1024,4097]) {
        let data: Vec<Quad> = (0..n as u32).map(|i| [i%3,i/7,1,i]).collect();
        let spo: Vec<u32> = (0..n as u32).collect();
        // Only SPO is selected. A graph filter discards physical candidates.
        for subject in [None,Some(0),Some((n/7) as u32),Some(99999)] {
            let query = Query { subject, predicate:None, object:None,
                                graph:Some(1), view:View::Closure };
            let candidates: Vec<_> = data.iter()
                .filter(|q| subject.is_none_or(|s| q[1] == s)).copied().collect();
            let expected: Vec<_> = candidates.iter().filter(|q| q[0] == 1).copied().collect();
            let actual: Vec<_> = matching(&data,&[],&spo,&[],&[],query).map(|(_,q)| q).collect();
            assert_eq!(actual,expected,"answer");
            assert_eq!(VISITS.swap(0,Relaxed),candidates.len(),"candidate count");
            let probes = if subject.is_none() || n == 0 { 0 }
                         else { 2 * (1 + n.next_power_of_two().ilog2() as usize) };
            assert_eq!(PROBES.swap(0,Relaxed),probes,"cost-cut");
        }
    }
}
"""
PAGES = r"""
pub fn verify() {
    let mut rows = Rows::new(true);
    for n in 0..=4097usize {
        assert_eq!(rows.len(),n);
        let segments = rows.pages.len() + usize::from(!rows.flat.is_empty());
        assert_eq!(segments,n.div_ceil(512),"cost-page");
        assert!(rows.flat.len() <= 512 && rows.pages.iter().all(|p|p.len() <= 512),"cost-page");
        rows.push(n);
    }
}
"""
# Exercise the actual sort with its production probe. Provide its error
# variant and the set type used only by the unrelated DISTINCT operator.
CONTROL = ROWS.with_name("control.rs")
SORT_DRIVER = r"""
extern crate self as rustc_hash;
pub type FxHashSet<T> = std::collections::HashSet<T>;
mod control;
mod rows;
use control::{Control,Work};
use rows::Rows;
use std::{cell::Cell, rc::Rc};
#[derive(Debug)]
enum QueryEvaluationError { Cancelled }

fn run(xs: &[usize], cap: usize) -> usize {
    let charges = Cell::new(0usize);
    let mut calls = 0;
    let control = Control(Some(Rc::new(|work| match work {
        Work::Poll => true,
        Work::SortComparison if charges.get() == cap => false,
        Work::SortComparison => { charges.set(charges.get()+1); true }
        _ => panic!("unrelated charge"),
    })));
    let mut rows = Rows::new(true);
    for x in xs { rows.push(*x); }
    let result = control.sort(&mut rows, |a,b| { calls += 1; a.cmp(b) });
    assert_eq!(calls, charges.get(), "one charge per comparator call");
    if cap == usize::MAX {
        result.unwrap();
        let mut expected = xs.to_vec();
        expected.sort_unstable();
        assert_eq!(rows.into_rows().collect::<Vec<_>>(), expected);
    } else {
        assert!(result.is_err());
        assert_eq!(calls,cap);
    }
    calls
}

fn check(xs: &[usize]) {
    let n = xs.len();
    let calls = run(xs,usize::MAX);
    let scan = n.saturating_sub(1);
    if xs.is_sorted() || xs.windows(2).all(|p| p[0] > p[1]) {
        assert_eq!(calls,scan);
    } else {
        assert!(calls <= scan + n*n.next_power_of_two().ilog2() as usize);
    }
    if calls > 0 { run(xs,calls-1); }
}

fn permute(xs: &mut [usize], i: usize) {
    if i == xs.len() { check(xs); return; }
    for j in i..xs.len() {
        xs.swap(i,j);
        permute(xs,i+1);
        xs.swap(i,j);
    }
}

fn main() {
    for n in 0..=7 { permute(&mut (0..n).collect::<Vec<_>>(),0); }
    for n in [511,512,513,1023,1024,1025,4097] {
        let mut xs = (0..n).collect::<Vec<_>>();
        check(&xs);
        xs.reverse();
        check(&xs);
        check(&xs.iter().map(|x| (x*31)%19).collect::<Vec<_>>());
    }
}
"""


def sort_control():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for source in (CONTROL, ROWS):
            shutil.copyfile(source, root / source.name)
        (root / "main.rs").write_text(SORT_DRIVER)
        subprocess.run(["rustc", "--edition=2024", "-Adead_code", "main.rs"], cwd=root, check=True)
        subprocess.run([root / "main"], cwd=root, check=True, timeout=15)
        print("Native cost control: controlled sort and early stop")


# Exercise the unchanged slot code with an observable dictionary. Real
# oxrdf terms and parser retries are checked in the compiler crate.
RECENT = Path("crates/compiler/src/v4/recent.rs")
RECENT_DRIVER = r"""
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
mod recent;
type Result<T> = std::result::Result<T, ()>;
#[derive(PartialEq,Eq,Hash,Clone)]
enum Term { NamedNode(String), Blank }
type LocalTerms = HashMap<Term, u32>;
static CALLS: AtomicUsize = AtomicUsize::new(0);
fn intern(table: &mut HashMap<Term,u32>, term: Term) -> Result<u32> {
    CALLS.fetch_add(1,Relaxed);
    if term == iri("urn:fail") { return Err(()); }
    let n = table.len() as u32;
    Ok(*table.entry(term).or_insert(n))
}
fn iri(s: &str) -> Term { Term::NamedNode(s.to_owned()) }
fn main() {
    let mut table = HashMap::new();
    let mut recent = recent::Recent::new();
    let mut get = |t| recent.resolve(&mut table,t);
    let limit = iri(&format!("urn:{}", "a".repeat(124)));
    assert_eq!(get(limit.clone()),Ok(0));
    assert_eq!(get(limit.clone()),Ok(0));
    assert_eq!(CALLS.swap(0,Relaxed),1,"cost-width");
    assert_eq!(get(iri("urn:ab")),Ok(1));
    assert_eq!(get(iri("urn:a")),Ok(2),"cost-length");
    assert_eq!(get(iri("urn:b")),Ok(3),"cost-content");
    assert_eq!(get(Term::Blank),Ok(4));
    let long = iri(&format!("urn:{}", "a".repeat(125)));
    assert_eq!(get(long.clone()),Ok(5));
    assert_eq!(get(long),Ok(5));
    assert_eq!(get(iri("urn:b")),Ok(3));
    assert_eq!(CALLS.swap(0,Relaxed),6);
    assert_eq!(get(iri("urn:fail")),Err(()));
    assert_eq!(get(iri("urn:fail")),Err(()));
    assert_eq!(get(iri("urn:b")),Ok(3));
    assert_eq!(CALLS.swap(0,Relaxed),3);
}
"""

DRIVER = r"""
mod matching_kernel;
mod rows;
mod wire_layout;
fn main() {
    matching_kernel::verify();
    rows::verify();
    for q in 0..=1025usize {
        let bytes = 56 + 8 + 36*q + q.div_ceil(8) + 4*3 + 7 + 11;
        for observed in [bytes-1,bytes,bytes+1] {
            assert_eq!(wire_layout::matches_body_size(1,q,3,7,11,observed),
                       observed == bytes,"cost-wire");
        }
    }
}
"""


def replace_once(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f"Missing or ambiguous Rust site: {old}")
    return src.replace(old, new, 1)


def run(kind, change):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        slot = kind == "recent" or (change and change[0] == str(RECENT))
        for path in ([RECENT] if slot else SOURCES):
            shutil.copyfile(path, root / path.name)
        if change:
            source, old, new = change
            target = root / Path(source).name
            target.write_text(replace_once(target.read_text(), old, new))
        if not slot:
            module = root / KERNEL.name
            code = replace_once(module.read_text(), "    before(\n        key(quads",
                                "    PROBES.fetch_add(1, Relaxed);\n    before(\n        key(quads")
            code = replace_once(code, "self.cursor += 1;",
                                "VISITS.fetch_add(1, Relaxed); self.cursor += 1;")
            module.write_text(code + SEARCH)
            (root / ROWS.name).write_text((root / ROWS.name).read_text() + PAGES)
        (root / "main.rs").write_text(RECENT_DRIVER if slot else DRIVER)
        subprocess.run(["rustc", "--edition=2024", "-Adead_code", "main.rs"], cwd=root, check=True)
        out = subprocess.run([root / "main"], timeout=15, capture_output=True, text=True)
        if change:
            if out.returncode != 101 or f"failed: {kind}" not in out.stderr:
                raise ValueError(f"Expected named assertion {kind}: {out.stderr}")
        else:
            out.check_returncode()
        print("Native cost control:", kind)


if __name__ == "__main__":
    controls = spec_matrix.validate_rust(Path(spec_matrix.RUST_CONTROLS).read_text())
    sort_control()
    run("original", None)
    run("recent", None)
    for item in ("cost-cut", "cost-page", "cost-wire", "cost-width", "cost-length", "cost-content"):
        run(item, controls[item])
