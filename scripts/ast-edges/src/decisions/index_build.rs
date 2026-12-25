//! Project the dispatch predicate, key columns and cursor arithmetic.
//! Pin the two traversals, mutable slices and scratch lifetime as complete
//! syntax trees. In particular a permutation of same-typed arguments matters.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let file = "crates/pack/src/v4/index_build.rs";
    let src = read(file);
    let verify = |item: syn::ItemFn| {
        let name = item.sig.ident.to_string();
        assert!(
            matches!(src.get(&name).map(Vec::as_slice), Some([(sig, b)])
                if sig == &item.sig && *b == *item.block),
            "failed: review {file} {name}"
        );
    };
    let b = body(file, "dense");
    let guard = tail(&b);
    verify(parse_quote!(fn dense(rows: usize, terms: usize) -> bool { #guard }));
    emit("bucketRoute (rows terms : Nat) : Bool", guard, &[
        (parse_quote!(rows), "rows"), (parse_quote!(terms), "terms"),
    ]);
    let b = body(file, "increment");
    let step = tail(&b);
    verify(parse_quote!(fn increment(value: u32) -> u32 { #step }));
    emit("bucketTick (value : Nat) : Nat", step, &[(parse_quote!(value), "value")]);
    let b = body(file, "advance");
    let next = tail(&b);
    verify(parse_quote!(fn advance(start: u32, size: u32) -> u32 { #next }));
    emit("bucketEnd (start size : Nat) : Nat", next, &[
        (parse_quote!(start), "start"), (parse_quote!(size), "size"),
    ]);
    let width = body(file, "index_width");
    emit("indexWidth : Nat", tail(&width), &[]);
    verify(parse_quote! {
        fn index_windows<const CHECKED: bool>(
            rows: usize,
            check: &dyn Fn() -> Result<()>,
            mut apply: impl FnMut(Range<usize>),
        ) -> Result<()> {
            if CHECKED {
                for start in (0..rows).step_by(index_width()) {
                    check()?;
                    apply(start..start.saturating_add(index_width()).min(rows));
                }
            } else {
                apply(0..rows);
            }
            Ok(())
        }
    });
    println!("def indexWindowEnd (start rows : Nat) : Nat := min (start + indexWidth) rows");
    verify(parse_quote! {
        fn distribute<const CHECKED: bool>(
            quads: &[Quad],
            input: &[u32],
            output: &mut [u32],
            cursors: &mut [u32],
            column: usize,
            check: &dyn Fn() -> Result<()>,
        ) -> Result<()> {
            index_windows::<CHECKED>(input.len(), check, |window| {
                for &id in &input[window] {
                    let slot = &mut cursors[quads[id as usize][column] as usize];
                    *slot = increment(*slot);
                }
            })?;
            let mut start = 0;
            index_windows::<CHECKED>(cursors.len(), check, |window| {
                for slot in &mut cursors[window] {
                    let size = *slot;
                    *slot = start;
                    start = advance(start, size);
                }
            })?;
            index_windows::<CHECKED>(input.len(), check, |window| {
                for &id in &input[window] {
                    let slot = &mut cursors[quads[id as usize][column] as usize];
                    output[*slot as usize] = id;
                    *slot = increment(*slot);
                }
            })
        }
    });
    let b = body(file, "secondary");
    let sites = Sites::new(&b);
    let object = sites.local("object");
    let predicate = sites.local("predicate");
    verify(parse_quote! {
        fn secondary<const CHECKED: bool>(
            quads: &[Quad],
            terms: usize,
            spo: &[u32],
            osp: &mut [u32],
            pos: &mut [u32],
            check: &dyn Fn() -> Result<()>,
        ) -> Result<()> {
            if dense(quads.len(), terms) {
                let object = #object;
                let predicate = #predicate;
                let mut cursors = vec![0u32; terms];
                distribute::<CHECKED>(quads, spo, osp, &mut cursors, object, check)?;
                index_windows::<CHECKED>(terms, check, |window| {
                    let cursors = &mut cursors[window];
                    cursors.fill(0);
                })?;
                distribute::<CHECKED>(quads, osp, pos, &mut cursors, predicate, check)?;
            } else {
                pos.par_sort_unstable_by_key(|&i| key(quads[i as usize], 1));
                if CHECKED { check()?; }
                osp.par_sort_unstable_by_key(|&i| key(quads[i as usize], 2));
            }
            Ok(())
        }
    });
    println!("def continueIndex (complete live : Bool) : Bool := complete && live");
    emit("ospColumn : Nat", object, &[]);
    emit("posColumn : Nat", predicate, &[]);
}
