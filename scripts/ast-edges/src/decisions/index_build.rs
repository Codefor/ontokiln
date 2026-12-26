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
    let limit = body(file, "graph_run_limit");
    emit("spoRunLimit : Nat", tail(&limit), &[]);
    verify(parse_quote! {
        fn graph_runs(quads: &[Quad], check: &dyn Fn() -> Result<()>) -> Result<Option<Vec<Range<usize>>>> {
            let mut runs = Vec::new();
            let mut start = 0;
            let mut graph = quads[0][0];
            for (window, rows) in quads.chunks(index_width()).enumerate() {
                check()?;
                for (offset, quad) in rows.iter().enumerate() {
                    if quad[0] != graph {
                        if runs.len() + 1 == graph_run_limit() {
                            return Ok(None);
                        }
                        let end = window * index_width() + offset;
                        runs.push(start..end);
                        start = end;
                        graph = quad[0];
                    }
                }
            }
            runs.push(start..quads.len());
            Ok(Some(runs))
        }
    });
    let primary = body(file, "primary");
    let sites = Sites::new(&primary);
    let object = sites.local("object_column");
    let predicate = sites.local("predicate_column");
    let subject = sites.local("subject_column");
    verify(parse_quote! {
        fn primary<const CHECKED: bool>(
            quads: &[Quad],
            terms: usize,
            spo: &mut [u32],
            pos: &mut [u32],
            osp: &mut [u32],
            check: &dyn Fn() -> Result<()>,
        ) -> Result<()> {
            if !CHECKED || quads.len() < index_width() {
                if quads
                    .first()
                    .is_some_and(|first| quads.iter().any(|quad| quad[0] != first[0]))
                {
                    spo.par_sort_unstable_by_key(|&id| key(quads[id as usize], 0));
                }
                return Ok(());
            }
            if quads.first().map(|q| q[0]) == quads.last().map(|q| q[0]) {
                return Ok(());
            }
            let Some(runs) = graph_runs(quads, check)? else {
                let object_column = #object;
                let predicate_column = #predicate;
                let subject_column = #subject;
                if dense_primary(quads.len(), terms) {
                    return primary_counted(
                        quads,
                        terms,
                        [object_column, predicate_column, subject_column],
                        spo,
                        pos,
                        osp,
                        check,
                    );
                }
                radix_column(
                    spo,
                    osp,
                    Some(pos),
                    |id| quads[id as usize][object_column],
                    check,
                )?;
                radix_column(
                    osp,
                    pos,
                    Some(spo),
                    |id| quads[id as usize][predicate_column],
                    check,
                )?;
                return radix_column(
                    pos,
                    spo,
                    Some(osp),
                    |id| quads[id as usize][subject_column],
                    check,
                );
            };
            let mut heads = BinaryHeap::new();
            index_windows::<true>(runs.len(), check, |window| {
                for run in &runs[window] {
                    heads.push(Reverse((key(quads[run.start], 0), run.start, run.end)));
                }
            })?;
            index_windows::<true>(spo.len(), check, |window| {
                for output in &mut spo[window] {
                    let mut head = heads.peek_mut().expect("one head per nonempty run");
                    let Reverse((_, position, end)) = *head;
                    *output = position as u32;
                    let next = position + 1;
                    if next == end {
                        std::collections::binary_heap::PeekMut::pop(head);
                    } else {
                        *head = Reverse((key(quads[next], 0), next, end));
                    }
                }
            })
        }
    });
    let counted = body(file, "dense_primary");
    let fits = tail(&counted);
    verify(parse_quote!(fn dense_primary(rows: usize, terms: usize) -> bool { #fits }));
    emit("spoCountFits (rows terms : Nat) : Bool", fits, &[
        (parse_quote!(rows), "rows"), (parse_quote!(terms), "terms"),
    ]);
    verify(parse_quote! {
        fn primary_counted(
            quads: &[Quad],
            terms: usize,
            [object, predicate, subject]: [usize; 3],
            spo: &mut [u32],
            pos: &mut [u32],
            osp: &mut [u32],
            check: &dyn Fn() -> Result<()>,
        ) -> Result<()> {
            let (objects, rest) = pos[..3 * terms].split_at_mut(terms);
            let (predicates, subjects) = rest.split_at_mut(terms);
            index_windows::<true>(terms, check, |window| {
                objects[window.clone()].fill(0);
                predicates[window.clone()].fill(0);
                subjects[window].fill(0);
            })?;
            index_windows::<true>(quads.len(), check, |window| {
                for quad in &quads[window] {
                    let o = &mut objects[quad[object] as usize];
                    *o = increment(*o);
                    let p = &mut predicates[quad[predicate] as usize];
                    *p = increment(*p);
                    let s = &mut subjects[quad[subject] as usize];
                    *s = increment(*s);
                }
            })?;
            distribute_counted::<true>(
                spo,
                osp,
                objects,
                |id| quads[id as usize][object] as usize,
                check,
            )?;
            index_windows::<true>(2 * terms, check, |window| {
                spo[window.clone()].copy_from_slice(&pos[terms + window.start..terms + window.end]);
            })?;
            distribute_counted::<true>(
                osp,
                pos,
                &mut spo[..terms],
                |id| quads[id as usize][predicate] as usize,
                check,
            )?;
            index_windows::<true>(terms, check, |window| {
                osp[window.clone()].copy_from_slice(&spo[terms + window.start..terms + window.end]);
            })?;
            distribute_counted::<true>(
                pos,
                spo,
                &mut osp[..terms],
                |id| quads[id as usize][subject] as usize,
                check,
            )
        }
    });
    emit("spoObject : Nat", object, &[]);
    emit("spoPredicate : Nat", predicate, &[]);
    emit("spoSubject : Nat", subject, &[]);
    println!("def spoGraphRuns (count : Nat) : Bool := decide (count ≤ spoRunLimit)");
    println!("def spoTakeHead (position endOfRun : Nat) : Option Nat := if position + 1 == endOfRun then none else some (position + 1)");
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
            input: &[u32],
            output: &mut [u32],
            cursors: &mut [u32],
            digit: impl Fn(u32) -> usize,
            check: &dyn Fn() -> Result<()>,
        ) -> Result<()> {
            index_windows::<CHECKED>(input.len(), check, |window| {
                for &id in &input[window] {
                    let slot = &mut cursors[digit(id)];
                    *slot = increment(*slot);
                }
            })?;
            distribute_counted::<CHECKED>(input, output, cursors, digit, check)
        }
    });
    verify(parse_quote! {
        fn distribute_counted<const CHECKED: bool>(
            input: &[u32],
            output: &mut [u32],
            cursors: &mut [u32],
            digit: impl Fn(u32) -> usize,
            check: &dyn Fn() -> Result<()>,
        ) -> Result<()> {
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
                    let slot = &mut cursors[digit(id)];
                    output[*slot as usize] = id;
                    *slot = increment(*slot);
                }
            })
        }
    });
    let byte = body(file, "radix_byte");
    let syn::Expr::Call(convert) = tail(&byte) else {
        panic!("failed: review {file} radix_byte conversion");
    };
    let Some(syn::Expr::Index(at)) = convert.args.first() else {
        panic!("failed: review {file} radix_byte position");
    };
    let position = &at.index;
    verify(parse_quote! { fn radix_byte(key: u32, byte: usize) -> usize {
        usize::from(key.to_le_bytes()[#position])
    } });
    emit("radixBytePosition (byte : Nat) : Nat", position, &[(parse_quote!(byte), "byte")]);
    println!("def radixByte (key byte : Nat) : Nat := key / 256 ^ (radixBytePosition byte) % 256");
    let span = body(file, "compact_span");
    let limit = tail(&span);
    verify(parse_quote! { fn compact_span(distance: usize, rows: usize) -> bool { #limit } });
    emit("radixCompactSpan (distance rows : Nat) : Bool", limit, &[
        (parse_quote!(distance), "distance"), (parse_quote!(rows), "rows"),
    ]);
    verify(parse_quote! {
        fn allocate_cursors(len: usize, check: &dyn Fn() -> Result<()>) -> Result<Vec<u32>> {
            check()?;
            let mut rows = Vec::new();
            rows.try_reserve_exact(len)?;
            index_windows::<true>(len, check, |window| rows.resize(window.end, 0))?;
            Ok(rows)
        }
    });
    verify(parse_quote! {
        fn radix_column(
            input: &[u32],
            output: &mut [u32],
            spare: Option<&mut [u32]>,
            field: impl Fn(u32) -> u32,
            check: &dyn Fn() -> Result<()>,
        ) -> Result<()> {
            let first = input.first().copied().map_or(0, &field);
            let mut variation = 0;
            let mut lower = first;
            let mut upper = first;
            index_windows::<true>(input.len(), check, |window| {
                for &id in &input[window] {
                    let key = field(id);
                    variation |= first ^ key;
                    lower = lower.min(key);
                    upper = upper.max(key);
                }
            })?;
            let active = variation.to_le_bytes().map(|byte| byte != 0);
            let passes = active.into_iter().filter(|&active| active).count();
            if passes == 0 {
                return index_windows::<true>(input.len(), check, |window| {
                    output[window.clone()].copy_from_slice(&input[window]);
                });
            }
            let distance = (upper - lower) as usize;
            if distance < 256 {
                return distribute::<true>(
                    input,
                    output,
                    &mut [0; 256],
                    |id| (field(id) - lower) as usize,
                    check,
                );
            }
            if compact_span(distance, input.len()) {
                let mut scratch;
                let cursors = if let Some(work) = spare {
                    let cursors = &mut work[..distance + 1];
                    index_windows::<true>(cursors.len(), check, |window| cursors[window].fill(0))?;
                    cursors
                } else {
                    scratch = allocate_cursors(distance + 1, check)?;
                    scratch.as_mut_slice()
                };
                return distribute::<true>(
                    input,
                    output,
                    cursors,
                    |id| (field(id) - lower) as usize,
                    check,
                );
            }

            let mut scratch;
            let spare = match (passes, spare) {
                (1, _) => &mut [][..],
                (_, Some(spare)) => spare,
                _ => {
                    scratch = allocate_cursors(input.len(), check)?;
                    scratch.as_mut_slice()
                }
            };
            let (mut source, mut target) = if passes.is_multiple_of(2) {
                (output, spare)
            } else {
                (spare, output)
            };
            let mut original = Some(input);
            for (byte, active) in active.into_iter().enumerate() {
                if active {
                    let input = original.take().unwrap_or(&*source);
                    distribute::<true>(
                        input,
                        target,
                        &mut [0; 256],
                        |id| radix_byte(field(id), byte),
                        check,
                    )?;
                    std::mem::swap(&mut source, &mut target);
                }
            }
            Ok(())
        }
    });
    println!("def radixVariation (first : Nat) (keys : List Nat) : Nat := keys.foldl (fun mask key => mask ||| (first ^^^ key)) 0");
    println!("def radixInOutput (passes : Nat) : Bool := passes % 2 != 0");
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
            let object = #object;
            let predicate = #predicate;
            if dense(quads.len(), terms) {
                let mut cursors = vec![0u32; terms];
                distribute::<CHECKED>(
                    spo,
                    osp,
                    &mut cursors,
                    |id| quads[id as usize][object] as usize,
                    check,
                )?;
                index_windows::<CHECKED>(terms, check, |window| {
                    let cursors = &mut cursors[window];
                    cursors.fill(0);
                })?;
                distribute::<CHECKED>(
                    osp,
                    pos,
                    &mut cursors,
                    |id| quads[id as usize][predicate] as usize,
                    check,
                )?;
            } else if CHECKED && quads.len() >= index_width() {
                radix_column(spo, osp, Some(pos), |id| quads[id as usize][object], check)?;
                check()?;
                radix_column(osp, pos, None, |id| quads[id as usize][predicate], check)?;
            } else {
                pos.par_sort_unstable_by_key(|&i| key(quads[i as usize], 1));
                if CHECKED {
                    check()?;
                }
                osp.par_sort_unstable_by_key(|&i| key(quads[i as usize], 2));
            }
            Ok(())
        }
    });
    println!("def continueIndex (complete live : Bool) : Bool := complete && live");
    emit("ospColumn : Nat", object, &[]);
    emit("posColumn : Nat", predicate, &[]);
}
