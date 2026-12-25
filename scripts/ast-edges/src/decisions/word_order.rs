//! Extract the checked dictionary ordering and allocation route.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let file = "crates/compiler/src/v4/word_order.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    for (constant, name) in [
        ("WORD_SORT_WINDOW", "wordSortWindow : Nat"),
        ("KEY_BYTES", "wordKeyBytes : Nat"),
    ] {
        let value = unique(parsed.items.iter().filter_map(|item| match item {
            syn::Item::Const(c) if c.ident == constant => Some(&*c.expr),
            _ => None,
        }), "dictionary ordering constant");
        emit(name, value, &[]);
    }
    fixed(file, "shared_prefix", r#"{
        let first = words[0].text.as_bytes();
        let mut end = first.len();
        for window in words.chunks(WORD_SORT_WINDOW) {
            check()?;
            for word in window {
                let suffix = word.text.as_bytes();
                let prefix = &first[..end];
                if !suffix.starts_with(prefix) {
                    end = suffix
                        .iter()
                        .zip(prefix)
                        .take_while(|(a, b)| a == b)
                        .count();
                    if end == 0 {
                        return Ok(0);
                    }
                }
            }
        }
        Ok(end)
    }"#);
    fixed(file, "prefix_key", r#"{
        let width = bytes.len().min(KEY_BYTES);
        let mut key = [0; KEY_BYTES];
        key[..width].copy_from_slice(&bytes[..width]);
        u64::from_be_bytes(key)
    }"#);
    let merge = body(file, "merge");
    let sites = Sites::new(&merge);
    let output: Expr = parse_quote!(output);
    let advance = unique(sites.exprs.iter().filter_map(|e| match e {
        Expr::Binary(b) if matches!(b.op, BinOp::AddAssign(_))
            && *b.left == output => Some(&*b.right),
        _ => None,
    }), "dictionary merge write increment");
    assert_eq!(merge, parse_quote!({
        saved.clear();
        for window in keys[..middle].chunks(WORD_SORT_WINDOW) {
            check()?;
            saved.extend_from_slice(window);
        }
        let mut left = 0;
        let mut right = middle;
        let mut output = 0usize;
        while left < middle {
            if output.is_multiple_of(WORD_SORT_WINDOW) {
                check()?;
            }
            if right == keys.len()
                || (left < middle && compare(&saved[left], &keys[right]) != Ordering::Greater)
            {
                keys[output] = saved[left];
                left += 1;
            } else {
                keys[output] = keys[right];
                right += 1;
            }
            output += #advance;
        }
        Ok(())
    }), "review {file} merge");
    emit("wordOutputAdvance : Nat", advance, &[]);
    fixed(file, "order", r#"{
        let prefix = shared_prefix(words, check)?;
        let suffix = |row: usize| &words[row].text.as_bytes()[prefix..];
        let compare = |&(left, a): &Key, &(right, b): &Key| {
            left.cmp(&right).then_with(|| suffix(a).cmp(suffix(b)))
        };
        let mut keys = Vec::with_capacity(words.len());
        for start in (0..words.len()).step_by(WORD_SORT_WINDOW) {
            check()?;
            let end = start + (words.len() - start).min(WORD_SORT_WINDOW);
            keys.extend((start..end).map(|row| (prefix_key(suffix(row)), row)));
            keys[start..end].sort_unstable_by(compare);
        }
        let mut scratch = Vec::new();
        let mut width = WORD_SORT_WINDOW;
        while width < keys.len() {
            for pair in keys.chunks_mut(width * 2) {
                if pair.len() > width {
                    merge(pair, width, &compare, &mut scratch, check)?;
                }
            }
            width *= 2;
        }
        Ok(keys)
    }"#);
    fixed(file, "allocate", r#"{
        if words.len() <= WORD_SORT_WINDOW {
            check()?;
            words.sort_unstable_by(|left, right| left.text.cmp(&right.text));
            check()?;
            return Ok(source_ids::allocate(words.into_iter(), table));
        }
        let mut order = order(&words, check)?.into_iter().enumerate();
        let mut status = Ok(());
        let rows = std::iter::from_fn(|| {
            let (i, (_, row)) = order.next()?;
            if i.is_multiple_of(WORD_SORT_WINDOW) {
                status = check();
                if status.is_err() {
                    return None;
                }
            }
            let word = &mut words[row];
            Some(Word {
                text: std::mem::take(&mut word.text),
                document: word.document,
                local: word.local,
                tag: word.tag,
            })
        });
        let result = source_ids::allocate(rows, table);
        status?;
        Ok(result)
    }"#);
    fixed(file, "FromFn::take_next", r#"{
        self.next()
    }"#);
    let normalize = body("crates/compiler/src/v4.rs", "compile_parsed_with");
    Sites::new(&normalize).sequence(parse_quote!({
        let table = Dictionary {
            vocabulary: Vec::new(),
            kind: Vec::new(),
            mappings,
        };
        let Dictionary {
            vocabulary,
            kind,
            mappings,
        } = if CHECKED {
            word_order::allocate(words, table, check)?
        } else {
            words.par_sort_unstable_by(|left, right| left.text.cmp(&right.text));
            source_ids::allocate(words.into_iter(), table)
        }
        .context("Pack v4 term ID space exhausted")?;
        if CHECKED { check()?; }
    }));
    println!("def wordSortRows (left : Nat) : Nat := min left wordSortWindow");
    println!("def wordTakeLeft (left middle right length : Nat) (smaller : Bool) : Bool :=");
    println!("  decide (right = length) || (decide (left < middle) && smaller)");
    println!("def wordPublishes (allocated stayedLive : Bool) : Bool := allocated && stayedLive");
}
