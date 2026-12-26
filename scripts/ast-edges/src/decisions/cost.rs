//! Cost-relevant decisions only. Reject extra instructions, including new
//! searches or allocations, rather than silently skipping them. AP11 already
//! checks the controlled sort, buffer guards and execution probe end to end
//! at the syntax boundary. Its decision terms are shared with the ledger.
use super::*;

fn search() {
    let file = "crates/pack/src/v4/matching_kernel.rs";
    let b = body(file, "partition");
    let sites = Sites::new(&b);
    let half = sites.local("half");
    assert_eq!(
        b,
        parse_quote!({
            let mut size = permutation.len();
            if size == 0 { return 0; }
            let mut base = 0;
            while size > 1 {
                let half = #half;
                let mid = base + half;
                if probe(quads, permutation, mid, bound, order, inclusive) { base = mid; }
                size -= half;
            }
            if probe(quads, permutation, base, bound, order, inclusive) { base + 1 } else { base }
        }),
        "review {file} partition"
    );
    emit("cut (n : Nat) : Nat", half, &[(parse_quote!(size), "n")]);
    fixed(
        file,
        "probe",
        "{
        before(key(quads[permutation[position] as usize], order), bound, inclusive,)
    }",
    );
    fixed(
        file,
        "range",
        "{
        if a.is_none() { (0, permutation.len()) } else {
            let low = [binding(a,0), binding(b,0), binding(c,0), 0];
            let high = [binding(a,u32::MAX), binding(b,u32::MAX), binding(c,u32::MAX), u32::MAX,];
            (partition(quads, permutation, low, order, false),
             partition(quads, permutation, high, order, true),)
        }
    }",
    );
    fixed(
        file,
        "matching",
        "{
        let order = index_selection::select_index(
            query.subject.is_some(), query.predicate.is_some(), query.object.is_some(),);
        let (permutation, a, b, c) = match order {
            1 => (pos, query.predicate, query.object, query.subject),
            2 => (osp, query.object, query.subject, query.predicate),
            _ => (spo, query.subject, query.predicate, query.object),
        };
        let (start, end) = range(quads, permutation, order, a, b, c);
        Matches { quads, permutation, asserted, cursor: start, end, query, }
    }",
    );
    let next = body(file, "Matches::next");
    let sites = Sites::new(&next);
    let advance = unique(
        sites.exprs.iter().filter_map(|x| match x {
            Expr::Binary(b) if matches!(b.op, BinOp::AddAssign(_)) => Some(&*b.right),
            _ => None,
        }),
        "candidate increment",
    );
    assert_eq!(
        next,
        parse_quote!({
            while self.cursor < self.end {
                let id = self.permutation[self.cursor] as usize;
                self.cursor += #advance;
                let q = self.quads[id];
                if eligible(self.query, q, self.asserted, id) { return Some((id, q)); }
            }
            None
        }),
        "review {file} Matches::next"
    );
    emit("stride : Nat", advance, &[]);
    let module = syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    let window = unique(
        module.items.iter().filter_map(|item| match item {
            syn::Item::Const(c) if c.ident == "UNION_WINDOW" => Some(&*c.expr),
            _ => None,
        }),
        "default union scan window",
    );
    emit("unionWindow : Nat", window, &[]);
    fixed(
        file,
        "checked_union",
        "{
        checked_rows(UnionTriples::new(matches), |source| &mut source.matches, check,)
    }",
    );
    fixed(
        file,
        "Matches::checked",
        "{ checked_rows(self, |matches| matches, check) }",
    );
    fixed(
        file,
        "checked_rows",
        "{
        let matches = physical(&mut source);
        let mut end = matches.end;
        matches.end = matches.cursor;
        std::iter::from_fn(move || { loop {
            if let Some(row) = source.next() {
                return Some(Ok(row));
            }
            let matches = physical(&mut source);
            if matches.cursor == end {
                return None;
            }
            if let Err(error) = check() {
                end = matches.cursor;
                return Some(Err(error));
            }
            matches.end = end.min(matches.cursor.saturating_add(UNION_WINDOW));
        } })
    }",
    );
    fixed(
        "crates/pack/src/v4.rs",
        "PackV4::checked_union_triples",
        "{
        matching_kernel::checked_union(self.matching(s, p, o, None, view), check)
    }",
    );
}

fn pages() {
    let file = "vendor/spareval/src/rows.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    let page = unique(
        parsed.items.iter().filter_map(|item| match item {
            syn::Item::Const(c) if c.ident == "PAGE" => Some(&*c.expr),
            _ => None,
        }),
        "row page size",
    );
    emit("pageSize : Nat", page, &[]);
    fixed(
        file,
        "Rows::new",
        "{
        Self { flat: Vec::new(), pages: Vec::new(), paged, }
    }",
    );
    fixed(
        file,
        "Rows::len",
        "{
        match self.pages.last() {
            None => self.flat.len(),
            Some(last) => (self.pages.len() - 1) * PAGE + last.len(),
        }
    }",
    );
    let b = body(file, "Rows::push");
    let sites = Sites::new(&b);
    let full = sites.condition(parse_quote!({
        self.pages.push(Vec::with_capacity(PAGE));
    }));
    assert_eq!(
        b,
        parse_quote!({
            if self.pages.is_empty() {
                if !self.paged || self.flat.len() < PAGE {
                    self.flat.push(value);
                    return;
                }
                self.pages.push(std::mem::take(&mut self.flat));
            }
            if #full { self.pages.push(Vec::with_capacity(PAGE)); }
            self.pages.last_mut().unwrap().push(value);
        }),
        "review {file} Rows::push"
    );
    emit(
        "newPage (last : Nat)",
        full,
        &[
            (parse_quote!(self.pages.last().unwrap().len()), "last"),
            (parse_quote!(PAGE), "pageSize"),
        ],
    );
}

fn layout() {
    let file = "crates/pack/src/v4/wire_layout.rs";
    let b = body(file, "matches_body_size");
    let sites = Sites::new(&b);
    let bitmap = sites.local("bitmap");
    let length = sites.local("length");
    assert_eq!(
        b,
        parse_quote!({
            let terms = terms as u128;
            let quads = quads as u128;
            let sources = sources as u128;
            let strings = strings as u128;
            let metadata = metadata as u128;
            let observed = observed as u128;
            #[allow(clippy::manual_div_ceil,
                reason = "The pinned source translator supports primitive arithmetic directly")]
            let bitmap = #bitmap;
            let length = #length;
            length == observed
        }),
        "review {file} matches_body_size"
    );
    emit(
        "bitmapSize (q : Nat) : Nat",
        bitmap,
        &[(parse_quote!(quads), "q")],
    );
    emit(
        "bodySize (t q r d m : Nat) : Nat",
        length,
        &[
            (parse_quote!(terms), "t"),
            (parse_quote!(quads), "q"),
            (parse_quote!(sources), "r"),
            (parse_quote!(strings), "d"),
            (parse_quote!(metadata), "m"),
            (parse_quote!(bitmap), "bitmapSize q"),
        ],
    );
}

// Project the two decisions that determine whether a pivot contributes
// any candidate visits. Keep the calling position and DFS structure fixed.
fn materialization() {
    let file = "crates/compiler/src/v4_materialize/join.rs";
    let b = body(file, "active");
    let Expr::Match(m) = tail(&b) else {
        panic!("review {file} active")
    };
    let [a, bv] = &m.arms[..] else {
        panic!("review {file} active")
    };
    let (count, variable) = (&a.body, &bv.body);
    assert_eq!(
        b,
        parse_quote!({
            match predicate {
                Cell::Fixed(p) => #count,
                Cell::Var(_) => #variable,
            }
        }),
        "review {file} active"
    );
    emit(
        "fixedPivot (n : Nat) : Bool",
        count,
        &[(parse_quote!(delta.predicate_count(p)), "n")],
    );
    emit("variablePivot : Bool", variable, &[]);
    fixed(
        "crates/compiler/src/v4_materialize/relation.rs",
        "IndexedRelation::predicate_count",
        "{ self.by_p.lookup(predicate).len() }",
    );
    fixed(
        file,
        "evaluate_pivot",
        "{
        if active(body[pivot][2], delta) {
            evaluate(head, body, checks, 0, pivot, env, all, delta, kinds, output)
        } else {
            Status::Done
        }
    }",
    );
    fixed(
        file,
        "all_pivots",
        "{
        let mut pivot = 0;
        while pivot < body.len() {
            let status = evaluate_pivot(head, body, checks, pivot, env, all, delta, kinds, output);
            match status {
                Status::Done => {}
                error => return error,
            }
            pivot += 1;
        }
        Status::Done
    }",
    );
    // Only the terminal head expression is outside the candidate traversal.
    let dfs = body(file, "evaluate");
    let Stmt::Expr(Expr::If(terminal), _) = &dfs.stmts[0] else {
        panic!("review {file} evaluate")
    };
    let leaf = &terminal.then_branch;
    assert_eq!(
        dfs,
        parse_quote!({
            if index == body.len() #leaf
            let atom = &body[index];
            let bound = atom_pattern(atom, env);
            let relation = if index == pivot { delta } else { all };
            for &quad in relation.candidates(bound) {
                let (compatible, trail) = bind_atom(atom, quad, env);
                let status = if compatible {
                    evaluate(head, body, checks, index + 1, pivot, env, all, delta, kinds, output,)
                } else { Status::Done };
                undo(trail, env);
                match status {
                    Status::Done => {}
                    error => return error,
                }
            }
            Status::Done
        }),
        "review {file} evaluate"
    );
}

pub(super) fn extract() {
    materialization();
    search();
    pages();
    layout();
    let file = "crates/compiler/src/v4.rs";
    assert!(
        crate::api::order_and_index(&read(file), &read("crates/pack/src/v4.rs")),
        "failed: review source rows and index"
    );
    let b = body(file, "trim_order");
    assert_eq!(b.stmts.len(), 1, "review {file} trim_order");
    emit(
        "trimOrder (n left : Nat) : Bool",
        tail(&b),
        &[(parse_quote!(count), "n"), (parse_quote!(left), "left")],
    );
}
