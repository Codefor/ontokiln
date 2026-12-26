use super::*;

pub(super) fn extract() {
    let core = "crates/compiler/src/v4_materialize/governed.rs";
    let items = syn::parse_file(&std::fs::read_to_string(core).unwrap())
        .unwrap()
        .items;
    let constant = |name: &str| {
        unique(
            items.iter().filter_map(|item| match item {
                syn::Item::Const(item) if item.ident == name => Some(item.expr.as_ref()),
                _ => None,
            }),
            name,
        )
    };
    emit("headBlockSize : Nat", constant("HEAD_BLOCK"), &[]);
    emit("headBlockCutoff : Nat", constant("HEAD_INDEX_AT"), &[]);
    assert_eq!(
        *constant("HEAD_BLOCK_SEARCH_WORK"),
        parse_quote!(HEAD_BLOCK.ilog2() as u64 + 1)
    );
    fixed(
        "crates/compiler/src/v4_materialize/governed/budget.rs",
        "Memory::can_charge",
        "{ room(self.usage.work, amount, self.limit) }",
    );
    let Expr::Cast(build) = constant("HEAD_BLOCK_BUILD_WORK") else {
        panic!("expected head block charge");
    };
    assert_eq!(*build.ty, parse_quote!(u64));
    emit(
        "headBlockBuildWork : Nat",
        &build.expr,
        &[(parse_quote!(HEAD_BLOCK), "headBlockSize")],
    );
    fixed(
        core,
        "single_bucket_probe_upper",
        r#"{
        let beginning = attempts.min(HEAD_INDEX_AT as u64);
        let later = u128::from(attempts - beginning);
        let base = head_probe_upper(beginning, capacity);
        if later == 0 || capacity < HEAD_INDEX_AT as u64 {
            return head_probe_upper(attempts, capacity);
        }
        let blocks = u128::from(capacity / HEAD_BLOCK as u64);
        let scan = blocks * u128::from(HEAD_BLOCK_SEARCH_WORK) + HEAD_BLOCK as u128;
        let probe = scan.max(HEAD_INDEX_AT as u128 - 1);
        base + later * probe + blocks * u128::from(HEAD_BLOCK_BUILD_WORK)
    }"#,
    );
    println!(
        "def headBlockProbePrice (capacity : Nat) : Nat :=
      max (capacity / headBlockSize * (headBlockSize.log2 + 1) + headBlockSize)
        (headBlockCutoff - 1)
    def headBlockProbeUpper (attempts capacity : Nat) : Nat :=
      let early := min attempts headBlockCutoff
      if attempts - early = 0 ∨ capacity < headBlockCutoff
      then headProbeUpper attempts capacity
      else headProbeUpper early capacity + (attempts - early) * headBlockProbePrice capacity
        + capacity / headBlockSize * headBlockBuildWork"
    );
    let install = body(core, "Execution::install_head_blocks");
    let compare = unique(
        Sites::new(&install).exprs.into_iter().filter(|expr| {
            matches!(
                expr,
                Expr::Binary(e) if *e.left == parse_quote!(self.quad(slots[position - 1] as usize))
                    && *e.right == parse_quote!(key)
            )
        }),
        "head block rank comparison",
    );
    emit(
        "headBlockShift (before key : Nat) : Bool",
        compare,
        &[
            (
                parse_quote!(self.quad(slots[position - 1] as usize)),
                "before",
            ),
            (parse_quote!(key), "key"),
        ],
    );
    assert_eq!(
        install,
        parse_quote!({
            let base = (self.plan.scratch_bytes / 4) as usize;
            while self.sorted_head_blocks < filled {
                let start = base + 5 * self.sorted_head_blocks * HEAD_BLOCK;
                let mut slots = std::array::from_fn::<_, HEAD_BLOCK, _>(|i| (start + 5 * i) as u32);
                for i in 1..HEAD_BLOCK {
                    let row = slots[i];
                    let key = self.quad(row as usize);
                    let mut position = i;
                    while position > 0 && #compare {
                        slots[position] = slots[position - 1];
                        position -= 1;
                    }
                    slots[position] = row;
                }
                for (i, pos) in slots.into_iter().enumerate() {
                    self.memory.slots()[start + 5 * i] = pos;
                }
                self.sorted_head_blocks += 1;
            }
        }),
        "review head block construction"
    );
    // Traverse the sorted prefix from its newest rank. Returning the preceding
    // rank before recursively inserting corresponds to the strided shift.
    println!(
        "def headBlockInsert (key : Nat → Nat) (row : Nat) : List Nat → List Nat
    | [] => [row]
    | before :: rest =>
      if headBlockShift (key before) (key row)
      then before :: headBlockInsert key row rest
      else row :: before :: rest
    def headBlockRanks (key : Nat → Nat) (rows : List Nat) : List Nat :=
      rows.foldl (fun ranks row => headBlockInsert key row ranks) []"
    );
    fixed(
        core,
        "Execution::scan_head_tail",
        r#"{
        let base = (self.plan.scratch_bytes / 4) as usize;
        for i in (first..end).rev() {
            self.memory.charge(1)?;
            if self.quad(base + 5 * i) == key {
                return Ok(true);
            }
        }
        Ok(false)
    }"#,
    );
    fixed(
        core,
        "Execution::probe_single_bucket",
        r#"{
        let n = self.count as usize;
        let base = (self.plan.scratch_bytes / 4) as usize;
        let runs = self.head_runs;
        self.memory.charge(1)?;
        let last = self.quad(base + 5 * (n - 1));
        if last == q {
            return Ok((true, runs));
        }
        let split = match runs {
            HeadRuns::One => 0,
            HeadRuns::Two(split) => split,
            HeadRuns::Unordered => {
                let filled = n / HEAD_BLOCK;
                let tail = (filled * HEAD_BLOCK).min(n - 1);
                if self.scan_head_tail(tail, n - 1, q)? {
                    return Ok((true, runs));
                }
                let install = (filled - self.sorted_head_blocks) as u64 * HEAD_BLOCK_BUILD_WORK;
                if install != 0 {
                    let indexed = filled as u64 * HEAD_BLOCK_SEARCH_WORK;
                    if !self.memory.can_charge(install + indexed) {
                        return Ok((self.scan_head_tail(0, tail, q)?, runs));
                    }
                    self.memory.charge(install)?;
                    self.install_head_blocks(filled);
                }
                for block in (0..filled).rev() {
                    let start = block * HEAD_BLOCK;
                    if self.contains_head_range(start, start + HEAD_BLOCK, q, true)? {
                        return Ok((true, runs));
                    }
                }
                return Ok((false, runs));
            }
        };
        if self.contains_head_range(0, split, q, false)?
            || (last > q && self.contains_head_range(split, n - 1, q, false)?)
        {
            return Ok((true, runs));
        }
        let next = if last <= q {
            runs
        } else if split == 0 {
            HeadRuns::Two(n)
        } else {
            HeadRuns::Unordered
        };
        Ok((false, next))
    }"#,
    );
}
