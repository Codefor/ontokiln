//! K14. Project the reverse bucket cursor, continuation and unmatched
//! guard. Reject changed probe selection, charge order or eager output
//! buffering. Term compatibility and hashing are separate assumptions.
use super::*;

#[rustfmt::skip]
pub(super) fn extract(build: &Block) {
    let file = "vendor/spareval/src/eval.rs";
    let b = body(file, "HashJoinIterator::next");
    let sites = Sites::new(&b);
    let slot = sites.local("slot");
    let resume = sites.condition(parse_quote!({
        self.pending = Some((probe, key, slot));
    }));
    let fallback = sites.condition(parse_quote!({
        return Some(Ok(probe));
    }));
    assert_eq!(b, parse_quote!({
        if let Some(error) = self.errors.pop() {
            return Some(error);
        }
        loop {
            let (probe, key, resume) = match self.pending.take() {
                Some((probe, key, rest)) => (probe, key, Some(rest)),
                None => {
                    let probe = match self.probe_iter.next()? {
                        Ok(row) => row,
                        Err(error) => return Some(Err(error)),
                    };
                    let key = self.built.tuple_key(&probe);
                    (probe, key, None)
                }
            };
            let bucket = self.built.map.get(&key).map_or(&[][..], Vec::as_slice);
            let mut remaining = resume.unwrap_or(bucket.len());
            while remaining > 0 {
                let slot = #slot;
                if let Err(error) = self.control.step(Work::JoinCandidate) {
                    return Some(Err(error));
                }
                if let Some(row) = probe.combine_with(&bucket[slot]) {
                    if #resume {
                        self.pending = Some((probe, key, slot));
                    }
                    return Some(Ok(row));
                }
                remaining = slot;
            }
            if #fallback {
                return Some(Ok(probe));
            }
        }
    }), "review {file} HashJoinIterator::next");
    emit("hashSlot (remaining : Nat) : Nat", slot, &[(parse_quote!(remaining), "remaining")]);
    emit("hashResume (slot : Nat) : Bool", resume, &[(parse_quote!(slot), "slot")]);
    emit("hashFallback (outer fresh : Bool) : Bool", fallback,
        &[(parse_quote!(self.optional), "outer"), (parse_quote!(resume.is_none()), "fresh")]);

    let sites = Sites::new(build);
    assert_eq!(*sites.local("unconditional"),
        parse_quote!(matches!(expression, Expression::Literal(l) if l == &Literal::from(true))),
        "review {file} unconditional left join");
    sites.sequence(parse_quote!({
        Box::new(HashJoinIterator {
            _buffer: buffer,
            control: control.clone(),
            probe_iter,
            built: built_values,
            pending: None,
            errors,
            optional: false,
        })
    }));
    sites.sequence(parse_quote!({
        if unconditional {
            return Box::new(HashJoinIterator {
                _buffer: buffer,
                control: control.clone(),
                probe_iter: left(from).peekable(),
                built: right_values,
                pending: None,
                errors,
                optional: true,
            });
        }
        Box::new(HashLeftJoinIterator {
            buffer,
            control: control.clone(),
            left_iter: left(from),
            right: right_values,
            buffered_results: errors,
            expression: Rc::clone(&expression),
        })
    }));
}
