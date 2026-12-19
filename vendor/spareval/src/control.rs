//! Optional cooperative checks for work that does not visit the dataset.
use crate::QueryEvaluationError;
use std::cmp::Ordering;
use std::rc::Rc;

/// Physical work, not a SPARQL solution count or a logical cost estimate.
#[derive(Clone, Copy)]
pub enum Work {
    /// Check for an outstanding stop without charging work.
    Poll,
    /// Successful tuple crossing a plan node's output.
    PlanRow,
    /// Candidate pair or correlated probe.
    JoinCandidate,
    /// Initial or successor item in a transitive closure.
    PathStep,
    /// Comparison of two rows, regardless of the number of keys.
    SortComparison,
    /// One entry about to be retained across pulls.
    Retain,
    /// Entries no longer held by a buffer.
    Release(u64),
}

/// A request-local callback. Once it returns false it must keep returning false.
/// The caller must reject the whole answer, even if an operator masks an error.
pub type Probe<'a> = Rc<dyn Fn(Work) -> bool + 'a>;

#[derive(Clone)]
pub(crate) struct Control<'a>(pub(crate) Option<Probe<'a>>);

impl Control<'_> {
    #[inline]
    pub(crate) fn step(&self, work: Work) -> Result<(), QueryEvaluationError> {
        if self.0.as_ref().is_some_and(|probe| !probe(work)) {
            Err(QueryEvaluationError::Cancelled)
        } else {
            Ok(())
        }
    }

    // The standard sort comparator cannot propagate cancellation. Never fake an
    // ordering on failure or unwind through a user expression. Merge row indices
    // instead, then apply the inverse permutation without cloning RDF bindings.
    pub(crate) fn sort<T>(
        &self,
        rows: &mut [T],
        mut compare: impl FnMut(&T, &T) -> Ordering,
    ) -> Result<(), QueryEvaluationError> {
        if self.0.is_none() {
            rows.sort_unstable_by(compare);
            return Ok(());
        }
        self.step(Work::Poll)?;
        let n = rows.len();
        if n < 2 {
            return Ok(());
        }
        // Fast path for an index-ordered stream or its exact reverse. A
        // descending run must be strict so reversing never reorders ties.
        self.step(Work::SortComparison)?;
        let reverse = compare(&rows[0], &rows[1]) == Ordering::Greater;
        let mut sorted = true;
        for pair in rows[1..].windows(2) {
            self.step(Work::SortComparison)?;
            if (compare(&pair[0], &pair[1]) == Ordering::Greater) != reverse {
                sorted = false;
                break;
            }
        }
        if sorted {
            if reverse {
                for i in 0..n / 2 {
                    if i % 1024 == 0 {
                        self.step(Work::Poll)?;
                    }
                    rows.swap(i, n - 1 - i);
                }
            }
            return Ok(());
        }
        let mut order = Vec::with_capacity(n);
        for i in 0..n {
            if i % 1024 == 0 {
                self.step(Work::Poll)?;
            }
            order.push(i);
        }
        let mut tmp = Vec::with_capacity(n);
        let mut width = 1;
        while width < n {
            tmp.clear();
            for lo in (0..n).step_by(width * 2) {
                let mid = (lo + width).min(n);
                let hi = (mid + width).min(n);
                let (mut left, mut right) = (lo, mid);
                while left < mid && right < hi {
                    self.step(Work::SortComparison)?;
                    if compare(&rows[order[left]], &rows[order[right]]) == Ordering::Greater {
                        tmp.push(order[right]);
                        right += 1;
                    } else {
                        tmp.push(order[left]);
                        left += 1;
                    }
                }
                for rest in [&order[left..mid], &order[right..hi]] {
                    for chunk in rest.chunks(1024) {
                        self.step(Work::Poll)?;
                        tmp.extend_from_slice(chunk);
                    }
                }
            }
            std::mem::swap(&mut order, &mut tmp);
            width *= 2;
        }
        for (dest, &source) in order.iter().enumerate() {
            if dest % 1024 == 0 {
                self.step(Work::Poll)?;
            }
            tmp[source] = dest;
        }
        for i in 0..n {
            if i % 1024 == 0 {
                self.step(Work::Poll)?;
            }
            while tmp[i] != i {
                self.step(Work::Poll)?;
                let dest = tmp[i];
                rows.swap(i, dest);
                tmp.swap(i, dest);
            }
        }
        Ok(())
    }
}

/// One guard per live operator, including each invocation in a correlated
/// subplan. Dropping an iterator early (LIMIT, ASK, EXISTS) gives back all
/// remaining entries. The budget is shared by the request's probe.
pub(crate) struct Buffer<'a> {
    control: Control<'a>,
    held: u64,
}

impl<'a> Control<'a> {
    pub(crate) fn buffer(&self) -> Buffer<'a> {
        Buffer {
            control: self.clone(),
            held: 0,
        }
    }
}

impl Buffer<'_> {
    #[inline]
    pub(crate) fn retain(&mut self) -> Result<(), QueryEvaluationError> {
        if self.control.0.is_some() {
            self.control.step(Work::Retain)?;
            self.held += 1;
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn release(&mut self, count: u64) {
        if count > 0 && self.control.0.is_some() {
            self.held -= count;
            // Drop cannot propagate errors. The caller's stop stays latched.
            drop(self.control.step(Work::Release(count)));
        }
    }

    pub(crate) fn extend<T>(
        &mut self,
        target: &mut impl Extend<T>,
        rows: impl Iterator<Item = T>,
    ) -> Result<(), QueryEvaluationError> {
        if self.control.0.is_none() {
            target.extend(rows);
            return Ok(());
        }
        let mut status = Ok(());
        target.extend(rows.take_while(|_| {
            status = self.retain();
            status.is_ok()
        }));
        status
    }

    // Charge distinct keys only once and check before growing the set.
    pub(crate) fn insert<T: Eq + std::hash::Hash>(
        &mut self,
        seen: &mut rustc_hash::FxHashSet<T>,
        item: T,
    ) -> Result<bool, QueryEvaluationError> {
        if self.control.0.is_some() {
            if seen.contains(&item) {
                return Ok(false);
            }
            self.retain()?;
        }
        Ok(seen.insert(item))
    }
}

impl Drop for Buffer<'_> {
    fn drop(&mut self) {
        self.release(self.held);
    }
}
