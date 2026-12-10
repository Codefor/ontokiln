//! Pack v4 index lookup and its physical row iterator.

use super::{Matches, PackV4, Quad, View, index_selection, key, matching_bounds};
use std::cmp::Ordering;

impl PackV4 {
    /// Indexed physical quad access. The caller chooses whether to request a
    /// physical named/default graph or the union of all graphs.
    pub fn matching(
        &self,
        subject: Option<u32>,
        predicate: Option<u32>,
        object: Option<u32>,
        graph: Option<u32>,
        view: View,
    ) -> Matches<'_> {
        // Pick the index with the longest bound prefix. Choosing POS merely
        // because P is bound forces an O(N_p) scan for every S+P lookup in
        // joins: use SPO for S+P, POS for P+O and OSP for O+S.
        let order =
            index_selection::select_index(subject.is_some(), predicate.is_some(), object.is_some());
        let permutation = match order {
            1 => &self.pos,
            2 => &self.osp,
            _ => &self.spo,
        };
        let bound = match order {
            1 => [predicate, object, subject],
            2 => [object, subject, predicate],
            _ => [subject, predicate, object],
        };
        let prefix = bound.iter().take_while(|value| value.is_some()).count();
        let low = [
            bound[0].unwrap_or(0),
            bound[1].unwrap_or(0),
            bound[2].unwrap_or(0),
            0,
        ];
        let high = [
            bound[0].unwrap_or(u32::MAX),
            bound[1].unwrap_or(u32::MAX),
            bound[2].unwrap_or(u32::MAX),
            u32::MAX,
        ];
        let (start, end) = if prefix == 0 {
            (0, permutation.len())
        } else {
            (
                permutation.partition_point(|&row| key(self.quads[row as usize], order) < low),
                permutation.partition_point(|&row| {
                    let [a, b, c, g] = key(self.quads[row as usize], order);
                    let [ha, hb, hc, hg] = high;
                    match [a, b, c].cmp(&[ha, hb, hc]) {
                        Ordering::Less => true,
                        Ordering::Greater => false,
                        Ordering::Equal => matching_bounds::upper_keeps(g, hg),
                    }
                }),
            )
        };
        Matches {
            pack: self,
            permutation,
            next: start,
            end,
            subject,
            predicate,
            object,
            graph,
            view,
        }
    }
}

impl Iterator for Matches<'_> {
    type Item = (usize, Quad);
    fn next(&mut self) -> Option<Self::Item> {
        while self.next < self.end {
            let i = self.permutation[self.next] as usize;
            self.next += 1;
            let q = self.pack.quads[i];
            if self.subject.is_some_and(|s| q[1] != s)
                || self.predicate.is_some_and(|p| q[2] != p)
                || self.object.is_some_and(|o| q[3] != o)
                || self.graph.is_some_and(|g| q[0] != g)
                || (self.view == View::Asserted && !self.pack.is_asserted(i))
                || (self.view == View::Inferred && self.pack.is_asserted(i))
            {
                continue;
            }
            return Some((i, q));
        }
        None
    }
}
