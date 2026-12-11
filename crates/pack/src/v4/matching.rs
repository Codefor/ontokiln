//! Bind an immutable Pack's storage to the search kernel.

use super::{Matches, PackV4, View, matching_kernel};

impl PackV4 {
    /// Common final gate for both constructed and decoded Packs.
    pub(crate) fn index_integrity(&self) -> matching_kernel::IndexCheck {
        let spo = matching_kernel::check_index(&self.quads, &self.spo, 0);
        match spo {
            matching_kernel::IndexCheck::Valid => {}
            error => return error,
        }
        let pos = matching_kernel::check_index(&self.quads, &self.pos, 1);
        match pos {
            matching_kernel::IndexCheck::Valid => {}
            error => return error,
        }
        matching_kernel::check_index(&self.quads, &self.osp, 2)
    }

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
        matching_kernel::matching(
            &self.quads,
            &self.asserted,
            &self.spo,
            &self.pos,
            &self.osp,
            matching_kernel::Query {
                subject,
                predicate,
                object,
                graph,
                view,
            },
        )
    }
}
