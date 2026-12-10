//! Bind an immutable Pack's storage to the search kernel.

use super::{Matches, PackV4, View, matching_kernel};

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
