//! Use the same ID transport when compiling sources and extending a dictionary.
use ontokiln_pack::v4::Quad;

#[inline]
fn mapped(id: u32, dictionary: &[u32], sentinel: u32) -> u32 {
    if id == sentinel {
        sentinel
    } else {
        dictionary[id as usize]
    }
}

#[inline]
pub(crate) fn remap_quad(quad: Quad, dictionary: &[u32], sentinel: u32) -> Quad {
    [
        mapped(quad[0], dictionary, sentinel),
        mapped(quad[1], dictionary, sentinel),
        mapped(quad[2], dictionary, sentinel),
        mapped(quad[3], dictionary, sentinel),
    ]
}
