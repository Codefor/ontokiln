//! Generate and verify inventory observations tied to one immutable byte slice.

pub(super) trait Format<P, M, H, E> {
    fn digest(bytes: &[u8]) -> H;
    fn decode(bytes: &[u8]) -> Result<(P, M), E>;
    fn same_digest(actual: &H, expected: &H) -> bool;
    fn same_metadata(actual: &M, expected: &M) -> bool;
}

pub(super) struct Observation<M, H> {
    pub(super) bytes: usize,
    pub(super) digest: H,
    pub(super) metadata: M,
}

pub(super) enum ArtifactBinding<P, E> {
    InventoryMismatch,
    DecodeFailed(E),
    MetadataMismatch,
    Bound(P),
}

pub(super) fn observe<P, M, H, E, F: Format<P, M, H, E>>(
    snapshot: &[u8],
) -> Result<Observation<M, H>, E> {
    match F::decode(snapshot) {
        Err(error) => Err(error),
        Ok((_, metadata)) => Ok(Observation {
            bytes: snapshot.len(),
            digest: F::digest(snapshot),
            metadata,
        }),
    }
}

pub(super) fn bind<P, M, H, E, F: Format<P, M, H, E>>(
    snapshot: &[u8],
    expected_len: usize,
    expected_digest: &H,
    expected_metadata: &M,
) -> ArtifactBinding<P, E> {
    if snapshot.len() != expected_len || !F::same_digest(&F::digest(snapshot), expected_digest) {
        return ArtifactBinding::InventoryMismatch;
    }
    match F::decode(snapshot) {
        Err(error) => ArtifactBinding::DecodeFailed(error),
        Ok((pack, metadata)) => {
            if F::same_metadata(&metadata, expected_metadata) {
                ArtifactBinding::Bound(pack)
            } else {
                ArtifactBinding::MetadataMismatch
            }
        }
    }
}
