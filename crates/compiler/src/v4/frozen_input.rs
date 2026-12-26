//! Digest-check and decode one frozen source. A retry can change the base, not the bytes.
#[derive(Clone, Copy)]
pub(super) enum Syntax {
    Turtle,
    TriG,
    NTriples,
    NQuads,
}

fn retry_allowed(syntax: Syntax) -> bool {
    matches!(syntax, Syntax::Turtle | Syntax::TriG)
}

pub(super) enum Attempt<P, E> {
    Accepted(P),
    SyntaxError(E),
    OtherError(E),
}

pub(super) enum Answer<P, E> {
    Accepted(P),
    DigestMismatch,
    Failed(E),
}

pub(super) trait Decoder<C, B, H, P, E> {
    fn digest(bytes: &[u8]) -> H;
    fn same_digest(actual: &H, expected: &H) -> bool;
    fn decode(context: &C, bytes: &[u8], syntax: Syntax, base: Option<B>) -> Attempt<P, E>;
    fn file_base(context: &C) -> Result<B, E>;
}

fn finish<P, E>(attempt: Attempt<P, E>) -> Answer<P, E> {
    match attempt {
        Attempt::Accepted(value) => Answer::Accepted(value),
        Attempt::SyntaxError(error) | Attempt::OtherError(error) => Answer::Failed(error),
    }
}

pub(super) fn verify<C, B, H, P, E, D: Decoder<C, B, H, P, E>>(
    context: &C,
    bytes: &[u8],
    syntax: Syntax,
    base: Option<B>,
    expected: &H,
) -> Answer<P, E> {
    if !D::same_digest(&D::digest(bytes), expected) {
        return Answer::DigestMismatch;
    }
    decode_snapshot::<_, _, H, _, _, D>(context, bytes, syntax, base)
}

/// The caller has already hashed this frozen slice, in source order.
pub(super) fn verify_observed<C, B, H, P, E, D: Decoder<C, B, H, P, E>>(
    context: &C,
    bytes: &[u8],
    syntax: Syntax,
    base: Option<B>,
    observed: &H,
    expected: &H,
) -> Answer<P, E> {
    if !D::same_digest(observed, expected) {
        return Answer::DigestMismatch;
    }
    decode_snapshot::<_, _, H, _, _, D>(context, bytes, syntax, base)
}

fn decode_snapshot<C, B, H, P, E, D: Decoder<C, B, H, P, E>>(
    context: &C,
    bytes: &[u8],
    syntax: Syntax,
    base: Option<B>,
) -> Answer<P, E> {
    match base {
        Some(base) => finish(D::decode(context, bytes, syntax, Some(base))),
        None => match D::decode(context, bytes, syntax, None) {
            Attempt::SyntaxError(_) if retry_allowed(syntax) => match D::file_base(context) {
                Ok(base) => finish(D::decode(context, bytes, syntax, Some(base))),
                Err(error) => Answer::Failed(error),
            },
            other => finish(other),
        },
    }
}
