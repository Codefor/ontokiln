//! One publication gate for direct Pack, build, prepared build and both
//! readers. Only a successful, marked candidate may reach initialization.
pub(super) trait Reader<P, E>: Sized {
    fn marked(pack: &P) -> bool;
    fn incomplete() -> E;
    fn initialize(pack: P) -> Self;
}

pub(super) fn publish<P, O: Reader<P, E>, E>(candidate: Result<P, E>) -> Result<O, E> {
    match candidate {
        Err(error) => Err(error),
        Ok(pack) => {
            if O::marked(&pack) {
                Ok(O::initialize(pack))
            } else {
                Err(O::incomplete())
            }
        }
    }
}

pub(super) fn built<P, O: Reader<P, E>, S, E>(candidate: Result<(P, S), E>) -> Result<(O, S), E> {
    match candidate {
        Err(error) => Err(error),
        Ok((pack, stats)) => match publish::<P, O, E>(Ok(pack)) {
            Err(error) => Err(error),
            Ok(engine) => Ok((engine, stats)),
        },
    }
}
