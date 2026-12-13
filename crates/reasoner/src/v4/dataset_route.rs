//! Which sources can contribute rows to a Dataset request.

pub(super) enum Scope {
    DefaultGraph,
    AllNamed,
    Named(u32, bool),
    AbsentNamed,
}

pub(super) enum Route {
    DefaultUnion,
    OverlayOnly,
    AllNamed,
    OneNamed(u32),
    Empty,
}

#[inline]
pub(super) fn route(scope: Scope, pack_terms: bool) -> Route {
    match scope {
        Scope::DefaultGraph => {
            if pack_terms {
                Route::DefaultUnion
            } else {
                Route::OverlayOnly
            }
        }
        Scope::AllNamed if pack_terms => Route::AllNamed,
        Scope::Named(id, true) if pack_terms => Route::OneNamed(id),
        _ => Route::Empty,
    }
}
