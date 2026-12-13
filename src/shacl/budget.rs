//! Numeric admission for an uncached composed SHACL evaluation.

pub(super) enum Admission {
    DepthExceeded,
    WorkExceeded,
    Visit(usize),
}

#[inline]
pub(super) fn admit(depth: usize, max_depth: usize, visits: usize, max_visits: usize) -> Admission {
    if depth > max_depth {
        Admission::DepthExceeded
    } else if visits >= max_visits {
        Admission::WorkExceeded
    } else {
        Admission::Visit(visits + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_limits_and_counter_exhaustion() {
        assert!(matches!(admit(2, 2, 4, 5), Admission::Visit(5)));
        assert!(matches!(admit(3, 2, 4, 5), Admission::DepthExceeded));
        assert!(matches!(admit(2, 2, 5, 5), Admission::WorkExceeded));
        assert!(matches!(
            admit(0, 0, usize::MAX, usize::MAX),
            Admission::WorkExceeded
        ));
    }
}
