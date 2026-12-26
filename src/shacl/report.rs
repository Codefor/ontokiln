//! Aggregation over ordered groups of distinct focus nodes. A visit may
//! update caches and budgets. A delayed read error also vetoes publication.
pub(super) struct Group<T> {
    pub shape: T,
    pub nodes: Vec<T>,
}

pub(super) struct Report<'a, T, R> {
    pub coverage: &'a [Group<T>],
    pub checked: usize,
    pub targets: usize,
    pub violations: Vec<R>,
    pub count: usize,
    pub conforms: bool,
}

pub(super) trait Evaluation<T, R, E> {
    fn visit(&mut self, shape: &T, node: &T) -> Result<Vec<R>, E>;
    fn check(&self) -> Result<(), E>;
}

pub(super) trait Checkpoint<E> {
    fn poll(&mut self) -> Result<(), E>;
}

pub(crate) trait Row: Sized {
    fn extend(rows: &mut Vec<Self>, more: Vec<Self>);
    fn sort(rows: &mut Vec<Self>);
    fn dedup(rows: &mut Vec<Self>);
}

fn visit_group<T, R: Row, E, C: Evaluation<T, R, E>>(
    group: &Group<T>,
    context: &mut C,
    violations: &mut Vec<R>,
) -> Result<(), E> {
    let nodes: &[T] = &group.nodes;
    let mut j = 0;
    while j < nodes.len() {
        match context.visit(&group.shape, &nodes[j]) {
            Ok(rows) => R::extend(violations, rows),
            Err(error) => return Err(error),
        }
        j += 1;
    }
    Ok(())
}

fn collect<T, R: Row, E, C: Evaluation<T, R, E>>(
    groups: &[Group<T>],
    mut context: C,
) -> Result<(usize, Vec<R>), E> {
    let mut violations = Vec::new();
    let mut targets = 0;
    let mut i = 0;
    while i < groups.len() {
        let group = &groups[i];
        visit_group(group, &mut context, &mut violations)?;
        targets += group.nodes.len();
        i += 1;
    }
    context.check()?;
    Ok((targets, violations))
}

pub(super) fn aggregate<T, R: Row, E, C: Evaluation<T, R, E>>(
    groups: &[Group<T>],
    context: C,
) -> Result<Report<'_, T, R>, E> {
    match collect(groups, context) {
        Err(error) => Err(error),
        Ok((targets, mut violations)) => {
            R::sort(&mut violations);
            Ok(summarize(groups, targets, violations))
        }
    }
}

#[expect(
    clippy::question_mark,
    reason = "Aeneas cannot elaborate the generic Try residual for this report result"
)]
pub(super) fn aggregate_checked<T, R: Row, E, C: Evaluation<T, R, E>, P: Checkpoint<E>>(
    groups: &[Group<T>],
    context: C,
    mut checkpoint: P,
) -> Result<Report<'_, T, R>, E> {
    let (targets, mut violations) = match collect(groups, context) {
        Ok(collected) => collected,
        Err(error) => return Err(error),
    };
    if let Err(error) = checkpoint.poll() {
        return Err(error);
    }
    R::sort(&mut violations);
    if let Err(error) = checkpoint.poll() {
        return Err(error);
    }
    Ok(summarize(groups, targets, violations))
}

fn summarize<T, R: Row>(
    groups: &[Group<T>],
    targets: usize,
    mut violations: Vec<R>,
) -> Report<'_, T, R> {
    R::dedup(&mut violations);
    Report {
        coverage: groups,
        checked: groups.len(),
        targets,
        count: violations.len(),
        conforms: violations.is_empty(),
        violations,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    struct StopAt {
        polls_left: usize,
    }

    impl Checkpoint<&'static str> for StopAt {
        fn poll(&mut self) -> Result<(), &'static str> {
            self.polls_left = self.polls_left.checked_sub(1).ok_or("stopped")?;
            Ok(())
        }
    }

    struct Visits {
        seen: Vec<(u8, u8)>,
        fail: Option<&'static str>,
    }

    impl Evaluation<u8, Value, &'static str> for Visits {
        fn visit(&mut self, shape: &u8, node: &u8) -> Result<Vec<Value>, &'static str> {
            self.seen.push((*shape, *node));
            if self.fail == Some("last") && *shape == 3 {
                return Err("last");
            }
            Ok(vec![json!(node), json!("shared"), json!(node)])
        }

        fn check(&self) -> Result<(), &'static str> {
            assert_eq!(self.seen, [(1, 2), (1, 5), (3, 2)]);
            self.fail.map_or(Ok(()), Err)
        }
    }

    #[test]
    fn all_visits_count_but_identical_results_collapse_and_errors_veto_reports() {
        let groups = [
            Group {
                shape: 1,
                nodes: vec![2, 5],
            },
            Group {
                shape: 2,
                nodes: vec![],
            },
            Group {
                shape: 3,
                nodes: vec![2],
            },
        ];
        let run = |fail| aggregate(&groups, Visits { seen: vec![], fail });
        let result = run(None).unwrap();
        assert_eq!(result.checked, 3);
        assert_eq!(result.targets, 3);
        assert!(result.coverage[1].nodes.is_empty());
        assert_eq!(result.violations, [json!("shared"), json!(2), json!(5)]);
        assert_eq!(result.count, 3);
        assert!(!result.conforms);
        assert!(matches!(run(Some("last")), Err("last")));
        assert!(matches!(run(Some("read")), Err("read")));
    }

    #[test]
    fn report_stops_before_sort_and_after_sort() {
        let groups = [
            Group {
                shape: 1,
                nodes: vec![2, 5],
            },
            Group {
                shape: 3,
                nodes: vec![2],
            },
        ];
        let run = |polls_left, fail| {
            aggregate_checked(
                &groups,
                Visits { seen: vec![], fail },
                StopAt { polls_left },
            )
        };
        let (early, stages) = super::super::measure(|| run(0, None));
        assert!(matches!(early, Err("stopped")));
        assert_eq!(stages["report_ms"], 0.);
        assert!(matches!(run(1, None), Err("stopped")));
        assert!(matches!(run(0, Some("read")), Err("read")));
        assert_eq!(
            run(2, None).unwrap().violations,
            [json!("shared"), json!(2), json!(5)]
        );
    }
}
