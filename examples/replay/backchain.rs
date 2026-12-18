//! Demand-driven reconstruction for positive one- and two-premise rules.
//! A closure row is a search hint. Only explicit rows and applications
//! whose premises already have proofs can establish a new result.
use super::{Failure, Step, fact, leaf, word};
use anyhow::{Context, Result, anyhow, ensure};
use ontokiln_compiler::Rule;
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, Quad, View};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

// Separate from the caller's output limit. Bound work and the number of
// pending applications even for highly ambiguous joins or cyclic rules.
pub(super) const MAX_VISITS: usize = 65_536;

type Bindings<'a> = BTreeMap<&'a str, u32>;

#[derive(Clone, Copy)]
enum Cell<'a> {
    Fixed(u32),
    Var(&'a str),
}
type Atom<'a> = [Cell<'a>; 4];

fn atom<'a>(pack: &PackV4, row: &'a [String]) -> Result<Atom<'a>> {
    let mut cells = [Cell::Fixed(DEFAULT_GRAPH); 4];
    ensure!(row.len() == 4, "expected a normalized rule atom");
    for (slot, token) in cells.iter_mut().zip(row) {
        *slot = match token.strip_prefix('?') {
            Some(name) => Cell::Var(name),
            None if token == "DEFAULT" => Cell::Fixed(DEFAULT_GRAPH),
            None => Cell::Fixed(pack.term_id(token).context("missing rule constant")?),
        }
    }
    Ok(cells)
}

fn pattern(atom: Atom<'_>, env: &Bindings<'_>) -> [Option<u32>; 4] {
    atom.map(|cell| match cell {
        Cell::Fixed(id) => Some(id),
        Cell::Var(x) => env.get(x).copied(),
    })
}

// Each candidate has its own environment. Check repeated variables even
// when their first occurrence was unbound in the index lookup.
fn unify<'a>(atom: Atom<'a>, row: Quad, mut env: Bindings<'a>) -> Option<Bindings<'a>> {
    for (cell, value) in atom.into_iter().zip(row) {
        let expected = match cell {
            Cell::Fixed(id) => id,
            Cell::Var(x) => *env.entry(x).or_insert(value),
        };
        if value != expected {
            return None;
        }
    }
    Some(env)
}

struct Application<'a> {
    head: usize,
    rule: &'a str,
    premises: Vec<usize>,
    env: Bindings<'a>,
}

struct Search<'a> {
    pack: &'a PackV4,
    visits_left: usize,
    expand: VecDeque<usize>,
    seen: BTreeSet<usize>,
    waiting: BTreeMap<usize, Vec<Application<'a>>>,
    proved: BTreeMap<usize, Application<'a>>,
}

impl<'a> Search<'a> {
    // Suspend on one missing premise. When it is proved, retry the entire
    // application. Cycles without a grounded alternative never wake up.
    fn submit(&mut self, candidate: Application<'a>) {
        let mut ready = vec![candidate];
        while let Some(app) = ready.pop() {
            let head = app.head;
            if self.proved.contains_key(&head) || app.premises.contains(&head) {
                continue;
            }
            let mut missing = None;
            for &row in &app.premises {
                if !self.pack.is_asserted(row) && !self.proved.contains_key(&row) {
                    if self.seen.insert(row) {
                        self.expand.push_back(row);
                    }
                    missing.get_or_insert(row);
                }
            }
            if let Some(row) = missing {
                self.waiting.entry(row).or_default().push(app);
            } else {
                self.proved.insert(head, app);
                if let Some(more) = self.waiting.remove(&head) {
                    ready.extend(more);
                }
            }
        }
    }

    // Recursion is only over the (at most two) body atoms, never over
    // derivation depth. Preserve rule order in the certificate.
    fn join(&mut self, body: &[Atom<'a>], app: Application<'a>) -> Result<(), Failure> {
        let Some((&first, rest)) = body.split_first() else {
            self.submit(app);
            return Ok(());
        };
        let [g, s, p, o] = pattern(first, &app.env);
        for (row, q) in self.pack.matching(s, p, o, g, View::Closure) {
            self.visits_left = self.visits_left.checked_sub(1).ok_or(Failure::Exhausted)?;
            if let Some(env) = unify(first, q, app.env.clone()) {
                let mut premises = app.premises.clone();
                premises.push(row);
                self.join(
                    rest,
                    Application {
                        head: app.head,
                        rule: app.rule,
                        premises,
                        env,
                    },
                )?;
                if self.proved.contains_key(&app.head) {
                    break;
                }
            }
        }
        Ok(())
    }

    // Postorder emits only the requested proof, sharing repeated premises.
    fn render(&self, root: usize, limit: usize) -> Result<Vec<Step>, Failure> {
        let mut stack = vec![root];
        let mut indices = BTreeMap::new();
        let mut steps = Vec::new();
        while let Some(row) = stack.pop() {
            if indices.contains_key(&row) {
                continue;
            }
            if steps.len() >= limit {
                return Err(Failure::Exhausted);
            }
            let step = if self.pack.is_asserted(row) {
                leaf(self.pack, row)?.1
            } else {
                let app = self
                    .proved
                    .get(&row)
                    .context("missing grounded application")?;
                let refs: Option<Vec<usize>> = app
                    .premises
                    .iter()
                    .map(|r| indices.get(r).copied())
                    .collect();
                let Some(refs) = refs else {
                    stack.push(row);
                    stack.extend(app.premises.iter().rev());
                    continue;
                };
                let bindings = app
                    .env
                    .iter()
                    .map(|(&key, &value)| Ok((key.to_owned(), word(self.pack, value)?)))
                    .collect::<Result<_>>()?;
                Step::Apply {
                    rule: app.rule.to_owned(),
                    refs,
                    bindings,
                    fact: fact(
                        self.pack,
                        self.pack.quad(row).context("missing conclusion")?,
                    )?,
                }
            };
            indices.insert(row, steps.len());
            steps.push(step);
        }
        Ok(steps)
    }
}

pub(super) fn explain(
    pack: &PackV4,
    rules: &[Rule],
    root: usize,
    limit: usize,
    visits_left: usize,
) -> Result<Vec<Step>, Failure> {
    if limit < 2 {
        return Err(Failure::Exhausted);
    }
    // This profile admits only IRIs, so the built-in range rule's
    // isResource(?y) guard always holds. Reject any other guard.
    let mut program = Vec::new();
    for rule in rules {
        if !(1..=2).contains(&rule.body.len())
            || !rule
                .filters
                .iter()
                .all(|f| rule.rule_id == "rdfs-v1:range" && f.op == "isResource" && f.var == "?y")
        {
            return Err(Failure::Unsupported);
        }
        let body = rule
            .body
            .iter()
            .map(|r| atom(pack, r))
            .collect::<Result<Vec<_>>>()?;
        program.push((rule.rule_id.as_str(), atom(pack, &rule.head)?, body));
    }
    let mut search = Search {
        pack,
        visits_left,
        expand: VecDeque::from([root]),
        seen: BTreeSet::from([root]),
        waiting: BTreeMap::new(),
        proved: BTreeMap::new(),
    };
    while let Some(head) = search.expand.pop_front() {
        if search.proved.contains_key(&head) {
            continue;
        }
        let goal = pack.quad(head).context("missing goal")?;
        for (rule, template, body) in &program {
            if let Some(env) = unify(*template, goal, Bindings::new()) {
                search.join(
                    body,
                    Application {
                        head,
                        rule,
                        premises: Vec::new(),
                        env,
                    },
                )?;
                if search.proved.contains_key(&root) {
                    return search.render(root, limit);
                }
                if search.proved.contains_key(&head) {
                    break;
                }
            }
        }
    }
    Err(anyhow!("snapshot conclusion has no grounded proof under these rules").into())
}

#[test]
fn a_cycle_in_the_closure_is_not_a_source() -> Result<()> {
    use super::{ids, lookup, parse_context, scope, snapshot};
    let context = parse_context(
        br#"{
        "profile":"datalog-iri-v1","graph":null,
        "sources":[["D",[null,"urn:a","urn:p","urn:b"]]],
        "rules":[
          {"id":"last","head":["?x","urn:r","?y"],"body":[["?x","urn:q","?y"]]},
          {"id":"cycle","head":["?x","urn:q","?y"],"body":[["?x","urn:r","?y"]]},
          {"id":"base","head":["?x","urn:q","?y"],"body":[["?x","urn:p","?y"]]}
        ]}"#,
    )
    .unwrap();
    let target = (None, "urn:a".into(), "urn:r".into(), "urn:b".into());
    scope(&context, &target).unwrap();
    let (engine, rules) = snapshot::open(&context, None)?;
    let pack = engine.pack();
    let root = lookup(pack, ids(pack, &target).unwrap()).unwrap();
    // Simulate a Pack with an extra row by taking away the only
    // grounding rule *after* building. Neither cyclic premise is a leaf.
    assert!(matches!(
        explain(pack, &rules[..2], root, 64, MAX_VISITS),
        Err(Failure::Engine(_))
    ));
    // Even the dead-end joins count towards the search budget. The step
    // budget separately bounds how much of the result can be published.
    assert!(matches!(
        explain(pack, &rules, root, 64, 2),
        Err(Failure::Exhausted)
    ));
    assert!(matches!(
        explain(pack, &rules, root, 2, 3),
        Err(Failure::Exhausted)
    ));
    let steps = explain(pack, &rules, root, 3, 3).unwrap();
    assert!(
        matches!(&steps[..], [Step::Leaf { .. }, Step::Apply {rule: base, ..},
        Step::Apply {rule: last, ..}] if base == "base" && last == "last")
    );
    Ok(())
}

#[test]
fn bound_join_needs_two_matches_even_in_a_wide_closure() -> Result<()> {
    use super::{ids, lookup, parse_context, scope, snapshot};
    let mut context = parse_context(
        br#"{
        "profile":"datalog-iri-v1","graph":null,"sources":[],
        "rules":[{"id":"join","head":["?x","urn:r","?y"],
                  "body":[["?x","urn:p","?z"],["?z","urn:q","?y"]]}]
        }"#,
    )
    .unwrap();
    for i in 0..128 {
        context.sources.push((
            "L".into(),
            (None, format!("urn:x{i:03}"), "urn:p".into(), "urn:m".into()),
        ));
        context.sources.push((
            "R".into(),
            (None, "urn:m".into(), "urn:q".into(), format!("urn:y{i:03}")),
        ));
    }
    // Both requested endpoints sort last. Dropping either binding in a
    // lookup would spend the visit budget on unrelated matches.
    let target = (None, "urn:x127".into(), "urn:r".into(), "urn:y127".into());
    scope(&context, &target).unwrap();
    let (engine, rules) = snapshot::open(&context, None)?;
    let pack = engine.pack();
    assert_eq!(
        pack.matching(None, None, None, None, View::Inferred)
            .count(),
        128 * 128
    );
    let root = lookup(pack, ids(pack, &target).unwrap()).unwrap();
    assert!(matches!(
        explain(pack, &rules, root, 3, 1),
        Err(Failure::Exhausted)
    ));
    let steps = explain(pack, &rules, root, 3, 2).unwrap();
    assert_eq!(steps.len(), 3);
    Ok(())
}
