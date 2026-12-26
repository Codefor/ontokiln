//! Fixed-stack SPARQL filter evaluation. The parser supplies a scoped tree,
//! never user-supplied jump targets or stack indices.
use super::{Env, Execution, Run};
use anyhow::{Result, ensure};
use ontokiln_pack::v4::PackV4;

#[derive(Clone, Copy)]
pub enum Kind {
    Iri,
    Blank,
    Literal,
    Triple,
}

pub enum Predicate {
    Bound(String),
    Is(Kind, String),
    Same(String, String),
    /// Variable name and canonical RDF spelling, respectively.
    Term(String, String),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}

#[derive(Clone, Copy)]
enum Op {
    Bound(Option<usize>),
    Is(u8, Option<usize>),
    Same(Option<usize>, Option<usize>),
    Term(Option<usize>, Option<u32>),
    And,
    Or,
    Not,
}

// K20. Errors carry neither bit. NOT swaps the bits, OR is dual to AND.
#[derive(Clone, Copy, Default)]
struct Truth {
    yes: bool,
    no: bool,
}
fn both(a: bool, b: bool) -> bool {
    a && b
}
fn either(a: bool, b: bool) -> bool {
    a || b
}
fn evaluation_cost(nodes: u64, bindings: u64) -> u64 {
    nodes * bindings
}
impl Truth {
    fn known(value: bool) -> Self {
        Self {
            yes: value,
            no: !value,
        }
    }
    fn negate(self) -> Self {
        Self {
            yes: self.no,
            no: self.yes,
        }
    }
    fn and(self, other: Self) -> Self {
        Self {
            yes: both(self.yes, other.yes),
            no: either(self.no, other.no),
        }
    }
}

pub(super) struct Conditions {
    pub seed: Env,
    // Position zero filters complete mappings. Each subsequent position
    // filters just the matching branch of the corresponding OPTIONAL.
    groups: Vec<Vec<Op>>,
}
impl Conditions {
    pub fn compile(
        pack: &PackV4,
        slots: &[String],
        mandatory: &[bool; 64],
        groups: usize,
        predicates: Vec<(usize, Predicate)>,
    ) -> Result<Self> {
        let mut out = Self {
            seed: [None; 64],
            groups: vec![vec![]; groups + 1],
        };
        let mut remaining = 64;
        for (group, tree) in predicates {
            ensure!(
                group <= groups && out.groups[group].is_empty(),
                "invalid FILTER scope"
            );
            out.lower(
                pack,
                slots,
                mandatory,
                (group, group == 0),
                &tree,
                &mut remaining,
            )?;
        }
        Ok(out)
    }

    fn lower(
        &mut self,
        pack: &PackV4,
        slots: &[String],
        mandatory: &[bool; 64],
        scope: (usize, bool),
        expr: &Predicate,
        remaining: &mut usize,
    ) -> Result<()> {
        ensure!(*remaining > 0, "FILTER exceeds 64 nodes");
        *remaining -= 1;
        let (group, required) = scope;
        let slot = |name: &str| slots.iter().position(|s| s.strip_prefix('?') == Some(name));
        let op = match expr {
            Predicate::And(a, b) | Predicate::Or(a, b) => {
                let conjunction = matches!(expr, Predicate::And(..));
                let inner = (group, required && conjunction);
                self.lower(pack, slots, mandatory, inner, a, remaining)?;
                self.lower(pack, slots, mandatory, inner, b, remaining)?;
                if conjunction { Op::And } else { Op::Or }
            }
            Predicate::Not(a) => {
                self.lower(pack, slots, mandatory, (group, false), a, remaining)?;
                Op::Not
            }
            Predicate::Bound(v) => Op::Bound(slot(v)),
            Predicate::Same(a, b) => Op::Same(slot(a), slot(b)),
            Predicate::Term(v, word) => {
                let s = slot(v);
                let id = pack.term_id(word);
                // Only an outer mandatory conjunct can constrain a mandatory
                // index prefix. Keep the test even for contradictory pins.
                if required
                    && let (Some(i), Some(value)) = (s, id)
                    && mandatory[i]
                {
                    self.seed[i] = Some(value);
                }
                Op::Term(s, id)
            }
            Predicate::Is(kind, v) => Op::Is(
                match kind {
                    Kind::Iri => b'I',
                    Kind::Blank => b'B',
                    Kind::Literal => b'L',
                    Kind::Triple => b'T',
                },
                slot(v),
            ),
        };
        self.groups[group].push(op);
        Ok(())
    }
    pub fn nodes(&self, group: usize) -> u64 {
        self.groups[group].len() as u64
    }
}

impl Execution<'_, '_> {
    pub(super) fn passes(&mut self, group: usize, env: &Env) -> Run<bool> {
        let code = &self.task.conditions.groups[group];
        if code.is_empty() {
            return Ok(true);
        }
        let charge = evaluation_cost(code.len() as u64, 1);
        self.memory.charge(charge)?;
        self.memory.usage.filter_ops += charge;
        let mut stack = [Truth::default(); 64];
        let mut n = 0;
        let value = |slot: Option<usize>| slot.and_then(|i| env[i]);
        for &op in code {
            let v = match op {
                Op::Bound(a) => Truth::known(value(a).is_some()),
                Op::Is(kind, a) => value(a)
                    .map(|id| Truth::known(self.task.kind(id) == kind))
                    .unwrap_or_default(),
                Op::Same(a, b) => value(a)
                    .zip(value(b))
                    .map(|(x, y)| Truth::known(x == y))
                    .unwrap_or_default(),
                Op::Term(a, id) => value(a)
                    .map(|x| Truth::known(Some(x) == id))
                    .unwrap_or_default(),
                Op::Not => {
                    n -= 1;
                    stack[n].negate()
                }
                Op::And | Op::Or => {
                    n -= 2;
                    let (a, b) = (stack[n], stack[n + 1]);
                    if matches!(op, Op::And) {
                        a.and(b)
                    } else {
                        a.negate().and(b.negate()).negate()
                    }
                }
            };
            stack[n] = v;
            n += 1;
        }
        debug_assert_eq!(n, 1);
        Ok(stack[0].yes)
    }
}
