//! Budgeted joins on a borrowed Pack. Preparation is separated from admission.
//! Both source modes reuse the Rule IR slot compiler and atom unifier. Query
//! atoms additionally distinguish the default union from a physical graph.
mod blocks;
mod budget;
mod hybrid;
mod plan;
mod predicate;
mod reduction;
mod sample;
pub use budget::{Governor, Limits, Rejected, Stop, Usage};
pub use plan::{Access, Choice, Forecast, Plan, Step};
use predicate::Conditions;
pub use predicate::{Kind, Predicate};
pub use reduction::Reduction;
pub use sample::Sample;

use super::{
    Cell, Program, Rule,
    binding::{atom_pattern, bind_atom, undo},
    compile_rules, filters, normalize_rules, rule_contract,
};
use anyhow::{Result, ensure};
use budget::Memory;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Matches, PackV4, Quad, View};
use std::collections::HashMap;

// K15. A validated Pack has at most u32::MAX rows and at most 33
// probes per endpoint. Repeated levels widen operands before multiplying.
fn access_cost(probes: u64, rows: u64) -> u64 {
    2 * probes + rows
}

fn probe_pack_head(terms: usize, [g, s, p, o]: Quad) -> bool {
    (p as usize) < terms
        && (s as usize) < terms
        && (o as usize) < terms
        && (g == DEFAULT_GRAPH || (g as usize) < terms)
}

fn repeat_cost(inputs: u128, step: u128) -> u128 {
    inputs * step
}
fn hash_words(rows: u64) -> u64 {
    6 * rows
}

fn frontier_limit(free: u64) -> u64 {
    free / 20 + 1
}

// Each earlier head attempt can retain at most one row, up to the lease limit.
fn head_probe_upper(attempts: u64, capacity: u64) -> u128 {
    let rising = u128::from(attempts.min(capacity));
    let prior = rising.saturating_sub(1);
    rising * prior / 2 + (u128::from(attempts) - rising) * u128::from(capacity)
}

/// A conservative envelope conditioned on the granted slab. None denotes
/// overflow of the work bound, never a prediction of zero cost.
#[derive(Debug, serde::Serialize)]
pub struct Envelope {
    pub choice: Choice,
    pub reservation: u64,
    pub max_rounds: u64,
    pub work_upper: Option<u64>,
}

#[derive(Debug)]
pub enum Output {
    Select(Vec<String>),
    Ask,
    Count(String),
    Inferred,
}

/// DISTINCT over projected columns, or the bound values of a COUNT variable.
pub enum Distinct {
    Projection,
    Count(String),
}

#[derive(Default)]
pub struct ReadOptions {
    /// Offsets of nonempty right operands after a nonempty mandatory BGP.
    /// Each group is a conjunction and ends at the next offset or body end.
    pub optional_starts: Vec<usize>,
    pub distinct: Option<Distinct>,
}

pub struct Task<'a> {
    pack: &'a PackV4,
    view: View,
    conditions: Conditions,
    extra: Vec<String>,
    program: Vec<Program>,
    dynamic: Vec<Vec<bool>>,
    widths: Vec<Vec<u64>>,
    slots: Vec<Option<usize>>,
    optional_starts: Vec<usize>,
    distinct: bool,
    output: Output,
    skip: u64,
    limit: u64,
    probes: u64,
    head_bitmap_words: usize,
}

pub struct Prepared<'a> {
    task: Task<'a>,
    forecast: Forecast,
}

type Run<T> = Result<T, Stop>;
const HEAD_BLOCK: usize = 32;
const HEAD_BLOCK_SEARCH_WORK: u64 = HEAD_BLOCK.ilog2() as u64 + 1;
const HEAD_INDEX_AT: usize = 256;
const HEAD_BITMAP_AT: usize = 64;
// Charge the initial and final rank writes and, for each insertion, its
// key read, comparisons, shifts and final rank write.
const HEAD_BLOCK_BUILD_WORK: u64 = (HEAD_BLOCK * (HEAD_BLOCK + 3)) as u64;

fn single_bucket_probe_upper(attempts: u64, capacity: u64) -> u128 {
    let beginning = attempts.min(HEAD_INDEX_AT as u64);
    let later = u128::from(attempts - beginning);
    let base = head_probe_upper(beginning, capacity);
    if later == 0 || capacity < HEAD_INDEX_AT as u64 {
        return head_probe_upper(attempts, capacity);
    }
    let blocks = u128::from(capacity / HEAD_BLOCK as u64);
    let scan = blocks * u128::from(HEAD_BLOCK_SEARCH_WORK) + HEAD_BLOCK as u128;
    let probe = scan.max(HEAD_INDEX_AT as u128 - 1);
    base + later * probe + blocks * u128::from(HEAD_BLOCK_BUILD_WORK)
}

fn head_bitmap_cutoff(words: usize, heads: usize) -> usize {
    words.saturating_sub(heads).max(HEAD_BITMAP_AT)
}

// One initialization per word. Each retained row contributes an object
// read and a read and write of its bitmap word.
fn head_bitmap_charge(words: u64, rows: u64) -> u64 {
    words + 3 * rows
}

fn bitmap_probe_upper(attempts: u64, capacity: u64, words: usize, heads: usize) -> u128 {
    let cutoff = head_bitmap_cutoff(words, heads) as u64;
    if words == 0 || heads < 2 {
        head_probe_upper(attempts, capacity)
    } else if words <= heads {
        0
    } else if capacity < cutoff || attempts <= cutoff {
        head_probe_upper(attempts, capacity)
    } else {
        head_probe_upper(attempts, cutoff) + u128::from(head_bitmap_charge(words as u64, capacity))
    }
}

fn bucket_segment_cap(span: u64, length: u64, heads: u64) -> u64 {
    span.div_ceil(heads).min(length)
}

// The predicate is fixed. A fixed subject selects SPO and a free subject
// selects POS. In either interval the object IDs are nondecreasing.
fn head_interval_cap(
    rows: &Matches<'_>,
    start: usize,
    length: usize,
    heads: u64,
    splits: &mut u8,
) -> Option<u64> {
    if length == 0 {
        return Some(0);
    }
    let (_, [_, _, _, first]) = rows.physical_at(start)?;
    let (_, [_, _, _, last]) = rows.physical_at(start + length - 1)?;
    let span = u64::from(last).checked_sub(u64::from(first))? + 1;
    if span > 2 * length as u64 && length > 1 && *splits != 0 {
        *splits -= 1;
        let midpoint = length / 2;
        return head_interval_cap(rows, start, midpoint, heads, splits)?.checked_add(
            head_interval_cap(rows, start + midpoint, length - midpoint, heads, splits)?,
        );
    }
    Some(bucket_segment_cap(span, length as u64, heads))
}

fn head_bitmap_slot(heads: usize, scratch: usize, word: usize) -> usize {
    if word < heads {
        word
    } else {
        scratch + 5 * (word - heads)
    }
}

fn head_bitmap_mask(object: usize) -> u32 {
    1 << (object % 32)
}

const NIL: u32 = u32::MAX;
type Env = [Option<u32>; 64];

fn shared_id(head: u32, body: u32) -> bool {
    head == body
}

fn pivot_slot_matches(slot: usize, other: usize) -> bool {
    slot == other
}

fn shares_single_pivot_key(first: &[Cell; 4], next: &[Cell; 4]) -> bool {
    let mut variables = first.iter().filter_map(|cell| match *cell {
        Cell::Fixed(_) => None,
        Cell::Var(slot) => Some(slot),
    });
    let Some(slot) = variables.next() else {
        return false;
    };
    variables.all(|other| pivot_slot_matches(slot, other))
        && next[1..]
            .iter()
            .any(|cell| matches!(cell, Cell::Var(other) if pivot_slot_matches(slot, *other)))
}

fn common_head_prefix(program: &[Program]) -> bool {
    let [g, s, p, _] = program[0].head;
    let [Cell::Fixed(g), Cell::Fixed(s), Cell::Fixed(p)] = [g, s, p] else {
        return false;
    };
    program.iter().skip(1).all(|rule| {
        matches!(
            rule.head,
            [Cell::Fixed(graph), Cell::Fixed(subject), Cell::Fixed(predicate), _]
                if graph == g && subject == s && predicate == p
        )
    })
}

fn head_minimum(cell: Cell) -> u32 {
    match cell {
        Cell::Fixed(id) => id,
        Cell::Var(_) => 0,
    }
}

fn empty_body_interval(rules: bool, width: u64) -> bool {
    rules && width == 0
}

fn could_feed(head: &[Cell; 4], body: &[Cell; 4]) -> bool {
    head.iter()
        .zip(body)
        .all(|(head, body)| match (head, body) {
            (Cell::Fixed(a), Cell::Fixed(b)) => shared_id(*a, *b),
            _ => true,
        })
}

impl<'a> Prepared<'a> {
    /// Compute only consequences not already present in the chosen view.
    /// The base Pack and its vocabulary are never modified.
    pub fn rules(pack: &'a PackV4, view: View, rules: &[Rule]) -> Result<Self> {
        ensure!(!rules.is_empty(), "expected a nonempty rule program");
        Self::prepare(
            pack,
            view,
            rules,
            Output::Inferred,
            (0, u64::MAX),
            ReadOptions::default(),
            vec![],
        )
    }
    /// Canonical GSPO patterns. DEFAULT selects the SPARQL union. The
    /// first atom is only a safe placeholder head for the slot compiler.
    pub fn read(
        pack: &'a PackV4,
        view: View,
        patterns: Vec<Vec<String>>,
        output: Output,
        skip: u64,
        limit: u64,
    ) -> Result<Self> {
        Self::read_with(
            pack,
            view,
            patterns,
            output,
            skip,
            limit,
            ReadOptions::default(),
        )
    }

    pub fn read_with(
        pack: &'a PackV4,
        view: View,
        patterns: Vec<Vec<String>>,
        output: Output,
        skip: u64,
        limit: u64,
        options: ReadOptions,
    ) -> Result<Self> {
        Self::read_filtered(pack, view, patterns, output, (skip, limit), options, vec![])
    }

    /// Outer filter at group 0, OPTIONAL conditions numbered from 1.
    pub fn read_filtered(
        pack: &'a PackV4,
        view: View,
        patterns: Vec<Vec<String>>,
        output: Output,
        (skip, limit): (u64, u64),
        options: ReadOptions,
        predicates: Vec<(usize, Predicate)>,
    ) -> Result<Self> {
        ensure!(
            options
                .optional_starts
                .iter()
                .all(|&i| i > 0 && i < patterns.len())
                && options.optional_starts.windows(2).all(|w| w[0] < w[1]),
            "invalid OPTIONAL boundaries"
        );
        ensure!(
            matches!(
                (&output, &options.distinct),
                (_, None)
                    | (Output::Select(_), Some(Distinct::Projection))
                    | (Output::Count(_), Some(Distinct::Count(_)))
            ),
            "invalid DISTINCT projection"
        );
        ensure!(
            !patterns.is_empty() && !matches!(output, Output::Inferred),
            "expected a nonempty read"
        );
        if let Output::Select(names) = &output {
            ensure!((1..=64).contains(&names.len()), "expected 1..64 columns");
        }
        let rule = Rule {
            rule_id: "read".into(),
            head: patterns[0].clone(),
            body: patterns,
            filters: vec![],
        };
        let limit = if matches!(output, Output::Ask) {
            limit.min(1)
        } else {
            limit
        };
        Self::prepare(
            pack,
            view,
            &[rule],
            output,
            (skip, limit),
            options,
            predicates,
        )
    }

    fn prepare(
        pack: &'a PackV4,
        view: View,
        rules: &[Rule],
        output: Output,
        (skip, limit): (u64, u64),
        options: ReadOptions,
        predicates: Vec<(usize, Predicate)>,
    ) -> Result<Self> {
        let normalized = normalize_rules(rules)?;
        // Intern missing head constants locally. Never clone the Pack dictionary.
        let mut dictionary = HashMap::new();
        let mut extra = Vec::new();
        for rule in &normalized {
            for word in rule.head.iter().chain(rule.body.iter().flatten()) {
                if word == "DEFAULT"
                    || word.starts_with('?')
                    || dictionary.contains_key(word.as_str())
                {
                    continue;
                }
                let id = if let Some(known) = pack.term_id(word) {
                    known
                } else {
                    let pos = pack.term_count() + extra.len();
                    ensure!(pos < u32::MAX as usize, "term ID space exhausted");
                    extra.push(word.clone());
                    pos as u32
                };
                dictionary.insert(word.as_str(), id);
            }
        }
        let program = compile_rules(&normalized, &dictionary)?;
        ensure!(
            rule_contract::accepts(&program) && program.iter().all(|p| p.variables <= 64),
            "invalid encoded program"
        );
        let slot = |v: &String| {
            normalized[0]
                .slots
                .iter()
                .position(|x| x.strip_prefix('?') == Some(v))
        };
        let slots = match (&output, &options.distinct) {
            (Output::Select(names), _) => names.iter().map(slot).collect(),
            (_, Some(Distinct::Count(name))) => vec![slot(name)],
            _ => vec![],
        };
        let n = pack.quad_count() as u64;
        let probes = if n == 0 {
            0
        } else {
            1 + u64::from((n - 1).checked_ilog2().map_or(0, |b| b + 1))
        };
        let mut mandatory = [false; 64];
        let end = options
            .optional_starts
            .first()
            .copied()
            .unwrap_or(program[0].body.len());
        for cell in program[0].body[..end].iter().flatten() {
            if let Cell::Var(i) = cell {
                mandatory[*i] = true;
            }
        }
        let conditions = Conditions::compile(
            pack,
            &normalized[0].slots,
            &mandatory,
            options.optional_starts.len(),
            predicates,
        )?;
        let head_bitmap_words =
            if matches!(output, Output::Inferred) && common_head_prefix(&program) {
                (pack.term_count() + extra.len()).div_ceil(32)
            } else {
                0
            };
        let mut task = Task {
            conditions,
            pack,
            view,
            extra,
            program,
            dynamic: vec![],
            widths: vec![],
            slots,
            optional_starts: options.optional_starts,
            distinct: options.distinct.is_some(),
            output,
            skip,
            limit,
            probes,
            head_bitmap_words,
        };
        let mut fixed_heads = HashMap::<u32, Vec<&[Cell; 4]>>::new();
        let mut variable_heads = Vec::new();
        if task.is_rules() {
            for rule in &task.program {
                match rule.head[2] {
                    Cell::Fixed(predicate) => {
                        fixed_heads.entry(predicate).or_default().push(&rule.head)
                    }
                    Cell::Var(_) => variable_heads.push(&rule.head),
                }
            }
        }
        let mut previous_width = None;
        for p in &task.program {
            task.dynamic.push(
                p.body
                    .iter()
                    .map(|atom| {
                        task.is_rules()
                            && match atom[2] {
                                Cell::Fixed(predicate) => fixed_heads
                                    .get(&predicate)
                                    .into_iter()
                                    .flatten()
                                    .chain(&variable_heads)
                                    .any(|head| could_feed(head, atom)),
                                Cell::Var(_) => {
                                    task.program.iter().any(|rule| could_feed(&rule.head, atom))
                                }
                            }
                    })
                    .collect(),
            );
            task.widths.push(
                p.body
                    .iter()
                    .map(|atom| {
                        let [_, s, p, o] = atom_pattern(atom, &task.conditions.seed);
                        let key = [s, p, o];
                        if let Some((previous, width)) = previous_width
                            && previous == key
                        {
                            return width;
                        }
                        let width = pack
                            .matching(s, p, o, None, View::Closure)
                            .size_hint()
                            .1
                            .expect("Pack interval") as u64;
                        previous_width = Some((key, width));
                        width
                    })
                    .collect(),
            );
        }
        let forecast = task.forecast();
        Ok(Self { task, forecast })
    }

    pub fn estimate(&self) -> &Forecast {
        &self.forecast
    }
    fn can_retry(&self, choice: Choice, held: u64, used: u64, cap: u64) -> bool {
        let plan = self.forecast.plan(choice);
        let bind = &self.forecast.bind;
        matches!(choice, Choice::Hash | Choice::Hybrid(_))
            && (self.task.row_words() > 0 || plan.reduction == Reduction::Table)
            && budget::reclaimable(
                plan.scratch_bytes,
                bind.scratch_bytes,
                bind.estimated_bytes,
                held,
            )
            && budget::room(used, bind.work, cap)
    }

    /// Include the entire fixpoint, even if uniform cardinality estimates
    /// are wrong. Admission uses the estimate, execution enforces the limits.
    pub fn envelope(&self, limits: Limits) -> Run<Envelope> {
        let choice = self.forecast.choose(limits)?;
        let plan = self.forecast.plan(choice);
        let reservation = self.forecast.reservation(choice, limits);
        let mut max_rounds = if self.task.is_rules() {
            frontier_limit(reservation - plan.scratch_bytes)
        } else {
            1
        };
        let mut work_upper = self.task.work_upper(plan, max_rounds - 1);
        // With no work spent yet, include every potentially affordable restart.
        if self.can_retry(choice, reservation, 0, limits.work) {
            let bind = &self.forecast.bind;
            let extra = if self.task.is_rules() {
                frontier_limit(reservation - bind.scratch_bytes)
            } else {
                1
            };
            max_rounds += extra;
            work_upper = work_upper
                .and_then(|first| first.checked_add(self.task.work_upper(bind, extra - 1)?));
        }
        Ok(Envelope {
            choice,
            reservation,
            max_rounds,
            work_upper,
        })
    }

    pub fn output(&self) -> &Output {
        &self.task.output
    }
    pub fn term(&self, id: u32) -> Option<&str> {
        self.task.term(id)
    }

    pub fn execute<'t, 'g>(
        &'t self,
        pool: &'g Governor,
        limits: Limits,
    ) -> Result<Answer<'t, 'g>, Rejected> {
        let (mut choice, memory) =
            pool.admit(&self.forecast, limits)
                .map_err(|reason| Rejected {
                    reason,
                    plan: None,
                    retried_from: None,
                    usage: Usage::default(),
                })?;
        let mut state = Execution::start(&self.task, self.forecast.plan(choice), memory);
        let mut retried_from = None;
        let mut outcome = state.run();
        // No output has escaped. Discard only the table and partial results.
        if outcome == Err(Stop::Bytes)
            && self.can_retry(
                choice,
                state.memory.usage.reserved_bytes,
                state.memory.usage.work,
                limits.work,
            )
        {
            retried_from = Some(choice);
            choice = Choice::Bind;
            state.memory.rewind();
            state = Execution::start(&self.task, &self.forecast.bind, state.memory);
            outcome = state.run();
        }
        if let Err(reason) = outcome {
            return Err(Rejected {
                reason,
                plan: Some(choice),
                retried_from,
                usage: state.memory.usage,
            });
        }
        let plan = state.plan;
        Ok(Answer {
            task: self,
            choice,
            retried_from,
            count: state.count,
            // Linked DISTINCT keys include skipped rows. Scalar aggregates
            // do not expose their key storage through rows().
            start: if self.task.row_words() == 0 {
                state.memory.data().len()
            } else {
                (plan.scratch_bytes / 4) as usize
                    + if plan.reduction == Reduction::Table {
                        (self.task.skip - state.skip) as usize * (1 + self.task.slots.len())
                    } else {
                        0
                    }
            },
            linked: self.task.is_rules() || plan.reduction == Reduction::Table,
            width: if plan.reduction == Reduction::Table {
                1 + self.task.slots.len()
            } else {
                self.task.row_words()
            },
            memory: state.memory,
        })
    }
}

/// Compact rows refer to the original snapshot plus task-local constants.
/// Unbound SELECT cells and the physical default graph use u32::MAX.
pub struct Answer<'t, 'g> {
    task: &'t Prepared<'t>,
    choice: Choice,
    retried_from: Option<Choice>,
    count: u64,
    width: usize,
    start: usize,
    linked: bool,
    memory: Memory<'g>,
}
impl Answer<'_, '_> {
    pub fn prepared(&self) -> &Prepared<'_> {
        self.task
    }
    pub fn choice(&self) -> Choice {
        self.choice
    }
    /// The initial plan if the final binding pass reclaimed its scratch space.
    pub fn retried_from(&self) -> Option<Choice> {
        self.retried_from
    }
    pub fn count(&self) -> u64 {
        self.count
    }
    pub fn reduction(&self) -> Reduction {
        self.task.forecast.plan(self.choice).reduction
    }
    pub fn usage(&self) -> Usage {
        self.memory.usage
    }
    /// Borrow the encoded projection runs, when the selected plan stores them.
    /// Each row is already sliced and should be consumed its recorded number
    /// of times before advancing to the next run.
    pub fn grouped_rows(&self) -> Option<impl Iterator<Item = (&[u32], u64)>> {
        let grouped = self.task.forecast.plan(self.choice).grouped;
        grouped.then(|| {
            self.memory.data()[self.start..]
                .chunks_exact(self.width + 2)
                .map(blocks::decode)
        })
    }
    pub fn rows(&self) -> impl Iterator<Item = &[u32]> {
        let data = &self.memory.data()[self.start..];
        let grouped = self.task.forecast.plan(self.choice).grouped;
        let skip = usize::from(self.linked);
        let width = if grouped {
            self.width + 2
        } else {
            self.width.max(1)
        };
        let mut blocks = data.chunks_exact(width);
        let mut remaining = 0u64;
        let mut row = &data[..0];
        std::iter::from_fn(move || {
            if !grouped {
                return blocks.next().map(|r| &r[skip..]);
            }
            if remaining == 0 {
                (row, remaining) = blocks::decode(blocks.next()?);
            }
            remaining -= 1;
            Some(row)
        })
    }
    /// Only inferred answers contain facts.
    pub fn facts(&self) -> impl Iterator<Item = Quad> + '_ {
        self.rows()
            .take(if self.task.task.is_rules() {
                usize::MAX
            } else {
                0
            })
            .map(|r| r.try_into().unwrap())
    }
}

impl Task<'_> {
    fn scan_upper(&self, step: &Step) -> u64 {
        if step.access == Access::Scan {
            self.pack.quad_count() as u64
        } else {
            access_cost(self.probes, step.physical_width)
        }
    }

    // Price the initial pass, then each dynamic pivot across all later
    // rounds. Scratch and hash builds are charged once per attempt.
    fn work_upper(&self, plan: &Plan, inferred: u64) -> Option<u64> {
        if self.limit == 0 {
            return Some(0);
        }
        let mut total = plan.scratch_bytes / 4;
        let mut head_attempts = 0;
        for (r, steps) in plan.steps.iter().enumerate() {
            let prior = head_attempts;
            for step in steps.iter().filter(|step| step.hash_slot.is_some()) {
                total = total.checked_add(self.scan_upper(step))?;
            }
            total = total.checked_add(self.pass_upper(
                r,
                steps,
                plan.reduction,
                inferred,
                None,
                &mut head_attempts,
            )?)?;
            if inferred > 0 {
                for (level, step) in steps.iter().enumerate() {
                    if self.dynamic[r][step.atom] {
                        total = total.checked_add(self.pass_upper(
                            r,
                            steps,
                            plan.reduction,
                            inferred,
                            Some(level),
                            &mut head_attempts,
                        )?)?;
                    }
                }
            }
            let attempts = head_attempts - prior;
            if attempts != 0 {
                // The Pack interval depends on the rule, not its pivot.
                let price = self.head_pack_cost(self.program[r].head);
                total = total.checked_add(attempts.checked_mul(price)?)?;
            }
        }
        let work = if plan.heads == 1 {
            single_bucket_probe_upper(head_attempts, inferred)
        } else {
            self.bitmap_work_upper(head_attempts, inferred, plan.heads)
        };
        let existing = u64::try_from(work).ok()?;
        total.checked_add(existing)
    }

    #[inline(never)]
    fn bitmap_work_upper(&self, attempts: u64, capacity: u64, heads: usize) -> u128 {
        let words = self.head_bitmap_words;
        let original = bitmap_probe_upper(attempts, capacity, words, heads);
        let cutoff = head_bitmap_cutoff(words, heads) as u64;
        if words > heads
            && heads > 1
            && capacity >= cutoff
            && attempts > cutoff
            && heads.is_power_of_two()
            && let Some(cap) = self.head_bucket_cap(heads)
        {
            let install = u128::from(head_bitmap_charge(words as u64, capacity));
            return original.min(head_probe_upper(attempts, cutoff.min(cap)) + install);
        }
        original
    }

    fn head_bucket_cap(&self, heads: usize) -> Option<u64> {
        let mut splits = 16;
        let mut cap = 0u64;
        for (r, rule) in self.program.iter().enumerate() {
            let increment = match rule.head[3] {
                Cell::Fixed(_) => 1,
                Cell::Var(v) => {
                    let (_, atom) = rule
                        .body
                        .iter()
                        .enumerate()
                        .filter(|(i, atom)| {
                            !self.dynamic[r][*i]
                                && matches!(atom[3], Cell::Var(slot) if slot == v)
                                && matches!(atom[2], Cell::Fixed(_))
                        })
                        .min_by_key(|(i, _)| self.widths[r][*i])?;
                    let [_, s, p, _] = atom.map(|cell| match cell {
                        Cell::Fixed(id) => Some(id),
                        Cell::Var(_) => None,
                    });
                    let rows = self.pack.matching(s, p, None, None, View::Closure);
                    head_interval_cap(&rows, 0, rows.size_hint().1?, heads as u64, &mut splits)?
                }
            };
            cap = cap.checked_add(increment)?;
        }
        Some(cap)
    }

    fn head_pack_cost(&self, head: [Cell; 4]) -> u64 {
        if !probe_pack_head(self.pack.term_count(), head.map(head_minimum)) {
            return 0;
        }
        let [_g, s, p, o] = head.map(|cell| match cell {
            Cell::Fixed(id) => Some(id),
            Cell::Var(_) => None,
        });
        // Include every physical graph that the ground lookup can traverse.
        let width = self
            .pack
            .matching(s, p, o, None, View::Closure)
            .size_hint()
            .1
            .expect("Pack interval") as u64;
        access_cost(self.probes, width)
    }

    fn pass_upper(
        &self,
        r: usize,
        steps: &[Step],
        reduction: Reduction,
        inferred: u64,
        pivot: Option<usize>,
        head_attempts: &mut u64,
    ) -> Option<u64> {
        let mut parents = 1u64;
        let mut work = 0u64;
        let mut boundary = None;
        for (level, step) in steps.iter().enumerate() {
            if pivot == Some(level) {
                // This pivot skips the Pack. The disjoint frontiers have
                // at most `inferred` rows in total, even on rejection.
                parents = u64::try_from(repeat_cost(inferred.into(), parents.into())).ok()?;
                work = work.checked_add(parents)?;
                continue;
            }
            if let Some(end) = step.optional_until {
                work = work.checked_add(parents)?;
                boundary = Some((end, parents));
            }
            let probe = if step.hash_slot.is_some() {
                1 + step.physical_width
            } else {
                self.scan_upper(step)
            };
            let delta = if pivot.is_some() && self.dynamic[r][step.atom] {
                inferred
            } else {
                0
            };
            // Before the pivot, parents bounds one round. After it, parents
            // already counts the maximum across all later rounds.
            let rounds = if pivot.is_some_and(|p| level < p) {
                inferred
            } else {
                1
            };
            if pivot == Some(0)
                && level == 1
                && step.access != Access::Scan
                && step.hash_slot.is_none()
                && delta == 0
                && shares_single_pivot_key(
                    &self.program[r].body[steps[0].atom],
                    &self.program[r].body[step.atom],
                )
            {
                // Distinct frontier rows with one variable yield distinct
                // keys. Indexed physical intervals for those keys are disjoint.
                let visits = u64::try_from(plan::batch_read(
                    self.probes.into(),
                    parents.into(),
                    step.physical_width.into(),
                ))
                .ok()?;
                work = work.checked_add(visits)?;
                parents = step.physical_width;
            } else {
                let visits = parents.checked_mul(probe + delta)?.checked_mul(rounds)?;
                work = work.checked_add(visits)?;
                parents = parents.checked_mul(step.physical_width + delta)?;
            }
            if let Some(group) = step.filter_group {
                let filter = parents
                    .checked_mul(self.conditions.nodes(group))?
                    .checked_mul(rounds)?;
                work = work.checked_add(filter)?;
            }
            if let Some((end, floor)) = boundary
                && end == level + 1
            {
                parents = left_extent(floor, parents);
            }
        }
        let terminal = if self.is_rules() {
            *head_attempts = head_attempts.checked_add(parents)?;
            (self.program[r].filters.len() as u64).checked_add(2)?
        } else if reduction == Reduction::Table {
            2u64.checked_add(self.key_limit(parents))?
        } else if self.distinct {
            2
        } else {
            1
        };
        work.checked_add(parents.checked_mul(terminal.checked_add(self.conditions.nodes(0))?)?)
    }

    fn term(&self, id: u32) -> Option<&str> {
        self.pack.term(id).or_else(|| {
            self.extra
                .get((id as usize).checked_sub(self.pack.term_count())?)
                .map(String::as_str)
        })
    }
    fn kind(&self, id: u32) -> u8 {
        // The Pack validates canonical spellings. Triple terms start with
        // two angle brackets and must not satisfy isIRI or isResource.
        match self.term(id).map(str::as_bytes) {
            Some([b'<', b'<', ..]) => b'T',
            Some([b'<', ..]) => b'I',
            Some([b'_', ..]) => b'B',
            Some([b'"', ..]) => b'L',
            _ => b'D',
        }
    }
    fn is_rules(&self) -> bool {
        matches!(self.output, Output::Inferred)
    }
    fn row_words(&self) -> usize {
        match &self.output {
            Output::Inferred => 5,
            Output::Select(v) => v.len(),
            _ => 0,
        }
    }
    fn visible(&self, row: usize) -> bool {
        match self.view {
            View::Asserted => self.pack.is_asserted(row),
            View::Inferred => !self.pack.is_asserted(row),
            View::Closure => true,
        }
    }
}

struct Execution<'t, 'g> {
    task: &'t Task<'t>,
    plan: &'t Plan,
    memory: Memory<'g>,
    count: u64,
    last_key: Option<u32>,
    max_head: Option<usize>,
    head_runs: HeadRuns,
    sorted_head_blocks: usize,
    head_bitmap: bool,
    skip: u64,
    front: usize,
    end: usize,
}

#[derive(Clone, Copy)]
enum HeadRuns {
    One,
    Two(usize),
    Unordered,
}

fn bucket(value: u32, len: usize) -> usize {
    (value.wrapping_mul(0x9e3779b1) as usize) % len
}
fn hash(q: impl IntoIterator<Item = u32>) -> u32 {
    q.into_iter()
        .fold(0u32, |h, x| h.wrapping_mul(16777619) ^ x)
}

// K18. A completed right operand contributes its left row exactly when
// it yielded no solutions, including solutions later skipped or duplicated.
fn left_fallback(before: u64, after: u64) -> bool {
    before == after
}

fn needs_floor(incoming: u64, joined: u64) -> bool {
    joined < incoming
}

fn left_extent(incoming: u64, joined: u64) -> u64 {
    if needs_floor(incoming, joined) {
        incoming
    } else {
        joined
    }
}

impl<'t, 'g> Execution<'t, 'g> {
    fn start(task: &'t Task<'t>, plan: &'t Plan, memory: Memory<'g>) -> Self {
        Self {
            task,
            plan,
            memory,
            count: 0,
            last_key: None,
            max_head: None,
            head_runs: HeadRuns::One,
            sorted_head_blocks: 0,
            head_bitmap: plan.heads > 1
                && task.head_bitmap_words != 0
                && task.head_bitmap_words <= plan.heads,
            skip: task.skip,
            front: 0,
            end: 0,
        }
    }

    fn run(&mut self) -> Run<()> {
        if self.task.limit == 0 {
            return Ok(());
        }
        self.memory.init((self.plan.scratch_bytes / 4) as usize)?;
        self.end = self.memory.data().len();
        let mut env = self.task.conditions.seed;
        for (r, steps) in self.plan.steps.iter().enumerate() {
            for step in steps {
                if let Some(slot) = step.hash_slot {
                    self.build(r, step, slot, &mut env)?;
                }
            }
        }
        loop {
            self.memory.usage.rounds += 1;
            for (r, steps) in self.plan.steps.iter().enumerate() {
                if self.front == 0 {
                    self.join(r, 0, None, &mut env)?;
                } else {
                    for (level, step) in steps.iter().enumerate() {
                        if self.task.dynamic[r][step.atom] {
                            self.join(r, 0, Some(level), &mut env)?;
                        }
                    }
                }
            }
            if !self.task.is_rules() || self.memory.data().len() == self.end {
                return Ok(());
            }
            // Freeze the frontier for the next round. New rows become visible
            // together. Every later grounding uses at least one frontier atom.
            self.front = self.end;
            self.end = self.memory.data().len();
        }
    }

    fn visit_pack(
        &mut self,
        r: usize,
        step: &Step,
        pattern: [Option<u32>; 4],
        mut visit: impl FnMut(&mut Self, Quad) -> Run<bool>,
    ) -> Run<()> {
        // The immutable Pack interval can only shrink as slots bind.
        // Inferred rows are visited independently by expand.
        if empty_body_interval(self.task.is_rules(), step.physical_width) {
            return Ok(());
        }
        let atom = &self.task.program[r].body[step.atom];
        let [_, s, p, o] = pattern;
        let pack = self.task.pack;
        let mut rows = if step.access == Access::Scan {
            pack.matching(None, None, None, None, View::Closure)
        } else {
            self.memory.charge(access_cost(self.task.probes, 0))?;
            self.memory.usage.intervals += 1;
            pack.matching(s, p, o, None, View::Closure)
        };
        let union = !self.task.is_rules() && matches!(atom[0], Cell::Fixed(DEFAULT_GRAPH));
        let mut previous = None;
        // Closure with no graph filter exposes every physical row, including
        // rows later rejected by visibility, compatibility or union dedup.
        for _ in 0..rows.size_hint().1.expect("physical bound") {
            self.memory.charge(1)?;
            self.memory.usage.physical_rows += 1;
            let (id, mut q) = rows.next().expect("full index prefix");
            if !self.task.visible(id) {
                continue;
            }
            if union {
                q[0] = DEFAULT_GRAPH;
                if previous == Some(q) {
                    continue;
                }
                previous = Some(q);
            } else if !self.task.is_rules() && q[0] == DEFAULT_GRAPH {
                continue;
            }
            if visit(self, q)? {
                break;
            }
        }
        Ok(())
    }

    fn build(&mut self, r: usize, step: &Step, slot: usize, env: &mut Env) -> Run<()> {
        let mut next = step.offset + step.physical_width as usize;
        let pattern = atom_pattern(&self.task.program[r].body[step.atom], env);
        self.visit_pack(r, step, pattern, |this, q| {
            let (ok, trail) = bind_atom(&this.task.program[r].body[step.atom], q, env);
            if ok {
                let index = step.offset + bucket(env[slot].unwrap(), step.physical_width as usize);
                let cells = this.memory.slots();
                cells[next] = cells[index];
                cells[next + 1..next + 5].copy_from_slice(&q);
                cells[index] = next as u32;
                next += 5;
            }
            undo(trail, env);
            Ok(false)
        })
    }

    fn join(&mut self, r: usize, level: usize, pivot: Option<usize>, env: &mut Env) -> Run<bool> {
        let Some(step) = self.plan.steps[r].get(level) else {
            return self.emit(r, env);
        };
        if let Some(end) = step.optional_until {
            self.memory.charge(1)?;
            self.memory.usage.optional_probes += 1;
            let before = self.memory.usage.solutions;
            if self.expand(r, level, pivot, step, env)? {
                return Ok(true);
            }
            if left_fallback(before, self.memory.usage.solutions) {
                self.memory.usage.optional_misses += 1;
                return self.join(r, end, pivot, env);
            }
            return Ok(false);
        }
        self.expand(r, level, pivot, step, env)
    }

    fn expand(
        &mut self,
        r: usize,
        level: usize,
        pivot: Option<usize>,
        step: &Step,
        env: &mut Env,
    ) -> Run<bool> {
        let pattern = atom_pattern(&self.task.program[r].body[step.atom], env);
        let probe_key = step.hash_slot.map(|slot| env[slot].unwrap());
        let mut accept = |this: &mut Self, q| -> Run<bool> {
            let (ok, trail) = bind_atom(&this.task.program[r].body[step.atom], q, env);
            let matched = ok
                && match step.filter_group {
                    Some(group) => this.passes(group, env)?,
                    None => true,
                };
            let before = this.count;
            let done = matched && this.join(r, level + 1, pivot, env)?;
            if level == 0 && this.plan.grouped {
                this.finish_block(before, env)?;
            }
            undo(trail, env);
            Ok(done)
        };
        if pivot != Some(level) {
            if step.hash_slot.is_some() {
                self.memory.charge(1)?;
                let index = step.offset + bucket(probe_key.unwrap(), step.physical_width as usize);
                let mut next = self.memory.data()[index];
                while next != NIL {
                    self.memory.charge(1)?;
                    self.memory.usage.hash_visits += 1;
                    let i = next as usize;
                    next = self.memory.data()[i];
                    if accept(self, self.quad(i))? {
                        return Ok(true);
                    }
                }
            } else {
                self.visit_pack(r, step, pattern, &mut accept)?;
                if self.count >= self.task.limit {
                    return Ok(true);
                }
            }
        }
        if self.front != 0 && self.task.dynamic[r][step.atom] {
            let begin = if pivot == Some(level) {
                self.front
            } else {
                (self.plan.scratch_bytes / 4) as usize
            };
            for i in (begin..self.end).step_by(5) {
                self.memory.charge(1)?;
                self.memory.usage.delta_visits += 1;
                if accept(self, self.quad(i))? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn quad(&self, i: usize) -> Quad {
        self.memory.data()[i + 1..i + 5].try_into().unwrap()
    }

    fn contains_head_range(
        &mut self,
        mut low: usize,
        mut high: usize,
        q: Quad,
        indexed: bool,
    ) -> Run<bool> {
        let base = (self.plan.scratch_bytes / 4) as usize;
        while low < high {
            let mid = low + (high - low) / 2;
            self.memory.charge(1)?;
            let row = base + 5 * mid;
            let pos = if indexed {
                self.memory.data()[row] as usize
            } else {
                row
            };
            let key = self.quad(pos);
            if key == q {
                return Ok(true);
            }
            if key < q {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        Ok(false)
    }

    // In the unordered one-bucket route the links are no longer read.
    // Use those words as a sorted permutation of each full block.
    fn install_head_blocks(&mut self, filled: usize) {
        let base = (self.plan.scratch_bytes / 4) as usize;
        while self.sorted_head_blocks < filled {
            let start = base + 5 * self.sorted_head_blocks * HEAD_BLOCK;
            let mut slots = std::array::from_fn::<_, HEAD_BLOCK, _>(|i| (start + 5 * i) as u32);
            for i in 1..HEAD_BLOCK {
                let row = slots[i];
                let key = self.quad(row as usize);
                let mut position = i;
                while position > 0 && self.quad(slots[position - 1] as usize) > key {
                    slots[position] = slots[position - 1];
                    position -= 1;
                }
                slots[position] = row;
            }
            for (i, pos) in slots.into_iter().enumerate() {
                self.memory.slots()[start + 5 * i] = pos;
            }
            self.sorted_head_blocks += 1;
        }
    }

    fn scan_head_tail(&mut self, first: usize, end: usize, key: Quad) -> Run<bool> {
        let base = (self.plan.scratch_bytes / 4) as usize;
        for i in (first..end).rev() {
            self.memory.charge(1)?;
            if self.quad(base + 5 * i) == key {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn probe_single_bucket(&mut self, q: Quad) -> Run<(bool, HeadRuns)> {
        let n = self.count as usize;
        let base = (self.plan.scratch_bytes / 4) as usize;
        let runs = self.head_runs;
        self.memory.charge(1)?;
        let last = self.quad(base + 5 * (n - 1));
        if last == q {
            return Ok((true, runs));
        }
        let split = match runs {
            HeadRuns::One => 0,
            HeadRuns::Two(split) => split,
            HeadRuns::Unordered => {
                let filled = n / HEAD_BLOCK;
                let tail = (filled * HEAD_BLOCK).min(n - 1);
                if self.scan_head_tail(tail, n - 1, q)? {
                    return Ok((true, runs));
                }
                let install = (filled - self.sorted_head_blocks) as u64 * HEAD_BLOCK_BUILD_WORK;
                if install != 0 {
                    let indexed = filled as u64 * HEAD_BLOCK_SEARCH_WORK;
                    // A scan may finish with less work than installing the
                    // index and completing this probe.
                    if !self.memory.can_charge(install + indexed) {
                        return Ok((self.scan_head_tail(0, tail, q)?, runs));
                    }
                    self.memory.charge(install)?;
                    self.install_head_blocks(filled);
                }
                for block in (0..filled).rev() {
                    let start = block * HEAD_BLOCK;
                    if self.contains_head_range(start, start + HEAD_BLOCK, q, true)? {
                        return Ok((true, runs));
                    }
                }
                return Ok((false, runs));
            }
        };
        if self.contains_head_range(0, split, q, false)?
            || (last > q && self.contains_head_range(split, n - 1, q, false)?)
        {
            return Ok((true, runs));
        }
        let next = if last <= q {
            runs
        } else if split == 0 {
            HeadRuns::Two(n)
        } else {
            HeadRuns::Unordered
        };
        Ok((false, next))
    }

    fn emit(&mut self, r: usize, env: &Env) -> Run<bool> {
        self.memory.charge(1)?;
        if self.task.is_rules() {
            self.derive(r, env)?;
        } else {
            // Even an outer FILTER rejection is a match for OPTIONAL.
            self.memory.usage.solutions += 1;
            if !self.passes(0, env)? {
                return Ok(false);
            }
            if self.task.distinct {
                if !self.retain_key(env)? {
                    return Ok(false);
                }
            } else if self.skip == 0 && !self.task.slots.is_empty() && !self.plan.grouped {
                let mut row = [NIL; 64];
                self.project(env, &mut row);
                self.memory.push(&row[..self.task.slots.len()])?;
            }
            if self.skip > 0 {
                self.skip -= 1;
            } else {
                self.count += 1;
            }
        }
        Ok(self.count >= self.task.limit)
    }

    // Installation runs once. It may replace old links and bucket slots
    // only after their common-prefix membership is recoverable from the
    // object column alone.
    fn install_head_bitmap(&mut self, charge: u64) -> Run<()> {
        let words = self.task.head_bitmap_words;
        let heads = self.plan.heads;
        let base = (self.plan.scratch_bytes / 4) as usize;
        self.memory.charge(charge)?;
        for word in 0..words {
            let slot = head_bitmap_slot(heads, base, word);
            self.memory.slots()[slot] = u32::MAX;
        }
        for row in 0..self.count as usize {
            let object = self.memory.data()[base + 5 * row + 4] as usize;
            let slot = head_bitmap_slot(heads, base, object / 32);
            self.memory.slots()[slot] &= !head_bitmap_mask(object);
        }
        self.head_bitmap = true;
        Ok(())
    }

    fn derive(&mut self, r: usize, env: &Env) -> Run<()> {
        let p = &self.task.program[r];
        for &(filter, slot) in &p.filters {
            self.memory.charge(1)?;
            let term = env[slot].ok_or(Stop::InvalidHead)?;
            if !filters::holds(filter, self.task.kind(term)) {
                return Ok(());
            }
        }
        let [Some(g), Some(s), Some(pred), Some(o)] = atom_pattern(&p.head, env) else {
            return Err(Stop::InvalidHead);
        };
        let resource = |id| matches!(self.task.kind(id), b'I' | b'B');
        if !resource(s)
            || self.task.kind(pred) != b'I'
            || o == DEFAULT_GRAPH
            || (g != DEFAULT_GRAPH && !resource(g))
        {
            return Err(Stop::InvalidHead);
        }
        let q = [g, s, pred, o];
        // Validated Pack rows cannot use task-local IDs. They can still
        // occur in the inferred rows immediately below.
        if probe_pack_head(self.task.pack.term_count(), q) {
            self.memory.charge(access_cost(self.task.probes, 0))?;
            self.memory.usage.intervals += 1;
            let mut rows =
                self.task
                    .pack
                    .matching(Some(s), Some(pred), Some(o), None, View::Closure);
            for _ in 0..rows.size_hint().1.unwrap() {
                self.memory.charge(1)?;
                self.memory.usage.physical_rows += 1;
                let (id, existing) = rows.next().unwrap();
                if existing == q && self.task.visible(id) {
                    return Ok(());
                }
            }
        }
        self.memory.charge(1)?;
        // A new GSPO maximum cannot match any previously derived fact.
        // The normal probe still handles every key at or below that maximum.
        let probe = !self.head_bitmap && self.max_head.is_some_and(|i| self.quad(i) >= q);
        let words = self.task.head_bitmap_words;
        let heads = self.plan.heads;
        if probe
            && heads > 1
            && words > heads
            && self.count as usize >= head_bitmap_cutoff(words, heads)
        {
            let charge = head_bitmap_charge(words as u64, self.count);
            if self.memory.can_charge(charge) {
                self.install_head_bitmap(charge)?;
            }
        }
        if self.head_bitmap {
            let object = o as usize;
            let base = (self.plan.scratch_bytes / 4) as usize;
            let slot = head_bitmap_slot(heads, base, object / 32);
            let bit = head_bitmap_mask(object);
            if self.memory.data()[slot] & bit != 0 {
                self.memory.push(&[NIL, g, s, pred, o])?;
                self.memory.slots()[slot] &= !bit;
                self.count += 1;
            }
            return Ok(());
        }
        let index = bucket(hash(q), self.plan.heads);
        let first = self.memory.data()[index];
        let mut runs = self.head_runs;
        if probe && self.plan.heads == 1 && self.count as usize >= HEAD_INDEX_AT {
            let (found, new) = self.probe_single_bucket(q)?;
            if found {
                return Ok(());
            }
            runs = new;
        } else if probe {
            let mut next = first;
            if self.plan.heads == 1 && !matches!(runs, HeadRuns::Unordered) && next != NIL {
                self.memory.charge(1)?;
                let i = next as usize;
                let last = self.quad(i);
                if last == q {
                    return Ok(());
                }
                next = self.memory.data()[i];
                if last > q {
                    runs = match runs {
                        HeadRuns::One => HeadRuns::Two(self.count as usize),
                        _ => HeadRuns::Unordered,
                    };
                } else if let HeadRuns::Two(prefix) = runs
                    && self.count as usize - prefix > u32::BITS as usize
                {
                    // The newer run is below q. Skip it only when it saves
                    // enough visits to pay for a binary search of the prefix.
                    if self.contains_head_range(0, prefix, q, false)? {
                        return Ok(());
                    }
                    next = NIL;
                }
            }
            while next != NIL {
                self.memory.charge(1)?;
                let i = next as usize;
                if self.quad(i) == q {
                    return Ok(());
                }
                next = self.memory.data()[i];
            }
        }
        let pos = self.memory.data().len();
        self.memory.push(&[first, g, s, pred, o])?;
        self.memory.slots()[index] = pos as u32;
        self.head_runs = runs;
        if !probe {
            self.max_head = Some(pos);
        }
        self.count += 1;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ontokiln_pack::v4::{Metadata, Statement};

    #[test]
    fn block_build_charge_covers_reverse_order() {
        let init_and_install = 2 * HEAD_BLOCK;
        let insertions = (1..HEAD_BLOCK).map(|prior| 2 * prior + 2).sum::<usize>();
        assert!(HEAD_BLOCK_BUILD_WORK as usize >= init_and_install + insertions);
    }

    #[test]
    fn head_probe_upper_prices_growth_and_full_capacity() {
        assert_eq!(head_probe_upper(0, 7), 0);
        assert_eq!(head_probe_upper(7, 0), 0);
        assert_eq!(head_probe_upper(3, 5), 3);
        assert_eq!(head_probe_upper(5, 2), 7);
        let max = u128::from(u64::MAX);
        assert_eq!(head_probe_upper(u64::MAX, u64::MAX), max / 2 * max);
        assert_eq!(head_probe_upper(u64::MAX, 1), max - 1);
    }

    #[test]
    fn bucket_segments_include_both_endpoints() {
        assert_eq!(bucket_segment_cap(33, 2, 32), 2);
        assert_eq!(bucket_segment_cap(33, 1, 32), 1);
        assert_eq!(bucket_segment_cap(32, 32, 32), 1);
    }

    #[test]
    fn head_bound_uses_indexed_closure_and_keeps_fallbacks() {
        let terms = (0..2049).map(|i| format!("<urn:bucket:{i:04}>")).collect();
        let rows = [
            ([DEFAULT_GRAPH, 36, 35, 0], true),
            ([38, 36, 35, 32], false),
            ([38, 37, 35, 32], true),
        ]
        .map(|(quad, asserted)| Statement {
            quad,
            asserted,
            sources: vec![],
        });
        let pack =
            PackV4::from_statements(terms, rows.to_vec(), Metadata::new("no-rules-v1", true))
                .unwrap();
        let term = |id| pack.term(id).unwrap();
        let prepare = |body: [&str; 3]| {
            let rule: Rule = serde_json::from_value(serde_json::json!({
                "rule_id": "head",
                "head": [term(36), term(34), "?v"],
                "body": [body],
            }))
            .unwrap();
            Prepared::rules(&pack, View::Asserted, &[rule]).unwrap()
        };
        for subject in [term(36), "?s"] {
            let prepared = prepare([subject, term(35), "?v"]);
            assert_eq!(prepared.task.head_bucket_cap(32), Some(2));
            let words = prepared.task.head_bitmap_words;
            assert!(
                prepared.task.bitmap_work_upper(200, 100, 32)
                    < bitmap_probe_upper(200, 100, words, 32)
            );
            assert_eq!(
                prepared.task.bitmap_work_upper(200, 100, 31),
                bitmap_probe_upper(200, 100, words, 31)
            );
        }
        for body in [[term(36), term(34), "?v"], [term(37), "?p", "?v"]] {
            let prepared = prepare(body);
            assert_eq!(prepared.task.head_bucket_cap(32), None);
            let words = prepared.task.head_bitmap_words;
            assert_eq!(
                prepared.task.bitmap_work_upper(200, 100, 32),
                bitmap_probe_upper(200, 100, words, 32)
            );
        }
    }
}
