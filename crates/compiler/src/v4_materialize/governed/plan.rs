//! Planning uses interval widths and bounded probes of the first join.
use super::{
    Cell, Program, Reduction, Task, access_cost,
    budget::{Limits, Stop, room},
    hash_words,
    sample::{JoinObservation, OptionalObservation},
};
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Choice {
    Bind,
    Hash,
    Ordered,
    /// Index into Forecast::hybrid, preserving the hash plan's join order.
    Hybrid(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Access {
    Scan,
    Spo,
    Pos,
    Osp,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Step {
    pub atom: usize,
    /// Exclusive end of an OPTIONAL group, only present on its first step.
    pub optional_until: Option<usize>,
    pub filter_group: Option<usize>,
    pub access: Access,
    pub physical_width: u64,
    pub sample: Option<super::Sample>,
    pub incoming: u64,
    pub predicted_matches: u64,
    pub work: u64,
    pub hash_slot: Option<usize>,
    pub(super) offset: usize,
    #[serde(skip)]
    pub(super) binding: (Access, u64),
}
#[derive(Clone, Debug, Serialize)]
pub struct Plan {
    pub steps: Vec<Vec<Step>>,
    pub reduction: Reduction,
    /// SELECT stores one projected row and a u64 count per productive root.
    pub grouped: bool,
    pub work: u64,
    pub scratch_bytes: u64,
    pub estimated_bytes: u64,
    pub estimated_rows: u64,
    pub(super) maximum_bytes: u64,
    pub(super) heads: usize,
    #[serde(skip)]
    rule_output: bool,
}
#[derive(Debug, Serialize)]
pub struct Forecast {
    pub bind: Plan,
    pub hash: Option<Plan>,
    pub ordered: Option<Plan>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub hybrid: Vec<Plan>,
    pub recursive: bool,
    pub probe_bound: u64,
    pub pinned_variables: usize,
    pub filter_nodes: u64,
}

// K22. Two endpoint probes per lookup, then charge physical candidates
// once for the batch. Widen before saturating the public u64 forecast.
pub(super) fn batch_read(depth: u128, lookups: u128, visits: u128) -> u128 {
    lookups * (2 * depth) + visits
}

fn hash_probe_work(parents: u64, visits: u64) -> u64 {
    parents + visits
}

fn keyed(index: u64, scan: u64) -> bool {
    index < scan
}
fn prefer_hash(bind: bool, hash: bool, a: u64, b: u64) -> bool {
    hash && (!bind || b < a)
}
// K26. A grouped binding plan has a deterministic workspace bound.
fn can_try_blocks(grouped: bool, maximum: u64, available: u64, work: u64) -> bool {
    grouped && maximum <= available && work > 0
}

fn whole_word_bytes(bytes: u64) -> u64 {
    bytes / 4 * 4
}

// K40. Estimated head attempts need not all leave a row in the arena.
fn can_try_rule_bind(rules: bool, scratch: u64, available: u64, quote: u64, work: u64) -> bool {
    rules && scratch <= whole_word_bytes(available) && quote <= work && work > 0
}

fn access(mask: [bool; 3]) -> Access {
    match mask {
        [true, true, _] | [true, false, false] => Access::Spo,
        [_, true, _] => Access::Pos,
        [_, _, true] => Access::Osp,
        _ => Access::Scan,
    }
}
const MAX_BYTES: u64 = u32::MAX as u64 * 4;

impl Forecast {
    pub(super) fn plan(&self, choice: Choice) -> &Plan {
        match choice {
            Choice::Bind => &self.bind,
            Choice::Hybrid(i) => &self.hybrid[usize::from(i)],
            Choice::Hash => self.hash.as_ref().expect("selected hash plan"),
            Choice::Ordered => self.ordered.as_ref().expect("selected ordered plan"),
        }
    }
    pub fn choose(&self, limits: Limits) -> Result<Choice, Stop> {
        let available = limits.bytes.min(MAX_BYTES);
        let fits = |plan: &Plan| {
            room(0, plan.estimated_bytes, available) && room(0, plan.work, limits.work)
        };
        let mut best = fits(&self.bind).then_some(Choice::Bind);
        let mut fits_bytes = self.bind.estimated_bytes <= available;
        let alternatives = self
            .hash
            .iter()
            .map(|p| (Choice::Hash, p))
            .chain(self.ordered.iter().map(|p| (Choice::Ordered, p)))
            .chain(
                (0u8..)
                    .zip(&self.hybrid)
                    .map(|(i, p)| (Choice::Hybrid(i), p)),
            );
        for (kind, other) in alternatives {
            fits_bytes |= other.estimated_bytes <= available;
            if prefer_hash(
                best.is_some(),
                fits(other),
                best.map_or(0, |choice| self.plan(choice).work),
                other.work,
            ) {
                best = Some(kind);
            }
        }
        if let Some(choice) = best {
            return Ok(choice);
        }
        if can_try_blocks(
            self.bind.grouped,
            self.bind.maximum_bytes,
            available,
            limits.work,
        ) {
            return Ok(Choice::Bind);
        }
        if can_try_rule_bind(
            self.bind.rule_output,
            self.bind.scratch_bytes,
            available,
            self.bind.work,
            limits.work,
        ) {
            return Ok(Choice::Bind);
        }
        if !fits_bytes {
            Err(Stop::AdmissionBytes)
        } else {
            Err(Stop::AdmissionWork)
        }
    }
    pub(super) fn reservation(&self, choice: Choice, limits: Limits) -> u64 {
        whole_word_bytes(
            self.plan(choice)
                .maximum_bytes
                .min(limits.bytes)
                .min(MAX_BYTES),
        )
    }
}

fn multiply(a: u64, b: u64) -> u64 {
    u64::try_from(super::repeat_cost(a.into(), b.into())).unwrap_or(u64::MAX)
}

impl Task<'_> {
    pub(super) fn forecast(&self) -> Forecast {
        // The first input has no join key and is the same in every plan.
        let mut samples = vec![[None; 16]; self.program.len()];
        let mut correlated = None;
        let mut optional = None;
        let bind = self.cost(false, false, &mut samples, &mut correlated, &mut optional);
        let hash = self.cost(true, false, &mut samples, &mut correlated, &mut optional);
        // If the prefix index does not group this key, an SPO pass may
        // eliminate all DISTINCT scratch at the expense of extra reads.
        let ordered = if self.distinct
            && self.slots.len() == 1
            && bind.reduction != Reduction::Runs
            && bind.steps[0][0].access != Access::Scan
        {
            let scan = self.cost(false, true, &mut samples, &mut correlated, &mut optional);
            (scan.reduction == Reduction::Runs).then_some(scan)
        } else {
            None
        };
        let any = hash.steps.iter().flatten().any(|s| s.hash_slot.is_some());
        Forecast {
            bind,
            hybrid: hash.hybrids(self.is_rules()),
            hash: any.then_some(hash),
            ordered,
            recursive: self.dynamic.iter().flatten().any(|&b| b),
            probe_bound: self.probes,
            pinned_variables: self.conditions.seed.iter().flatten().count(),
            filter_nodes: (0..=self.optional_starts.len())
                .map(|g| self.conditions.nodes(g))
                .sum(),
        }
    }

    fn cost(
        &self,
        hashed: bool,
        ordered: bool,
        samples: &mut [[Option<JoinObservation>; 16]],
        correlated: &mut Option<([usize; 3], super::Sample)>,
        optional: &mut Option<OptionalObservation>,
    ) -> Plan {
        let mut steps = Vec::new();
        let mut scratch = 0u64;
        let mut total = 0u64;
        let mut output = 0u64;
        let mut upper = 0u64;
        for (rule, p) in self.program.iter().enumerate() {
            let widths = &self.widths[rule];
            let mut order: Vec<Step> = Vec::new();
            let mut used = [false; 16];
            let mut mandatory = [false; 64];
            let mut parents = 1u64;
            let mut maximum = 1u64;
            // Greedy left-deep order. Compare every remaining input under
            // the current bindings. Break ties by fanout and source order.
            // No reordering across a left join. A previous OPTIONAL may
            // have left every one of its new variables unbound.
            for (group, start) in std::iter::once(0)
                .chain(self.optional_starts.iter().copied())
                .enumerate()
            {
                let end = self
                    .optional_starts
                    .get(group)
                    .copied()
                    .unwrap_or(p.body.len());
                let mut bound = mandatory;
                let incoming = parents;
                let top = maximum;
                if start != 0 {
                    total = total.saturating_add(incoming);
                }
                for level in start..end {
                    // Sample only when at least two rows per stratum are
                    // expected. Tiny inputs and short slices keep the cheap quote.
                    if level == 1 && !hashed && !ordered && parents >= 64 {
                        for i in start..end {
                            if !used[i] {
                                samples[rule][i] =
                                    self.sample(p, order[0].atom, None, i, widths[i]);
                            }
                        }
                    }
                    if level == 1
                        && !hashed
                        && !ordered
                        && parents >= 64
                        && self.optional_starts == [2]
                        && p.body.len() == 3
                    {
                        let first = order[0].atom;
                        *optional = self.observe_optional(p, [first, 1 - first, 2], widths);
                    }
                    // The last atom in a three-atom BGP may use a key
                    // introduced by the middle lookup. Follow that lookup
                    // only if all observed middle intervals were singletons.
                    if level == 2
                        && end == 3
                        && group == 0
                        && !self.is_rules()
                        && !hashed
                        && !ordered
                        && parents >= 64
                        && super::sample::allows_correlated_prefix(order[0].physical_width)
                        && order[0].access != Access::Scan
                        && order[1].access != Access::Scan
                        && order[1]
                            .sample
                            .is_some_and(|s| s.total_width == 32 && s.max_width == 1)
                    {
                        let i = (0..end).find(|&i| !used[i]).unwrap();
                        if samples[rule][i]
                            .is_none_or(|_| !self.same_keys(p, order[0].atom, i, &bound))
                            && p.body[i][1..].iter().all(|c| match c {
                                Cell::Fixed(_) => true,
                                Cell::Var(v) => bound[*v],
                            })
                        {
                            let prefix = [order[0].atom, order[1].atom, i];
                            *correlated = self
                                .sample(p, prefix[0], Some(prefix[1]), i, widths[i])
                                .map(|observation| (prefix, observation.sample));
                        }
                    }
                    let mut step = (start..end)
                        .filter(|&i| !used[i])
                        .map(|i| {
                            let first = samples[rule][i];
                            let sample = first
                                .filter(|_| {
                                    level > 0 && self.same_keys(p, order[0].atom, i, &bound)
                                })
                                .map(|observation| observation.sample);
                            let correlation = correlated
                                .filter(|(prefix, _)| {
                                    level == 2
                                        && !ordered
                                        && *prefix == [order[0].atom, order[1].atom, i]
                                })
                                .map(|(_, sample)| sample);
                            // The two estimates cover the same strata only
                            // when the correlated lookup uses midpoints.
                            let hash_fanout = first
                                .filter(|_| {
                                    hashed
                                        && correlation
                                            .is_some_and(|s| s.probes < order[0].physical_width)
                                        && self.samples_hash_key(p, order[0].atom, i, &bound)
                                })
                                .map(|observation| observation.sample.fanout);
                            let hash_visits = first
                                .filter(|observation| {
                                    hashed
                                        && !ordered
                                        && level == 1
                                        && order[0].access != Access::Scan
                                        && parents == observation.sample.probes
                                        && self.samples_hash_key(p, order[0].atom, i, &bound)
                                })
                                .and_then(|observation| observation.hash_visits);
                            let exact = optional
                                .filter(|o| {
                                    !ordered
                                        && level > 0
                                        && o.atoms.get(level) == Some(&i)
                                        && order
                                            .iter()
                                            .zip(o.atoms)
                                            .all(|(step, atom)| step.atom == atom)
                                })
                                .map(|o| if level == 1 { o.mandatory } else { o.right })
                                .filter(|o| o.sample.probes == parents);
                            let (sample, hash_visits) = exact
                                .map_or((sample.or(correlation), hash_visits), |o| {
                                    (Some(o.sample), o.hash_visits)
                                });
                            self.step(
                                p,
                                i,
                                (widths[i], sample, hash_fanout, hash_visits),
                                &bound,
                                parents,
                                hashed,
                            )
                        })
                        .min_by_key(|s| (s.work, s.predicted_matches, s.physical_width, s.atom))
                        .unwrap();
                    if ordered && level == 0 {
                        step.access = Access::Scan;
                        step.work = self.pack.quad_count() as u64;
                    }
                    if level == start && start != 0 {
                        step.optional_until = Some(end);
                    }
                    let i = step.atom;
                    used[i] = true;
                    for c in p.body[i] {
                        if let Cell::Var(slot) = c {
                            bound[slot] = true;
                        }
                    }
                    total = total.saturating_add(step.work);
                    parents = step.predicted_matches;
                    if start != 0 && level + 1 == end && self.conditions.nodes(group) > 0 {
                        step.filter_group = Some(group);
                        total =
                            total.saturating_add(multiply(parents, self.conditions.nodes(group)));
                    }
                    maximum = multiply(maximum, widths[i]);
                    order.push(step);
                }
                if start == 0 {
                    mandatory = bound;
                } else {
                    parents = optional
                        .filter(|o| {
                            !ordered
                                && order.len() == 3
                                && order
                                    .iter()
                                    .zip(o.atoms)
                                    .all(|(step, atom)| step.atom == atom)
                                && o.right.sample.probes == incoming
                        })
                        .map_or_else(|| super::left_extent(incoming, parents), |o| o.retained);
                    maximum = super::left_extent(top, maximum);
                }
            }
            // A rule emits a checked head, looks up existing physical
            // assertions and probes the output set. Later rounds are data-dependent.
            let terminal = if self.is_rules() {
                3 + 2 * self.probes + p.filters.len() as u64
            } else if self.distinct {
                2
            } else {
                1
            };
            total = total.saturating_add(multiply(parents, terminal + self.conditions.nodes(0)));
            output = output.saturating_add(parents);
            upper = upper.saturating_add(maximum);
            steps.push(order);
        }
        let (reduction, heads) = self.reduction(&steps, output);
        scratch += heads as u64;
        total = total.saturating_add(heads as u64);
        for step in steps.iter_mut().flatten().filter(|s| s.hash_slot.is_some()) {
            step.offset = scratch as usize;
            scratch = scratch.saturating_add(hash_words(step.physical_width));
        }
        let scratch_bytes = scratch.saturating_mul(4);
        let estimated_rows = self.key_limit(output).saturating_sub(self.skip);
        let flat = self.payload(reduction, output);
        let blocks = self.block_payload(&steps[0][0], flat);
        let estimated_bytes = scratch_bytes.saturating_add(blocks.unwrap_or(flat));
        let maximum_bytes = if self.is_rules() {
            MAX_BYTES
        } else {
            scratch_bytes.saturating_add(blocks.unwrap_or_else(|| self.payload(reduction, upper)))
        };
        Plan {
            steps,
            reduction,
            grouped: blocks.is_some(),
            work: if self.limit == 0 { 0 } else { total },
            scratch_bytes,
            estimated_bytes,
            estimated_rows,
            maximum_bytes,
            heads,
            rule_output: self.is_rules(),
        }
    }

    fn step(
        &self,
        p: &Program,
        i: usize,
        (width, sample, hash_fanout, hash_visits): (
            u64,
            Option<super::Sample>,
            Option<u64>,
            Option<u64>,
        ),
        bound: &[bool; 64],
        parents: u64,
        hashed: bool,
    ) -> Step {
        let atom = p.body[i];
        let n = self.pack.quad_count() as u64;
        let fixed = |c: Cell| match c {
            Cell::Fixed(_) => true,
            Cell::Var(v) => self.conditions.seed[v].is_some(),
        };
        let known = |c: Cell| match c {
            Cell::Fixed(_) => true,
            Cell::Var(v) => bound[v] || fixed(c),
        };
        let mask = |f: &dyn Fn(Cell) -> bool| [f(atom[1]), f(atom[2]), f(atom[3])];
        let index = access(mask(&known));
        let slot = self.hash_key(&atom, bound);
        // Uniform independent values are only an estimate. The execution
        // guard below the planner checks each real interval and collision.
        let fan = if let Some(observation) = sample {
            observation.fanout
        } else if slot.is_some() {
            width.div_ceil((self.pack.term_count() as u64).max(1))
        } else {
            width
        };
        // A slice can stop early. Clip an unfiltered full scan only when
        // there is no fresh join key. Visibility and skew can still cause
        // extra work, so the runtime guard remains mandatory.
        let demand = if self.limit == 0 {
            0
        } else {
            self.limit.saturating_add(self.skip)
        };
        let fan = fan.min(demand);
        let n = if slot.is_none() && width == n {
            n.min(demand)
        } else {
            n
        };
        let visits = match sample {
            Some(observation) => observation.rows(parents).min(multiply(parents, fan)),
            None => multiply(parents, fan),
        };
        let predicted_matches = visits.min(demand);
        let seek = u64::try_from(batch_read(
            self.probes.into(),
            parents.into(),
            visits.into(),
        ))
        .unwrap_or(u64::MAX);
        let scan = multiply(parents, n);
        // A later recursive round can populate an initially empty input.
        // Keep the per-lookup comparison when neither batch price separates them.
        let prefer = if parents == 0 || (seek == u64::MAX && scan == u64::MAX) {
            keyed(access_cost(self.probes, fan), n)
        } else {
            keyed(seek, scan)
        };
        let use_key = index != Access::Scan && prefer;
        let path = if use_key { index } else { Access::Scan };
        let work = if use_key { seek } else { scan };
        let mut step = Step {
            atom: i,
            optional_until: None,
            filter_group: None,
            access: path,
            binding: (path, work),
            physical_width: width,
            sample,
            incoming: parents,
            predicted_matches,
            work,
            hash_slot: None,
            offset: 0,
        };
        if hashed
            && parents > 1
            && width > 0
            && let Some(slot) = slot
        {
            let static_index = access(mask(&fixed));
            let cost = access_cost(self.probes, width);
            let seek = static_index != Access::Scan && keyed(cost, n);
            let build = if seek { cost } else { n };
            let hash_fan = hash_fanout.unwrap_or(fan).min(demand);
            let probes = match hash_visits {
                Some(visits) if seek => hash_probe_work(parents, visits),
                _ => multiply(parents, 1 + hash_fan),
            };
            let alternative = hash_words(width)
                .saturating_add(build)
                .saturating_add(probes);
            if alternative < work {
                step.work = alternative;
                step.access = if seek { static_index } else { Access::Scan };
                step.hash_slot = Some(slot);
            }
        }
        step
    }
}
