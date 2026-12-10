//! Integer-only rule-atom unification and rollback. The evaluator calls this
//! same code on every body candidate before it descends to the next atom.

#[derive(Clone, Copy)]
pub(super) enum Cell {
    Fixed(u32),
    Var(usize),
}

pub(super) enum Binding {
    Conflict,
    Existing,
    Assigned(usize),
}

#[inline]
pub(super) fn bind_cell(cell: Cell, expected: u32, env: &mut [Option<u32>]) -> Binding {
    match cell {
        Cell::Fixed(id) => {
            if id == expected {
                Binding::Existing
            } else {
                Binding::Conflict
            }
        }
        Cell::Var(variable) => match resolve(Cell::Var(variable), env) {
            Some(id) => {
                if id == expected {
                    Binding::Existing
                } else {
                    Binding::Conflict
                }
            }
            None => {
                env[variable] = Some(expected);
                Binding::Assigned(variable)
            }
        },
    }
}

#[inline]
pub(super) fn bind_atom(
    atom: &[Cell; 4],
    quad: [u32; 4],
    env: &mut [Option<u32>],
) -> (bool, [Option<usize>; 4]) {
    let mut trail = [None; 4];
    let mut column = 0;
    while column < 4 {
        match bind_cell(atom[column], quad[column], env) {
            Binding::Conflict => return (false, trail),
            Binding::Existing => {}
            Binding::Assigned(variable) => trail[column] = Some(variable),
        }
        column += 1;
    }
    (true, trail)
}

#[inline]
fn clear(env: &mut [Option<u32>], variable: usize, empty: Option<u32>) {
    env[variable] = empty;
}

#[inline]
pub(super) fn undo(trail: [Option<usize>; 4], env: &mut [Option<u32>]) {
    let mut i = 0;
    while i < 4 {
        let entry = trail[i];
        if let Some(variable) = entry {
            clear(env, variable, None);
        }
        i += 1;
    }
}

#[inline]
pub(super) fn resolve(cell: Cell, env: &[Option<u32>]) -> Option<u32> {
    match cell {
        Cell::Fixed(id) => Some(id),
        Cell::Var(i) => env[i],
    }
}

/// Resolve a complete RDF atom into its currently bound coordinates.
#[inline]
pub(super) fn atom_pattern(atom: &[Cell; 4], env: &[Option<u32>]) -> [Option<u32>; 4] {
    [
        resolve(atom[0], env),
        resolve(atom[1], env),
        resolve(atom[2], env),
        resolve(atom[3], env),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn atom_matches_existential_oracle_and_always_rolls_back() {
        let cells = [Cell::Fixed(0), Cell::Fixed(1), Cell::Var(0), Cell::Var(1)];
        let slots = [None, Some(0), Some(1)];
        for code in 0..256 {
            let atom = std::array::from_fn(|i| cells[(code >> (2 * i)) & 3]);
            for bits in 0..16 {
                let quad = std::array::from_fn(|i| (bits >> i) & 1);
                for a in slots {
                    for b in slots {
                        let initial = [a, b];
                        let expected = slots
                            .into_iter()
                            .flat_map(|x| slots.into_iter().map(move |y| [x, y]))
                            .find(|env| {
                                initial.iter().zip(env).all(|(a, b)| a.is_none() || a == b)
                                    && atom.iter().zip(quad).all(|(cell, term)| match *cell {
                                        Cell::Fixed(id) => id == term,
                                        Cell::Var(var) => env[var] == Some(term),
                                    })
                                    && env.iter().enumerate().all(|(i, value)| {
                                        value == &initial[i]
                                            || atom.iter().zip(quad).any(|(c, t)| {
                                                matches!(c, Cell::Var(j) if *j == i)
                                                    && *value == Some(t)
                                            })
                                    })
                            });
                        let mut actual = initial;
                        let (accepts, trail) = bind_atom(&atom, quad, &mut actual);
                        assert_eq!(accepts.then_some(actual), expected);
                        undo(trail, &mut actual);
                        assert_eq!(actual, initial);
                    }
                }
            }
        }
    }
}
