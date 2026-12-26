//! The executable boundary between rule encoding and rule evaluation.
use super::{Program, binding::Cell, filters::Check};

pub(super) fn variable_name(bytes: &[u8]) -> bool {
    if bytes.len() < 2 || bytes[0] != b'?' {
        return false;
    }
    let mut i = 1;
    while i < bytes.len() {
        let b = bytes[i];
        if !name_byte(b) {
            return false;
        }
        i += 1;
    }
    true
}

fn ascii_alphanumeric(b: u8) -> bool {
    matches!(b, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9')
}

fn name_byte(b: u8) -> bool {
    ascii_alphanumeric(b) || b == b'_'
}

fn cell_in_range(cell: Cell, slots: usize) -> bool {
    match cell {
        Cell::Fixed(_) => true,
        Cell::Var(slot) => slot < slots,
    }
}

pub(super) fn body_size(len: usize) -> bool {
    len > 0 && len <= 16
}

fn atom_in_range(atom: &[Cell; 4], slots: usize) -> bool {
    let mut col = 0;
    while col < 4 {
        if !cell_in_range(atom[col], slots) {
            return false;
        }
        col += 1;
    }
    true
}

fn body_in_range(body: &[[Cell; 4]], slots: usize) -> bool {
    let mut i = 0;
    while i < body.len() {
        if !atom_in_range(&body[i], slots) {
            return false;
        }
        i += 1;
    }
    true
}

fn same_slot(cell: Cell, slot: usize) -> bool {
    match cell {
        Cell::Fixed(_) => false,
        Cell::Var(found) => found == slot,
    }
}

pub(super) fn binds_atom(atom: &[Cell; 4], slot: usize) -> bool {
    let mut col = 0;
    while col < 4 {
        if same_slot(atom[col], slot) {
            return true;
        }
        col += 1;
    }
    false
}

fn binds(body: &[[Cell; 4]], slot: usize) -> bool {
    let mut i = 0;
    while i < body.len() {
        if binds_atom(&body[i], slot) {
            return true;
        }
        i += 1;
    }
    false
}

fn cell_is_bound(cell: Cell, body: &[[Cell; 4]]) -> bool {
    match cell {
        Cell::Fixed(_) => true,
        Cell::Var(slot) => binds(body, slot),
    }
}

fn head_is_bound(head: &[Cell; 4], body: &[[Cell; 4]]) -> bool {
    let mut i = 0;
    while i < 4 {
        if !cell_is_bound(head[i], body) {
            return false;
        }
        i += 1;
    }
    true
}

fn filters_are_bound(filters: &[(Check, usize)], body: &[[Cell; 4]]) -> bool {
    let mut i = 0;
    while i < filters.len() {
        if !binds(body, filters[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

fn well_formed(rule: &Program) -> bool {
    body_size(rule.body.len())
        && body_in_range(&rule.body, rule.variables)
        && head_is_bound(&rule.head, &rule.body)
        && filters_are_bound(&rule.filters, &rule.body)
}

pub(super) fn accepts(program: &[Program]) -> bool {
    let mut i = 0;
    while i < program.len() {
        if !well_formed(&program[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grammar_and_bound_outputs_are_checked_at_the_encoded_boundary() {
        assert!(variable_name(b"?Ab_90"));
        assert!(!variable_name(b"?"));
        assert!(!variable_name(b"?a.b"));
        assert!(!variable_name("?中".as_bytes()));
        let mut p = Program {
            head: [Cell::Var(0); 4],
            body: vec![[Cell::Var(0); 4]],
            filters: vec![(Check::Iri, 0)],
            variables: 2,
        };
        assert!(well_formed(&p));
        p.filters[0].1 = 1;
        assert!(!well_formed(&p));
        p.filters[0].1 = 0;
        p.head[0] = Cell::Var(1);
        assert!(!well_formed(&p));
        p.head[0] = Cell::Var(0);
        p.body[0][0] = Cell::Var(2);
        assert!(!well_formed(&p));
        p.body.clear();
        assert!(!well_formed(&p));
    }
}
