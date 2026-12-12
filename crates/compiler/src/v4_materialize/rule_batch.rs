//! Stateful, fallible passes shared by normalization and program construction.
pub(super) trait Pass<'a, I: 'a, O, E> {
    fn apply(&mut self, item: &'a I) -> Result<O, E>;
}

impl<'a, I: 'a, O, E, F: FnMut(&'a I) -> Result<O, E>> Pass<'a, I, O, E> for F {
    fn apply(&mut self, item: &'a I) -> Result<O, E> {
        self(item)
    }
}

pub(super) fn traverse<'a, I, O, E, F: Pass<'a, I, O, E>>(
    items: &'a [I],
    mut pass: F,
) -> Result<Vec<O>, E> {
    let mut output = Vec::new();
    let mut i = 0;
    while i < items.len() {
        match pass.apply(&items[i]) {
            Ok(item) => output.push(item),
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(output)
}
