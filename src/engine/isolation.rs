//! Cache transitions run under one Engine-local lock. All mutable evaluation
//! state belongs to a request, including each ordered chain's initial overlay.
#[derive(Default)]
pub(crate) struct Cache<K, M> {
    config: Option<K>,
    entries: M,
}

pub(crate) trait Map<K, V> {
    fn same(left: &K, right: &K) -> bool;
    fn empty() -> Self;
    fn get(&self, key: &K) -> Option<V>;
    fn store(&mut self, key: K, value: &V);
}

pub(crate) trait Compile<V, E> {
    fn build(self) -> Result<V, E>;
}

impl<V, E, F: FnOnce() -> Result<V, E>> Compile<V, E> for F {
    fn build(self) -> Result<V, E> {
        self()
    }
}

pub(crate) fn fetch<K, V, E, M: Map<K, V>, F: Compile<V, E>>(
    cache: &mut Cache<K, M>,
    config: K,
    shape: K,
    compile: F,
) -> Result<V, E> {
    let matches = match &cache.config {
        None => false,
        Some(previous) => M::same(previous, &config),
    };
    if !matches {
        cache.config = Some(config);
        cache.entries = M::empty();
    }
    if let Some(hit) = cache.entries.get(&shape) {
        return Ok(hit);
    }
    match compile.build() {
        Ok(schema) => {
            cache.entries.store(shape, &schema);
            Ok(schema)
        }
        Err(error) => Err(error),
    }
}

pub(crate) trait Pass<T, R, E> {
    fn run(&mut self, query: &T, visible: &[R]) -> Result<Vec<R>, E>;
    fn extend(overlay: &mut Vec<R>, rows: Vec<R>);
}

impl<T, R, E, F: FnMut(&T, &[R]) -> Result<Vec<R>, E>> Pass<T, R, E> for F {
    fn run(&mut self, query: &T, visible: &[R]) -> Result<Vec<R>, E> {
        self(query, visible)
    }
    fn extend(overlay: &mut Vec<R>, rows: Vec<R>) {
        overlay.extend(rows);
    }
}

pub(super) fn derive<T, R, E, F: Pass<T, R, E>>(queries: &[T], mut pass: F) -> Result<Vec<R>, E> {
    let mut overlay = Vec::new();
    let mut i = 0;
    while i < queries.len() {
        match pass.run(&queries[i], &overlay) {
            Ok(rows) => F::extend(&mut overlay, rows),
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(overlay)
}

pub(crate) trait Empty {
    fn empty() -> Self;
}

impl<T: Default> Empty for T {
    fn empty() -> T {
        T::default()
    }
}

pub(crate) fn validation<R: Empty, C: Empty, A: Empty>() -> (R, C, A, usize) {
    (R::empty(), C::empty(), A::empty(), 0)
}
