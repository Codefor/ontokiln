//! Request-local row storage. Avoid repeatedly growing a multi-MiB allocation
//! for tuple headers. The directory still grows with the number of pages.
use std::ops::{Index, IndexMut};

// 12 KiB of tuple headers (4 KiB of sort indices) on 64-bit hosts.
const PAGE: usize = 512;

pub(crate) struct Rows<T> {
    // Keep the normal Vec growth policy for small inputs and plain queries.
    flat: Vec<T>,
    pages: Vec<Vec<T>>,
    paged: bool,
}

impl<T> Rows<T> {
    pub(crate) fn new(paged: bool) -> Self {
        Self {
            flat: Vec::new(),
            pages: Vec::new(),
            paged,
        }
    }

    pub(crate) fn len(&self) -> usize {
        match self.pages.last() {
            None => self.flat.len(),
            Some(last) => (self.pages.len() - 1) * PAGE + last.len(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.pages.is_empty() && self.flat.is_empty()
    }

    pub(crate) fn push(&mut self, value: T) {
        if self.pages.is_empty() {
            if !self.paged || self.flat.len() < PAGE {
                self.flat.push(value);
                return;
            }
            self.pages.push(std::mem::take(&mut self.flat));
        }
        if self.pages.last().unwrap().len() == PAGE {
            self.pages.push(Vec::with_capacity(PAGE));
        }
        self.pages.last_mut().unwrap().push(value);
    }

    pub(crate) fn swap(&mut self, a: usize, b: usize) {
        if self.pages.is_empty() {
            self.flat.swap(a, b);
        } else if a / PAGE == b / PAGE {
            self.pages[a / PAGE].swap(a % PAGE, b % PAGE);
        } else {
            let [left, right] = self.pages.get_disjoint_mut([a / PAGE, b / PAGE]).unwrap();
            std::mem::swap(&mut left[a % PAGE], &mut right[b % PAGE]);
        }
    }

    pub(crate) fn flat_mut(&mut self) -> &mut [T] {
        assert!(self.pages.is_empty());
        &mut self.flat
    }

    pub(crate) fn into_rows(self) -> impl Iterator<Item = T> {
        self.flat
            .into_iter()
            .chain(self.pages.into_iter().flatten())
    }
}

impl<T> Extend<T> for Rows<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, values: I) {
        if self.paged {
            for value in values {
                self.push(value);
            }
        } else {
            self.flat.extend(values);
        }
    }
}

impl<T> Index<usize> for Rows<T> {
    type Output = T;

    fn index(&self, i: usize) -> &T {
        if self.pages.is_empty() {
            &self.flat[i]
        } else {
            &self.pages[i / PAGE][i % PAGE]
        }
    }
}

impl<T> IndexMut<usize> for Rows<T> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        if self.pages.is_empty() {
            &mut self.flat[i]
        } else {
            &mut self.pages[i / PAGE][i % PAGE]
        }
    }
}
