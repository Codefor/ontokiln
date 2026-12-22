//! Standalone probes only. The library never installs a global allocator.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};

struct Counting;
#[global_allocator]
static ALLOCATOR: Counting = Counting;
pub static PEAK: AtomicUsize = AtomicUsize::new(0);
pub static LIVE: AtomicUsize = AtomicUsize::new(0);

pub static LARGEST: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every pointer and layout is passed through unchanged to System.
// The counters never allocate or call into application code.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            LARGEST.fetch_max(layout.size(), Relaxed);
            let before = LIVE.fetch_add(layout.size(), Relaxed);
            PEAK.fetch_max(before + layout.size(), Relaxed);
        }
        ptr
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let new = unsafe { System.realloc(ptr, layout, size) };
        if !new.is_null() {
            LARGEST.fetch_max(size, Relaxed);
            let before = LIVE.fetch_add(size.wrapping_sub(layout.size()), Relaxed);
            PEAK.fetch_max(before - layout.size() + size, Relaxed);
        }
        new
    }
}
