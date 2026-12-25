//! Sort canonical spellings in bounded runs of cached keys.
use super::{
    PrepareCheck,
    source_ids::{self, Items, Table, Word},
};
use anyhow::Result;
use std::cmp::Ordering;

const WORD_SORT_WINDOW: usize = 4096;
const KEY_BYTES: usize = 8;

fn shared_prefix(words: &[Word<String>], check: PrepareCheck<'_>) -> Result<usize> {
    let first = words[0].text.as_bytes();
    let mut end = first.len();
    for window in words.chunks(WORD_SORT_WINDOW) {
        check()?;
        for word in window {
            let suffix = word.text.as_bytes();
            let prefix = &first[..end];
            if !suffix.starts_with(prefix) {
                end = suffix
                    .iter()
                    .zip(prefix)
                    .take_while(|(a, b)| a == b)
                    .count();
                if end == 0 {
                    return Ok(0);
                }
            }
        }
    }
    Ok(end)
}

fn prefix_key(bytes: &[u8]) -> u64 {
    let width = bytes.len().min(KEY_BYTES);
    let mut key = [0; KEY_BYTES];
    key[..width].copy_from_slice(&bytes[..width]);
    u64::from_be_bytes(key)
}

impl<T, F: FnMut() -> Option<T>> Items<T> for std::iter::FromFn<F> {
    fn take_next(&mut self) -> Option<T> {
        self.next()
    }
}

type Key = (u64, usize);

fn merge(
    keys: &[Key],
    middle: usize,
    compare: &impl Fn(&Key, &Key) -> Ordering,
    output: &mut Vec<Key>,
    check: PrepareCheck<'_>,
) -> Result<()> {
    let mut left = 0;
    let mut right = middle;
    while left < middle || right < keys.len() {
        if output.len().is_multiple_of(WORD_SORT_WINDOW) {
            check()?;
        }
        if right == keys.len()
            || (left < middle && compare(&keys[left], &keys[right]) != Ordering::Greater)
        {
            output.push(keys[left]);
            left += 1;
        } else {
            output.push(keys[right]);
            right += 1;
        }
    }
    Ok(())
}

fn order(words: &[Word<String>], check: PrepareCheck<'_>) -> Result<Vec<Key>> {
    let prefix = shared_prefix(words, check)?;
    let suffix = |row: usize| &words[row].text.as_bytes()[prefix..];
    let compare = |&(left, a): &Key, &(right, b): &Key| {
        left.cmp(&right).then_with(|| suffix(a).cmp(suffix(b)))
    };
    let mut keys = Vec::with_capacity(words.len());
    for start in (0..words.len()).step_by(WORD_SORT_WINDOW) {
        check()?;
        let end = start + (words.len() - start).min(WORD_SORT_WINDOW);
        keys.extend((start..end).map(|row| (prefix_key(suffix(row)), row)));
        keys[start..end].sort_unstable_by(compare);
    }
    let mut scratch = Vec::with_capacity(keys.len());
    let mut width = WORD_SORT_WINDOW;
    while width < keys.len() {
        for pair in keys.chunks(width * 2) {
            merge(pair, pair.len().min(width), &compare, &mut scratch, check)?;
        }
        std::mem::swap(&mut keys, &mut scratch);
        scratch.clear();
        width *= 2;
    }
    Ok(keys)
}

pub(super) fn allocate<D: Table<String>>(
    mut words: Vec<Word<String>>,
    table: D,
    check: PrepareCheck<'_>,
) -> Result<Option<D>> {
    if words.len() <= WORD_SORT_WINDOW {
        check()?;
        words.sort_unstable_by(|left, right| left.text.cmp(&right.text));
        check()?;
        return Ok(source_ids::allocate(words.into_iter(), table));
    }
    let mut order = order(&words, check)?.into_iter().enumerate();
    let mut status = Ok(());
    let rows = std::iter::from_fn(|| {
        let (i, (_, row)) = order.next()?;
        if i.is_multiple_of(WORD_SORT_WINDOW) {
            status = check();
            if status.is_err() {
                return None;
            }
        }
        let word = &mut words[row];
        Some(Word {
            text: std::mem::take(&mut word.text),
            document: word.document,
            local: word.local,
            tag: word.tag,
        })
    });
    let result = source_ids::allocate(rows, table);
    status?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::{super::Dictionary, *};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    fn fixture(count: usize) -> Vec<Word<String>> {
        let tied = [
            "",
            "abcdefgh",
            "abcdefgh\0",
            "abcdefgh\0z",
            "\u{e9}",
            "\u{e8}",
        ];
        (0..count)
            .rev()
            .map(|i| Word {
                text: if i % 5 == 0 {
                    tied[(i / 5) % tied.len()].to_owned()
                } else {
                    format!("abcdefgh{:06}", i / 17)
                },
                document: i % 2,
                local: (i / 2) as u32,
                tag: b'I',
            })
            .collect()
    }

    fn table(count: usize) -> Dictionary {
        Dictionary {
            vocabulary: Vec::new(),
            kind: Vec::new(),
            mappings: vec![vec![u32::MAX; count.div_ceil(2)]; 2],
        }
    }

    #[test]
    fn checked_dictionary_keeps_spelling_ids_and_document_slots() {
        for count in [0, 4096, 8193] {
            let words = fixture(count);
            let mut expected = words.iter().map(|row| row.text.clone()).collect::<Vec<_>>();
            expected.sort_unstable();
            expected.dedup();
            let dictionary = allocate(words, table(count), &|| Ok(())).unwrap().unwrap();
            assert_eq!(dictionary.vocabulary, expected);
            assert_eq!(dictionary.kind, vec![b'I'; expected.len()]);
            for word in fixture(count) {
                let id = dictionary.mappings[word.document][word.local as usize];
                assert_eq!(dictionary.vocabulary[id as usize], word.text);
            }
        }
    }

    #[test]
    fn shared_prefix_stops_before_reading_the_next_window() {
        let mut words = fixture(4097);
        for word in &mut words {
            word.text = "shared".to_owned();
        }
        let checks = AtomicUsize::new(0);
        let stop = || {
            anyhow::ensure!(checks.fetch_add(1, Relaxed) == 0, "stop prefix");
            Ok(())
        };
        assert_eq!(
            shared_prefix(&words, &stop).unwrap_err().to_string(),
            "stop prefix"
        );
    }

    #[test]
    fn a_stopped_numbering_window_cannot_return_a_partial_dictionary() {
        let words = fixture(8193);
        let polls = AtomicUsize::new(0);
        order(&words, &|| {
            polls.fetch_add(1, Relaxed);
            Ok(())
        })
        .unwrap();
        let stop_at = polls.load(Relaxed) + 1;
        polls.store(0, Relaxed);
        let stop = || {
            anyhow::ensure!(polls.fetch_add(1, Relaxed) < stop_at, "stop numbering");
            Ok(())
        };
        let result = allocate(words, table(8193), &stop);
        assert_eq!(result.err().unwrap().to_string(), "stop numbering");
    }
}

#[cfg(test)]
mod timing {
    use super::*;
    use rayon::prelude::*;
    use std::time::{Duration, Instant};

    #[test]
    #[ignore = "Release-only production ordering probe"]
    fn dictionary_timing() {
        let mode = std::env::var("WORD_SORT_MODE").unwrap();
        let timeout = std::env::var("WORD_SORT_TIMEOUT_MS")
            .unwrap()
            .parse::<u64>()
            .unwrap();
        let mut words: Vec<_> = (0..500_000)
            .map(|i| format!("<urn:s:{i:06}>"))
            .chain((0..251).map(|i| format!("<urn:o:{i:03}>")))
            .chain(["<urn:input>".into(), "<urn:derived>".into()])
            .enumerate()
            .map(|(local, text)| Word {
                text,
                local: local as u32,
                document: 0,
                tag: b'I',
            })
            .collect();
        let mut state: u64 = 1209;
        for i in (1..words.len()).rev() {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            words.swap(i, (state % (i + 1) as u64) as usize);
        }
        let start = Instant::now();
        let check = || {
            anyhow::ensure!(
                timeout == 0 || start.elapsed() < Duration::from_millis(timeout),
                "stopped"
            );
            Ok(())
        };
        let table = super::super::Dictionary {
            vocabulary: Vec::new(),
            kind: Vec::new(),
            mappings: vec![vec![u32::MAX; words.len()]],
        };
        let output = (move || {
            check()?;
            let table = if mode == "candidate" {
                super::allocate(words, table, &check)?
            } else {
                words.par_sort_unstable_by(|left, right| left.text.cmp(&right.text));
                check()?;
                source_ids::allocate(words.into_iter(), table)
            };
            check()?;
            Ok::<_, anyhow::Error>(table)
        })();
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if timeout == 0 {
            let table = output.unwrap().unwrap();
            assert!(table.vocabulary.is_sorted_by(|a, b| a < b));
            assert_eq!(table.vocabulary.len(), 500_253);
            assert_eq!(
                table.vocabulary[table.mappings[0][0] as usize],
                "<urn:s:000000>"
            );
        } else {
            assert_eq!(output.err().unwrap().to_string(), "stopped");
        }
        println!("DICTIONARY_METRIC {elapsed_ms:.3}");
    }
}
