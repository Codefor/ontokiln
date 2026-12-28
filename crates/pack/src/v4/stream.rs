//! File adapter for Pack v4. Small files keep the slice codec. A large
//! file never becomes a second in-memory copy of the fixed-width columns.
use super::{
    FORMAT_VERSION, FactColumns, HEADER_BYTES, MAGIC, PackV4, PendingFile, Quad, SaveCheckpoint,
    body, frame, wire_layout,
};
use anyhow::{Context, Result, ensure};
use body::Writer;
use frame::Sink;
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::{self, BufReader, Read, Seek, SeekFrom, Write};
use std::path::Path;

pub(super) const WINDOW: usize = 65536;
const READ_BATCH: usize = 4096;

fn chunk_size(left: usize) -> usize {
    left.min(WINDOW)
}

// Writer's interface is infallible. Latch the first error, stop accepting
// bytes, and propagate it before patching the digest or installing the file.
struct Encoder<'a, W, C> {
    file: &'a mut W,
    hash: Sha256,
    buffer: Vec<u8>,
    written: usize,
    failure: Option<io::Error>,
    check: C,
}

impl<W: Write, C: Fn() -> Result<()>> Encoder<'_, W, C> {
    fn drain(&mut self) {
        if self.failure.is_some() || self.buffer.is_empty() {
            return;
        }
        if let Err(e) = (self.check)()
            .map_err(io::Error::other)
            .and_then(|()| self.file.write_all(&self.buffer))
        {
            self.failure = Some(e);
            return;
        }
        self.hash.update(&self.buffer);
        self.written += self.buffer.len();
        self.buffer.clear();
    }

    #[inline]
    fn append(&mut self, mut bytes: &[u8]) {
        while !bytes.is_empty() && self.failure.is_none() {
            let n = bytes.len().min(WINDOW - self.buffer.len());
            self.buffer.extend_from_slice(&bytes[..n]);
            bytes = &bytes[n..];
            if self.buffer.len() == WINDOW {
                self.drain();
            }
        }
    }

    fn append_column<const N: usize>(&mut self, mut bytes: impl Iterator<Item = [u8; N]>) {
        while self.failure.is_none() {
            let whole = (WINDOW - self.buffer.len()) / N;
            if whole == 0 {
                let Some(value) = bytes.next() else {
                    break;
                };
                self.append(&value);
                continue;
            }
            for _ in 0..whole {
                let Some(value) = bytes.next() else {
                    return;
                };
                self.buffer.extend_from_slice(&value);
            }
            if self.buffer.len() == WINDOW {
                self.drain();
            }
        }
    }
}

impl<W: Write, C: Fn() -> Result<()>> body::Writer for Encoder<'_, W, C> {
    fn number(&mut self, n: usize) {
        self.append(&(n as u64).to_le_bytes());
    }
    fn offsets(&mut self, values: &[u64]) {
        self.append_column(values.iter().copied().map(u64::to_le_bytes));
    }
    fn ids(&mut self, values: &[u32]) {
        self.append_column(values.iter().copied().map(u32::to_le_bytes));
    }
    fn quads(&mut self, values: &[Quad]) {
        self.ids(values.as_flattened());
    }
    fn bytes(&mut self, values: &[u8]) {
        self.append(values);
    }
}

fn write_body<W: Write + Seek>(
    file: &mut W,
    bytes: usize,
    pack: &PackV4,
    offsets: &[u64],
    metadata: &[u8],
    check: impl Fn() -> Result<()>,
) -> Result<()> {
    file.write_all(&[0; 32])?;
    let mut out = Encoder {
        file,
        hash: Sha256::new(),
        buffer: Vec::with_capacity(WINDOW),
        written: 0,
        failure: None,
        check,
    };
    let facts = pack.fact_columns();
    let dictionary_bytes = usize::try_from(offsets.last().copied().unwrap_or(0))?;
    out.number(pack.terms.len());
    out.number(facts.quads.len());
    out.number(facts.source_ids.len());
    out.number(dictionary_bytes);
    out.number(metadata.len());
    out.offsets(offsets);
    for term in &pack.terms {
        if out.failure.is_some() {
            break;
        }
        out.bytes(term.as_bytes());
    }
    out.quads(facts.quads);
    out.bytes(facts.asserted);
    out.ids(&pack.spo);
    out.ids(&pack.pos);
    out.ids(&pack.osp);
    out.offsets(facts.source_offsets);
    out.ids(facts.source_ids);
    out.bytes(metadata);
    out.drain();
    if let Some(e) = out.failure {
        return Err(e.into());
    }
    ensure!(out.written == bytes, "inconsistent Pack v4 encoded length");
    let digest = out.hash.finalize();
    file.seek(SeekFrom::Start(20))?;
    file.write_all(&digest)?;
    Ok(())
}

pub(super) fn publish(
    temp: &mut PendingFile<'_>,
    bytes: usize,
    pack: &PackV4,
    offsets: &[u64],
    metadata: &[u8],
) -> Result<()> {
    use frame::Event;
    temp.send(Event::Magic)?;
    temp.send(Event::Version(FORMAT_VERSION))?;
    temp.send(Event::Length(bytes))?;
    if let Some(check) = temp.check {
        write_body(
            temp.temp()?.as_file_mut(),
            bytes,
            pack,
            offsets,
            metadata,
            || check(SaveCheckpoint::Poll),
        )?;
    } else {
        write_body(
            temp.temp()?.as_file_mut(),
            bytes,
            pack,
            offsets,
            metadata,
            || Ok(()),
        )?;
    }
    temp.send(Event::SyncFile)?;
    temp.send(Event::InstallNoReplace)?;
    temp.send(Event::SyncDirectory)
}

/// A single opened file. No reopen by name between verification and decode.
pub enum Source {
    Inline(Vec<u8>),
    Large(Stream),
}

pub struct Stream {
    file: File,
    size: usize,
}

/// The original metadata bytes, not a re-encoding of the typed metadata.
pub struct Verified {
    pub pack: PackV4,
    pub metadata: Vec<u8>,
    pub digest: String,
    pub bytes: usize,
}

fn eof(reader: &mut impl Read) -> Result<bool> {
    Ok(reader.read(&mut [0])? == 0)
}

pub fn open(path: &Path) -> Result<Source> {
    let mut file = File::open(path)?;
    let size = usize::try_from(file.metadata()?.len())?;
    if size <= WINDOW {
        let mut bytes = vec![0; size];
        file.read_exact(&mut bytes)?;
        ensure!(eof(&mut file)?, "Pack v4 body size mismatch");
        return Ok(Source::Inline(bytes));
    }
    Ok(Source::Large(Stream { file, size }))
}

impl Stream {
    pub fn decode(mut self, expected: Option<(usize, &str)>) -> Result<Verified> {
        let checked = verify(&mut self.file, self.size, expected)?;
        decode(&mut self.file, checked)
    }
}

struct Checked {
    bytes: usize,
    header: [u8; HEADER_BYTES],
    counts: [u8; 40],
    digest: Option<String>,
}

// Verify the complete body before any count-sized allocation. Retain the
// header and count prefix so a changed file cannot substitute new dimensions.
fn verify(file: &mut impl Read, bytes: usize, expected: Option<(usize, &str)>) -> Result<Checked> {
    let mut header = [0; HEADER_BYTES];
    file.read_exact(&mut header)?;
    let mut full = expected.map(|_| Sha256::new());
    let mut hash = Sha256::new();
    let mut counts = [0; 40];
    file.read_exact(&mut counts)?;
    if let Some(h) = &mut full {
        h.update(header);
        h.update(counts);
    }
    hash.update(counts);
    let mut left = bytes
        .checked_sub(HEADER_BYTES + counts.len())
        .context("truncated Pack v4 body")?;
    let mut buffer = vec![0; WINDOW];
    while left > 0 {
        let n = chunk_size(left);
        file.read_exact(&mut buffer[..n])?;
        if let Some(h) = &mut full {
            h.update(&buffer[..n]);
        }
        hash.update(&buffer[..n]);
        left -= n;
    }
    ensure!(eof(file)?, "Pack v4 body size mismatch");
    let digest = full.map(|h| format!("{:x}", h.finalize()));
    if let Some((size, sha)) = expected {
        ensure!(
            bytes == size && digest.as_deref() == Some(sha),
            "Pack bytes or digest differ"
        );
    }
    ensure!(&header[..8] == MAGIC, "invalid Pack v4 header");
    let version = u32::from_le_bytes(header[8..12].try_into()?);
    ensure!(
        version == FORMAT_VERSION,
        "unsupported Pack format v{version}"
    );
    ensure!(
        u64::from_le_bytes(header[12..20].try_into()?) == (bytes - HEADER_BYTES) as u64,
        "Pack v4 body size mismatch"
    );
    ensure!(
        hash.finalize()[..] == header[20..],
        "Pack v4 checksum mismatch"
    );
    Ok(Checked {
        bytes,
        header,
        counts,
        digest,
    })
}

// Hash exactly the data supplying the decoder, including the original
// header in the inventory. Do not trust a second pass just because it uses
// the same descriptor. The prefix must agree before any reservation.
struct HashRead<'a, R> {
    file: &'a mut R,
    body: Option<Sha256>,
    full: Sha256,
    read: usize,
}
impl<R: Read> Read for HashRead<'_, R> {
    fn read(&mut self, output: &mut [u8]) -> io::Result<usize> {
        let n = self.file.read(output)?;
        if let Some(h) = &mut self.body {
            h.update(&output[..n]);
        }
        self.full.update(&output[..n]);
        self.read += n;
        Ok(n)
    }
}

struct Decoder<'f, R> {
    input: BufReader<HashRead<'f, R>>,
    counts: [u8; 40],
    next: usize,
    size: usize,
}

impl<R: Read> Decoder<'_, R> {
    #[inline]
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let mut b = [0; N];
        self.input.read_exact(&mut b)?;
        Ok(b)
    }
    fn number(&mut self) -> Result<usize> {
        let raw = self.take::<8>()?;
        ensure!(
            self.counts.get(self.next..self.next + 8) == Some(raw.as_slice()),
            "Pack v4 counts changed"
        );
        self.next += 8;
        Ok(usize::try_from(u64::from_le_bytes(raw))?)
    }
    fn check(&self, t: usize, q: usize, r: usize, d: usize, m: usize) -> Result<()> {
        ensure!(
            t < u32::MAX as usize && q < u32::MAX as usize,
            "Pack v4 ID space exhausted"
        );
        ensure!(
            wire_layout::matches_body_size(t, q, r, d, m, self.size),
            "Pack v4 section lengths do not match the checksummed body"
        );
        Ok(())
    }
    fn read_words<const N: usize, T>(
        &mut self,
        n: usize,
        mut decode: impl FnMut([u8; N]) -> T,
    ) -> Result<Vec<T>> {
        let mut out = Vec::new();
        out.try_reserve_exact(n)?;
        let mut buffer = [0; READ_BATCH];
        while out.len() < n {
            let count = (n - out.len()).min(buffer.len() / N);
            let bytes = &mut buffer[..count * N];
            self.input.read_exact(bytes)?;
            out.extend(bytes.as_chunks::<N>().0.iter().copied().map(&mut decode));
        }
        Ok(out)
    }
    fn offsets(&mut self, n: usize) -> Result<Vec<u64>> {
        self.read_words(n, u64::from_le_bytes)
    }
    fn ids(&mut self, n: usize) -> Result<Vec<u32>> {
        self.read_words(n, u32::from_le_bytes)
    }
    fn quads(&mut self, n: usize) -> Result<Vec<Quad>> {
        self.read_words(n, |raw: [u8; 16]| {
            let (words, _) = raw.as_chunks::<4>();
            std::array::from_fn(|i| u32::from_le_bytes(words[i]))
        })
    }
    fn bytes(&mut self, n: usize) -> Result<Vec<u8>> {
        let mut section = Vec::new();
        section.try_reserve_exact(n)?;
        section.resize(n, 0);
        self.input.read_exact(&mut section)?;
        Ok(section)
    }

    fn dictionary(&mut self, count: usize, bytes: usize) -> Result<Vec<String>> {
        let offsets = self.offsets(count + 1)?;
        ensure!(
            offsets.first() == Some(&0) && offsets.last() == Some(&(bytes as u64)),
            "invalid Pack v4 term offsets"
        );
        let mut terms = Vec::new();
        terms.try_reserve_exact(count)?;
        for pair in offsets.windows(2) {
            let start = usize::try_from(pair[0])?;
            let end = usize::try_from(pair[1])?;
            ensure!(start < end && end <= bytes, "invalid Pack v4 term boundary");
            // Move this term's storage into the dictionary without a copy.
            terms.push(String::from_utf8(self.bytes(end - start)?)?);
        }
        Ok(terms)
    }
}

fn decode(file: &mut (impl Read + Seek), checked: Checked) -> Result<Verified> {
    file.seek(SeekFrom::Start(HEADER_BYTES as u64))?;
    let mut full = Sha256::new();
    full.update(checked.header);
    let source = HashRead {
        file,
        body: check_body(checked.digest.is_some()).then(Sha256::new),
        full,
        read: 0,
    };
    let size = checked.bytes - HEADER_BYTES;
    let (pack, metadata, digest) = {
        let mut reader = Decoder {
            input: BufReader::with_capacity(WINDOW - READ_BATCH, source),
            counts: checked.counts,
            next: 0,
            size,
        };
        let t = reader.number()?;
        let q = reader.number()?;
        let r = reader.number()?;
        let d = reader.number()?;
        let m = reader.number()?;
        reader.check(t, q, r, d, m)?;
        let terms = reader.dictionary(t, d)?;
        let quads = reader.quads(q)?;
        let asserted = reader.bytes(q.div_ceil(8))?;
        let spo = reader.ids(q)?;
        let pos = reader.ids(q)?;
        let osp = reader.ids(q)?;
        let source_offsets = reader.offsets(q + 1)?;
        let source_ids = reader.ids(r)?;
        let metadata = reader.bytes(m)?;
        let exact_end = eof(&mut reader.input)?;
        let observed = reader.input.into_inner();
        let digest = format!("{:x}", observed.full.finalize());
        let same_body = bind_input(
            checked.digest.is_some(),
            observed
                .body
                .is_some_and(|h| h.finalize()[..] == checked.header[20..]),
            checked.digest.as_ref() == Some(&digest),
        );
        ensure!(
            accept(
                reader.next == checked.counts.len(),
                same_body,
                exact_end && observed.read == size
            ),
            "Pack v4 file changed during decode"
        );
        let pack = PackV4::assemble(
            terms,
            FactColumns {
                quads,
                asserted,
                source_offsets,
                source_ids,
            },
            spo,
            pos,
            osp,
            serde_json::from_slice(&metadata)?,
        );
        pack.validate()?;
        (pack, metadata, digest)
    };
    Ok(Verified {
        pack,
        metadata,
        digest,
        bytes: checked.bytes,
    })
}

// With a manifest both passes hash the retained header and the body.
// Without one, both check the body against the retained header. Always
// compute the returned file digest from the actual decoding pass.
fn check_body(manifest: bool) -> bool {
    !manifest
}

fn bind_input(manifest: bool, body_ok: bool, file_ok: bool) -> bool {
    (manifest && file_ok) || (!manifest && body_ok)
}

fn accept(same_counts: bool, same_body: bool, exact_end: bool) -> bool {
    same_counts && same_body && exact_end
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4::Metadata;
    use std::io::Cursor;

    #[test]
    fn chunk_boundaries_preserve_bytes_and_latch_write_errors() {
        assert_eq!(chunk_size(65537), 65536);
        let bytes: Vec<_> = (0..196_612).map(|i| i as u8).collect();
        for n in [1, 65535, 65536, 65537, bytes.len()] {
            let mut output = Vec::new();
            let mut encoder = Encoder {
                file: &mut output,
                hash: Sha256::new(),
                buffer: Vec::with_capacity(WINDOW),
                written: 0,
                failure: None,
                check: || Ok(()),
            };
            for b in bytes.chunks(n) {
                encoder.append(b);
                assert!(encoder.buffer.len() < WINDOW);
                assert_eq!(encoder.buffer.capacity(), WINDOW);
            }
            encoder.drain();
            assert_eq!(encoder.written, bytes.len());
            assert_eq!(encoder.hash.finalize(), Sha256::digest(&bytes));
            assert_eq!(output, bytes);
        }
        let mut target = [0; 9];
        let mut out = Encoder {
            file: &mut &mut target[..],
            hash: Sha256::new(),
            buffer: Vec::with_capacity(WINDOW),
            written: 0,
            failure: None,
            check: || Ok(()),
        };
        out.append(&bytes);
        out.append(&[1, 2]);
        out.drain();
        assert_eq!(out.failure.unwrap().kind(), io::ErrorKind::WriteZero);
        assert_eq!(out.written, 0);
    }

    #[test]
    fn write_error_stops_pulling_current_and_later_columns() {
        for prefix in [0, 3] {
            let mut target = [0; WINDOW + 9];
            let mut out = Encoder {
                file: &mut &mut target[..],
                hash: Sha256::new(),
                buffer: Vec::with_capacity(WINDOW),
                written: 0,
                failure: None,
                check: || Ok(()),
            };
            out.append(&[0; 3][..prefix]);
            let mut pulled = 0;
            let words = (0..(3 * WINDOW / 4) as u32)
                .inspect(|_| pulled += 1)
                .map(u32::to_le_bytes);
            out.append_column(words);
            assert_eq!(pulled, (2 * WINDOW - prefix).div_ceil(4));
            assert_eq!(out.written, WINDOW);

            out.append_column(std::iter::from_fn(|| -> Option<[u8; 8]> {
                panic!("a later column was read after the write failed")
            }));
            assert_eq!(out.failure.unwrap().kind(), io::ErrorKind::WriteZero);
        }
    }

    #[test]
    fn one_common_digest_domain_is_required() {
        for manifest in [false, true] {
            assert_ne!(check_body(manifest), manifest, "cost-domain");
            for body in [false, true] {
                for file in [false, true] {
                    assert_eq!(
                        bind_input(manifest, body, file),
                        if manifest { file } else { body },
                        "cost-bind"
                    );
                }
            }
        }
    }

    #[test]
    fn verification_does_not_authorize_changed_or_malformed_second_pass() {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("large.pack");
        let mut meta = Metadata::new("x".repeat(70000), true);
        meta.documents.clear();
        let pack = PackV4::from_statements(vec![], vec![], meta).unwrap();
        pack.save(&path).unwrap();
        let bytes = std::fs::read(path).unwrap();
        let check = || verify(&mut bytes.as_slice(), bytes.len(), None).unwrap();
        assert!(decode(&mut Cursor::new(&bytes), check()).is_ok());
        let mut changed = bytes.clone();
        changed[52..60].fill(255);
        let error = decode(&mut Cursor::new(&changed), check()).err().unwrap();
        assert!(error.to_string().contains("counts changed"));
        // A different but still syntactically valid profile of identical size.
        changed.clone_from(&bytes);
        let offset = changed
            .windows(10)
            .position(|x| x == b"xxxxxxxxxx")
            .unwrap();
        changed[offset] = b'y';
        let error = decode(&mut Cursor::new(&changed), check()).err().unwrap();
        assert!(error.to_string().contains("changed during decode"));
        let sha = format!("{:x}", Sha256::digest(&bytes));
        let manifest = || {
            verify(
                &mut bytes.as_slice(),
                bytes.len(),
                Some((bytes.len(), &sha)),
            )
            .unwrap()
        };
        assert!(check().digest.is_none());
        assert_eq!(manifest().digest.as_ref(), Some(&sha));
        assert_eq!(
            decode(&mut Cursor::new(&bytes), manifest()).unwrap().digest,
            sha
        );
        assert_eq!(
            decode(&mut Cursor::new(&bytes), check()).unwrap().digest,
            sha
        );
        let error = decode(&mut Cursor::new(&changed), manifest())
            .err()
            .unwrap();
        assert!(
            error.to_string().contains("changed during decode"),
            "cost-bind"
        );
        // Even a manifest matching a corrupt file cannot bypass the body check.
        let bad_sha = format!("{:x}", Sha256::digest(&changed));
        let bad = verify(
            &mut changed.as_slice(),
            changed.len(),
            Some((changed.len(), &bad_sha)),
        );
        assert!(bad.err().unwrap().to_string().contains("checksum mismatch"));
        let mut extra = bytes.clone();
        extra.push(0);
        assert!(decode(&mut Cursor::new(extra), check()).is_err());
        assert!(decode(&mut Cursor::new(&bytes[..bytes.len() - 1]), check()).is_err());
        let mut malformed = bytes;
        malformed[60..68].copy_from_slice(&2_000_000_000u64.to_le_bytes());
        let digest = Sha256::digest(&malformed[52..]);
        malformed[20..52].copy_from_slice(&digest);
        let checked = verify(&mut malformed.as_slice(), malformed.len(), None).unwrap();
        let e = decode(&mut Cursor::new(malformed), checked).err().unwrap();
        assert!(e.to_string().contains("section lengths"));
    }
}
