//! Pack v4: a compact, immutable, fully materialized RDF dataset.
//!
//! This module intentionally does not reinterpret source documents as RDF named
//! graphs. Source provenance and the RDF graph column are independent.
//! It is an in-memory representation with a deterministic, checksummed portable
//! serialization. The v3 pack stays available during semantic migration.
use anyhow::{Context, Result, ensure};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::Path;
use tempfile::NamedTempFile;

#[path = "v4/bitmap.rs"]
mod bitmap;
mod body;
mod compile_rows;
#[path = "v4/dictionary.rs"]
mod dictionary;
mod frame;
mod index_build;
mod matching;
mod matching_kernel;
#[path = "v4/provenance.rs"]
mod provenance;
pub mod stream;
mod validation;
#[path = "v4/wire_layout.rs"]
mod wire_layout;

use matching_kernel::is_asserted;
pub use matching_kernel::{Matches, Quad, View};

/// Reserved graph ID representing the physical default graph. All other graph
/// IDs refer to terms in the same dictionary as subjects and objects.
pub const DEFAULT_GRAPH: u32 = u32::MAX;
pub const FORMAT_VERSION: u32 = 4;
const COMPACT_CHECK_ROWS: usize = 256;
const VALIDATION_CHECK_ROWS: usize = 256;
const MAGIC: &[u8; 8] = b"ONTOKILN";
const HEADER_BYTES: usize = 8 + 4 + 8 + 32;

#[doc(hidden)]
pub enum SaveCheckpoint {
    Poll,
    OutputBytes(usize),
}

#[doc(hidden)]
pub struct SaveOutcome {
    pub installed: bool,
    pub result: Result<()>,
}

type SaveCheck<'a> = dyn Fn(SaveCheckpoint) -> Result<()> + 'a;

fn poll_save(check: Option<&SaveCheck<'_>>) -> Result<()> {
    if let Some(check) = check {
        check(SaveCheckpoint::Poll)?;
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Document {
    pub document_id: String,
    pub sha256: String,
    pub format: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_iri: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Metadata {
    /// The logical dataset remains stable as storage implementations change.
    pub semantics: String,
    pub profile_id: String,
    /// Inferred and closure views may only be offered when this is true.
    pub fixpoint_reached: bool,
    pub source_tree_digest: String,
    pub semantic_fingerprint: String,
    pub documents: Vec<Document>,
}

impl Metadata {
    pub fn new(profile_id: impl Into<String>, fixpoint_reached: bool) -> Self {
        Self {
            semantics: "rdf-dataset-union/v1".into(),
            profile_id: profile_id.into(),
            fixpoint_reached,
            source_tree_digest: String::new(),
            semantic_fingerprint: String::new(),
            documents: vec![],
        }
    }
}

/// Input record. Multiple records with the same physical quad are combined:
/// asserted wins, while every original asserting document is retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Statement {
    pub quad: Quad,
    pub asserted: bool,
    pub sources: Vec<u32>,
}

/// All arrays use integer IDs; neither source RDF text nor a second decoded
/// graph is retained in the runtime representation.
pub struct PackV4 {
    terms: Vec<String>,
    quads: Vec<Quad>,
    asserted: Vec<u8>, // one bit per quad
    spo: Vec<u32>,
    pos: Vec<u32>,
    osp: Vec<u32>,
    source_offsets: Vec<u64>,
    source_ids: Vec<u32>,
    metadata: Metadata,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum TermKind {
    Iri,
    Blank,
    Other,
}

impl TermKind {
    fn from_term(term: &oxrdf::Term) -> Self {
        match term {
            oxrdf::Term::NamedNode(_) => Self::Iri,
            oxrdf::Term::BlankNode(_) => Self::Blank,
            _ => Self::Other,
        }
    }

    fn is_resource(self) -> bool {
        matches!(self, Self::Iri | Self::Blank)
    }
}

// Keep the four columns tied to physical row order together while moving
// them into the Pack and borrowing them for the wire encoder.
struct FactColumns<Q, B, O, I> {
    quads: Q,
    asserted: B,
    source_offsets: O,
    source_ids: I,
}

type OwnedFacts = FactColumns<Vec<Quad>, Vec<u8>, Vec<u64>, Vec<u32>>;
type BorrowedFacts<'a> = FactColumns<&'a [Quad], &'a [u8], &'a [u64], &'a [u32]>;

impl PackV4 {
    fn assemble(
        terms: Vec<String>,
        facts: OwnedFacts,
        spo: Vec<u32>,
        pos: Vec<u32>,
        osp: Vec<u32>,
        metadata: Metadata,
    ) -> Self {
        Self {
            terms,
            quads: facts.quads,
            asserted: facts.asserted,
            spo,
            pos,
            osp,
            source_offsets: facts.source_offsets,
            source_ids: facts.source_ids,
            metadata,
        }
    }

    fn fact_columns(&self) -> BorrowedFacts<'_> {
        FactColumns {
            quads: &self.quads,
            asserted: &self.asserted,
            source_offsets: &self.source_offsets,
            source_ids: &self.source_ids,
        }
    }
    pub fn from_statements(
        terms: Vec<String>,
        mut statements: Vec<Statement>,
        metadata: Metadata,
    ) -> Result<Self> {
        statements.par_sort_unstable_by_key(compile_rows::statement_key);
        Self::from_sorted_statements(terms, statements.into_iter(), metadata)
    }

    /// Compiler adapter for sorted input, with the same validation and compaction
    /// as owned statements. The final Pack check rejects out-of-order keys.
    #[doc(hidden)]
    pub fn from_sorted_statements(
        terms: Vec<String>,
        statements: impl ExactSizeIterator<Item = Statement>,
        metadata: Metadata,
    ) -> Result<Self> {
        Self::from_sorted_statements_with::<false>(terms, statements, metadata, &|| Ok(()))
    }

    /// Compact the same sorted input under the caller's existing budget.
    #[doc(hidden)]
    pub fn from_sorted_statements_checked(
        terms: Vec<String>,
        statements: impl ExactSizeIterator<Item = Statement>,
        metadata: Metadata,
        check: &dyn Fn() -> Result<()>,
    ) -> Result<Self> {
        Self::from_sorted_statements_with::<true>(terms, statements, metadata, check)
    }

    fn from_sorted_statements_with<const CHECKED: bool>(
        terms: Vec<String>,
        statements: impl ExactSizeIterator<Item = Statement>,
        metadata: Metadata,
        check: &dyn Fn() -> Result<()>,
    ) -> Result<Self> {
        if CHECKED {
            check()?;
        }
        ensure!(
            terms.len() < u32::MAX as usize && statements.len() < u32::MAX as usize,
            "Pack v4 term/row ID space exhausted"
        );
        ensure!(!metadata.profile_id.is_empty(), "empty rule profile");
        ensure!(
            metadata.semantics == "rdf-dataset-union/v1",
            "unsupported Pack v4 dataset semantics"
        );
        for pair in terms.windows(2) {
            ensure!(pair[0] < pair[1], "Pack v4 terms must be sorted and unique");
        }
        let parsed = parse_dictionary(&terms)?;
        let mut documents = HashSet::new();
        for document in &metadata.documents {
            ensure!(
                !document.document_id.is_empty() && documents.insert(document.document_id.as_str()),
                "missing or duplicate source document ID"
            );
        }
        let capacity = statements.len();
        let validate = |statement: &Statement| -> Result<()> {
            let [g, s, p, o] = statement.quad;
            for id in [s, p, o]
                .into_iter()
                .chain((g != DEFAULT_GRAPH).then_some(g))
            {
                ensure!(
                    (id as usize) < parsed.len(),
                    "Pack v4 term ID out of bounds"
                );
            }
            ensure!(
                parsed[s as usize].is_resource(),
                "RDF subject must be an IRI or blank node"
            );
            ensure!(
                parsed[p as usize] == TermKind::Iri,
                "RDF predicate must be an IRI"
            );
            if g != DEFAULT_GRAPH {
                ensure!(
                    parsed[g as usize].is_resource(),
                    "RDF graph must be an IRI or blank node"
                );
            }
            ensure!(
                statement.asserted || statement.sources.is_empty(),
                "inferred facts cannot invent asserting documents"
            );
            for source in &statement.sources {
                ensure!(
                    (*source as usize) < metadata.documents.len(),
                    "Pack v4 source document ID out of bounds"
                );
            }
            Ok(())
        };
        let mut status = Ok(());
        let mut scanned = 0usize;
        let checked = statements.map_while(|statement| {
            if CHECKED && scanned.is_multiple_of(COMPACT_CHECK_ROWS) {
                status = check();
                if status.is_err() {
                    return None;
                }
            }
            scanned += 1;
            status = validate(&statement);
            status.is_ok().then_some(statement)
        });
        let compile_rows::Columns {
            mut quads,
            flags,
            offsets: mut source_offsets,
            ids: source_ids,
        } = compile_rows::compact(
            checked,
            compile_rows::Columns {
                quads: Vec::with_capacity(capacity),
                flags: Vec::with_capacity(capacity),
                offsets: Vec::with_capacity(capacity + 1),
                ids: Vec::new(),
            },
        );
        status?;
        ensure!(
            metadata.fixpoint_reached || !flags.contains(&false),
            "Pack v4 inferred facts require a completed rule fixpoint"
        );
        let count = quads.len();
        // Reserve for the worst case during the pass, but don't keep spare
        // space proportional to the duplicate input in the resident Pack.
        if count < capacity / 2 {
            quads.shrink_to_fit();
            source_offsets.shrink_to_fit();
        }
        if CHECKED {
            check()?;
        }
        let asserted = bitmap::build(&flags);
        drop(flags);
        let mut spo = sequence(count)?;
        let mut pos = spo.clone();
        let mut osp = spo.clone();
        index_build::primary::<CHECKED>(&quads, terms.len(), &mut spo, &mut pos, &mut osp, check)?;
        if CHECKED {
            check()?;
        }
        index_build::secondary::<CHECKED>(&quads, terms.len(), &spo, &mut osp, &mut pos, check)?;
        if CHECKED {
            check()?;
        }
        let pack = Self::assemble(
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
            metadata,
        );
        pack.validate_with_terms::<CHECKED>(Some(&parsed), check)?;
        Ok(pack)
    }

    /// Borrow the canonical dictionary; IDs are local to this Pack.
    pub fn terms(&self) -> &[String] {
        &self.terms
    }

    /// Iterate the physical quads with asserted/source provenance.
    pub fn statements(&self) -> impl Iterator<Item = Statement> + '_ {
        self.quads
            .iter()
            .copied()
            .enumerate()
            .map(|(row, quad)| Statement {
                quad,
                asserted: self.is_asserted(row),
                sources: self
                    .sources(row)
                    .expect("validated provenance offsets")
                    .to_vec(),
            })
    }

    pub fn metadata(&self) -> &Metadata {
        &self.metadata
    }
    pub fn term_count(&self) -> usize {
        self.terms.len()
    }
    pub fn quad_count(&self) -> usize {
        self.quads.len()
    }
    pub fn term(&self, id: u32) -> Option<&str> {
        self.terms.get(id as usize).map(String::as_str)
    }
    pub fn term_id(&self, term: &str) -> Option<u32> {
        self.terms
            .binary_search_by(|value| value.as_str().cmp(term))
            .ok()
            .map(|index| index as u32)
    }
    pub fn quad(&self, row: usize) -> Option<Quad> {
        self.quads.get(row).copied()
    }
    pub fn is_asserted(&self, row: usize) -> bool {
        is_asserted(&self.asserted, row)
    }
    /// Names in physical graph order and their presence in the asserted and
    /// inferred views. The default graph is sorted last and has no name.
    #[doc(hidden)]
    pub fn named_graphs(&self) -> impl Iterator<Item = (u32, bool, bool)> + '_ {
        let last = self.quads.partition_point(|q| q[0] != DEFAULT_GRAPH);
        let mut start = 0;
        self.quads[..last]
            .chunk_by(|a, b| a[0] == b[0])
            .map(move |run| {
                let end = start + run.len();
                let mut asserted = false;
                let mut inferred = false;
                if end - start >= 128 {
                    (asserted, inferred) = self.large_graph_flags(start, end);
                } else {
                    for row in start..end {
                        if self.is_asserted(row) {
                            asserted = true;
                        } else {
                            inferred = true;
                        }
                        if asserted && inferred {
                            break;
                        }
                    }
                }
                start = end;
                (run[0][0], asserted, inferred)
            })
    }

    #[cold]
    fn large_graph_flags(&self, start: usize, end: usize) -> (bool, bool) {
        let mut asserted = false;
        let mut inferred = false;
        let first = start.div_ceil(8);
        let last = end / 8;
        for &byte in &self.asserted[first..last] {
            asserted |= byte != 0;
            inferred |= byte != u8::MAX;
            if asserted && inferred {
                return (true, true);
            }
        }
        for row in (start..first * 8).chain(last * 8..end) {
            if self.is_asserted(row) {
                asserted = true;
            } else {
                inferred = true;
            }
            if asserted && inferred {
                break;
            }
        }
        (asserted, inferred)
    }

    pub fn sources(&self, row: usize) -> Option<&[u32]> {
        let start = *self.source_offsets.get(row)? as usize;
        let end = *self.source_offsets.get(row + 1)? as usize;
        self.source_ids.get(start..end)
    }

    /// The SPARQL default graph and SHACL data graph are the distinct SPO union
    /// of selected physical quads; named graph identities are not invented from
    /// source documents.
    pub fn union_triples(
        &self,
        s: Option<u32>,
        p: Option<u32>,
        o: Option<u32>,
        view: View,
    ) -> impl Iterator<Item = [u32; 3]> + '_ {
        matching_kernel::UnionTriples::new(self.matching(s, p, o, None, view))
    }

    /// Scan the same default union, checking before each physical window.
    /// The first callback error ends the scan and is yielded once.
    #[doc(hidden)]
    pub fn checked_union_triples<'a, E: 'a>(
        &'a self,
        s: Option<u32>,
        p: Option<u32>,
        o: Option<u32>,
        view: View,
        check: impl FnMut() -> std::result::Result<(), E> + 'a,
    ) -> impl Iterator<Item = std::result::Result<[u32; 3], E>> + 'a {
        matching_kernel::checked_union(self.matching(s, p, o, None, view), check)
    }

    pub fn save(&self, path: &Path) -> Result<()> {
        self.write_pack(path, None, &mut false)
    }

    #[doc(hidden)]
    pub fn save_checked(&self, path: &Path, check: &SaveCheck<'_>) -> SaveOutcome {
        let mut installed = false;
        let result = self.write_pack(path, Some(check), &mut installed);
        SaveOutcome { installed, result }
    }

    fn write_pack(
        &self,
        path: &Path,
        check: Option<&SaveCheck<'_>>,
        installed: &mut bool,
    ) -> Result<()> {
        poll_save(check)?;
        let directory = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::create_dir_all(directory)?;
        let metadata = if check.is_some() {
            let mut buffer = SaveBuffer::new(check);
            serde_json::to_writer(&mut buffer, &self.metadata)?;
            buffer.bytes
        } else {
            serde_json::to_vec(&self.metadata)?
        };
        poll_save(check)?;
        let mut dictionary_bytes = 0usize;
        let mut term_offsets = Vec::with_capacity(self.terms.len() + 1);
        term_offsets.push(0u64);
        for (index, term) in self.terms.iter().enumerate() {
            if index != 0 && index.is_multiple_of(4096) {
                poll_save(check)?;
            }
            dictionary_bytes = dictionary_bytes
                .checked_add(term.len())
                .context("Pack v4 dictionary size overflow")?;
            term_offsets.push(dictionary_bytes as u64);
        }
        let facts = self.fact_columns();
        // Compute the length from validated resident columns, never from wire counts.
        let lengths = [
            std::mem::size_of_val(term_offsets.as_slice()),
            dictionary_bytes,
            std::mem::size_of_val(facts.quads),
            facts.asserted.len(),
            std::mem::size_of_val(self.spo.as_slice()),
            std::mem::size_of_val(self.pos.as_slice()),
            std::mem::size_of_val(self.osp.as_slice()),
            std::mem::size_of_val(facts.source_offsets),
            std::mem::size_of_val(facts.source_ids),
            metadata.len(),
        ];
        let bytes = lengths
            .into_iter()
            .try_fold(5 * 8usize, usize::checked_add)
            .context("Pack v4 body size overflow")?;
        if let Some(check) = check {
            check(SaveCheckpoint::OutputBytes(
                bytes
                    .checked_add(HEADER_BYTES)
                    .context("Pack v4 file size overflow")?,
            ))?;
        }
        let mut temp = PendingFile {
            file: Some(NamedTempFile::new_in(directory)?),
            directory,
            path,
            check,
            installed,
        };
        if bytes > stream::WINDOW - HEADER_BYTES {
            return stream::publish(&mut temp, bytes, self, &term_offsets, &metadata);
        }
        let mut strings = SaveBuffer::new(check);
        for term in &self.terms {
            strings.write_all(term.as_bytes())?;
        }
        temp.publish(
            bytes,
            &body::Fields {
                offsets: &term_offsets,
                strings: &strings.bytes,
                quads: facts.quads,
                bitmap: facts.asserted,
                spo: &self.spo,
                pos: &self.pos,
                osp: &self.osp,
                source_offsets: facts.source_offsets,
                source_ids: facts.source_ids,
                metadata: &metadata,
            },
        )
    }

    pub fn load(path: &Path) -> Result<Self> {
        match stream::open(path).with_context(|| format!("read {}", path.display()))? {
            stream::Source::Inline(bytes) => Self::from_bytes(&bytes),
            stream::Source::Large(file) => Ok(file.decode(None)?.pack),
        }
    }

    /// Hash and decode the same bytes even when the path is replaced.
    pub fn load_with_digest(path: &Path) -> Result<(Self, String)> {
        match stream::open(path).with_context(|| format!("read {}", path.display()))? {
            stream::Source::Inline(bytes) => Ok((
                Self::from_bytes(&bytes)?,
                format!("{:x}", Sha256::digest(&bytes)),
            )),
            stream::Source::Large(file) => {
                let data = file.decode(None)?;
                Ok((data.pack, data.digest))
            }
        }
    }

    /// Decode the same verified bytes used by an artifact's digest check.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        Ok(Self::decode(bytes)?.0)
    }

    /// Return the original metadata JSON for artifact contract validation.
    pub fn from_bytes_with_metadata(bytes: &[u8]) -> Result<(Self, serde_json::Value)> {
        let (pack, metadata) = Self::decode(bytes)?;
        Ok((pack, serde_json::from_slice(metadata)?))
    }

    fn decode(bytes: &[u8]) -> Result<(Self, &[u8])> {
        let body = match frame::verify::<V4Codec>(bytes) {
            frame::Checked::Truncated => anyhow::bail!("truncated Pack v4 header"),
            frame::Checked::Magic => anyhow::bail!("invalid Pack v4 header"),
            frame::Checked::Version(version) => anyhow::bail!("unsupported Pack format v{version}"),
            frame::Checked::Length => anyhow::bail!("Pack v4 body size mismatch"),
            frame::Checked::Checksum => anyhow::bail!("Pack v4 checksum mismatch"),
            frame::Checked::Body(body) => body,
        };
        let mut input = Input { body, offset: 0 };
        let fields = body::decode(&mut input)?;
        ensure!(input.offset == body.len(), "Pack v4 trailing bytes");
        Self::finish(fields)
    }

    fn finish(fields: body::Decoded<'_>) -> Result<(Self, &[u8])> {
        let body::Decoded {
            offsets: term_offsets,
            strings,
            quads,
            bitmap,
            spo,
            pos,
            osp,
            source_offsets,
            source_ids,
            metadata: encoded_metadata,
        } = fields;
        let string_bytes = strings.len();
        ensure!(
            term_offsets.first() == Some(&0) && term_offsets.last() == Some(&(string_bytes as u64)),
            "invalid Pack v4 term offsets"
        );
        let mut terms = Vec::with_capacity(term_offsets.len() - 1);
        for offsets in term_offsets.windows(2) {
            let (a, b) = (usize::try_from(offsets[0])?, usize::try_from(offsets[1])?);
            ensure!(a < b && b <= strings.len(), "invalid Pack v4 term boundary");
            terms.push(std::str::from_utf8(&strings[a..b])?.to_owned());
        }
        let asserted = bitmap.to_vec();
        let metadata: Metadata = serde_json::from_slice(encoded_metadata)?;
        let pack = Self::assemble(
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
            metadata,
        );
        pack.validate()?;
        Ok((pack, encoded_metadata))
    }

    fn validate(&self) -> Result<()> {
        self.validate_with_terms::<false>(None, &|| Ok(()))
    }

    fn provenance_integrity(&self) -> provenance::Check {
        provenance::check(
            &self.source_offsets,
            &self.source_ids,
            self.quads.len(),
            self.metadata.documents.len(),
            &self.asserted,
        )
    }

    fn validate_with_terms<const CHECKED: bool>(
        &self,
        parsed: Option<&[TermKind]>,
        check: &dyn Fn() -> Result<()>,
    ) -> Result<()> {
        ensure!(
            self.metadata.semantics == "rdf-dataset-union/v1"
                && !self.metadata.profile_id.is_empty(),
            "invalid Pack v4 semantic metadata"
        );
        ensure!(
            self.quads.len() < u32::MAX as usize && self.terms.len() < u32::MAX as usize,
            "Pack v4 ID space exhausted"
        );
        for (position, pair) in self.terms.windows(2).enumerate() {
            if CHECKED && position.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            ensure!(pair[0] < pair[1], "Pack v4 term order is invalid");
        }
        let owned_terms;
        let terms = if let Some(parsed) = parsed {
            parsed
        } else {
            owned_terms = parse_dictionary(&self.terms)?;
            &owned_terms
        };
        for (row, quad) in self.quads.iter().enumerate() {
            if CHECKED && row.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            if row > 0 {
                ensure!(
                    self.quads[row - 1] < *quad,
                    "unsorted or duplicate Pack v4 quads"
                );
            }
            let [g, s, p, o] = *quad;
            for id in [s, p, o]
                .into_iter()
                .chain((g != DEFAULT_GRAPH).then_some(g))
            {
                ensure!((id as usize) < terms.len(), "invalid Pack v4 quad term ID");
            }
            ensure!(
                terms[s as usize].is_resource()
                    && terms[p as usize] == TermKind::Iri
                    && (g == DEFAULT_GRAPH || terms[g as usize].is_resource()),
                "invalid Pack v4 RDF quad"
            );
            if !self.is_asserted(row) {
                ensure!(
                    self.metadata.fixpoint_reached,
                    "incomplete inferred Pack v4"
                );
            }
        }
        match bitmap::check(&self.asserted, self.quads.len()) {
            bitmap::Check::Valid => {}
            bitmap::Check::Length => anyhow::bail!("invalid Pack v4 assertion bitmap"),
            bitmap::Check::Padding => anyhow::bail!("nonzero Pack v4 unused assertion bits"),
        }
        let mut seen = HashSet::new();
        for (position, document) in self.metadata.documents.iter().enumerate() {
            if CHECKED && position.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            ensure!(
                !document.document_id.is_empty() && seen.insert(document.document_id.as_str()),
                "duplicate or empty Pack v4 document ID"
            );
        }
        match if CHECKED {
            validation::sources(self, check)?
        } else {
            self.provenance_integrity()
        } {
            provenance::Check::Valid => {}
            provenance::Check::Offsets => anyhow::bail!("invalid Pack v4 provenance offsets"),
            provenance::Check::Range => anyhow::bail!("invalid source range"),
            provenance::Check::InferredSources => {
                anyhow::bail!("inferred quad has asserting sources")
            }
            provenance::Check::Document => {
                anyhow::bail!("Pack v4 provenance document out of bounds")
            }
            provenance::Check::Order => anyhow::bail!("duplicate provenance source"),
        }
        match if CHECKED {
            validation::indexes(self, check)?
        } else {
            self.index_integrity()
        } {
            matching_kernel::IndexCheck::Valid => {}
            matching_kernel::IndexCheck::Length => anyhow::bail!("invalid Pack v4 index length"),
            matching_kernel::IndexCheck::RowId => anyhow::bail!("Pack v4 index ID out of bounds"),
            matching_kernel::IndexCheck::Order => {
                anyhow::bail!("duplicate or out-of-order Pack v4 index row")
            }
        }
        if CHECKED {
            check()?;
        }
        Ok(())
    }
}

// Both the builder and the loader use this gate. Reasoner lookup uses the
// same term formatter, so accepting another spelling can lose matches.
// Row validation only needs the kind after the spelling has been checked.
fn parse_dictionary(terms: &[String]) -> Result<Vec<TermKind>> {
    use std::fmt::Write as _;
    let mut parsed = Vec::with_capacity(terms.len());
    let mut canonical = String::new();
    for stored in terms {
        if let Some(iri) = stored
            .strip_prefix('<')
            .and_then(|text| text.strip_suffix('>'))
            && !iri.contains(['>', '\\'])
            && oxrdf::NamedNodeRef::new(iri).is_ok()
        {
            parsed.push(TermKind::Iri);
            continue;
        }
        let term: oxrdf::Term = stored.parse().context("invalid Pack v4 RDF dictionary")?;
        canonical.clear();
        write!(&mut canonical, "{term}")?;
        ensure!(
            dictionary::canonical_spelling(stored.as_bytes(), canonical.as_bytes()),
            "noncanonical Pack v4 RDF term spelling"
        );
        parsed.push(TermKind::from_term(&term));
    }
    Ok(parsed)
}

fn sequence(len: usize) -> Result<Vec<u32>> {
    (0..len)
        .map(|n| u32::try_from(n).map_err(Into::into))
        .collect()
}
struct V4Codec;

impl frame::Codec for V4Codec {
    fn part(bytes: &[u8], start: usize, end: usize) -> &[u8] {
        &bytes[start..end]
    }
    fn magic(bytes: &[u8]) -> bool {
        bytes == MAGIC
    }
    fn little32(bytes: &[u8]) -> u32 {
        u32::from_le_bytes(bytes.try_into().expect("checked four-byte version"))
    }
    fn little64(bytes: &[u8]) -> u64 {
        u64::from_le_bytes(bytes.try_into().expect("checked eight-byte body length"))
    }
    fn matches(body: &[u8], digest: &[u8]) -> bool {
        Sha256::digest(body).as_slice() == digest
    }
}

struct SaveBuffer<'a> {
    bytes: Vec<u8>,
    left: usize,
    check: Option<&'a SaveCheck<'a>>,
}

impl<'a> SaveBuffer<'a> {
    fn new(check: Option<&'a SaveCheck<'a>>) -> Self {
        Self {
            bytes: Vec::new(),
            left: stream::WINDOW,
            check,
        }
    }
}

impl Write for SaveBuffer<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.left == 0 {
            poll_save(self.check).map_err(io::Error::other)?;
            self.left = stream::WINDOW;
        }
        let size = bytes.len().min(self.left);
        self.bytes.extend_from_slice(&bytes[..size]);
        self.left -= size;
        Ok(size)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

struct PendingFile<'a> {
    file: Option<NamedTempFile>,
    directory: &'a Path,
    path: &'a Path,
    check: Option<&'a SaveCheck<'a>>,
    installed: &'a mut bool,
}

impl PendingFile<'_> {
    fn publish(&mut self, bytes: usize, fields: &body::Fields<'_>) -> Result<()> {
        let mut body = Vec::new();
        body.try_reserve_exact(bytes)?;
        body::encode(&mut body, fields);
        ensure!(body.len() == bytes, "inconsistent Pack v4 encoded length");
        frame::publish(self, &body)
    }

    fn temp(&mut self) -> Result<&mut NamedTempFile> {
        self.file.as_mut().context("Pack already published")
    }
}

impl frame::Sink<anyhow::Error> for PendingFile<'_> {
    fn send(&mut self, event: frame::Event<'_>) -> Result<()> {
        use frame::Event;
        match event {
            Event::Magic => self.temp()?.write_all(MAGIC)?,
            Event::Version(v) => self.temp()?.write_all(&v.to_le_bytes())?,
            Event::Length(n) => self.temp()?.write_all(&(n as u64).to_le_bytes())?,
            Event::Digest(body) => self.temp()?.write_all(&Sha256::digest(body))?,
            Event::Bytes(bytes) => self.temp()?.write_all(bytes)?,
            Event::SyncFile => {
                poll_save(self.check)?;
                self.temp()?.as_file_mut().sync_all()?;
            }
            Event::InstallNoReplace => {
                poll_save(self.check)?;
                self.file
                    .take()
                    .context("Pack already published")?
                    .persist_noclobber(self.path)
                    .context("publish immutable Pack v4")?;
                *self.installed = true;
            }
            Event::SyncDirectory => File::open(self.directory)?.sync_all()?,
        }
        Ok(())
    }
}

#[cfg(test)]
mod save_tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn save_checks_preparation_windows_and_publication_fence() {
        for length in [3, 2 * stream::WINDOW + 11] {
            let term = format!("\"{}\"", "a".repeat(length));
            let meta = Metadata::new("x".repeat(length), true);
            let meta_bytes = serde_json::to_vec(&meta).unwrap().len();
            let pack = PackV4::from_statements(vec![term], vec![], meta).unwrap();
            let dir = tempfile::tempdir().unwrap();
            let original = dir.path().join("original.pack");
            let output = dir.path().join("output.pack");
            pack.save(&original).unwrap();
            let expected = fs::read(&original).unwrap();
            let windows = if expected.len() > stream::WINDOW {
                (expected.len() - HEADER_BYTES).div_ceil(stream::WINDOW)
            } else {
                0
            };
            let total = 5 + (meta_bytes - 1) / stream::WINDOW + windows;
            for stop in 1..=total + 1 {
                let calls = Cell::new(0);
                let report = pack.save_checked(&output, &|point| {
                    assert!(!output.exists(), "checked after installation");
                    if let SaveCheckpoint::OutputBytes(bytes) = point {
                        assert_eq!(bytes, expected.len());
                        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
                    }
                    calls.set(calls.get() + 1);
                    ensure!(calls.get() != stop, "requested stop");
                    Ok(())
                });
                if stop <= total {
                    assert!(!report.installed);
                    assert!(format!("{:#}", report.result.unwrap_err()).contains("requested stop"));
                    assert!(!output.exists());
                    assert_eq!(calls.get(), stop);
                } else {
                    assert!(report.installed);
                    report.result.unwrap();
                    assert_eq!(calls.get(), total);
                    assert_eq!(fs::read(&output).unwrap(), expected);
                    fs::remove_file(&output).unwrap();
                }
                assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
                assert_eq!(fs::read(&original).unwrap(), expected);
            }
        }
    }

    #[test]
    fn save_preserves_installation_status_after_directory_sync_failure() {
        let root = tempfile::tempdir().unwrap();
        let output = root.path().join("installed.pack");
        let missing = root.path().join("missing");
        let mut installed = false;
        let calls = Cell::new(0);
        let check = |_| {
            assert!(!output.exists(), "checked after installation");
            calls.set(calls.get() + 1);
            Ok(())
        };
        let mut temp = PendingFile {
            file: Some(NamedTempFile::new_in(root.path()).unwrap()),
            directory: &missing,
            path: &output,
            check: Some(&check),
            installed: &mut installed,
        };
        let result = frame::publish(&mut temp, b"body");
        assert!(installed && output.exists());
        assert_eq!(calls.get(), 2);
        assert_eq!(
            result
                .unwrap_err()
                .downcast_ref::<io::Error>()
                .unwrap()
                .kind(),
            io::ErrorKind::NotFound
        );
    }
}

impl body::Writer for Vec<u8> {
    fn number(&mut self, n: usize) {
        self.extend_from_slice(&(n as u64).to_le_bytes());
    }
    fn offsets(&mut self, values: &[u64]) {
        for value in values {
            self.extend_from_slice(&value.to_le_bytes());
        }
    }
    fn ids(&mut self, values: &[u32]) {
        for value in values {
            self.extend_from_slice(&value.to_le_bytes());
        }
    }
    fn quads(&mut self, values: &[Quad]) {
        for row in values {
            body::Writer::ids(self, row);
        }
    }
    fn bytes(&mut self, values: &[u8]) {
        self.extend_from_slice(values);
    }
}

impl<'a> body::Reader<'a, anyhow::Error> for Input<'a> {
    fn number(&mut self) -> Result<usize> {
        Ok(usize::try_from(self.u64()?)?)
    }
    fn check(
        &self,
        n_terms: usize,
        n_quads: usize,
        n_sources: usize,
        string_bytes: usize,
        metadata_bytes: usize,
    ) -> Result<()> {
        ensure!(
            n_terms < u32::MAX as usize && n_quads < u32::MAX as usize,
            "Pack v4 ID space exhausted"
        );
        // Check the exact wire layout *before* reserving any vector capacity.
        // A correctly checksummed but structurally invalid header must not
        // trigger arbitrarily large allocations during Pack loading.
        ensure!(
            wire_layout::matches_body_size(
                n_terms,
                n_quads,
                n_sources,
                string_bytes,
                metadata_bytes,
                self.body.len(),
            ),
            "Pack v4 section lengths do not match the checksummed body"
        );
        Ok(())
    }
    fn offsets(&mut self, n: usize) -> Result<Vec<u64>> {
        let mut result = Vec::with_capacity(n);
        for _ in 0..n {
            result.push(self.u64()?);
        }
        Ok(result)
    }
    fn ids(&mut self, n: usize) -> Result<Vec<u32>> {
        self.u32s(n)
    }
    fn quads(&mut self, n: usize) -> Result<Vec<Quad>> {
        let mut result = Vec::with_capacity(n);
        for _ in 0..n {
            result.push([self.u32()?, self.u32()?, self.u32()?, self.u32()?]);
        }
        Ok(result)
    }
    fn bytes(&mut self, n: usize) -> Result<&'a [u8]> {
        self.take(n)
    }
}
struct Input<'a> {
    body: &'a [u8],
    offset: usize,
}
impl<'a> Input<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8]> {
        let end = wire_layout::section_end(self.offset, len, self.body.len())
            .context("truncated Pack v4 section")?;
        let chunk = self
            .body
            .get(self.offset..end)
            .context("truncated Pack v4 section")?;
        self.offset = end;
        Ok(chunk)
    }
    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into()?))
    }
    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into()?))
    }
    fn u32s(&mut self, count: usize) -> Result<Vec<u32>> {
        let mut values = Vec::with_capacity(count);
        for _ in 0..count {
            values.push(self.u32()?);
        }
        Ok(values)
    }
}

#[cfg(any(test, kani))]
mod matching_verification;

#[cfg(test)]
mod tests {
    #[test]
    fn borrowed_iris_keep_the_existing_dictionary_admission() {
        let check = |text: String| {
            let expected = text
                .parse::<oxrdf::Term>()
                .ok()
                .filter(|term| term.to_string() == text)
                .map(|term| TermKind::from_term(&term));
            let actual = parse_dictionary(std::slice::from_ref(&text))
                .ok()
                .map(|terms| terms[0]);
            assert!(actual == expected, "{text:?}");
        };
        for ascii in 0..=127 {
            check(format!("<urn:x{}y>", char::from(ascii)));
        }
        for text in [
            "<urn:雪>",
            "<https://example.org/%20>",
            "<relative>",
            r"<urn:\u0061>",
            r"<urn:\U00000061>",
            "<urn:a>>",
            "<urn:a> <urn:b>",
            " <urn:a>",
            "_:blank",
            r#""quoted""#,
        ] {
            check(text.to_owned());
        }
    }

    #[test]
    fn checked_compaction_discards_the_prefix_before_validating_the_next_window() {
        use std::cell::Cell;
        let rows = (0..257).map(|i| Statement {
            quad: [DEFAULT_GRAPH, u32::from(i == 256), 0, 0],
            asserted: true,
            sources: vec![],
        });
        let checks = Cell::new(0);
        let stopped = PackV4::from_sorted_statements_checked(
            vec!["<urn:t>".into()],
            rows,
            Metadata::new("no-rules-v1", true),
            &|| {
                let seen = checks.get();
                checks.set(seen + 1);
                ensure!(seen < 2, "compact window stopped");
                Ok(())
            },
        );
        assert_eq!(stopped.err().unwrap().to_string(), "compact window stopped");
        assert_eq!(checks.get(), 3);
    }

    use super::*;

    #[test]
    fn named_graph_flags_exclude_partial_bytes_from_adjacent_graphs() {
        for prefix in 1..8 {
            let end = prefix + 130;
            for inside in [false, true] {
                let words = ["<urn:g0>", "<urn:g1>", "<urn:g2>", "<urn:o>", "<urn:p>"]
                    .map(str::to_owned)
                    .into_iter()
                    .chain((0..end + 7).map(|i| format!("<urn:s{i:03}>")))
                    .collect();
                let facts = (0..end + 7)
                    .map(|i| {
                        let (graph, asserted) = if i < prefix {
                            (0, !inside)
                        } else if i < end {
                            (1, inside)
                        } else {
                            (2, !inside)
                        };
                        Statement {
                            quad: [graph, (5 + i) as u32, 4, 3],
                            asserted,
                            sources: vec![],
                        }
                    })
                    .collect();
                let pack =
                    PackV4::from_statements(words, facts, Metadata::new("no-rules-v1", true))
                        .unwrap();
                assert_eq!(
                    pack.named_graphs().collect::<Vec<_>>(),
                    [
                        (0, !inside, inside),
                        (1, inside, !inside),
                        (2, !inside, inside)
                    ]
                );
            }
        }
    }

    #[test]
    fn checked_union_keeps_its_key_and_can_stop_inside_hidden_rows() {
        let graphs = 700;
        let mut terms: Vec<_> = (0..graphs).map(|g| format!("<urn:g{g:04}>")).collect();
        terms.extend(["<urn:o>", "<urn:p>", "<urn:s>", "<urn:z>"].map(str::to_owned));
        let [o, p, s, z] = [graphs, graphs + 1, graphs + 2, graphs + 3];
        let rows = (0..graphs)
            .map(|g| Statement {
                quad: [g, s, p, o],
                asserted: true,
                sources: vec![],
            })
            .chain([Statement {
                quad: [DEFAULT_GRAPH, z, p, o],
                asserted: false,
                sources: vec![],
            }])
            .collect();
        let pack = PackV4::from_statements(terms, rows, Metadata::new("test", true)).unwrap();
        for (view, expected) in [
            (View::Asserted, vec![[s, p, o]]),
            (View::Inferred, vec![[z, p, o]]),
            (View::Closure, vec![[s, p, o], [z, p, o]]),
        ] {
            let mut checks = 0;
            let complete = pack
                .checked_union_triples(None, Some(p), None, view, || {
                    checks += 1;
                    Ok::<_, &str>(())
                })
                .collect::<std::result::Result<Vec<_>, _>>()
                .unwrap();
            assert_eq!(complete, expected);
            assert_eq!(checks, 3);

            let mut checks = 0;
            let mut rows = pack.checked_union_triples(None, Some(p), None, view, || {
                checks += 1;
                if checks == 2 { Err("stop") } else { Ok(()) }
            });
            if view != View::Inferred {
                assert_eq!(rows.next(), Some(Ok([s, p, o])));
            }
            assert_eq!(rows.next(), Some(Err("stop")));
            assert_eq!(rows.next(), None);
            drop(rows);
            assert_eq!(checks, 2);
        }

        let mut checks = 0;
        let mut named = pack
            .matching(None, Some(p), None, Some(graphs - 1), View::Asserted)
            .checked(|| {
                checks += 1;
                if checks == 2 { Err("stop") } else { Ok(()) }
            });
        assert_eq!(named.next(), Some(Err("stop")));
        assert_eq!(named.next(), None);
        drop(named);
        assert_eq!(checks, 2);
        let rows = pack
            .matching(None, Some(p), None, Some(graphs - 1), View::Asserted)
            .checked(|| Ok::<_, &str>(()))
            .collect::<std::result::Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].1, [graphs - 1, s, p, o]);
    }

    fn fixture() -> PackV4 {
        let terms = vec![
            "<urn:g>".to_owned(),
            "<urn:o>".to_owned(),
            "<urn:p>".to_owned(),
            "<urn:s>".to_owned(),
        ];
        let metadata = Metadata {
            documents: vec![Document {
                document_id: "a.ttl".into(),
                sha256: "sha".into(),
                format: "turtle".into(),
                base_iri: None,
            }],
            ..Metadata::new("rdfs-supported-v1", true)
        };
        let facts = vec![
            Statement {
                quad: [DEFAULT_GRAPH, 3, 2, 1],
                asserted: true,
                sources: vec![0],
            },
            Statement {
                quad: [0, 3, 2, 1],
                asserted: false,
                sources: vec![],
            },
            Statement {
                quad: [0, 3, 2, 1],
                asserted: true,
                sources: vec![0, 0],
            },
        ];
        PackV4::from_statements(terms, facts, metadata).unwrap()
    }

    #[test]
    fn repeated_assertions_merge_without_losing_other_documents_or_the_final_row() {
        let base = fixture();
        let mut metadata = base.metadata().clone();
        metadata.documents.push(Document {
            document_id: "b.ttl".into(),
            ..metadata.documents[0].clone()
        });
        let common = [0, 3, 2, 1];
        let other = [DEFAULT_GRAPH, 3, 2, 1];
        let mut rows = vec![
            Statement {
                quad: other,
                asserted: false,
                sources: vec![],
            },
            Statement {
                quad: common,
                asserted: false,
                sources: vec![],
            },
        ];
        for sources in [vec![1, 1], vec![0], vec![1, 0], vec![1], vec![0]] {
            rows.push(Statement {
                quad: common,
                asserted: true,
                sources,
            });
        }
        let pack = PackV4::from_statements(base.terms().to_vec(), rows, metadata).unwrap();
        assert_eq!(pack.quads, [common, other]);
        assert_eq!(pack.source_ids, [0, 1]);
        assert_eq!(pack.source_offsets, [0, 2, 2]);
        assert!(pack.is_asserted(0));
        assert!(!pack.is_asserted(1));
    }

    #[test]
    fn v4_validation_rejects_invalid_index_permutations() {
        use matching_kernel::IndexCheck;
        let pack = fixture();
        assert!(matches!(pack.index_integrity(), IndexCheck::Valid));

        let mut wrong = fixture();
        wrong.spo.pop();
        assert!(matches!(wrong.index_integrity(), IndexCheck::Length));
        assert!(wrong.validate().is_err());

        let mut wrong = fixture();
        wrong.pos[0] = u32::MAX;
        assert!(matches!(wrong.index_integrity(), IndexCheck::RowId));
        assert!(wrong.validate().is_err());

        let mut wrong = fixture();
        wrong.osp[1] = wrong.osp[0];
        assert!(matches!(wrong.index_integrity(), IndexCheck::Order));
        assert!(wrong.validate().is_err());

        let mut wrong = fixture();
        wrong.spo.swap(0, 1);
        assert!(matches!(wrong.index_integrity(), IndexCheck::Order));
        assert!(wrong.validate().is_err());
    }

    #[test]
    fn v4_dictionary_kinds_preserve_rdf_positions() {
        let terms = Vec::from([r#""value""#, "<urn:p>", "_:b"].map(str::to_owned));
        let metadata = Metadata::new("no-rules-v1", true);
        let build = |quad| {
            PackV4::from_statements(
                terms.clone(),
                vec![Statement {
                    quad,
                    asserted: true,
                    sources: vec![],
                }],
                metadata.clone(),
            )
        };
        assert_eq!(std::mem::size_of::<TermKind>(), 1);
        build([2, 2, 1, 0]).unwrap().validate().unwrap();
        build([DEFAULT_GRAPH, 2, 1, 0]).unwrap().validate().unwrap();
        for (quad, error) in [
            ([0, 2, 1, 0], "RDF graph must be an IRI or blank node"),
            (
                [DEFAULT_GRAPH, 0, 1, 0],
                "RDF subject must be an IRI or blank node",
            ),
            ([DEFAULT_GRAPH, 2, 2, 0], "RDF predicate must be an IRI"),
        ] {
            assert_eq!(build(quad).err().unwrap().to_string(), error);
        }
    }

    #[test]
    fn v4_rejects_noncanonical_dictionary_spelling_on_build_and_load() {
        let terms = vec![r#""a""#.into(), "<urn:p>".into(), "<urn:s>".into()];
        let records = vec![Statement {
            quad: [DEFAULT_GRAPH, 2, 1, 0],
            asserted: true,
            sources: vec![],
        }];
        let metadata = Metadata::new("no-rules-v1", true);
        let mut pack = PackV4::from_statements(terms, records.clone(), metadata.clone()).unwrap();
        pack.terms[0] = r#""\u0061""#.into();
        let err = PackV4::from_statements(pack.terms.clone(), records, metadata)
            .err()
            .expect("noncanonical dictionary rejected");
        assert_eq!(err.to_string(), "noncanonical Pack v4 RDF term spelling");
        // Saving supplies the standard metadata envelope so the reader test
        // reaches the same dictionary gate instead of failing a header check.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("noncanonical.pack");
        pack.save(&path).unwrap();
        let err = PackV4::load(&path)
            .err()
            .expect("noncanonical dictionary rejected");
        assert_eq!(err.to_string(), "noncanonical Pack v4 RDF term spelling");
    }

    #[test]
    fn v4_roundtrip_preserves_graphs_assertions_provenance_and_union() {
        let pack = fixture();
        assert_eq!(pack.quad_count(), 2);
        assert_eq!(pack.sources(0), Some(&[0][..]));
        assert_eq!(pack.sources(1), Some(&[0][..]));
        assert_eq!(
            pack.union_triples(None, None, None, View::Closure).count(),
            1
        );
        assert_eq!(
            pack.union_triples(None, None, None, View::Asserted).count(),
            1
        );
        assert_eq!(
            pack.union_triples(None, None, None, View::Inferred).count(),
            0
        );
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("graph.pack");
        pack.save(&path).unwrap();
        let restored = PackV4::load(&path).unwrap();
        assert_eq!(restored.metadata(), pack.metadata());
        assert_eq!(restored.quad_count(), 2);
        assert_eq!(
            restored
                .matching(None, None, None, Some(DEFAULT_GRAPH), View::Closure)
                .count(),
            1
        );
        assert_eq!(
            restored
                .matching(None, None, None, Some(0), View::Closure)
                .count(),
            1
        );
        assert_eq!(
            restored
                .union_triples(None, None, None, View::Closure)
                .collect::<Vec<_>>(),
            pack.union_triples(None, None, None, View::Closure)
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn v4_spo_reads_remain_ordered_for_single_and_multiple_graphs() {
        for graphs in [[DEFAULT_GRAPH, DEFAULT_GRAPH], [1, 1], [1, DEFAULT_GRAPH]] {
            let terms = ["<urn:a>", "<urn:g>", "<urn:o>", "<urn:p>", "<urn:z>"]
                .map(str::to_owned)
                .to_vec();
            let facts = vec![
                Statement {
                    quad: [graphs[0], 4, 3, 2],
                    asserted: true,
                    sources: vec![],
                },
                Statement {
                    quad: [graphs[1], 0, 3, 2],
                    asserted: true,
                    sources: vec![],
                },
            ];
            let pack =
                PackV4::from_statements(terms, facts, Metadata::new("no-rules-v1", true)).unwrap();
            let subjects: Vec<_> = pack
                .matching(None, None, None, None, View::Asserted)
                .map(|(_, quad)| pack.term(quad[1]).unwrap())
                .collect();
            assert_eq!(subjects, ["<urn:a>", "<urn:z>"]);
            assert_eq!(
                pack.matching(Some(0), Some(3), Some(2), Some(graphs[1]), View::Asserted)
                    .count(),
                1
            );
        }
    }

    #[test]
    fn v4_detects_corrupt_snapshot() {
        let pack = fixture();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("bad.pack");
        pack.save(&path).unwrap();
        let mut bytes = fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&path, bytes).unwrap();
        assert!(PackV4::load(&path).is_err());
    }

    #[test]
    fn v4_rejects_checksums_with_impossible_section_lengths() {
        let pack = fixture();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("adversarial.pack");
        pack.save(&path).unwrap();
        let mut bytes = fs::read(&path).unwrap();
        // A new valid checksum is not enough to trust attacker-chosen counts.
        bytes[HEADER_BYTES..HEADER_BYTES + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        let digest = Sha256::digest(&bytes[HEADER_BYTES..]);
        bytes[20..HEADER_BYTES].copy_from_slice(digest.as_slice());
        fs::write(&path, bytes).unwrap();
        assert!(PackV4::load(&path).is_err());
    }

    #[test]
    fn v4_rejects_unfinished_inference() {
        let terms = vec!["<urn:o>".into(), "<urn:p>".into(), "<urn:s>".into()];
        assert!(
            PackV4::from_statements(
                terms,
                vec![Statement {
                    quad: [DEFAULT_GRAPH, 2, 1, 0],
                    asserted: false,
                    sources: vec![]
                }],
                Metadata::new("datalog-v1", false)
            )
            .is_err()
        );
    }

    #[test]
    fn index_selector_prefers_longest_bound_prefix_for_joins() {
        let pack = fixture();
        let selected = |subject, predicate, object| {
            pack.matching(subject, predicate, object, None, View::Closure)
                .permutation
                .as_ptr()
        };
        assert_eq!(selected(Some(3), Some(2), None), pack.spo.as_ptr());
        assert_eq!(selected(Some(3), None, Some(1)), pack.osp.as_ptr());
        assert_eq!(selected(None, Some(2), Some(1)), pack.pos.as_ptr());
        assert_eq!(selected(Some(3), None, None), pack.spo.as_ptr());
        assert_eq!(selected(None, Some(2), None), pack.pos.as_ptr());
        assert_eq!(selected(None, None, Some(1)), pack.osp.as_ptr());
        assert_eq!(selected(None, None, None), pack.spo.as_ptr());
    }

    #[test]
    fn v4_indexed_lookup_and_union_preserve_independent_graphs() {
        let pack = fixture();
        assert_eq!(
            pack.matching(Some(3), Some(2), Some(1), None, View::Closure)
                .count(),
            2
        );
        assert_eq!(
            pack.matching(Some(3), Some(2), Some(1), None, View::Asserted)
                .count(),
            2
        );
        assert_eq!(
            pack.matching(Some(3), Some(2), Some(1), None, View::Inferred)
                .count(),
            0
        );
        assert_eq!(
            pack.union_triples(Some(3), Some(2), Some(1), View::Closure)
                .count(),
            1
        );
    }
}
