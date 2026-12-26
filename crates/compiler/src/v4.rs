//! Explicit RDF compilation into the immutable in-memory Pack v4.
//!
//! This entry point has no rule materialization. It is deliberately restricted
//! to the no-rules profile until the Full rule semantics are migrated, so an
//! incomplete reasoned snapshot is never silently published as a complete one.
#[path = "v4/blank_scope.rs"]
mod blank_scope;
#[path = "v4/frozen_input.rs"]
mod frozen_input;
mod recent;
pub(crate) mod reuse;
mod source_ids;
#[path = "v4/term_remap.rs"]
pub(crate) mod term_remap;
mod word_order;

use anyhow::{Context, Result, ensure};
use indexmap::IndexMap;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Document, Metadata, PackV4, Quad, Statement};
use oxrdf::{BlankNode, GraphName, NamedNode, NamedOrBlankNode, Term, TermRef};
use oxrdfio::{RdfFormat, RdfParser};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use source_ids::Local;
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, HashMap, binary_heap::PeekMut};
use std::fs;
use std::io::{self, Read};
use std::path::PathBuf;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    pub path: PathBuf,
    pub document_id: String,
    pub format: String,
    pub expected_sha256: String,
    #[serde(default)]
    pub base_iri: Option<String>,
}

#[path = "v4_projection.rs"]
mod projection;
pub use projection::{
    ProjectionDocument, ProjectionStatement, SourceProjection, SourceSelection, SourceTerm,
};

/// Normalized asserted facts; provenance stays compact until final Pack assembly.
pub(crate) struct CompiledSources {
    pub terms: Vec<String>,
    pub quads: Vec<Quad>,
    // Empty offsets mean exactly one document ID per row, as emitted by parsing.
    pub source_offsets: Vec<u64>,
    pub source_ids: Vec<u32>,
    pub metadata: Metadata,
    pub kind: Vec<u8>,
}

impl CompiledSources {
    pub(crate) fn into_pack(self) -> Result<PackV4> {
        let rows = source_statements(self.quads, self.source_offsets, self.source_ids, 0)?;
        PackV4::from_sorted_statements(self.terms, rows.sorted(), self.metadata)
    }

    pub(crate) fn into_pack_checked(self, check: PrepareCheck<'_>) -> Result<PackV4> {
        let rows = source_statements_checked(
            self.quads,
            self.source_offsets,
            self.source_ids,
            Vec::new(),
            check,
        )?;
        PackV4::from_sorted_statements_checked(self.terms, rows, self.metadata, check)
    }
}

// Keep only the original occurrence index alongside the sort key. Even grouped
// provenance stays in flat columns until the compactor requests the next row.
pub(crate) struct SourceRows {
    order: Vec<(Quad, u32)>,
    offsets: Vec<u64>,
    ids: Vec<u32>,
}

pub(crate) fn source_statements(
    quads: Vec<Quad>,
    offsets: Vec<u64>,
    ids: Vec<u32>,
    additional: usize,
) -> Result<SourceRows> {
    let count = source_row_count(quads.len(), additional)?;
    let mut order = Vec::with_capacity(count);
    order.extend(
        quads
            .into_iter()
            .enumerate()
            .map(|(row, quad)| (quad, row as u32)),
    );
    Ok(SourceRows {
        order,
        offsets,
        ids,
    })
}

fn source_row_count(asserted: usize, additional: usize) -> Result<usize> {
    let count = asserted
        .checked_add(additional)
        .context("Pack v4 row count overflow")?;
    ensure!(count < u32::MAX as usize, "Pack v4 row ID space exhausted");
    Ok(count)
}

fn source_statement(quad: Quad, row: u32, offsets: &[u64], ids: &[u32]) -> Statement {
    if row == u32::MAX {
        return Statement {
            quad,
            asserted: false,
            sources: vec![],
        };
    }
    let (start, end) = source_ids::interval(offsets, row as usize);
    Statement {
        quad,
        asserted: true,
        sources: ids[start..end].to_vec(),
    }
}

const SOURCE_SORT_ROWS: usize = 8192;

// Release the original buffers as their tails move into runs. At most
// three quarters of each original buffer can be relocated by the cuts.
fn trim_sort_input(quads: &mut Vec<Quad>, original: usize, previous: usize) {
    let len = quads.len();
    if (previous > original / 2 && len <= original / 2)
        || (previous > original / 4 && len <= original / 4)
        || (previous > 0 && len == 0)
    {
        quads.shrink_to_fit();
    }
}

pub(crate) fn source_statements_checked(
    quads: Vec<Quad>,
    offsets: Vec<u64>,
    ids: Vec<u32>,
    inferred: Vec<Quad>,
    check: PrepareCheck<'_>,
) -> Result<impl ExactSizeIterator<Item = Statement> + use<>> {
    let mut quads = quads;
    let mut inferred = inferred;
    let asserted = quads.len();
    let derived = inferred.len();
    let count = source_row_count(asserted, derived)?;
    let mut left = count;
    let mut runs = Vec::new();
    let mut heads = BinaryHeap::new();
    while left > 0 {
        check()?;
        let limit = left.min(SOURCE_SORT_ROWS);
        let mut run = Vec::with_capacity(limit);
        let end = quads.len();
        let start = end.saturating_sub(limit);
        run.extend(
            quads
                .drain(start..)
                .enumerate()
                .map(|(offset, quad)| (quad, (start + offset) as u32)),
        );
        trim_sort_input(&mut quads, asserted, end);
        let end = inferred.len();
        let start = end - (limit - run.len());
        run.extend(inferred.drain(start..).map(|quad| (quad, u32::MAX)));
        trim_sort_input(&mut inferred, derived, end);
        run.sort_unstable_by_key(|&(quad, _)| quad);
        let mut run = run.into_iter();
        let (quad, row) = run.next().expect("nonempty source run");
        heads.push(Reverse((quad, runs.len(), row)));
        runs.push(run);
        left -= limit;
    }
    check()?;
    // Keep only one key per run in the heap. Free each run as it drains;
    // the checked Pack compactor observes the request while pulling rows.
    Ok((0..count).map(move |_| {
        let mut head = heads
            .peek_mut()
            .expect("one occurrence per sorted position");
        let Reverse((quad, index, row)) = *head;
        if let Some((next, occurrence)) = runs[index].next() {
            *head = Reverse((next, index, occurrence));
        } else {
            PeekMut::pop(head);
            runs[index] = Vec::new().into_iter();
        }
        source_statement(quad, row, &offsets, &ids)
    }))
}

// Two geometric cuts bound the remaining key storage during compaction.
// A relocating allocator copies at most 3/4 of the original row count.
fn trim_order(count: usize, left: usize) -> bool {
    left == count / 2 || left == count / 4
}

impl SourceRows {
    // Only rule output may be appended. MAX cannot be an occurrence index.
    pub(crate) fn extend(&mut self, inferred: impl Iterator<Item = Statement>) {
        self.order.extend(inferred.map(|row| {
            assert!(!row.asserted && row.sources.is_empty());
            (row.quad, u32::MAX)
        }));
    }

    pub(crate) fn sorted(self) -> impl ExactSizeIterator<Item = Statement> {
        let Self {
            mut order,
            offsets,
            ids,
        } = self;
        order.par_sort_unstable_by_key(|&(quad, _)| quad);
        // Pop in the original sorted order, including ties. Keep the exact
        // remaining length visible to the Pack column builder.
        order.reverse();
        let count = order.len();
        (0..count).map(move |_| {
            let (quad, row) = order.pop().expect("one occurrence per sorted position");
            if trim_order(count, order.len()) {
                order.shrink_to_fit();
            }
            source_statement(quad, row, &offsets, &ids)
        })
    }
}

pub(crate) fn term_kind(term: &Term) -> u8 {
    match term {
        Term::NamedNode(_) => b'I',
        Term::BlankNode(_) => b'B',
        Term::Literal(_) => b'L',
        #[allow(unreachable_patterns)]
        _ => b'T',
    }
}

fn source_spelling(term: Term) -> (String, u8) {
    match term {
        Term::NamedNode(node) => {
            // OxRDF writes the IRI as-is between ASCII brackets.
            let mut iri = node.into_string();
            iri.reserve_exact(2);
            iri.insert(0, '<');
            iri.push('>');
            (iri, b'I')
        }
        Term::Literal(literal)
            if literal.datatype() == oxrdf::vocab::xsd::STRING
                && literal.value().len() <= 128
                && literal.value().bytes().all(unescaped_ascii) =>
        {
            let (mut text, _, _, _) = literal.destruct();
            text.reserve_exact(2);
            text.insert(0, '"');
            text.push('"');
            (text, b'L')
        }
        other => (other.to_string(), term_kind(&other)),
    }
}

#[inline]
fn unescaped_ascii(byte: u8) -> bool {
    byte.is_ascii() && !byte.is_ascii_control() && byte != b'"' && byte != b'\\'
}

/// Frozen parsed RDF. Not queryable; consumed by compilation after optional selection.
pub struct PreparedSources {
    parsed_sources: Vec<ParsedSource>,
}

struct ParsedSource {
    document: Document,
    terms: LocalTerms,
    quads: Vec<[u32; 4]>,
}

#[derive(Default)]
struct LocalTerms {
    // Store named terms in dense entries. IDs still span both collections.
    named: IndexMap<NamedNode, u32>,
    other: HashMap<Term, u32>,
}

// The projection keeps one compact reference per local ID.
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum LocalTermRef<'a> {
    Named(&'a NamedNode),
    Other(&'a Term),
}

impl<'a> LocalTermRef<'a> {
    fn as_term(self) -> TermRef<'a> {
        match self {
            Self::Named(name) => name.as_ref().into(),
            Self::Other(term) => term.as_ref(),
        }
    }
}

impl LocalTerms {
    fn iter(&self) -> impl Iterator<Item = (LocalTermRef<'_>, u32)> {
        self.named
            .iter()
            .map(|(name, id)| (LocalTermRef::Named(name), *id))
            .chain(
                self.other
                    .iter()
                    .map(|(term, id)| (LocalTermRef::Other(term), *id)),
            )
    }

    fn into_terms(self) -> impl Iterator<Item = (Term, u32)> {
        self.named
            .into_iter()
            .map(|(name, id)| (Term::NamedNode(name), id))
            .chain(self.other)
    }
}

impl Local<Term> for LocalTerms {
    fn len(&self) -> usize {
        self.named.len() + self.other.len()
    }
    fn get(&self, text: &Term) -> Option<u32> {
        match text {
            Term::NamedNode(name) => self.named.get(name).copied(),
            other => self.other.get(other).copied(),
        }
    }
    fn get_or_insert(&mut self, text: Term, id: u32) -> u32 {
        match text {
            Term::NamedNode(name) => *self.named.entry(name).or_insert(id),
            other => *self.other.entry(other).or_insert(id),
        }
    }
}

fn intern(terms: &mut LocalTerms, term: Term) -> Result<u32> {
    source_ids::intern(terms, term).context("Pack v4 term ID space exhausted")
}

pub(crate) type PrepareCheck<'a> = &'a (dyn Fn() -> Result<()> + Sync);

const SNAPSHOT_READ_BYTES: usize = 64 * 1024;
const PARSE_CHECK_ROWS: usize = 256;

fn read_snapshot(mut file: impl Read, check: PrepareCheck<'_>) -> Result<(Vec<u8>, String)> {
    let mut bytes = Vec::new();
    let mut hash = Sha256::new();
    let mut chunk = [0; SNAPSHOT_READ_BYTES];
    loop {
        check()?;
        let count = match file.read(&mut chunk) {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            other => other?,
        };
        if count == 0 {
            break;
        }
        let read = &chunk[..count];
        hash.update(read);
        bytes.extend_from_slice(read);
    }
    Ok((bytes, format!("{:x}", hash.finalize())))
}

fn parse_source(source: &Source, document: usize) -> Result<ParsedSource> {
    parse_source_with::<false>(source, document, &|| Ok(()))
}

fn parse_source_with<const CHECKED: bool>(
    source: &Source,
    document: usize,
    check: PrepareCheck<'_>,
) -> Result<ParsedSource> {
    use frozen_input::{Answer, Syntax};
    if CHECKED {
        check()?;
    }
    ensure!(
        source.expected_sha256.len() == 64
            && source
                .expected_sha256
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
        "invalid expected source SHA-256"
    );
    let metadata = fs::symlink_metadata(&source.path)
        .with_context(|| format!("source {}", source.path.display()))?;
    ensure!(
        metadata.file_type().is_file(),
        "source must be a regular non-symlink file"
    );
    let syntax = match source.format.as_str() {
        "turtle" => Syntax::Turtle,
        "ntriples" => Syntax::NTriples,
        "trig" => Syntax::TriG,
        "nquads" => Syntax::NQuads,
        _ => anyhow::bail!("unsupported RDF source format"),
    };
    // Both parser attempts use the same observed bytes. In particular a
    // fallback must not reopen the path and use a different snapshot.
    let context = SourceContext {
        source,
        document,
        check,
    };
    let read_context = || format!("read RDF document {}", source.document_id);
    let answer = if CHECKED {
        let file = fs::File::open(&source.path).with_context(read_context)?;
        let (bytes, observed) = read_snapshot(file, check).with_context(read_context)?;
        frozen_input::verify_observed::<_, _, _, _, _, OxRdfInput<CHECKED>>(
            &context,
            &bytes,
            syntax,
            source.base_iri.clone(),
            &observed,
            &source.expected_sha256,
        )
    } else {
        let bytes = fs::read(&source.path).with_context(read_context)?;
        verify_plain_snapshot(source, &context, &bytes, syntax)
    };
    match answer {
        Answer::Accepted(parsed) => Ok(parsed),
        Answer::DigestMismatch => {
            anyhow::bail!("RDF source SHA-256 mismatch: {}", source.document_id)
        }
        Answer::Failed(error) => Err(error),
    }
}

fn verify_plain_snapshot(
    source: &Source,
    context: &SourceContext<'_>,
    bytes: &[u8],
    syntax: frozen_input::Syntax,
) -> frozen_input::Answer<ParsedSource, anyhow::Error> {
    frozen_input::verify::<_, _, _, _, _, OxRdfInput<false>>(
        context,
        bytes,
        syntax,
        source.base_iri.clone(),
        &source.expected_sha256,
    )
}

struct SourceContext<'a> {
    source: &'a Source,
    document: usize,
    check: PrepareCheck<'a>,
}

struct OxRdfInput<const CHECKED: bool>;

impl<const CHECKED: bool>
    frozen_input::Decoder<SourceContext<'_>, String, String, ParsedSource, anyhow::Error>
    for OxRdfInput<CHECKED>
{
    fn digest(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    fn same_digest(actual: &String, expected: &String) -> bool {
        actual == expected
    }

    fn decode(
        context: &SourceContext<'_>,
        bytes: &[u8],
        syntax: frozen_input::Syntax,
        base: Option<String>,
    ) -> frozen_input::Attempt<ParsedSource, anyhow::Error> {
        use frozen_input::{Attempt, Syntax};
        let format = match syntax {
            Syntax::Turtle => RdfFormat::Turtle,
            Syntax::TriG => RdfFormat::TriG,
            Syntax::NTriples => RdfFormat::NTriples,
            Syntax::NQuads => RdfFormat::NQuads,
        };
        match parse_snapshot::<CHECKED>(
            context.source,
            context.document,
            bytes,
            format,
            base,
            context.check,
        ) {
            Ok(parsed) => Attempt::Accepted(parsed),
            Err(error)
                if matches!(
                    error.downcast_ref::<oxrdfio::RdfParseError>(),
                    Some(oxrdfio::RdfParseError::Syntax(_))
                ) =>
            {
                Attempt::SyntaxError(error)
            }
            Err(error) => Attempt::OtherError(error),
        }
    }

    fn file_base(context: &SourceContext<'_>) -> Result<String> {
        let base = url::Url::from_file_path(context.source.path.canonicalize()?)
            .map_err(|_| anyhow::anyhow!("invalid RDF source file URL"))?;
        Ok(base.into())
    }
}

/// Apply the document's existing blank-node mapping throughout an RDF
/// object. Shared by source compilation and external SHACL parsing.
#[doc(hidden)]
pub fn scope_object(mut object: Term, mut scope: impl FnMut(BlankNode) -> BlankNode) -> Term {
    // A triple term may contain a blank subject and another triple
    // in object position. Share the outer document's map at every level.
    let mut cursor = &mut object;
    while let Term::Triple(triple) = cursor {
        if let NamedOrBlankNode::BlankNode(blank) = &mut triple.subject {
            *blank = scope(blank.clone());
        }
        cursor = &mut triple.object;
    }
    if let Term::BlankNode(blank) = cursor {
        *blank = scope(blank.clone());
    }
    object
}

fn parse_snapshot<const CHECKED: bool>(
    source: &Source,
    document: usize,
    bytes: &[u8],
    format: RdfFormat,
    base: Option<String>,
    check: PrepareCheck<'_>,
) -> Result<ParsedSource> {
    let mut terms = LocalTerms::default();
    let mut quads = Vec::new();
    let mut parser = RdfParser::from_format(format);
    if let Some(base) = &base {
        parser = parser.with_base_iri(base)?;
    }
    let mut blanks = HashMap::<BlankNode, BlankNode>::new();
    let mut scope = |blank: BlankNode| {
        let next = blanks.len();
        let scoped = blanks.entry(blank).or_insert_with(|| {
            let bytes = blank_scope::label(document, next);
            let label = String::from_utf8(bytes).expect("generated blank-node label is ASCII");
            BlankNode::new_unchecked(label)
        });
        scoped.clone()
    };
    let mut subjects = recent::Recent::new();
    let mut predicates = recent::Recent::new();
    let mut parser = parser.for_slice(bytes);
    loop {
        if CHECKED && quads.len().is_multiple_of(PARSE_CHECK_ROWS) {
            check()?;
        }
        let Some(quad) = parser.next() else {
            break;
        };
        let quad = quad
            .map_err(oxrdfio::RdfParseError::Syntax)
            .with_context(|| format!("parse RDF document {}", source.document_id))?;
        let graph = match quad.graph_name {
            GraphName::DefaultGraph => None,
            GraphName::NamedNode(name) => Some(Term::NamedNode(name)),
            GraphName::BlankNode(blank) => Some(Term::BlankNode(scope(blank))),
        };
        let subject = match quad.subject {
            NamedOrBlankNode::NamedNode(name) => Term::NamedNode(name),
            NamedOrBlankNode::BlankNode(blank) => Term::BlankNode(scope(blank)),
        };
        let predicate = Term::NamedNode(quad.predicate);
        let object = scope_object(quad.object, &mut scope);
        quads.push([
            graph
                .map(|value| intern(&mut terms, value))
                .transpose()?
                .unwrap_or(DEFAULT_GRAPH),
            subjects.resolve(&mut terms, subject)?,
            predicates.resolve(&mut terms, predicate)?,
            intern(&mut terms, object)?,
        ]);
    }
    Ok(ParsedSource {
        document: Document {
            document_id: source.document_id.clone(),
            sha256: source.expected_sha256.clone(),
            format: source.format.clone(),
            base_iri: base,
        },
        terms,
        quads,
    })
}

/// Parse and verify each original source once, preserving document order and scope.
pub fn prepare_sources(sources: &[Source]) -> Result<PreparedSources> {
    prepare_sources_with::<false>(sources, &|| Ok(()))
}

/// Observe the caller's stop condition during source snapshot and RDF parsing.
#[doc(hidden)]
pub fn prepare_sources_checked(
    sources: &[Source],
    check: PrepareCheck<'_>,
) -> Result<PreparedSources> {
    prepare_sources_with::<true>(sources, check)
}

fn prepare_sources_with<const CHECKED: bool>(
    sources: &[Source],
    check: PrepareCheck<'_>,
) -> Result<PreparedSources> {
    if CHECKED {
        check()?;
    }
    ensure!(!sources.is_empty(), "no RDF sources supplied");
    let parsed_sources = parse_sources::<CHECKED>(sources, 0, BTreeSet::new(), check)?;
    if CHECKED {
        check()?;
    }
    Ok(PreparedSources { parsed_sources })
}

fn parse_sources<'a, const CHECKED: bool>(
    sources: &'a [Source],
    offset: usize,
    mut seen: BTreeSet<&'a str>,
    check: PrepareCheck<'_>,
) -> Result<Vec<ParsedSource>> {
    ensure!(
        offset
            .checked_add(sources.len())
            .is_some_and(|count| count < u32::MAX as usize),
        "Pack v4 document ID space exhausted"
    );
    let mut scan = Ok(());
    let source_count = sources
        .iter()
        .enumerate()
        .take_while(|(index, source)| {
            if CHECKED && index.is_multiple_of(PARSE_CHECK_ROWS) {
                scan = check();
                if scan.is_err() {
                    return false;
                }
            }
            !source.document_id.is_empty() && seen.insert(source.document_id.as_str())
        })
        .count();
    scan?;
    let parsed = if source_count == 0 {
        Vec::new()
    } else if source_count == 1 {
        let document =
            parse_source_with::<CHECKED>(&sources[0], blank_scope::source_number(offset, 0), check);
        vec![document]
    } else {
        sources[..source_count]
            .par_iter()
            .enumerate()
            .map(|(document, source)| {
                parse_source_with::<CHECKED>(
                    source,
                    blank_scope::source_number(offset, document),
                    check,
                )
            })
            .collect::<Vec<_>>()
    };
    // Preserve Source-order errors even when documents finish out of order.
    let parsed_sources = parsed.into_iter().collect::<Result<Vec<_>>>()?;
    ensure!(
        source_count == sources.len(),
        "duplicate or empty source document ID"
    );
    Ok(parsed_sources)
}

/// Start of a synchronous build phase. Only a successful return publishes a Pack.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuildPhase {
    Normalize,
    Materialize,
    Pack,
}

impl PreparedSources {
    /// Consume the verified snapshot, parsing only the additional sources.
    pub fn compile(self, additional_sources: &[Source]) -> Result<PackV4> {
        self.normalize(additional_sources)?.into_pack()
    }

    /// Materialize normalized source facts without constructing an intermediate Pack.
    pub fn build(
        self,
        additional_sources: &[Source],
        profile: &str,
        rules: &[crate::v4_materialize::Rule],
    ) -> Result<(PackV4, crate::v4_materialize::Materialization)> {
        self.build_observed(additional_sources, profile, rules, |_| {})
    }

    /// Observe normalization, rule evaluation and Pack construction on this call only.
    pub fn build_observed(
        self,
        additional_sources: &[Source],
        profile: &str,
        rules: &[crate::v4_materialize::Rule],
        mut start: impl FnMut(BuildPhase),
    ) -> Result<(PackV4, crate::v4_materialize::Materialization)> {
        start(BuildPhase::Normalize);
        let input = self.normalize(additional_sources)?;
        start(BuildPhase::Materialize);
        crate::v4_materialize::materialize_compiled(input, profile, rules, &mut start)
    }

    /// Finish a frozen snapshot under the caller's existing request budget.
    #[doc(hidden)]
    pub fn build_checked(
        mut self,
        additional_sources: &[Source],
        profile: &str,
        rules: &[crate::v4_materialize::Rule],
        check: PrepareCheck<'_>,
    ) -> Result<(PackV4, crate::v4_materialize::Materialization)> {
        check()?;
        self.append_sources::<true>(additional_sources, check)?;
        let input = compile_parsed_with::<true>(self.parsed_sources, check)?;
        check()?;
        crate::v4_materialize::materialize_compiled_checked(input, profile, rules, check)
    }

    fn normalize(mut self, additional_sources: &[Source]) -> Result<CompiledSources> {
        self.append_sources::<false>(additional_sources, &|| Ok(()))?;
        compile_parsed(self.parsed_sources)
    }

    fn append_sources<const CHECKED: bool>(
        &mut self,
        additional_sources: &[Source],
        check: PrepareCheck<'_>,
    ) -> Result<()> {
        if additional_sources.is_empty() {
            return Ok(());
        }
        let seen = self
            .parsed_sources
            .iter()
            .map(|source| source.document.document_id.as_str())
            .collect();
        let additional =
            parse_sources::<CHECKED>(additional_sources, self.parsed_sources.len(), seen, check)?;
        self.parsed_sources.extend(additional);
        Ok(())
    }
}

pub fn compile_sources(sources: &[Source]) -> Result<PackV4> {
    prepare_sources(sources)?.compile(&[])
}

struct Dictionary {
    vocabulary: Vec<String>,
    kind: Vec<u8>,
    mappings: Vec<Vec<u32>>,
}

impl source_ids::Table<String> for Dictionary {
    fn last_is(&self, text: &String) -> bool {
        self.vocabulary.last() == Some(text)
    }
    fn append(&mut self, text: String, tag: u8) {
        self.vocabulary.push(text);
        self.kind.push(tag);
    }
    fn write(&mut self, document: usize, local: u32, id: u32) {
        self.mappings[document][local as usize] = id;
    }
}

struct Facts {
    quads: Vec<Quad>,
    source_ids: Vec<u32>,
}

impl source_ids::Columns<Quad> for Facts {
    fn repeat(&mut self, document: u32, count: usize) {
        self.source_ids.extend(std::iter::repeat_n(document, count));
    }
    fn extend(&mut self, rows: Vec<Quad>) {
        self.quads.extend(rows);
    }
}

const NORMALIZE_CHECK_ROWS: usize = 256;

fn compile_parsed(parsed_sources: Vec<ParsedSource>) -> Result<CompiledSources> {
    compile_parsed_with::<false>(parsed_sources, &|| Ok(()))
}

fn reserve_source_words(
    words: &mut Vec<source_ids::Word<String>>,
    document_count: usize,
    term_count: usize,
) {
    if document_count == 1 {
        // Keep incremental growth if the allocator cannot reserve this early.
        let _ = words.try_reserve_exact(term_count);
    }
}

fn compile_parsed_with<const CHECKED: bool>(
    mut parsed_sources: Vec<ParsedSource>,
    check: PrepareCheck<'_>,
) -> Result<CompiledSources> {
    let mut mappings = Vec::with_capacity(parsed_sources.len());
    let mut words = Vec::new();
    let document_count = parsed_sources.len();
    for (document, parsed) in parsed_sources.iter_mut().enumerate() {
        if CHECKED {
            check()?;
        }
        let terms = std::mem::take(&mut parsed.terms);
        reserve_source_words(&mut words, document_count, terms.len());
        mappings.push(vec![DEFAULT_GRAPH; terms.len()]);
        for (index, (term, local)) in terms.into_terms().enumerate() {
            if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) {
                check()?;
            }
            let (text, tag) = source_spelling(term);
            words.push(source_ids::Word {
                text,
                document,
                local,
                tag,
            });
        }
    }
    if CHECKED {
        check()?;
    }
    let table = Dictionary {
        vocabulary: Vec::new(),
        kind: Vec::new(),
        mappings,
    };
    let Dictionary {
        vocabulary,
        kind,
        mappings,
    } = if CHECKED {
        word_order::allocate(words, table, check)?
    } else {
        words.par_sort_unstable_by(|left, right| left.text.cmp(&right.text));
        source_ids::allocate(words.into_iter(), table)
    }
    .context("Pack v4 term ID space exhausted")?;
    if CHECKED {
        check()?;
    }
    let mut meta = Metadata::new("no-rules-v1", true);
    meta.documents = parsed_sources
        .iter()
        .map(|parsed| parsed.document.clone())
        .collect();
    let remap = |(document, mut parsed): (usize, ParsedSource)| -> Result<_> {
        let document_id = u32::try_from(document)?;
        let mapping = &mappings[document];
        for (index, quad) in parsed.quads.iter_mut().enumerate() {
            if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) {
                check()?;
            }
            *quad = term_remap::remap_quad(*quad, mapping, DEFAULT_GRAPH);
        }
        Ok((parsed.quads, document_id))
    };
    let remapped = if parsed_sources.len() == 1 {
        parsed_sources
            .into_iter()
            .enumerate()
            .map(remap)
            .collect::<Vec<Result<_>>>()
    } else {
        parsed_sources
            .into_par_iter()
            .enumerate()
            .map(remap)
            .collect::<Vec<Result<_>>>()
    };
    let remapped = remapped.into_iter().collect::<Result<Vec<_>>>()?;
    if CHECKED {
        check()?;
    }
    let count = remapped
        .iter()
        .try_fold(0usize, |total, (quads, _)| total.checked_add(quads.len()))
        .context("Pack v4 row count overflow")?;
    ensure!(count < u32::MAX as usize, "Pack v4 row ID space exhausted");
    let Facts { quads, source_ids } = source_ids::flatten(
        remapped.into_iter(),
        Facts {
            quads: Vec::with_capacity(count),
            source_ids: Vec::with_capacity(count),
        },
    );
    // These identities describe this specific Pack v4 source/recipe contract.
    // They do not pretend to be the existing Full manifest's digest formula.
    let serialized = serde_json::to_vec(&meta.documents)?;
    meta.source_tree_digest = format!("{:x}", Sha256::digest(&serialized));
    meta.semantic_fingerprint = format!(
        "{:x}",
        Sha256::digest(format!("pack-v4:no-rules-v1:{}", meta.source_tree_digest).as_bytes())
    );
    Ok(CompiledSources {
        terms: vocabulary,
        quads,
        source_offsets: Vec::new(),
        source_ids,
        metadata: meta,
        kind,
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn word_reservation_is_only_for_one_document() {
        let mut words = Vec::new();
        super::reserve_source_words(&mut words, 0, 17);
        super::reserve_source_words(&mut words, 2, 17);
        assert_eq!(words.capacity(), 0);
        super::reserve_source_words(&mut words, 1, 0);
        super::reserve_source_words(&mut words, 1, usize::MAX);
        assert_eq!(words.capacity(), 0);
        super::reserve_source_words(&mut words, 1, 17);
        assert!(words.capacity() >= 17);
        assert!(words.is_empty());
    }

    #[test]
    fn split_local_terms_keep_one_id_sequence_and_typed_keys() {
        use super::*;
        use oxrdf::{Literal, Triple};

        let iri = NamedNode::new("urn:same").unwrap();
        let literal = Literal::new_simple_literal("urn:same");
        let blank = BlankNode::new("local").unwrap();
        let triple = Triple::new(iri.clone(), iri.clone(), literal.clone());
        let expected: [Term; 4] = [iri.into(), literal.into(), blank.into(), triple.into()];
        let mut terms = LocalTerms::default();
        for (id, term) in expected.iter().enumerate() {
            assert_eq!(intern(&mut terms, term.clone()).unwrap(), id as u32);
            assert_eq!(terms.len(), id + 1);
        }
        for (id, term) in expected.iter().enumerate().rev() {
            assert_eq!(terms.get(term), Some(id as u32));
            assert_eq!(intern(&mut terms, term.clone()).unwrap(), id as u32);
        }
        let mut entries: Vec<_> = terms.into_terms().collect();
        entries.sort_unstable_by_key(|(_, id)| *id);
        assert!(entries.into_iter().map(|(term, _)| term).eq(expected));
    }

    #[test]
    fn source_spelling_matches_the_canonical_codec_and_kind() {
        use super::*;
        use oxrdf::{Literal, NamedNode, Triple};

        let subject = NamedNode::new("urn:example:café/%2F").unwrap();
        let predicate = NamedNode::new("urn:example:p").unwrap();
        let blank = BlankNode::new("scope123").unwrap();
        let literal = Literal::new_language_tagged_literal("line\n\"quoted\" ☃", "en").unwrap();
        let quoted = Triple::new(subject.clone(), predicate, literal.clone());
        for term in [
            Term::from(subject),
            Term::from(blank),
            Term::from(literal),
            Term::from(quoted),
        ] {
            let display = term.to_string();
            let kind = term_kind(&term);
            assert_eq!(source_spelling(term), (display, kind));
        }
    }

    #[test]
    fn ascii_literal_spelling_matches_oxrdf_at_codec_boundaries() {
        use super::*;
        use oxrdf::{BaseDirection, Literal, vocab::xsd};

        let verify = |literal: Literal| {
            let expected = literal.to_string();
            assert_eq!(source_spelling(literal.into()), (expected, b'L'));
        };
        for byte in 0..=127 {
            verify(Literal::new_simple_literal(format!(
                "a{}z",
                char::from(byte)
            )));
        }
        for value in [
            String::new(),
            "x".repeat(128),
            "x".repeat(129),
            "é𐐷\u{fffe}\u{ffff}".into(),
        ] {
            verify(Literal::new_simple_literal(value));
        }
        verify(Literal::new_typed_literal("one", xsd::STRING));
        verify(Literal::new_typed_literal("001", xsd::INTEGER));
        verify(Literal::new_language_tagged_literal("text", "en").unwrap());
        verify(
            Literal::new_directional_language_tagged_literal("text", "en", BaseDirection::Rtl)
                .unwrap(),
        );
    }

    #[test]
    fn checked_source_sort_merges_runs_without_losing_occurrences() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let quads: Vec<Quad> = (0..8191)
            .rev()
            .map(|i| [if i % 3 == 0 { 12 } else { DEFAULT_GRAPH }, i % 19, 1, 0])
            .collect();
        let inferred = vec![quads[0], quads[1]];
        let offsets: Vec<_> = (0..=8191).map(|row| row * 2).collect();
        let ids: Vec<_> = (0..16_382).collect();
        let mut expected: Vec<_> = quads
            .iter()
            .enumerate()
            .map(|(i, &q)| (q, true, vec![i as u32 * 2, i as u32 * 2 + 1]))
            .chain(inferred.iter().map(|&q| (q, false, vec![])))
            .collect();
        expected.sort();
        let checks = AtomicUsize::new(0);
        let rows = source_statements_checked(quads, offsets, ids, inferred, &|| {
            checks.fetch_add(1, Relaxed);
            Ok(())
        })
        .unwrap();
        assert_eq!(checks.load(Relaxed), 3);
        assert_eq!(rows.len(), 8193);
        let mut actual: Vec<_> = rows.map(|r| (r.quad, r.asserted, r.sources)).collect();
        assert!(actual.windows(2).all(|rows| rows[0].0 <= rows[1].0));
        actual.sort();
        assert_eq!(actual, expected);
    }

    #[test]
    fn checked_source_sort_returns_no_iterator_when_a_check_stops() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let quads = vec![[DEFAULT_GRAPH, 0, 1, 2]; 8193];
        for stop in [0, 1, 2] {
            let checks = AtomicUsize::new(0);
            let stopped = source_statements_checked(quads.clone(), vec![], vec![], vec![], &|| {
                ensure!(checks.fetch_add(1, Relaxed) < stop, "source sort stopped");
                Ok(())
            });
            assert_eq!(stopped.err().unwrap().to_string(), "source sort stopped");
            assert_eq!(checks.load(Relaxed), stop + 1);
        }
    }

    #[test]
    fn checked_normalization_stops_before_remapping_the_next_window() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let doc = ParsedSource {
            document: Document {
                document_id: "rows".into(),
                sha256: String::new(),
                format: "ntriples".into(),
                base_iri: None,
            },
            terms: LocalTerms {
                named: IndexMap::from([(NamedNode::new("urn:t").unwrap(), 0)]),
                other: HashMap::new(),
            },
            quads: (0..257)
                .map(|i| [DEFAULT_GRAPH, u32::from(i == 256), 0, 0])
                .collect(),
        };
        let checks = AtomicUsize::new(0);
        // The short dictionary checks before and after sorting. Allow those
        // checks and the first remap window before stopping on the next one.
        let checks_before_second_remap_window = 7;
        let stopped = compile_parsed_with::<true>(vec![doc], &|| {
            ensure!(
                checks.fetch_add(1, Relaxed) < checks_before_second_remap_window,
                "remap window stopped"
            );
            Ok(())
        });
        assert_eq!(stopped.err().unwrap().to_string(), "remap window stopped");
        assert_eq!(checks.load(Relaxed), checks_before_second_remap_window + 1);
    }

    #[test]
    fn checked_snapshot_hashes_copies_and_stops_before_the_next_read() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let bytes = vec![b'z'; 2 * 65536 + 7];
        let (snapshot, digest) = read_snapshot(bytes.as_slice(), &|| Ok(())).unwrap();
        assert_eq!(snapshot, bytes);
        assert_eq!(digest, format!("{:x}", Sha256::digest(&bytes)));

        let mut input = bytes.as_slice();
        let checks = AtomicUsize::new(0);
        let result = read_snapshot(&mut input, &|| {
            ensure!(checks.fetch_add(1, Relaxed) == 0, "read stopped");
            Ok(())
        });
        assert_eq!(result.unwrap_err().to_string(), "read stopped");
        assert_eq!(input, &bytes[65536..]);
    }

    #[test]
    fn checked_parser_stops_before_a_late_syntax_error() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let mut text = "<urn:s> <urn:p> <urn:o> .\n".repeat(256);
        text.push_str("invalid Turtle");
        let input = Source {
            path: "unopened.ttl".into(),
            document_id: "late-syntax".into(),
            format: "turtle".into(),
            expected_sha256: format!("{:x}", Sha256::digest(text.as_bytes())),
            base_iri: None,
        };
        let checks = AtomicUsize::new(0);
        let parsed =
            parse_snapshot::<true>(&input, 0, text.as_bytes(), RdfFormat::Turtle, None, &|| {
                ensure!(checks.fetch_add(1, Relaxed) == 0, "parser stopped");
                Ok(())
            });
        assert_eq!(parsed.err().unwrap().to_string(), "parser stopped");
        assert_eq!(checks.load(Relaxed), 2);
    }

    #[test]
    fn checked_preparation_requires_the_final_publication_check() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let fixture = tempfile::NamedTempFile::new().unwrap();
        let text = b"<urn:s> <urn:p> <urn:o> .";
        fs::write(fixture.path(), text).unwrap();
        let input = Source {
            path: fixture.path().to_path_buf(),
            document_id: "ready".into(),
            format: "turtle".into(),
            expected_sha256: format!("{:x}", Sha256::digest(text)),
            base_iri: None,
        };
        let checks = AtomicUsize::new(0);
        let result = prepare_sources_checked(&[input], &|| {
            ensure!(checks.fetch_add(1, Relaxed) < 6, "final stop");
            Ok(())
        });
        assert_eq!(result.err().unwrap().to_string(), "final stop");
        assert_eq!(checks.load(Relaxed), 7);
    }

    use super::*;
    use ontokiln_pack::v4::View;
    use std::{fs::File, io::Write};

    fn file(dir: &std::path::Path, name: &str, body: &str, format: &str) -> Source {
        let path = dir.join(name);
        let mut stream = File::create(&path).unwrap();
        stream.write_all(body.as_bytes()).unwrap();
        Source {
            path,
            document_id: name.into(),
            format: format.into(),
            expected_sha256: format!("{:x}", Sha256::digest(body.as_bytes())),
            base_iri: None,
        }
    }

    #[test]
    fn recent_iris_preserve_local_ids_in_each_graph_and_document() {
        let dir = tempfile::tempdir().unwrap();
        let a = file(
            dir.path(),
            "a.nq",
            concat!(
                "<urn:ab> <urn:pp> <urn:o> <urn:g> .\n",
                "<urn:a> <urn:p> <urn:ab> .\n",
                "<urn:b> <urn:q> <urn:a> <urn:g> .\n",
                "<urn:b> <urn:q> <urn:a> <urn:h> .\n",
                "_:b <urn:q> _:b .\n",
                "<urn:b> <urn:q> <urn:q> .\n",
            ),
            "nquads",
        );
        let b = file(
            dir.path(),
            "b.nt",
            "<urn:b> <urn:q> <urn:b> .\n",
            "ntriples",
        );
        let parsed = prepare_sources(&[a, b]).unwrap().parsed_sources;
        let g = DEFAULT_GRAPH;
        // Independent first-occurrence numbering, graph before subject.
        assert_eq!(
            parsed[0].quads,
            [
                [0, 1, 2, 3],
                [g, 4, 5, 1],
                [0, 6, 7, 4],
                [8, 6, 7, 4],
                [g, 9, 7, 9],
                [g, 6, 7, 7],
            ]
        );
        assert_eq!(parsed[0].terms.len(), 10);
        assert_eq!(parsed[1].quads, [[g, 0, 1, 0]]);
        assert_eq!(parsed[1].terms.len(), 2);
    }

    #[test]
    fn recent_iri_boundary_and_parser_retry_start_with_fresh_ids() {
        let dir = tempfile::tempdir().unwrap();
        // A multibyte IRI of exactly 128 bytes and its 129-byte extension.
        let key = format!("urn:{}x", "界".repeat(41));
        assert_eq!(key.len(), 128);
        let body = format!(
            "<{key}> <urn:p> <{key}> .\n<{key}z> <urn:p> <{key}> .\n\
             <{key}> <urn:p> <relative> .\n"
        );
        let input = file(dir.path(), "retry.ttl", &body, "turtle");
        let parsed = parse_source(&input, 0).unwrap();
        assert!(parsed.document.base_iri.is_some());
        let g = DEFAULT_GRAPH;
        assert_eq!(parsed.quads, [[g, 0, 1, 0], [g, 2, 1, 0], [g, 0, 1, 3]]);
        assert_eq!(parsed.terms.len(), 4);
    }

    #[test]
    fn order_budget_and_sorted_occurrences() {
        assert_eq!(std::mem::size_of::<(Quad, u32)>(), 20);
        for count in 0..=257 {
            let mut slots = count;
            let mut cuts = 0;
            for left in (0..count).rev() {
                if trim_order(count, left) {
                    slots = left;
                    cuts += 1;
                }
                assert!(slots >= left && 20 * slots + 25 * (count - left) <= 33 * count);
                assert_eq!(
                    slots,
                    if 4 * left <= count {
                        count / 4
                    } else if 2 * left <= count {
                        count / 2
                    } else {
                        count
                    },
                    "cost-trim"
                );
            }
            assert!(cuts <= 2);
        }
        let a = [0, 3, 1, 2];
        let b = [0, 5, 2, 1];
        let mut input =
            source_statements(vec![b, a, b], vec![0, 2, 3, 5], vec![2, 1, 7, 6, 4], 2).unwrap();
        input.extend([a, b].into_iter().map(|quad| Statement {
            quad,
            asserted: false,
            sources: vec![],
        }));
        let mut rows = input.sorted();
        let mut seen = vec![];
        for (i, expected) in [a, a, b, b, b].into_iter().enumerate() {
            assert_eq!(rows.len(), 5 - i);
            let row = rows.next().unwrap();
            assert_eq!(row.quad, expected);
            assert_eq!(row.asserted, !row.sources.is_empty());
            seen.push((row.quad, row.sources));
        }
        assert_eq!(rows.len(), 0);
        assert_eq!(rows.next(), None);
        seen.sort();
        assert_eq!(
            seen,
            [
                (a, vec![]),
                (a, vec![7]),
                (b, vec![]),
                (b, vec![2, 1]),
                (b, vec![6, 4])
            ]
        );
    }

    #[test]
    fn compiled_ids_follow_spelling_and_sources_follow_input_order() {
        let dir = tempfile::tempdir().unwrap();
        let pack = compile_sources(&[
            file(
                dir.path(),
                "z.ttl",
                r#"<urn:s> <urn:p> "a" . <urn:s> <urn:p> "a" ."#,
                "turtle",
            ),
            file(dir.path(), "empty.ttl", "", "turtle"),
            file(
                dir.path(),
                "a.trig",
                r#"<urn:g> { <urn:s> <urn:p> "a" . }
                                          <urn:s> <urn:p> "\u0061" ."#,
                "trig",
            ),
        ])
        .unwrap();
        assert_eq!(pack.terms(), [r#""a""#, "<urn:g>", "<urn:p>", "<urn:s>"]);
        assert_eq!(pack.quad_count(), 2);
        assert_eq!(pack.quad(0), Some([1, 3, 2, 0]));
        assert_eq!(pack.sources(0), Some(&[2][..]));
        assert_eq!(pack.quad(1), Some([DEFAULT_GRAPH, 3, 2, 0]));
        assert_eq!(pack.sources(1), Some(&[0, 2][..]));
        let docs: Vec<_> = pack
            .metadata()
            .documents
            .iter()
            .map(|d| d.document_id.as_str())
            .collect();
        assert_eq!(docs, ["z.ttl", "empty.ttl", "a.trig"]);
    }

    #[test]
    fn v4_compiles_turtle_trig_and_nquads_with_scoped_blank_nodes() {
        let dir = tempfile::tempdir().unwrap();
        let sources = vec![
            file(dir.path(), "a.ttl", "_:shared <urn:p> <urn:o> .", "turtle"),
            file(
                dir.path(),
                "b.trig",
                "<urn:g> { _:shared <urn:p> <urn:o> . }",
                "trig",
            ),
            file(
                dir.path(),
                "c.nq",
                "<urn:s> <urn:p> <urn:o> <urn:g> .",
                "nquads",
            ),
        ];
        let pack = compile_sources(&sources).unwrap();
        assert_eq!(pack.quad_count(), 3);
        assert!(pack.metadata().fixpoint_reached);
        assert_eq!(pack.metadata().profile_id, "no-rules-v1");
        assert_eq!(
            pack.matching(None, None, None, Some(DEFAULT_GRAPH), View::Closure)
                .count(),
            1
        );
        assert_eq!(
            pack.union_triples(None, None, None, View::Closure).count(),
            3
        );
        assert_eq!(pack.metadata().documents.len(), 3);
        let target = dir.path().join("compiled.pack");
        pack.save(&target).unwrap();
        let loaded = PackV4::load(&target).unwrap();
        assert_eq!(loaded.quad_count(), pack.quad_count());
        assert_eq!(loaded.metadata(), pack.metadata());
    }

    #[test]
    fn v4_rejects_digest_mismatch() {
        let dir = tempfile::tempdir().unwrap();
        let mut source = file(
            dir.path(),
            "input.nt",
            "<urn:s> <urn:p> <urn:o> .",
            "ntriples",
        );
        source.expected_sha256 = "0".repeat(64);
        assert!(compile_sources(&[source]).is_err());
    }

    #[test]
    fn frozen_source_digest_precedes_syntax_and_fallback_only_changes_base() {
        let dir = tempfile::tempdir().unwrap();
        let mut source = file(dir.path(), "relative.ttl", "<s> <p> <o> .\n", "turtle");
        let from_path = parse_source(&source, 0).unwrap();
        let file_url = url::Url::from_file_path(source.path.canonicalize().unwrap()).unwrap();
        assert_eq!(
            from_path.document.base_iri.as_deref(),
            Some(file_url.as_str())
        );
        assert_eq!(from_path.document.sha256, source.expected_sha256);
        assert_eq!(from_path.quads.len(), 1);
        source.base_iri = Some("https://example.com/rdf/".into());
        let explicit = parse_source(&source, 0).unwrap();
        assert_eq!(explicit.document.base_iri, source.base_iri);
        assert!(
            explicit
                .terms
                .get(&"<https://example.com/rdf/s>".parse::<Term>().unwrap())
                .is_some()
        );
        fs::write(&source.path, b"malformed").unwrap();
        let error = parse_source(&source, 0).err().unwrap();
        assert!(error.to_string().contains("RDF source SHA-256 mismatch"));
    }

    #[test]
    fn v4_single_small_source_does_not_require_a_rayon_pool() {
        const CHILD: &str = "ONTOKILN_TEST_NO_RAYON_POOL";
        if std::env::var_os(CHILD).is_none() {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "v4::tests::v4_single_small_source_does_not_require_a_rayon_pool",
                    "--nocapture",
                ])
                .env(CHILD, "1")
                .output()
                .unwrap();
            assert!(
                output.status.success()
                    && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
                "isolated compilation failed: stdout={} stderr={}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }
        // Poison only this child process's global pool without creating threads.
        let error = rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .spawn_handler(|_| Err(std::io::Error::other("test thread spawn denied")))
            .build_global()
            .unwrap_err();
        assert!(error.to_string().contains("test thread spawn denied"));
        let dir = tempfile::tempdir().unwrap();
        let source = file(
            dir.path(),
            "input.ttl",
            "<urn:Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Animal> .\n<urn:Fido> a <urn:Dog> .\n",
            "turtle",
        );
        let pack = compile_sources(&[source]).unwrap();
        assert_eq!(pack.quad_count(), 2);
        assert_eq!(pack.metadata().documents.len(), 1);
        let saved = dir.path().join("compiled.pack");
        pack.save(&saved).unwrap();
        assert_eq!(PackV4::load(&saved).unwrap().metadata(), pack.metadata());
    }

    #[test]
    fn v4_parallel_source_parsing_preserves_pack_bytes() {
        let dir = tempfile::tempdir().unwrap();
        let sources = vec![
            file(
                dir.path(),
                "first.nt",
                concat!(
                    "_:shared <urn:p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n",
                    "<urn:s> <urn:p> <urn:o> .\n",
                    "<urn:s> <urn:p> <urn:o> .\n"
                ),
                "ntriples",
            ),
            file(
                dir.path(),
                "second.trig",
                concat!(
                    "<urn:g> { _:shared <urn:p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> . }\n",
                    "<urn:s> <urn:p> <urn:o> .\n"
                ),
                "trig",
            ),
            file(
                dir.path(),
                "third.ttl",
                "<urn:s> <urn:p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .",
                "turtle",
            ),
        ];
        let build = |threads| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap()
                .install(|| compile_sources(&sources).unwrap())
        };
        let serial = build(1);
        let parallel = build(4);
        assert_eq!(parallel.quad_count(), 4);
        assert!(
            parallel
                .term_id("\"01\"^^<http://www.w3.org/2001/XMLSchema#integer>")
                .is_some()
        );
        assert!(
            parallel
                .term_id("\"1\"^^<http://www.w3.org/2001/XMLSchema#integer>")
                .is_some()
        );
        let first = dir.path().join("serial.pack");
        let second = dir.path().join("parallel.pack");
        serial.save(&first).unwrap();
        parallel.save(&second).unwrap();
        assert_eq!(fs::read(first).unwrap(), fs::read(second).unwrap());
    }
    #[test]
    fn prepared_snapshot_compiles_only_the_supplement_and_preserves_pack_bytes() {
        let dir = tempfile::tempdir().unwrap();
        let original = file(
            dir.path(),
            "original.trig",
            "_:g { _:shared <urn:p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> . }",
            "trig",
        );
        let supplement = file(
            dir.path(),
            "extra.nt",
            "_:shared <urn:p> \"bonjour\"@fr .",
            "ntriples",
        );
        let expected = compile_sources(&[original.clone(), supplement.clone()]).unwrap();
        let prepared = prepare_sources(std::slice::from_ref(&original)).unwrap();
        fs::remove_file(&original.path).unwrap();
        let actual = prepared.compile(&[supplement]).unwrap();
        let a = dir.path().join("expected.pack");
        let b = dir.path().join("actual.pack");
        expected.save(&a).unwrap();
        actual.save(&b).unwrap();
        assert_eq!(fs::read(a).unwrap(), fs::read(b).unwrap());
        assert!(actual.term_id("_:f0n1").is_some());
        assert!(actual.term_id("_:f1n0").is_some());
    }

    #[test]
    fn prepared_supplement_rejects_duplicate_ids_and_bad_digest_in_source_order() {
        let dir = tempfile::tempdir().unwrap();
        let original = file(
            dir.path(),
            "original.nt",
            "<urn:s> <urn:p> <urn:o> .",
            "ntriples",
        );
        let mut bad = file(
            dir.path(),
            "extra.nt",
            "<urn:s> <urn:p> <urn:o> .",
            "ntriples",
        );
        bad.expected_sha256 = "0".repeat(64);
        let prepare = || prepare_sources(std::slice::from_ref(&original)).unwrap();
        assert!(
            prepare()
                .compile(&[bad, original.clone()])
                .err()
                .unwrap()
                .to_string()
                .contains("SHA-256 mismatch")
        );
        assert!(
            prepare()
                .compile(&[original])
                .err()
                .unwrap()
                .to_string()
                .contains("duplicate")
        );
    }

    #[test]
    fn generic_projection_retains_late_related_values_and_member_existence() {
        let dir = tempfile::tempdir().unwrap();
        let sources = [
            file(
                dir.path(),
                "first.trig",
                "<urn:g> { <urn:snapshot> <urn:link> <urn:e1>, <urn:e2> . <urn:member> <urn:kind> <urn:Other> ; <urn:link> <urn:actual>, <urn:second> . _:module <urn:parent> <urn:snapshot> . }",
                "trig",
            ),
            file(
                dir.path(),
                "second.ttl",
                "<urn:snapshot> <urn:kind> <urn:Selected> . _:module <urn:parent> <urn:other> . <urn:untyped> <urn:link> <urn:ignored> .",
                "turtle",
            ),
        ];
        let selection = SourceSelection {
            predicates: [
                ("urn:kind".into(), Some(["<urn:Selected>".into()].into())),
                ("urn:parent".into(), None),
            ]
            .into(),
            subject_predicates: ["urn:kind".into()].into(),
            relation_predicates: ["urn:link".into()].into(),
            subject_types: Default::default(),
        };
        let prepared = prepare_sources(&sources).unwrap();
        let projected = prepared.project(&selection, 20).unwrap();
        let terms = projected
            .terms
            .iter()
            .map(|term| match term {
                SourceTerm::NamedNode { value } => format!("<{value}>"),
                SourceTerm::BlankNode { value } => format!("_:{value}"),
                _ => panic!("unexpected fixture literal"),
            })
            .collect::<Vec<_>>();
        let rows = projected
            .documents
            .iter()
            .flat_map(|doc| &doc.metadata)
            .map(|row| row.map(|id| terms[id as usize].as_str()))
            .collect::<BTreeSet<_>>();
        assert_eq!(
            rows,
            [
                ["<urn:snapshot>", "<urn:link>", "<urn:e1>"],
                ["<urn:snapshot>", "<urn:link>", "<urn:e2>"],
                ["<urn:snapshot>", "<urn:kind>", "<urn:Selected>"],
                ["_:f0n0", "<urn:parent>", "<urn:snapshot>"],
                ["_:f1n0", "<urn:parent>", "<urn:other>"],
            ]
            .into()
        );
        assert_eq!(projected.direct.len(), 1);
        assert_eq!(
            projected.direct[0]
                .triple
                .map(|id| terms[id as usize].as_str()),
            ["<urn:member>", "<urn:link>", "<urn:actual>"]
        );
        assert_eq!(projected.documents[0].members.len(), 1);
        assert_eq!(projected.documents[1].members.len(), 1);
        assert!(
            prepared
                .project(&selection, 4)
                .err()
                .unwrap()
                .to_string()
                .contains("BUDGET_EXCEEDED")
        );
        assert!(prepared.project(&selection, 0).is_err());
        let invalid = SourceSelection {
            predicates: [("bad IRI".into(), None)].into(),
            ..selection.clone()
        };
        assert!(prepared.project(&invalid, 20).is_err());
        let invalid = SourceSelection {
            predicates: [("urn:kind".into(), Some(["bad term".into()].into()))].into(),
            ..selection
        };
        assert!(prepared.project(&invalid, 20).is_err());
    }

    #[test]
    fn subject_type_filters_use_late_types_and_keep_scoped_blank_nodes() {
        let dir = tempfile::tempdir().unwrap();
        let sources = [
            file(
                dir.path(),
                "first.ttl",
                "<urn:s> <urn:parent> <urn:root> ; <urn:link> <urn:e1>, <urn:e2> . <urn:unrelated> <urn:parent> <urn:noise> . _:module a <urn:Module> ; <urn:parent> <urn:root> .",
                "turtle",
            ),
            file(
                dir.path(),
                "late.ttl",
                "<urn:s> a <urn:Module> . _:module a <urn:Other> ; <urn:parent> <urn:noise> .",
                "turtle",
            ),
        ];
        let mut selection = SourceSelection {
            predicates: [("urn:parent".into(), None)].into(),
            relation_predicates: ["urn:link".into()].into(),
            subject_types: [("urn:parent".into(), ["urn:Module".into()].into())].into(),
            ..SourceSelection::default()
        };
        let prepared = prepare_sources(&sources).unwrap();
        let projection = prepared.project(&selection, 4).unwrap();
        let json = serde_json::to_value(&projection).unwrap();
        assert_eq!(projection.documents[0].metadata.len(), 4);
        assert!(projection.documents[1].metadata.is_empty());
        assert!(
            json["terms"]
                .as_array()
                .unwrap()
                .iter()
                .any(|term| term["value"] == "f0n0")
        );
        assert!(
            !json["terms"]
                .as_array()
                .unwrap()
                .iter()
                .any(|term| term["value"] == "urn:noise")
        );
        assert_eq!(
            serde_json::to_value(prepared.project(&selection, 4).unwrap()).unwrap(),
            json
        );
        selection.subject_types.clear();
        assert_eq!(
            prepared.project(&selection, 6).unwrap().documents[1]
                .metadata
                .len(),
            1
        );
        selection
            .subject_types
            .insert("urn:missing".into(), ["urn:Module".into()].into());
        assert!(prepared.project(&selection, 20).is_err());
        selection.subject_types = [("urn:parent".into(), Default::default())].into();
        assert!(prepared.project(&selection, 20).is_err());
        selection.subject_types = [("urn:parent".into(), ["bad IRI".into()].into())].into();
        assert!(prepared.project(&selection, 20).is_err());
        // One-document filtering uses the same semantics without a Rayon pool.
        selection.subject_types = [("urn:parent".into(), ["urn:Module".into()].into())].into();
        let single = prepare_sources(&sources[..1])
            .unwrap()
            .project(&selection, 1)
            .unwrap();
        assert_eq!(single.documents[0].metadata.len(), 1);
    }

    #[test]
    fn projection_preserves_literal_lexical_forms_and_scoped_graph_blank_nodes() {
        let dir = tempfile::tempdir().unwrap();
        let source = file(
            dir.path(),
            "input.nq",
            "_:s <urn:p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> _:g .\n_:s <urn:p> \"bonjour\"@fr _:g .",
            "nquads",
        );
        let projection = prepare_sources(&[source])
            .unwrap()
            .project(
                &SourceSelection {
                    predicates: [("urn:p".into(), None)].into(),
                    ..SourceSelection::default()
                },
                2,
            )
            .unwrap();
        let data = serde_json::to_value(&projection).unwrap();
        assert!(
            data["terms"]
                .as_array()
                .unwrap()
                .iter()
                .any(|term| term["kind"] == "literal" && term["value"] == "01")
        );
        assert!(
            data["terms"]
                .as_array()
                .unwrap()
                .iter()
                .any(|term| term["kind"] == "literal" && term["language"] == "fr")
        );
        assert!(
            data["terms"]
                .as_array()
                .unwrap()
                .iter()
                .any(|term| term["kind"] == "blank_node" && term["value"] == "f0n1")
        );
        assert_eq!(projection.documents[0].metadata.len(), 2);
    }
}
