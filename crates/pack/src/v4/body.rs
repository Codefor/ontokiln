//! Ordered Pack sections between checksum verification and semantic checks.
use super::Quad;

pub(super) struct Fields<'a> {
    pub offsets: &'a [u64],
    pub strings: &'a [u8],
    pub quads: &'a [Quad],
    pub bitmap: &'a [u8],
    pub spo: &'a [u32],
    pub pos: &'a [u32],
    pub osp: &'a [u32],
    pub source_offsets: &'a [u64],
    pub source_ids: &'a [u32],
    pub metadata: &'a [u8],
}

pub(super) trait Writer {
    fn number(&mut self, n: usize);
    fn offsets(&mut self, values: &[u64]);
    fn ids(&mut self, values: &[u32]);
    fn quads(&mut self, values: &[Quad]);
    fn bytes(&mut self, values: &[u8]);
}

pub(super) fn encode<W: Writer>(out: &mut W, fields: &Fields<'_>) {
    out.number(fields.offsets.len() - 1);
    out.number(fields.quads.len());
    out.number(fields.source_ids.len());
    out.number(fields.strings.len());
    out.number(fields.metadata.len());
    out.offsets(fields.offsets);
    out.bytes(fields.strings);
    out.quads(fields.quads);
    out.bytes(fields.bitmap);
    out.ids(fields.spo);
    out.ids(fields.pos);
    out.ids(fields.osp);
    out.offsets(fields.source_offsets);
    out.ids(fields.source_ids);
    out.bytes(fields.metadata);
}

pub(super) struct Decoded<'a> {
    pub offsets: Vec<u64>,
    pub strings: &'a [u8],
    pub quads: Vec<Quad>,
    pub bitmap: &'a [u8],
    pub spo: Vec<u32>,
    pub pos: Vec<u32>,
    pub osp: Vec<u32>,
    pub source_offsets: Vec<u64>,
    pub source_ids: Vec<u32>,
    pub metadata: &'a [u8],
}

pub(super) trait Reader<'a, E> {
    fn number(&mut self) -> Result<usize, E>;
    fn check(
        &self,
        terms: usize,
        quads: usize,
        sources: usize,
        strings: usize,
        metadata: usize,
    ) -> Result<(), E>;
    fn offsets(&mut self, n: usize) -> Result<Vec<u64>, E>;
    fn ids(&mut self, n: usize) -> Result<Vec<u32>, E>;
    fn quads(&mut self, n: usize) -> Result<Vec<Quad>, E>;
    fn bytes(&mut self, n: usize) -> Result<&'a [u8], E>;
}

pub(super) fn decode<'a, E, R: Reader<'a, E>>(input: &mut R) -> Result<Decoded<'a>, E> {
    let terms = input.number()?;
    let count = input.number()?;
    let sources = input.number()?;
    let strings = input.number()?;
    let metadata = input.number()?;
    // Before the first allocation, check ID limits and the exact body size.
    input.check(terms, count, sources, strings, metadata)?;
    Ok(Decoded {
        offsets: input.offsets(terms + 1)?,
        strings: input.bytes(strings)?,
        quads: input.quads(count)?,
        bitmap: input.bytes(count.div_ceil(8))?,
        spo: input.ids(count)?,
        pos: input.ids(count)?,
        osp: input.ids(count)?,
        source_offsets: input.offsets(count + 1)?,
        source_ids: input.ids(sources)?,
        metadata: input.bytes(metadata)?,
    })
}
