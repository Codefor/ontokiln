//! Capture the window and the final admission predicate. Each I/O operation
//! is a closed instruction. Keep the projection separate from the old
//! slice-based proof: seeking, hashing and OS semantics are assumptions.
use super::*;

fn extract_layout(file: &str) {
    let write = body(file, "write_body");
    let args: [(&str, Expr); 15] = [
        ("terms", parse_quote!(out.number(pack.terms.len()))),
        ("facts", parse_quote!(out.number(facts.quads.len()))),
        ("sources", parse_quote!(out.number(facts.source_ids.len()))),
        (
            "dictionaryBytes",
            parse_quote!(out.number(dictionary_bytes)),
        ),
        ("metadataBytes", parse_quote!(out.number(metadata.len()))),
        ("termOffsets", parse_quote!(out.offsets(offsets))),
        ("dictionary", parse_quote!(out.bytes(term.as_bytes()))),
        ("quads", parse_quote!(out.quads(facts.quads))),
        ("bitmap", parse_quote!(out.bytes(facts.asserted))),
        ("spo", parse_quote!(out.ids(&pack.spo))),
        ("pos", parse_quote!(out.ids(&pack.pos))),
        ("osp", parse_quote!(out.ids(&pack.osp))),
        (
            "sourceOffsets",
            parse_quote!(out.offsets(facts.source_offsets)),
        ),
        ("sourceIds", parse_quote!(out.ids(facts.source_ids))),
        ("metadata", parse_quote!(out.bytes(metadata))),
    ];
    let sites = Sites::new(&write);
    let written = sites.exprs.into_iter().filter_map(|expr| {
        args.iter()
            .find(|(_, call)| call == expr)
            .map(|(tag, _)| *tag)
    });
    let read = body(file, "decode");
    let reads: [(&[&str], Stmt); 14] = [
        (&["terms"], parse_quote!(let t = reader.number()?;)),
        (&["facts"], parse_quote!(let q = reader.number()?;)),
        (&["sources"], parse_quote!(let r = reader.number()?;)),
        (
            &["dictionaryBytes"],
            parse_quote!(let d = reader.number()?;),
        ),
        (&["metadataBytes"], parse_quote!(let m = reader.number()?;)),
        (
            &["termOffsets", "dictionary"],
            parse_quote!(let terms = reader.dictionary(t, d)?;),
        ),
        (&["quads"], parse_quote!(let quads = reader.quads(q)?;)),
        (
            &["bitmap"],
            parse_quote!(let asserted = reader.bytes(q.div_ceil(8))?;),
        ),
        (&["spo"], parse_quote!(let spo = reader.ids(q)?;)),
        (&["pos"], parse_quote!(let pos = reader.ids(q)?;)),
        (&["osp"], parse_quote!(let osp = reader.ids(q)?;)),
        (
            &["sourceOffsets"],
            parse_quote!(let source_offsets = reader.offsets(q + 1)?;),
        ),
        (
            &["sourceIds"],
            parse_quote!(let source_ids = reader.ids(r)?;),
        ),
        (
            &["metadata"],
            parse_quote!(let metadata = reader.bytes(m)?;),
        ),
    ];
    let sites = Sites::new(&read);
    let decoded = sites
        .blocks
        .into_iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| {
            reads
                .iter()
                .find(|(_, candidate)| candidate == stmt)
                .map(|(tags, _)| tags.iter().copied())
        })
        .flatten();
    for (name, fields) in [
        ("ioWriteLayout", written.collect::<Vec<_>>()),
        ("ioReadLayout", decoded.collect()),
    ] {
        let fields = fields
            .iter()
            .map(|tag| format!(".{tag}"))
            .collect::<Vec<_>>()
            .join(", ");
        println!("def {name} : List StreamWire.Field := [{fields}]");
    }
}

#[rustfmt::skip]
pub(super) fn extract() {
    let file = "crates/pack/src/v4/stream.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    let window = unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Const(c) if c.ident == "WINDOW" => Some(&*c.expr),
        _ => None,
    }), "stream window");
    emit("ioWindow : Nat", window, &[]);
    let batch = unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Const(c) if c.ident == "READ_BATCH" => Some(&*c.expr),
        _ => None,
    }), "stream read batch");
    emit("ioReadBatch : Nat", batch, &[]);
    println!("def ioDecodeWindow : Nat := ioWindow - ioReadBatch");
    let b = body(file, "accept");
    assert_eq!(b.stmts.len(), 1, "review {file} accept");
    emit("ioAccept (counts digest endOK : Bool)", tail(&b), &[
        (parse_quote!(same_counts), "counts"),
        (parse_quote!(same_body), "digest"),
        (parse_quote!(exact_end), "endOK"),
    ]);
    let b = body(file, "check_body");
    assert_eq!(b.stmts.len(), 1, "review {file} check_body");
    emit("checkBody (manifest : Bool) : Bool", tail(&b), &[(parse_quote!(manifest), "manifest")]);
    let b = body(file, "bind_input");
    assert_eq!(b.stmts.len(), 1, "review {file} bind_input");
    emit("bindInput (manifest bodyOK fileOK : Bool) : Bool", tail(&b), &[
        (parse_quote!(manifest), "manifest"),
        (parse_quote!(body_ok), "bodyOK"),
        (parse_quote!(file_ok), "fileOK"),
    ]);
    fixed(file, "chunk_size", "{ left.min(WINDOW) }");
    println!("def ioNext (left : Nat) := min left ioWindow");
    fixed(file, "Encoder::drain", r##"{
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
    }"##);
    fixed(file, "Encoder::append", r##"{
        while !bytes.is_empty() && self.failure.is_none() {
            let n = bytes.len().min(WINDOW - self.buffer.len());
            self.buffer.extend_from_slice(&bytes[..n]);
            bytes = &bytes[n..];
            if self.buffer.len() == WINDOW {
                self.drain();
            }
        }
    }"##);
    let column = body(file, "Encoder::append_column");
    let [syn::Stmt::Expr(Expr::While(writer), None)] = &column.stmts[..] else {
        panic!("review {file} Encoder::append_column loop");
    };
    let next: Block = parse_quote!({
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
        });
    assert!(writer.label.is_none() && writer.body == next,
            "review {file} Encoder::append_column sequence");
    emit("ioColumnOpen (failed : Bool) : Bool", &writer.cond, &[
        (parse_quote!(self.failure.is_none()), "(!failed)"),
        (parse_quote!(self.failure.is_some()), "failed"),
    ]);
    println!("def ioColumnVisits (failed : Bool) : List Bool → Nat
  | [] => 0
  | next :: rest => if ioColumnOpen failed then 1 + ioColumnVisits next rest else 0");
    fixed(file, "Encoder::number", r##"{
        self.append(&(n as u64).to_le_bytes());
    }"##);
    fixed(file, "Encoder::offsets", r##"{
        self.append_column(values.iter().copied().map(u64::to_le_bytes));
    }"##);
    fixed(file, "Encoder::ids", r##"{
        self.append_column(values.iter().copied().map(u32::to_le_bytes));
    }"##);
    fixed(file, "Encoder::quads", r##"{
        self.ids(values.as_flattened());
    }"##);
    fixed(file, "Encoder::bytes", r##"{
        self.append(values);
    }"##);
    fixed(file, "write_body", r##"{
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
}"##);
    fixed(file, "publish", r##"{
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
}"##);
    fixed(file, "eof", r##"{
    Ok(reader.read(&mut [0])? == 0)
}"##);
    fixed(file, "open", r##"{
    let mut file = File::open(path)?;
    let size = usize::try_from(file.metadata()?.len())?;
    if size <= WINDOW {
        let mut bytes = vec![0; size];
        file.read_exact(&mut bytes)?;
        ensure!(eof(&mut file)?, "Pack v4 body size mismatch");
        return Ok(Source::Inline(bytes));
    }
    Ok(Source::Large(Stream { file, size }))
}"##);
    fixed(file, "Stream::decode", r##"{
        let checked = verify(&mut self.file, self.size, expected)?;
        decode(&mut self.file, checked)
    }"##);
    fixed(file, "verify", r##"{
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
}"##);
    fixed(file, "HashRead::read", r##"{
        let n = self.file.read(output)?;
        if let Some(h) = &mut self.body {
            h.update(&output[..n]);
        }
        self.full.update(&output[..n]);
        self.read += n;
        Ok(n)
    }"##);
    fixed(file, "Decoder::take", r##"{
        let mut b = [0; N];
        self.input.read_exact(&mut b)?;
        Ok(b)
    }"##);
    fixed(file, "Decoder::number", r##"{
        let raw = self.take::<8>()?;
        ensure!(
            self.counts.get(self.next..self.next + 8) == Some(raw.as_slice()),
            "Pack v4 counts changed"
        );
        self.next += 8;
        Ok(usize::try_from(u64::from_le_bytes(raw))?)
    }"##);
    fixed(file, "Decoder::check", r##"{
        ensure!(
            t < u32::MAX as usize && q < u32::MAX as usize,
            "Pack v4 ID space exhausted"
        );
        ensure!(
            wire_layout::matches_body_size(t, q, r, d, m, self.size),
            "Pack v4 section lengths do not match the checksummed body"
        );
        Ok(())
    }"##);
    fixed(file, "Decoder::read_words", r##"{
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
    }"##);
    fixed(file, "Decoder::offsets", r##"{
        self.read_words(n, u64::from_le_bytes)
    }"##);
    fixed(file, "Decoder::ids", r##"{
        self.read_words(n, u32::from_le_bytes)
    }"##);
    fixed(file, "Decoder::quads", r##"{
        self.read_words(n, |raw: [u8; 16]| {
            let (words, _) = raw.as_chunks::<4>();
            std::array::from_fn(|i| u32::from_le_bytes(words[i]))
        })
    }"##);
    fixed(file, "Decoder::bytes", r##"{
        let mut section = Vec::new();
        section.try_reserve_exact(n)?;
        section.resize(n, 0);
        self.input.read_exact(&mut section)?;
        Ok(section)
    }"##);
    fixed(file, "Decoder::dictionary", r##"{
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
    }"##);
    let pack = body("crates/pack/src/v4.rs", "PackV4::write_pack");
    let offsets: Block = parse_quote!({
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
    });
    assert!(pack.stmts.windows(offsets.stmts.len()).any(|block| block == offsets.stmts),
            "verify the streaming dictionary offset pass");
    // On the successful path, checked addition is exact and each validated
    // adjacent pair selects its encoded byte span.
    println!("def ioTermEnds (start : Nat) : List Nat → List Nat
  | [] => []
  | width :: rest => (start + width) :: ioTermEnds (start + width) rest
def ioTermWidths (start : Nat) : List Nat → List Nat
  | [] => []
  | stop :: rest => (stop - start) :: ioTermWidths stop rest");
    fixed(file, "decode", r##"{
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
}"##);
    fixed("crates/pack/src/v4.rs", "PackV4::load_with_digest", r##"{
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
    }"##);
    fixed(file, "Stream::decode", r##"{
        let checked = verify(&mut self.file, self.size, expected)?;
        decode(&mut self.file, checked)
    }"##);
    fixed("src/artifact.rs", "load_pack", r##"{
        let manifest = validate_manifest(manifest)?;
        let input = stream::open(path)
            .with_context(|| format!("PACK_MANIFEST_MISMATCH|read {}", path.display()))?;
        let expected = usize::try_from(manifest.pack.bytes)
            .context("PACK_MANIFEST_MISMATCH|Pack bytes or digest differ")?;
        let bytes = match input {
            stream::Source::Inline(bytes) => bytes,
            stream::Source::Large(file) => {
                let data = file
                    .decode(Some((expected, &manifest.pack.sha256)))
                    .map_err(|err| anyhow::anyhow!("PACK_MANIFEST_MISMATCH|{err:#}"))?;
                let actual: Value =
                    serde_json::from_slice(&data.metadata).context("PACK_MANIFEST_MISMATCH")?;
                ensure!(
                    PackFormat::same_metadata(&actual, &manifest.metadata),
                    "PACK_MANIFEST_MISMATCH|Pack metadata differ"
                );
                return Ok(data.pack);
            }
        };
        match binding::bind::<_, _, _, _, PackFormat>(
            &bytes,
            expected,
            &manifest.pack.sha256,
            &manifest.metadata,
        ) {
            binding::ArtifactBinding::InventoryMismatch => {
                anyhow::bail!("PACK_MANIFEST_MISMATCH|Pack bytes or digest differ")
            }
            binding::ArtifactBinding::DecodeFailed(error) => {
                Err(error.context("PACK_MANIFEST_MISMATCH"))
            }
            binding::ArtifactBinding::MetadataMismatch => {
                anyhow::bail!("PACK_MANIFEST_MISMATCH|Pack metadata differ")
            }
            binding::ArtifactBinding::Bound(pack) => Ok(pack),
        }
    }"##);
    fixed("src/artifact.rs", "PackFormat::same_metadata", "{ actual == expected }");
    extract_layout(file);
    println!("def ioManifestDelivery (inventory counts fileOK exactEnd packOK metadataOK : Bool) :=
  inventory && ioAccept counts (bindInput true false fileOK) exactEnd && packOK && metadataOK");
}
