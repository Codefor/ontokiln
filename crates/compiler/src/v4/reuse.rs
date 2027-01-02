//! Restore asserted documents from a trusted Pack built by the same parser.
//! A hit saves RDF parsing, never the digest check. Document position is
//! part of the identity because it scopes the labels of blank nodes.
use super::*;

pub(crate) fn prepare(
    base: &PackV4,
    sources: &[Source],
    start: &mut impl FnMut(BuildPhase),
) -> Result<(CompiledSources, usize)> {
    ensure!(!sources.is_empty(), "no RDF sources supplied");
    ensure!(
        sources.len() < u32::MAX as usize,
        "Pack v4 document ID space exhausted"
    );
    let mut seen = BTreeSet::new();
    ensure!(
        sources
            .iter()
            .all(|s| !s.document_id.is_empty() && seen.insert(&s.document_id)),
        "duplicate or empty source document ID"
    );
    let documents = &base.metadata().documents;
    let hits: Vec<_> = sources
        .iter()
        .enumerate()
        .map(|(i, s)| {
            documents.get(i).is_some_and(|d| {
                d.document_id == s.document_id
                    && d.format == s.format
                    && d.sha256 == s.expected_sha256
                    && d.base_iri == s.base_iri
            })
        })
        .collect();
    let parse = |(i, source): (usize, &Source)| -> Result<_> {
        if !hits[i] {
            return parse_source(source, i);
        }
        ensure!(
            fs::symlink_metadata(&source.path)?.file_type().is_file(),
            "source must be a regular non-symlink file"
        );
        let mut digest = Sha256::new();
        std::io::copy(&mut fs::File::open(&source.path)?, &mut digest)?;
        ensure!(
            format!("{:x}", digest.finalize()) == source.expected_sha256,
            "RDF source SHA-256 mismatch: {}",
            source.document_id
        );
        // Keep this slot, including for empty documents. Restore its physical
        // assertions below after compiling only the changed RDF.
        Ok(ParsedSource {
            document: documents[i].clone(),
            terms: LocalTerms::default(),
            quads: vec![],
        })
    };
    let parsed: Vec<_> = sources.par_iter().enumerate().map(parse).collect();
    let parsed = parsed.into_iter().collect::<Result<_>>()?;
    start(BuildPhase::Normalize);
    let mut input = compile_parsed(parsed)?;
    let reused = hits.iter().filter(|hit| **hit).count();
    if reused > 0 {
        restore(base, &hits, &mut input)?;
    }
    Ok((input, reused))
}

fn restore(base: &PackV4, hits: &[bool], input: &mut CompiledSources) -> Result<()> {
    let first = input.quads.len();
    // A zero marks a used ID until the ordered merge assigns its final value.
    // Old rule constants and terms exclusive to dropped documents must vanish.
    let mut old = vec![DEFAULT_GRAPH; base.terms().len()];
    for row in 0..base.quad_count() {
        if !base.is_asserted(row) {
            continue;
        }
        for &doc in base.sources(row).context("missing assertion sources")? {
            if hits.get(doc as usize) == Some(&true) {
                ensure!(
                    input.quads.len() < u32::MAX as usize - 1,
                    "Pack v4 row ID space exhausted"
                );
                let quad = base.quad(row).context("missing asserted quad")?;
                for id in quad {
                    if id != DEFAULT_GRAPH {
                        old[id as usize] = 0;
                    }
                }
                input.quads.push(quad);
                input.source_ids.push(doc);
            }
        }
    }
    if input.quads.len() == first {
        return Ok(());
    }
    let mut fresh = Vec::with_capacity(input.terms.len());
    let mut added = std::mem::take(&mut input.terms)
        .into_iter()
        .zip(std::mem::take(&mut input.kind))
        .peekable();
    let mut append = |word: String, kind: u8| -> Result<u32> {
        ensure!(
            input.terms.len() < u32::MAX as usize - 1,
            "Pack v4 term ID space exhausted"
        );
        let id = input.terms.len() as u32;
        input.terms.push(word);
        input.kind.push(kind);
        Ok(id)
    };
    for (word, id) in base.terms().iter().zip(&mut old) {
        if *id == DEFAULT_GRAPH {
            continue;
        }
        while let Some((text, kind)) = added.next_if(|(next, _)| next < word) {
            fresh.push(append(text, kind)?);
        }
        if let Some((text, kind)) = added.next_if(|(next, _)| next == word) {
            *id = append(text, kind)?;
            fresh.push(*id);
        } else {
            // Restore only canonical asserted terms from the trusted Pack.
            // Preserve the parser for quoted triples and unusual spellings.
            let kind = match word.as_bytes() {
                [b'<', second, ..] if *second != b'<' => b'I',
                [b'_', b':', ..] => b'B',
                [b'"', ..] => b'L',
                _ => term_kind(&word.parse::<Term>()?),
            };
            *id = append(word.clone(), kind)?;
        }
    }
    for (text, kind) in added {
        fresh.push(append(text, kind)?);
    }
    let (changed, saved) = input.quads.split_at_mut(first);
    for (rows, mapping) in [(changed, fresh), (saved, old)] {
        for row in rows {
            *row = term_remap::remap_quad(*row, &mapping, DEFAULT_GRAPH);
        }
    }
    Ok(())
}
