//! Bounded JSON Lines adapter. Stage the entire result before writing stdout
//! so an engine failure or a batch limit never exposes a misleading prefix.
use super::{Context, Fact, Failure, Generator, IriCheck, context_scope, supported};

pub(super) const MAX_BYTES: usize = 16 * 1024 * 1024;
const MAX_SOURCES: usize = 100_000;
const MAX_TARGETS: usize = 1024;

pub(super) enum Goals<'a> {
    One(Fact),
    Many(Vec<&'a [u8]>, IriCheck),
}

impl<'a> Goals<'a> {
    pub(super) fn parse(ctx: &Context, input: &'a [u8]) -> Result<Self, Failure> {
        if input.is_empty() {
            return Err(Failure::Invalid);
        }
        let lines: Vec<_> = input
            .strip_suffix(b"\n")
            .unwrap_or(input)
            .split(|&b| b == b'\n')
            .take(MAX_TARGETS + 1)
            .collect();
        if lines.len() > MAX_TARGETS {
            return Err(Failure::Exhausted);
        }
        let valid_iri = context_scope(ctx, MAX_SOURCES)?;
        if ctx.sources.is_empty() {
            return Err(Failure::NotFound);
        }
        Ok(Self::Many(lines, valid_iri))
    }
}

fn candidate(
    generator: &Generator<'_>,
    line: &[u8],
    valid_iri: IriCheck,
) -> Result<Vec<u8>, Failure> {
    if line.len() > super::MAX_BYTES {
        return Err(Failure::Exhausted);
    }
    let target = serde_json::from_slice(line).map_err(|_| Failure::Invalid)?;
    if !supported(&target, valid_iri) {
        return Err(Failure::Unsupported);
    }
    generator.certificate(&target)
}

pub(super) fn generate(
    generator: &Generator<'_>,
    lines: Vec<&[u8]>,
    valid_iri: IriCheck,
) -> Result<(Vec<u8>, bool), Failure> {
    let mut output = Vec::new();
    let mut complete = true;
    for line in lines {
        let result = candidate(generator, line, valid_iri);
        complete &= result.is_ok();
        let row: &[u8] = match result {
            Ok(ref bytes) => bytes,
            Err(Failure::Invalid) => br#"{"error":"invalid"}"#,
            Err(Failure::Unsupported) => br#"{"error":"unsupported"}"#,
            Err(Failure::Exhausted) => br#"{"error":"exhausted"}"#,
            Err(Failure::NotFound) => br#"{"error":"not-found"}"#,
            Err(e @ Failure::Engine(_)) => return Err(e),
        };
        if output.len() + row.len() + 1 > MAX_BYTES {
            return Err(Failure::Exhausted);
        }
        output.extend_from_slice(row);
        output.push(b'\n');
    }
    Ok((output, complete))
}

#[cfg(test)]
mod tests {
    use super::super::{Failure, Request, generate};
    use serde_json::json;
    use std::fs;
    use tempfile::tempdir;

    const EDGE: &str = r#"[null,"urn:A","urn:depends","urn:B"]"#;
    const GOAL: &str = r#"[null,"urn:A","urn:depends","urn:C"]"#;

    #[test]
    fn batch_preserves_positions_and_resets_the_proof_budget() -> anyhow::Result<()> {
        let tmp = tempdir()?;
        let request = |batch| Request {
            batch,
            context: tmp.path().join("context"),
            target: tmp.path().join("targets"),
            load_pack: None,
            save_pack: None,
            limit: 1,
        };
        fs::write(request(false).context, include_bytes!("context.json"))?;
        fs::write(request(false).target, EDGE)?;
        let expected = generate(request(false)).unwrap();
        let long = " ".repeat(super::super::MAX_BYTES + 1);
        let padded = EDGE.to_owned() + &" ".repeat(super::super::MAX_BYTES - EDGE.len());
        let lines = format!(
            "{padded}\n{GOAL}\n\n[null,\"x\",\"urn:p\",\"urn:o\"]\n[null,\"urn:x\",\"urn:p\",\"urn:o\"]\n{long}\n{EDGE}"
        );
        let mut req = request(true);
        let pack = tmp.path().join("incomplete.pack");
        req.save_pack = Some(pack.clone());
        fs::write(&req.target, lines)?;
        let result = generate(req).unwrap();
        assert!(!pack.exists());
        let rows = std::str::from_utf8(&result)?.lines().collect::<Vec<_>>();
        assert_eq!(rows.len(), 7);
        assert_eq!(rows[0].as_bytes(), expected);
        assert_eq!(rows[6], rows[0]);
        assert_eq!(rows[1], r#"{"error":"exhausted"}"#);
        assert_eq!(rows[2], r#"{"error":"invalid"}"#);
        assert_eq!(rows[3], r#"{"error":"unsupported"}"#);
        assert_eq!(rows[4], r#"{"error":"not-found"}"#);
        assert_eq!(rows[5], rows[1]);
        Ok(())
    }

    #[test]
    fn batch_limits_are_checked_before_pack_publication() -> anyhow::Result<()> {
        let tmp = tempdir()?;
        let context = tmp.path().join("context");
        let target = tmp.path().join("targets");
        let pack = tmp.path().join("snapshot.pack");
        let request = || Request {
            context: context.clone(),
            target: target.clone(),
            batch: true,
            load_pack: None,
            save_pack: Some(pack.clone()),
            limit: 1,
        };
        let goal = serde_json::from_str::<serde_json::Value>(EDGE)?;
        let mut ctx = json!({
            "profile": "transitive-iri-v1", "graph": null, "predicate": "urn:depends",
            "sources": [["D", goal]],
        });
        fs::write(&context, serde_json::to_vec(&ctx)?)?;
        fs::write(&target, "")?;
        assert!(matches!(generate(request()), Err(Failure::Invalid)));
        let row = format!("{EDGE}\n");
        fs::write(&target, row.repeat(super::MAX_TARGETS + 1))?;
        assert!(matches!(generate(request()), Err(Failure::Exhausted)));
        fs::write(&target, row.repeat(super::MAX_TARGETS))?;
        // Each certificate fits, but their concatenation exceeds the cap.
        ctx["sources"][0][0] = json!("D".repeat(super::MAX_BYTES / super::MAX_TARGETS));
        fs::write(&context, serde_json::to_vec(&ctx)?)?;
        assert!(matches!(generate(request()), Err(Failure::Exhausted)));
        assert!(!pack.exists());
        ctx["sources"] = json!(vec![json!(["D", goal]); 257]);
        fs::write(&context, serde_json::to_vec(&ctx)?)?;
        let output = generate(request()).unwrap();
        assert_eq!(
            output.iter().filter(|&&b| b == b'\n').count(),
            super::MAX_TARGETS
        );
        assert!(pack.exists());
        let mut reload = request();
        reload.load_pack = reload.save_pack.take();
        assert_eq!(generate(reload).unwrap(), output);
        Ok(())
    }
}
