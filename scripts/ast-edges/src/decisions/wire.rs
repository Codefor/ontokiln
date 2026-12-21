use super::*;

// Body/Frame already prove the generic code. Interpret its concrete
// little-endian primitives, exact section reader and filesystem sink.
pub(super) fn extract() {
    let file = "crates/pack/src/v4.rs";
    fixed(
        file,
        "PendingFile::send",
        r##"{
        use frame::Event;
        match event {
            Event::Magic => self.temp()?.write_all(MAGIC)?,
            Event::Version(v) => self.temp()?.write_all(&v.to_le_bytes())?,
            Event::Length(n) => self.temp()?.write_all(&(n as u64).to_le_bytes())?,
            Event::Digest(body) => self.temp()?.write_all(&Sha256::digest(body))?,
            Event::Bytes(bytes) => self.temp()?.write_all(bytes)?,
            Event::SyncFile => self.temp()?.as_file_mut().sync_all()?,
            Event::InstallNoReplace => {
                self.file
                    .take()
                    .context("Pack already published")?
                    .persist_noclobber(self.path)
                    .context("publish immutable Pack v4")?;
            }
            Event::SyncDirectory => File::open(self.directory)?.sync_all()?,
        }
        Ok(())
    }"##,
    );
    fixed(
        file,
        "Vec::number",
        r##"{
        self.extend_from_slice(&(n as u64).to_le_bytes());
    }"##,
    );
    fixed(
        file,
        "Vec::ids",
        r##"{
        for value in values {
            self.extend_from_slice(&value.to_le_bytes());
        }
    }"##,
    );
    fixed(
        file,
        "Vec::quads",
        r##"{
        for row in values {
            body::Writer::ids(self, row);
        }
    }"##,
    );
    fixed(
        file,
        "Vec::offsets",
        r##"{
        for value in values {
            self.extend_from_slice(&value.to_le_bytes());
        }
    }"##,
    );
    fixed(
        file,
        "Vec::bytes",
        r##"{
        self.extend_from_slice(values);
    }"##,
    );
    fixed(
        file,
        "Input::number",
        r##"{
        Ok(usize::try_from(self.u64()?)?)
    }"##,
    );
    fixed(
        file,
        "Input::offsets",
        r##"{
        let mut result = Vec::with_capacity(n);
        for _ in 0..n {
            result.push(self.u64()?);
        }
        Ok(result)
    }"##,
    );
    fixed(
        file,
        "Input::ids",
        r##"{
        self.u32s(n)
    }"##,
    );
    fixed(
        file,
        "Input::quads",
        r##"{
        let mut result = Vec::with_capacity(n);
        for _ in 0..n {
            result.push([self.u32()?, self.u32()?, self.u32()?, self.u32()?]);
        }
        Ok(result)
    }"##,
    );
    fixed(
        file,
        "Input::bytes",
        r##"{
        self.take(n)
    }"##,
    );
    fixed(
        file,
        "Input::take",
        r##"{
        let end = wire_layout::section_end(self.offset, len, self.body.len())
            .context("truncated Pack v4 section")?;
        let chunk = self
            .body
            .get(self.offset..end)
            .context("truncated Pack v4 section")?;
        self.offset = end;
        Ok(chunk)
    }"##,
    );
    fixed(
        file,
        "Input::u32s",
        r##"{
        let mut values = Vec::with_capacity(count);
        for _ in 0..count {
            values.push(self.u32()?);
        }
        Ok(values)
    }"##,
    );
    fixed(
        file,
        "Input::check",
        r##"{
        ensure!(
            n_terms < u32::MAX as usize && n_quads < u32::MAX as usize,
            "Pack v4 ID space exhausted"
        );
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
    }"##,
    );

    for (name, ty) in [("Input::u32", "u32"), ("Input::u64", "u64")] {
        let b = body(file, name);
        let s = Sites::new(&b);
        let width = unique(
            s.exprs.iter().filter_map(|e| match e {
                Expr::MethodCall(c) if c.method == "take" && c.args.len() == 1 => Some(&c.args[0]),
                _ => None,
            }),
            "little endian read",
        );
        let lit = term(width, &[]);
        fixed(
            file,
            name,
            &format!("{{ Ok({ty}::from_le_bytes(self.take({lit})?.try_into()?)) }}"),
        );
        println!("def {ty}Width : Nat := {lit}");
    }
    let b = body(file, "PackV4::decode");
    let s = Sites::new(&b);
    emit(
        "offsets (first last size : Nat)",
        s.ensure("invalid Pack v4 term offsets"),
        &[
            (parse_quote!(term_offsets.first()), "first"),
            (parse_quote!(Some(&0)), "0"),
            (parse_quote!(term_offsets.last()), "last"),
            (parse_quote!(Some(&(string_bytes as u64))), "size"),
        ],
    );
    // The no-replace primitive has committed before the last fallible sync.
    println!(
        "def install {{α : Type}} (prior : Option α) (fresh : α) (written atomic synced : Bool) :=
  if written && atomic && prior.isNone then (some fresh, synced) else (prior,false)"
    );
}
