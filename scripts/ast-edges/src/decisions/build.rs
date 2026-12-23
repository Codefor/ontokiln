use super::*;

pub(super) fn extract() {
    let file = "crates/compiler/src/v4_materialize.rs";
    let b = body(file, "profile_rules");
    let sites = Sites::new(&b);
    let Expr::MethodCall(m) = sites.ensure("UNSUPPORTED_RULE_PROFILE: unknown profile") else {
        panic!()
    };
    assert!(m.method == "contains" && m.args.len() == 1 && m.args[0] == parse_quote!(&profile));
    let Expr::Array(a) = &*m.receiver else {
        panic!()
    };
    println!(
        "def profiles : List String := [{}]",
        a.elems
            .iter()
            .map(|e| term(e, &[]))
            .collect::<Vec<_>>()
            .join(", ")
    );
    for (name, method) in [
        ("directGuard", "materialize"),
        ("preparedGuard", "materialize_with_base"),
    ] {
        let b = body(file, method);
        let sites = Sites::new(&b);
        emit(
            &format!("{name} (profile : String) (count : Nat)"),
            sites.ensure("UNSUPPORTED_RULE_PROFILE: no-rules does not accept rules"),
            &[
                (parse_quote!(profile), "profile"),
                (parse_quote!(user_rules.is_empty()), "decide (count = 0)"),
            ],
        );
    }
    let seed = body(file, "rule_seed");
    let s = Sites::new(&seed);
    let dense = s.condition(parse_quote!({
        return Cow::Borrowed(quads);
    }));
    // K5 charges one predicate scan, plus one copy scan only on the
    // sparse branch. Pin the entire loop and allocation context.
    assert_eq!(
        seed,
        parse_quote!({
            use std::borrow::Cow;
            let mut used = Vec::new();
            for rule in program {
                for atom in std::iter::once(&rule.head).chain(&rule.body) {
                    let Cell::Fixed(id) = atom[2] else {
                        return Cow::Borrowed(quads);
                    };
                    used.push(id);
                }
            }
            if used.is_empty() { return Cow::Borrowed(&[]); }
            let mut active = vec![false; terms];
            for id in used { active[id as usize] = true; }
            let keep = |q: &&Quad| active[q[2] as usize];
            let count = quads.iter().filter(keep).count();
            if #dense { return Cow::Borrowed(quads); }
            let mut selected = Vec::with_capacity(count);
            selected.extend(quads.iter().filter(keep).copied());
            Cow::Owned(selected)
        }),
        "review rule seed allocation"
    );
    emit(
        "dense (n total : Nat)",
        dense,
        &[
            (parse_quote!(count), "n"),
            (parse_quote!(quads.len()), "total"),
        ],
    );
    println!(
        "def seed (used : List Nat) (facts : List Nat) :=
  let relevant := facts.filter (fun p => decide (p ∈ used))
  if used.isEmpty then [] else if dense relevant.length facts.length then facts else relevant"
    );
    let b = body(
        "crates/compiler/src/v4_projection.rs",
        "PreparedSources::project",
    );
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        for row in type_rows {
            for (class, subjects) in row {
                subjects_by_type.entry(class).or_default().extend(subjects);
            }
        }
    }));
    emit(
        "selected (objectMatch typeMatch : Bool)",
        s.condition(parse_quote!({
            result.metadata.insert([*s, *p, *o]);
        })),
        &[
            (
                parse_quote!(
                    rule.objects
                        .as_ref()
                        .is_none_or(|values| values.contains(o))
                ),
                "objectMatch",
            ),
            (
                parse_quote!(rule.types.as_ref().is_none_or(|classes| {
                    classes.iter().any(|class| {
                        subjects_by_type
                            .get(class)
                            .is_some_and(|subjects| subjects.contains(terms[*s as usize]))
                    })
                })),
                "typeMatch",
            ),
        ],
    );
    let guards = s
        .guards
        .iter()
        .filter(|(m, _)| m == "SOURCE_PROJECTION_BUDGET_EXCEEDED")
        .map(|(_, g)| g)
        .collect::<Vec<_>>();
    assert_eq!(guards.len(), 6);
    for (i, g) in guards.iter().enumerate() {
        emit(
            &format!("projectLimit{i} (members metadata relations cap : Nat)"),
            g,
            &[
                (parse_quote!(result.members.len()), "members"),
                (parse_quote!(member_count), "members"),
                (parse_quote!(result.metadata.len()), "metadata"),
                (parse_quote!(metadata_union.len()), "metadata"),
                (parse_quote!(projection.metadata.len()), "metadata"),
                (parse_quote!(projection.relations.len()), "relations"),
                (parse_quote!(first_relations.len()), "relations"),
                (parse_quote!(max_items), "cap"),
            ],
        );
    }
    inspect();
    manifest();
}

fn inspect() {
    assert_eq!(
        body("src/identity.rs", "inspect"),
        parse_quote!({
            match stream::open(path).with_context(|| format!("read {}", path.display()))? {
                stream::Source::Inline(bytes) => inspect_bytes(&bytes),
                stream::Source::Large(file) => {
                    let data = file.decode(None)?;
                    Ok(json!({
                        "pack_version": FORMAT_VERSION,
                        "pack_sha256": data.digest,
                        "terms": data.pack.term_count(),
                        "quads": data.pack.quad_count(),
                        "metadata": data.pack.metadata(),
                        "kernel": kernel()
                    }))
                }
            }
        })
    );
    let b = body("src/identity.rs", "inspect_bytes");
    assert_eq!(b.stmts.len(), 3);
    assert_eq!(
        b.stmts[0],
        parse_quote!(let pack=PackV4::from_bytes(bytes)?;)
    );
    assert_eq!(
        *tail(&b),
        parse_quote!(Ok(json!({
            "pack_version":FORMAT_VERSION,"pack_sha256":digest,
            "terms":pack.term_count(),"quads":pack.quad_count(),"metadata":pack.metadata(),"kernel":kernel()
        })))
    );
    let sites = Sites::new(&b);
    let Expr::Macro(call) = sites.local("digest") else {
        panic!()
    };
    assert!(call.mac.path.is_ident("format"));
    let args = call
        .mac
        .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
        .unwrap();
    assert!(args.len() == 2 && args[0] == parse_quote!("{:x}"));
    let Expr::Call(c) = &args[1] else { panic!() };
    assert!(*c.func == parse_quote!(Sha256::digest) && c.args.len() == 1);
    let skip = if c.args[0] == parse_quote!(bytes) {
        String::from("0")
    } else if let Expr::Reference(r) = &c.args[0]
        && let Expr::Index(i) = &*r.expr
        && *i.expr == parse_quote!(bytes)
        && let Expr::Range(range) = &*i.index
        && range.end.is_none()
    {
        term(range.start.as_ref().unwrap(), &[])
    } else {
        panic!("unrecognized digest input")
    };
    println!("def inspect {{P H : Type}} (decode : List UInt8 → Option P) (digest : List UInt8 → H) (bytes : List UInt8) :=
  match decode bytes with
  | none => none
  | some pack => some (pack, digest (bytes.drop {skip}))");
    let b = body("crates/pack/src/v4.rs", "PackV4::finish");
    let s = Sites::new(&b);
    emit(
        "termRange (a b size : Nat)",
        s.ensure("invalid Pack v4 term boundary"),
        &[
            (parse_quote!(a), "a"),
            (parse_quote!(b), "b"),
            (parse_quote!(strings.len()), "size"),
        ],
    );
    let b = body("crates/pack/src/v4.rs", "PackV4::decode");
    let s = Sites::new(&b);
    emit(
        "endOfPack (offset size : Nat)",
        s.ensure("Pack v4 trailing bytes"),
        &[
            (parse_quote!(input.offset), "offset"),
            (parse_quote!(body.len()), "size"),
        ],
    );
}

#[rustfmt::skip]
fn manifest() {
    let file = "src/artifact.rs";
    let hex = body(file, "hex");
    emit(
        "hex (digits expected : Nat) (lower : Bool)",
        tail(&hex),
        &[
            (parse_quote!(value.len()), "digits"),
            (parse_quote!(length), "expected"),
            (
                parse_quote!(
                    value
                        .bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                ),
                "lower",
            ),
        ],
    );
    let b = body(file, "validate_manifest");
    let s = Sites::new(&b);
    emit(
        "inventory (bytes digits : Nat) (lower : Bool)",
        s.ensure("PACK_MANIFEST_INVALID|invalid Pack inventory"),
        &[
            (parse_quote!(manifest.pack.bytes), "bytes"),
            (
                parse_quote!(hex(&manifest.pack.sha256, 64)),
                "hex digits 64 lower",
            ),
        ],
    );
    emit(
        "metadata (keys : Bool) (semantics profile : String) (complete tree fingerprint : Bool)",
        s.ensure("PACK_MANIFEST_INVALID|unsupported or incomplete metadata"),
        &[
            (
                parse_quote!(manifest.metadata.as_object().is_some_and(|fields| fields.keys().all(|key| matches!(
                    key.as_str(), "semantics" | "profile_id" | "fixpoint_reached" |
                    "source_tree_digest" | "semantic_fingerprint" | "documents"
                )))),
                "keys",
            ),
            (parse_quote!(metadata.semantics), "semantics"),
            (
                parse_quote!(metadata.profile_id.is_empty()),
                "decide (profile = \"\")",
            ),
            (parse_quote!(metadata.fixpoint_reached), "complete"),
            (parse_quote!(hex(&metadata.source_tree_digest, 64)), "tree"),
            (
                parse_quote!(hex(&metadata.semantic_fingerprint, 64)),
                "fingerprint",
            ),
        ],
    );
    assert_eq!(
        body(file, "PackFormat::decode"),
        parse_quote!({ PackV4::from_bytes_with_metadata(bytes) })
    );
    assert_eq!(
        body(file, "PackFormat::same_metadata"),
        parse_quote!({ actual == expected })
    );
    let loader = body(file, "load_pack");
    let Expr::Match(m) = tail(&loader) else {
        panic!()
    };
    assert_eq!(
        *m.expr,
        parse_quote!(binding::bind::<_, _, _, _, PackFormat>(
            &bytes,
            expected,
            &manifest.pack.sha256,
            &manifest.metadata,
        ))
    );
}
