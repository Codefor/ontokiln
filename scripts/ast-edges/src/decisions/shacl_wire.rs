use super::*;

pub(super) fn extract() {
    let file = "src/shacl/wire.rs";
    let list_room = body("src/shacl.rs", "list_room");
    emit(
        "shaclListRoom (items : Nat) : Bool",
        tail(&list_room),
        &[(parse_quote!(items), "items")],
    );
    fixed(
        "src/shacl.rs",
        "rdf_list",
        r#"{
        const NIL: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>";
        const FIRST: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>";
        const REST: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>";
        let mut node = head;
        let mut result = vec![];
        let mut seen = BTreeSet::new();
        while node != NIL {
            ensure!(seen.insert(node) && list_room(result.len()), "invalid or oversized SHACL list");
            result.push(shapes.one_term(node, FIRST)?);
            node = shapes.one_term(node, REST)?;
        }
        Ok(result)
    }"#,
    );
    fixed("src/shacl.rs", "Value::prepare", "{ Ok(rows) }");
    fixed(
        file,
        "charge",
        r#"{
        let Some(after) = remaining.checked_sub(bytes) else {
            return false;
        };
        *remaining = after;
        true
    }"#,
    );
    println!(
        "def shaclWireCharge (remaining bytes : Nat) : Option Nat :=
        if bytes ≤ remaining then some (remaining - bytes) else none"
    );
    let bound = body(file, "string_bound");
    let Expr::MethodCall(add) = tail(&bound) else {
        panic!("expected SHACL string charge");
    };
    let Expr::MethodCall(mul) = &*add.receiver else {
        panic!("expected SHACL escape expansion");
    };
    assert_eq!(add.method, "saturating_add");
    assert_eq!(mul.method, "saturating_mul");
    assert_eq!(*mul.receiver, parse_quote!(text.len()));
    assert_eq!((mul.args.len(), add.args.len()), (1, 1));
    assert_eq!(bound.stmts.len(), 1);
    let expansion = term(&mul.args[0], &[]);
    let framing = term(&add.args[0], &[]);
    println!(
        "def shaclWireStringBytes (length wordMax : Nat) : Nat :=
        min (min (length * {expansion}) wordMax + {framing}) wordMax"
    );
    fixed(
        file,
        "fits",
        r#"{
        if depth == 0 {
            return false;
        }
        match row {
            Value::Null => charge(remaining, 4),
            Value::Bool(_) => charge(remaining, 5),
            Value::String(text) => charge(remaining, string_bound(text)),
            Value::Array(rows) => {
                charge(remaining, 2) && rows.iter().all(|part|
                    charge(remaining, 1) && fits(part, depth - 1, remaining))
            }
            Value::Object(fields) => {
                charge(remaining, 2) && fields.iter().all(|(key, part)| {
                    charge(remaining, string_bound(key).saturating_add(2))
                        && fits(part, depth - 1, remaining)
                })
            }
            Value::Number(_) => false,
        }
    }"#,
    );
    fixed(
        file,
        "WireViolation::bounded",
        r#"{
        let mut remaining = COMPACT_BYTES;
        if fits(&row, COMPACT_DEPTH, &mut remaining) {
            return Ok(Self::Compact(to_raw_value(&row)?));
        }
        Ok(Self::Tree(row))
    }"#,
    );
    fixed(
        file,
        "WireViolation::prepare",
        r#"{
        rows.into_iter().map(|row| {
            check_scope(scope)?;
            Self::bounded(row)
        }).collect()
    }"#,
    );
    fixed(file, "WireViolation::extend", "{ rows.extend(more); }");
    let mixed = body(file, "compare_compact");
    let mixed_sites = Sites::new(&mixed);
    let safe = mixed_sites.condition(parse_quote!({
        return encoded.cmp(scratch);
    }));
    emit(
        "shaclWireUsePreview (encodedStarts scratchStarts : Bool) : Bool",
        safe,
        &[
            (parse_quote!(encoded.starts_with(scratch)), "encodedStarts"),
            (parse_quote!(scratch.starts_with(encoded)), "scratchStarts"),
        ],
    );
    assert_eq!(
        mixed,
        parse_quote!({
            let encoded = left.get().as_bytes();
            scratch.clear();
            if let Some(focus) = first_report_focus(right) {
                scratch.extend_from_slice(b"{\"focus_node\":");
                serde_json::to_writer(&mut *scratch, focus).expect("JSON value written to a vector");
                if #safe {
                    return encoded.cmp(scratch);
                }
                scratch.clear();
            }
            serde_json::to_writer(&mut *scratch, right).expect("JSON value written to a vector");
            encoded.cmp(scratch)
        }),
        "review SHACL mixed row comparison"
    );
    println!(
        "def shaclWireMixedOrder (encoded preview whole : List UInt8) : Ordering :=
        if shaclWireUsePreview (preview.isPrefixOf encoded) (encoded.isPrefixOf preview)
        then compare encoded preview else compare encoded whole"
    );
    fixed(
        file,
        "WireViolation::sort",
        r#"{
        profile::begin_report();
        let mut compare_trees = compare_report_rows();
        let mut scratch = Vec::new();
        rows.sort_by(|left, right| match (left, right) {
            (Self::Compact(a), Self::Compact(b)) => a.get().cmp(b.get()),
            (Self::Tree(a), Self::Tree(b)) => compare_trees(a, b),
            (Self::Compact(a), Self::Tree(b)) => compare_compact(a, b, &mut scratch),
            (Self::Tree(a), Self::Compact(b)) => compare_compact(b, a, &mut scratch).reverse(),
        });
    }"#,
    );
    println!(
        "def shaclWireOrder (compactA compactB : Bool)
        (rawA treeA rawB treeB : List UInt8) : Ordering :=
        match compactA, compactB with
        | true, true => compare rawA rawB
        | false, false => compare treeA treeB
        | true, false => compare rawA treeB
        | false, true => (compare rawB treeA).swap"
    );
    fixed(
        file,
        "WireViolation::dedup",
        r#"{
        rows.dedup_by(|left, right| match (left, right) {
            (Self::Compact(a), Self::Compact(b)) => a.get() == b.get(),
            (Self::Tree(a), Self::Tree(b)) => a == b,
            (Self::Compact(a), Self::Tree(b)) | (Self::Tree(b), Self::Compact(a)) => {
                serde_json::from_str::<Value>(a.get()).expect("serialized compact violation") == *b
            }
        });
    }"#,
    );
    println!(
        "def shaclWireSame {{R : Type}} [DecidableEq R] (compactA compactB : Bool)
        (rawA rawB : List UInt8) (treeA treeB decodedA decodedB : R) : Bool :=
        match compactA, compactB with
        | true, true => decide (rawA = rawB)
        | false, false => decide (treeA = treeB)
        | true, false => decide (decodedA = treeB)
        | false, true => decide (decodedB = treeA)"
    );
    let structs = |path: &str| {
        syn::parse_file(&std::fs::read_to_string(path).unwrap())
            .unwrap()
            .items
    };
    let compact = unique(
        structs(file).into_iter().filter_map(|item| match item {
            syn::Item::Enum(item) if item.ident == "WireViolation" => Some(item),
            _ => None,
        }),
        "SHACL compact row serializer",
    );
    assert_eq!(
        compact,
        parse_quote!(
            #[derive(serde::Serialize)]
            #[serde(untagged)]
            pub(crate) enum WireViolation {
                Compact(Box<RawValue>),
                Tree(Value),
            }
        )
    );
    for (name, expected) in [
        (
            "COMPACT_BYTES",
            parse_quote!(
                const COMPACT_BYTES: usize = 4096;
            ),
        ),
        (
            "COMPACT_DEPTH",
            parse_quote!(
                const COMPACT_DEPTH: usize = 4;
            ),
        ),
    ] {
        let actual = unique(
            structs(file).into_iter().filter_map(|item| match item {
                syn::Item::Const(item) if item.ident == name => Some(item),
                _ => None,
            }),
            "SHACL compact row bound",
        );
        assert_eq!(actual, expected);
    }
    for (name, expected) in [
        (
            "Validation",
            parse_quote!(
                #[derive(serde::Serialize)]
                pub(crate) struct Validation<R> {
                    #[serde(rename = "checked_shapes")]
                    pub(crate) checked: usize,
                    pub(crate) conforms: bool,
                    pub(crate) report: ValidationReport<R>,
                    #[serde(rename = "violations")]
                    pub(crate) count: usize,
                }
            ),
        ),
        (
            "ValidationReport",
            parse_quote!(
                #[derive(serde::Serialize)]
                pub(crate) struct ValidationReport<R> {
                    conforms: bool,
                    coverage: Vec<Value>,
                    engine: Value,
                    kernel: Value,
                    target_count: usize,
                    violations: Vec<R>,
                }
            ),
        ),
    ] {
        let actual = unique(
            structs("src/shacl.rs")
                .into_iter()
                .filter_map(|item| match item {
                    syn::Item::Struct(item) if item.ident == name => Some(item),
                    _ => None,
                }),
            "SHACL report envelope",
        );
        assert_eq!(actual, expected);
    }
}
