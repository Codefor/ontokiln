use super::*;

// Interpret the two-cursor loop only for lexicographic GSPO keys. The
// physical rank used by the proof is the common order, not either local ID.
#[rustfmt::skip]
pub(super) fn extract() {
    let file = "src/diff.rs";
    assert_eq!(body(file,"key"), syn::parse_str::<Block>(r##"{
    let q = pack.quad(row)?;
    Some((q[0] == DEFAULT_GRAPH, q.map(|id| pack.term(id))))
}"##).unwrap());
    let b = body(file, "facts");
    let sites = Sites::new(&b);
    let drop = sites.condition(parse_quote!({ closure.removed.record(limit, row); }));
    let add = sites.condition(parse_quote!({ closure.added.record(limit, row); }));
    let changed = unique(sites.exprs.iter().filter_map(|e| match e {
        Expr::If(c) if c.then_branch.stmts.len()==3 && matches!(&c.cond.as_ref(), Expr::Binary(_)) => Some(&*c.cond),
        _ => None,
    }),"physical transition");
    assert_eq!(b, parse_quote!({
    let mut asserted = Delta::default();
    let mut inferred = Delta::default();
    let mut closure = Delta::default();
    let (mut i, mut j) = (0, 0);
    loop {
        let (left, right) = (key(a, i), key(b, j));
        let order = match (&left, &right) {
            (None, None) => break,
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (Some(l), Some(r)) => l.cmp(r),
        };
        let old = (order != Ordering::Greater).then(|| a.is_asserted(i));
        let new = (order != Ordering::Less).then(|| b.is_asserted(j));
        if #changed {
            let row = left.filter(|_| old.is_some()).or(right).unwrap().1;
            if let Some(explicit) = old {
                let view = if explicit {
                    &mut asserted
                } else {
                    &mut inferred
                };
                view.removed.record(limit, row);
                if #drop {
                    closure.removed.record(limit, row);
                }
            }
            if let Some(explicit) = new {
                let view = if explicit {
                    &mut asserted
                } else {
                    &mut inferred
                };
                view.added.record(limit, row);
                if #add {
                    closure.added.record(limit, row);
                }
            }
        }
        i += usize::from(old.is_some());
        j += usize::from(new.is_some());
    }
    json!({"asserted":asserted,"inferred":inferred,"closure":closure})
}));
    emit("change (old new : Option Bool)", changed, &[(parse_quote!(old),"old"),(parse_quote!(new),"new")]);
    for (s,x) in [("gone",drop),("arrived",add)] {
        emit(&format!("{s} (old new : Option Bool)"), x, &[
            (parse_quote!(old.is_none()), "old.isNone"), (parse_quote!(new.is_none()), "new.isNone")
        ]);
    }
    let b = body(file, "compare_answers");
    emit("projection (xs ys : List String)", Sites::new(&b).ensure("SELECT projection mismatch"),
        &[(parse_quote!(a["head"]["vars"]), "xs"), (parse_quote!(b["head"]["vars"]), "ys")]);
    assert_eq!(b, syn::parse_str::<Block>(r##"{
    if let (Some(x), Some(y)) = (a["boolean"].as_bool(), b["boolean"].as_bool()) {
        return Ok(json!({"before":x,"after":y,"changed":x!=y}));
    }
    ensure!(
        a["head"]["vars"] == b["head"]["vars"],
        "SELECT projection mismatch"
    );
    let x = a["results"]["bindings"]
        .as_array()
        .context("missing SELECT rows")?;
    let y = b["results"]["bindings"]
        .as_array()
        .context("missing SELECT rows")?;
    Ok(
        json!({"vars":a["head"]["vars"], "before":x.len(), "after":y.len(),
        "rows":bag(x,y,limit)?, "sequence_changed":x!=y}),
    )
}"##).unwrap());
    let b = body(file,"compare_files");
    emit("shapes (leftEmpty rightEmpty embedded : Bool)", Sites::new(&b).ensure("invalid Shapes selection"),
        &[(parse_quote!(files.before_shapes.is_empty()),"leftEmpty"),(parse_quote!(files.after_shapes.is_empty()),"rightEmpty"),
            (parse_quote!(files.embedded),"embedded")]);
    Sites::new(&b).sequence(syn::parse_str::<Block>(r##"{    let (x, y) = (
        sources(&files.before_shapes)?,
        sources(&files.after_shapes)?,
    );
    let shapes = if files.embedded {
        Some(Shapes::Embedded)
    } else if x.is_empty() {
        None
    } else {
        Some(Shapes::External(&x, &y))
    };
    let recipes = match (&files.before_recipe, &files.after_recipe) {
        (Some(l), Some(r)) => Some((Recipe::read(l)?, Recipe::read(r)?)),
        (None, None) => None,
        _ => anyhow::bail!("both rule receipts required"),
    };
    let (a, first, load_a) = load(before).context("before")?;
    let (b, second, load_b) = load(after).context("after")?;
    let plan = Plan {
        queries: &queries,
        shapes,
        recipes: recipes.as_ref().map(|(l, r)| (l, r)),
        samples: files.samples,
        options: controlled::Options {
            max_rows: Some(files.max_rows),
            ..Default::default()
        },
    };
    let mut result = compare(&a, &b, &plan)?;
    result["before"]["pack_sha256"] = json!(first);
    result["after"]["pack_sha256"] = json!(second);
    result["metrics"]["load"] = json!({"before":load_a,"after":load_b});
    Ok(result)
}"##).unwrap());
    assert_eq!(body(file,"load"),syn::parse_str::<Block>(r##"{
    let start = Measurement::start();
    let bytes = fs::read(path).with_context(|| path.display().to_string())?;
    let engine = OntologyEngine::from_pack(PackV4::from_bytes(&bytes)?)?;
    let digest = sha(&bytes);
    drop(bytes);
    Ok((engine, digest, start.finish("load_and_hash")))
}"##).unwrap());
    assert_eq!(body(file,"identity"),syn::parse_str::<Block>(r##"{
    let meta = pack.metadata();
    json!({"profile":meta.profile_id,"source_tree_digest":meta.source_tree_digest,
        "semantic_fingerprint":meta.semantic_fingerprint,"quads":pack.quad_count()})
}"##).unwrap());
    assert_eq!(body(file,"validate"),syn::parse_str::<Block>(r##"{
    let start = Measurement::start();
    let report = if let Some(s) = sources {
        ensure!(!s.is_empty(), "missing external Shapes");
        engine.validate_shape_sources(s, None, None, 64)?
    } else {
        engine.validate(None, None, None, 64)?
    };
    let phase = start.finish("validate");
    let digests: Vec<_> = sources
        .unwrap_or_default()
        .iter()
        .map(|s| &s.expected_sha256)
        .collect();
    Ok((
        json!({"shape_sha256":digests,"embedded":sources.is_none(),"targets":report["report"]["target_count"],
        "conforms":report["conforms"],"violations":report["violations"]}),
        report,
        phase,
    ))
}"##).unwrap());
    assert_eq!(body(file,"compare"),syn::parse_str::<Block>(r##"{
    let (old, new) = (a.pack(), b.pack());
    let documents = |p: &PackV4| {
        p.metadata()
            .documents
            .iter()
            .map(|d| json!(d))
            .collect::<Vec<_>>()
    };
    let docs = bag(&documents(old), &documents(new), plan.samples)?;
    let rules = if let Some((x, y)) = plan.recipes {
        x.explainer(old).context("before recipe")?;
        y.explainer(new).context("after recipe")?;
        let names = |r: &Recipe| {
            r.rules.iter().map(|rule|json!({"id":rule.rule_id,"sha256":sha(&serde_json::to_vec(rule).expect("serializable rule"))})).collect::<Vec<_>>()
        };
        let (l, r) = (names(x), names(y));
        json!({"user_rules":bag(&l,&r,plan.samples)?,"sequence_changed":l!=r})
    } else {
        Value::Null
    };
    let start = Measurement::start();
    let changes = facts(old, new, plan.samples);
    let phase = start.finish("compare_facts");
    let queries = plan
        .queries
        .iter()
        .map(|(name, text)| query(a, b, name, text, plan))
        .collect::<Result<Vec<_>>>()?;
    let shacl = if let Some(mode) = &plan.shapes {
        let (before, after) = match mode {
            Shapes::Embedded => (None, None),
            Shapes::External(x, y) => (Some(*x), Some(*y)),
        };
        let (x, l, old_time) = validate(a, before).context("before Shapes")?;
        let (y, r, new_time) = validate(b, after).context("after Shapes")?;
        let left = l["report"]["violations"]
            .as_array()
            .context("before report")?;
        let right = r["report"]["violations"]
            .as_array()
            .context("after report")?;
        json!({"before":x,"after":y,"violations":bag(left,right,plan.samples)?,
               "metrics":{"before":old_time,"after":new_time}})
    } else {
        Value::Null
    };
    Ok(
        json!({"format":"ontokiln-pack-diff/v1","before":identity(old),"after":identity(new),
        "blank_nodes":"local-labels-only","samples_per_direction":plan.samples,
        "documents":docs,"rules":rules,"facts":changes,"queries":queries,"shacl":shacl,
        "metrics":{"facts":phase}}),
    )
}"##).unwrap());
    assert_eq!(body(file,"query"),syn::parse_str::<Block>(r##"{
    let mut result = json!({"sha256":sha(text.as_bytes()),"path":path});
    for (name, view) in [
        ("asserted", View::Asserted),
        ("inferred", View::Inferred),
        ("closure", View::Closure),
    ] {
        let read = |engine: &OntologyEngine| -> Result<(Value, controlled::Report)> {
            let response = controlled::query(engine, text, view, &plan.options);
            ensure!(
                response.report.status == controlled::Status::Complete,
                "{path} {name}: {:?} {:?}",
                response.report.status,
                response.report.error
            );
            Ok((
                serde_json::from_slice(&response.answer.context("missing answer")?)?,
                response.report,
            ))
        };
        let (left, old) = read(a).context("before")?;
        let (right, new) = read(b).context("after")?;
        result[name] = compare_answers(&left, &right, plan.samples)?;
        result["metrics"][name] = json!({"before":old,"after":new});
    }
    Ok(result)
}"##).unwrap());
}
