use super::*;

pub(super) fn extract() {
    let file = "src/delivery.rs";
    fixed(
        file,
        "Recipe::new",
        r##"{
        let meta = pack.metadata();
        let receipt = Self {
            format: "ontokiln-recipe/v1".into(),
            semantic_fingerprint: meta.semantic_fingerprint.clone(),
            source_tree_digest: meta.source_tree_digest.clone(),
            profile: meta.profile_id.clone(),
            rules: rules.to_vec(),
        };
        receipt.explainer(pack)?;
        Ok(receipt)
    }"##,
    );
    fixed(
        file,
        "Recipe::read",
        r##"{
        let mut body: serde_json::Value = serde_json::from_slice(&std::fs::read(path)?)?;
        if let Some(nested) = body.get_mut("recipe") {
            return Ok(serde_json::from_value(nested.take())?);
        }
        Ok(serde_json::from_value(body)?)
    }"##,
    );

    let b = body(file, "Recipe::explainer");
    let [_, Stmt::Macro(m), _] = &*b.stmts else {
        panic!()
    };
    let args = m
        .mac
        .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
        .unwrap();
    assert!(m.mac.path.is_ident("ensure") && args.len() == 2);
    emit(
        "receipt (format profile current fp stored src tree : String)",
        &args[0],
        &[
            (parse_quote!(self.format), "format"),
            (parse_quote!(self.profile), "profile"),
            (parse_quote!(meta.profile_id), "current"),
            (parse_quote!(self.semantic_fingerprint), "fp"),
            (parse_quote!(meta.semantic_fingerprint), "stored"),
            (parse_quote!(self.source_tree_digest), "src"),
            (parse_quote!(meta.source_tree_digest), "tree"),
        ],
    );
    assert_eq!(
        *tail(&b),
        parse_quote!(Ok(explain::Explainer::new(pack, &self.rules)?))
    );
    let file = "crates/compiler/src/v4_materialize/witness.rs";
    fixed(
        file,
        "Explainer::explain",
        r##"{
        validate_target(target)?;
        let (root, _) = locate(self.pack, target)?;
        if limits.max_steps == 0 {
            return Err(Error::Exhausted);
        }
        let mut search = Search::new(self.pack, limits.max_visits);
        if !self.pack.is_asserted(root) {
            if limits.max_steps < 2 {
                return Err(Error::Exhausted);
            }
            search.find(root, &self.rules)?;
        }
        let proof = Proof {
            snapshot: self.snapshot.clone(),
            steps: search.render(root, limits.max_steps, &self.rules)?,
        };
        self.verify(target, &proof, limits.max_steps)?;
        Ok(proof)
    }"##,
    );
    fixed(
        file,
        "Entry::instantiate",
        r##"{
        if premises.len() != self.code.body.len() {
            return Err(Error::InvalidProof);
        }
        let mut env = vec![None; self.code.variables];
        for (pattern, &row) in self.code.body.iter().zip(premises) {
            let q = pack.quad(row).ok_or(Error::InvalidProof)?;
            if !binding::bind_atom(pattern, q, &mut env).0 {
                return Err(Error::InvalidProof);
            }
        }
        if !self.allows(pack, &env)
            || binding::atom_pattern(&self.code.head, &env) != head.map(Some)
        {
            return Err(Error::InvalidProof);
        }
        self.slots
            .iter()
            .zip(env)
            .map(|(name, id)| Ok((name.clone(), value(pack, id.ok_or(Error::InvalidProof)?))))
            .collect()
    }"##,
    );
    fixed(
        file,
        "Entry::allows",
        r##"{
        self.code.filters.iter().all(|&(check, slot)| {
            let Some(id) = env[slot] else { return false };
            if id == DEFAULT_GRAPH {
                return false;
            }
            pack.term(id)
                .and_then(|s| s.parse::<oxrdf::Term>().ok())
                .is_some_and(|t| filters::holds(check, crate::v4::term_kind(&t)))
        })
    }"##,
    );
    fixed(
        file,
        "locate",
        r##"{
    let term = |s: &str| pack.term_id(s).ok_or(Error::NotFound);
    let g = target
        .0
        .as_deref()
        .map(term)
        .transpose()?
        .unwrap_or(DEFAULT_GRAPH);
    pack.matching(
        Some(term(&target.1)?),
        Some(term(&target.2)?),
        Some(term(&target.3)?),
        Some(g),
        View::Closure,
    )
    .next()
    .ok_or(Error::NotFound)
}"##,
    );
    fixed(
        file,
        "fact",
        r##"{
    Fact(
        value(pack, g),
        spelling(pack, s),
        spelling(pack, p),
        spelling(pack, o),
    )
}"##,
    );
    fixed(
        file,
        "Step::fact",
        r##"{
        match self {
            Self::Asserted { fact, .. } | Self::Apply { fact, .. } => fact,
        }
    }"##,
    );

    let b = body(file, "Explainer::new");
    let s = Sites::new(&b);
    let last=unique(s.exprs.iter().filter_map(|e|match e{
        Expr::If(c) if matches!(&*c.cond,Expr::Binary(x) if *x.left==parse_quote!(!original)) => Some(&*c.cond),
        _=> None,
    }),"original no-rules identity");
    emit(
        "recipeRejected (original : Bool) (fp stored : String)",
        last,
        &[
            (parse_quote!(original), "original"),
            (parse_quote!(fingerprint), "fp"),
            (parse_quote!(meta.semantic_fingerprint), "stored"),
        ],
    );
    assert_eq!(
        b,
        parse_quote!({
            let meta = pack.metadata();
            let profile = meta.profile_id.as_str();
            if !matches!(
                profile,
                "no-rules-v1" | "rdfs-supported-v1" | "datalog-v1" | "rdfs-property-chain-v1"
            ) {
                return Err(Error::Unsupported);
            }
            let tree = format!(
                "{:x}",
                Sha256::digest(serde_json::to_vec(&meta.documents).expect("serializable documents"))
            );
            if !meta.fixpoint_reached
                || tree != meta.source_tree_digest
                || (profile == "no-rules-v1" && !user_rules.is_empty())
            {
                return Err(Error::SnapshotMismatch);
            }
            let mut recipe = profile_rules(profile).map_err(|_| Error::Unsupported)?;
            if profile == "rdfs-property-chain-v1" {
                let quads: Vec<_> = [
                    "<http://www.w3.org/2002/07/owl#propertyChainAxiom>",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>",
                    "<http://www.w3.org/2002/07/owl#inverseOf>",
                ]
                .iter()
                .filter_map(|p| pack.term_id(p))
                .flat_map(|p| pack.matching(None, Some(p), None, None, View::Asserted))
                .map(|(_, q)| q)
                .collect();
                recipe.extend(
                    super::property_chain_rules(pack.terms(), &quads)
                        .map_err(|_| Error::SnapshotMismatch)?,
                );
            }
            recipe.extend_from_slice(user_rules);
            let normalized = normalize_rules(&recipe).map_err(|_| Error::SnapshotMismatch)?;
            let encoded = serde_json::to_vec(&(profile, &normalized)).expect("serializable rules");
            let fingerprint = format!(
                "{:x}",
                Sha256::new()
                    .chain_update(&tree)
                    .chain_update(encoded)
                    .finalize()
            );
            let original = profile == "no-rules-v1"
                && meta.semantic_fingerprint
                    == format!(
                        "{:x}",
                        Sha256::digest(format!("pack-v4:no-rules-v1:{tree}"))
                    );
            if #last {
                return Err(Error::SnapshotMismatch);
            }
            let mut terms = HashMap::new();
            for rule in &normalized {
                for token in std::iter::once(&rule.head).chain(&rule.body).flatten() {
                    if token != "DEFAULT" && !token.starts_with('?') {
                        terms.insert(
                            token.as_str(),
                            pack.term_id(token).ok_or(Error::SnapshotMismatch)?,
                        );
                    }
                }
            }
            let program = compile_rules(&normalized, &terms).map_err(|_| Error::SnapshotMismatch)?;
            let rules: Vec<_> = normalized
                .into_iter()
                .zip(program)
                .map(|(r, code)| Entry {
                    name: r.rule_id,
                    slots: r.slots,
                    code,
                })
                .collect();
            let by_name = rules
                .iter()
                .enumerate()
                .map(|(i, r)| (r.name.clone(), i))
                .collect();
            Ok(Self {
                pack,
                rules,
                by_name,
                snapshot: Snapshot {
                    profile_id: meta.profile_id.clone(),
                    source_tree_digest: tree,
                    semantic_fingerprint: meta.semantic_fingerprint.clone(),
                },
            })
        }),
        "review Explainer::new"
    );
    let b = body(file, "Explainer::verify");
    let s = Sites::new(&b);
    let [.., Stmt::Expr(Expr::If(last), None), Stmt::Expr(_, None)] = &*b.stmts else {
        panic!("review Explainer::verify tail")
    };
    let unused = &last.cond;
    assert_eq!(
        b,
        parse_quote!({
            validate_target(target)?;
            if proof.snapshot != self.snapshot {
                return Err(Error::SnapshotMismatch);
            }
            if proof.steps.len() > max_steps {
                return Err(Error::Exhausted);
            }
            if proof.steps.last().map(Step::fact) != Some(target) {
                return Err(Error::InvalidProof);
            }
            let mut rows = Vec::new();
            let mut used = vec![false; proof.steps.len()];
            let mut seen = BTreeSet::new();
            for step in &proof.steps {
                let (row, quad) = locate(self.pack, step.fact()).map_err(|_| Error::InvalidProof)?;
                if !seen.insert(row) {
                    return Err(Error::InvalidProof);
                }
                match step {
                    Step::Asserted {
                        document_id,
                        sha256,
                        ..
                    } => {
                        if !self.pack.is_asserted(row)
                            || !self.pack.sources(row).is_some_and(|ids| {
                                ids.iter().any(|&id| {
                                    let d = &self.pack.metadata().documents[id as usize];
                                    d.document_id == *document_id && d.sha256 == *sha256
                                })
                            })
                        {
                            return Err(Error::InvalidProof);
                        }
                    }
                    Step::Apply {
                        rule,
                        refs,
                        bindings,
                        ..
                    } => {
                        let entry = &self.rules[*self.by_name.get(rule).ok_or(Error::InvalidProof)?];
                        if self.pack.is_asserted(row) || refs.len() != entry.code.body.len() {
                            return Err(Error::InvalidProof);
                        }
                        let mut premises = Vec::new();
                        for &index in refs {
                            premises.push(*rows.get(index).ok_or(Error::InvalidProof)?);
                            used[index] = true;
                        }
                        if entry.instantiate(self.pack, quad, &premises)? != *bindings {
                            return Err(Error::InvalidProof);
                        }
                    }
                }
                rows.push(row);
            }
            if #unused {
                return Err(Error::InvalidProof);
            }
            Ok(())
        }),
        "review Explainer::verify"
    );
    let invalid: Block = parse_quote!({
        return Err(Error::InvalidProof);
    });
    let arity=unique(s.exprs.iter().filter_map(|e|match e {
        Expr::If(c) if c.then_branch==invalid && matches!(&*c.cond,Expr::Binary(x) if *x.left==parse_quote!(self.pack.is_asserted(row)))=>Some(&*c.cond),
        _=>None,
    }),"derived arity");
    emit(
        "refusedRule (asserted : Bool) (refs arity : Nat)",
        arity,
        &[
            (parse_quote!(self.pack.is_asserted(row)), "asserted"),
            (parse_quote!(refs.len()), "refs"),
            (parse_quote!(entry.code.body.len()), "arity"),
        ],
    );
    println!(
        "def deliverProof {{α : Type}} (check : α → Bool) (candidate : Option α) :=
  candidate.bind fun proof => if check proof then some proof else none"
    );
}
