use super::*;

#[test]
fn frozen_questions_and_traces_survive_delivery() -> Result<()> {
    let live = build()?;
    let temp = tempfile::tempdir()?;
    let path = temp.path().join("fixture.pack");
    live.save_pack(&path)?;
    let reloaded = OntologyEngine::load_pack(&path)?;
    let (left, right) = (Lab::new(&live)?, Lab::new(&reloaded)?);
    assert_eq!(left.version, right.version);
    let cases: Vec<Case> = serde_json::from_str(include_str!("cases.json"))?;
    assert_eq!(cases.len(), 14);
    for q in cases {
        let ask = |lab: &Lab<'_>| {
            lab.evaluate(q.sources.as_deref(), q.impact.as_deref(), &q.context, true)
        };
        let a = ask(&left)?;
        assert_eq!(a.certain, q.certain, "{}", q.id);
        assert_eq!(a.possible, q.possible, "{}", q.id);
        assert_eq!(serde_json::to_vec(&a)?, serde_json::to_vec(&ask(&right)?)?);
    }
    Ok(())
}

#[test]
fn absent_inputs_are_not_false_and_inactive_guards_do_not_decide_results() -> Result<()> {
    let engine = build()?;
    let lab = Lab::new(&engine)?;
    let panel = Some("DeliveryPanel.text");
    let a = lab.evaluate(panel, None, &Flags::from([("badge".into(), true)]), true)?;
    assert_eq!(a.alternatives.len(), 3);
    assert_eq!(a.certain, Names::from(["Campaign.badge".into()]));
    assert_eq!(
        a.unknown,
        Names::from(["partner".into(), "aliasReady".into()])
    );
    assert_eq!(a.affects_results, a.unknown);
    let normal = a
        .alternatives
        .iter()
        .find(|w| !w.requires["partner"])
        .unwrap();
    assert!(!normal.requires.contains_key("aliasReady"));
    let expression = &normal.trace["DeliveryPanel.text"]["FormatAddress"];
    assert_eq!(expression.edges["arg0"], "Order.city");
    assert_eq!(expression.edges["arg1"], "Order.detail");
    assert_eq!(
        expression.evidence.as_deref(),
        Some("checkout.go#formatAddress")
    );
    let reverse = lab.evaluate(None, Some("Order.city"), &Flags::new(), false)?;
    assert_eq!(reverse.affects_results, Names::from(["partner".into()]));
    assert!(reverse.unknown.contains("badge"));
    Ok(())
}

#[test]
fn opposite_inputs_on_shared_engine_are_isolated_and_do_not_persist() -> Result<()> {
    let engine = build()?;
    let lab = Lab::new(&engine)?;
    let start = std::sync::Barrier::new(8);
    std::thread::scope(|scope| {
        for i in 0..8 {
            let (lab, start) = (&lab, &start);
            scope.spawn(move || {
                let enabled = i % 2 == 0;
                let flags = Flags::from([
                    ("partner".into(), true),
                    ("aliasReady".into(), enabled),
                    ("badge".into(), false),
                ]);
                start.wait();
                let answer = lab
                    .evaluate(Some("DeliveryPanel.text"), None, &flags, false)
                    .unwrap();
                let field = if enabled {
                    "Order.alias"
                } else {
                    "Order.postcode"
                };
                assert_eq!(answer.certain, Names::from([field.into()]));
                assert!(answer.possible.is_empty() && answer.unknown.is_empty());
            });
        }
    });
    let ask = "PREFIX x: <urn:ontokiln:lab:> ASK { ?s (x:selected|x:requestValue) ?o }";
    let result: Value = serde_json::from_slice(&engine.query(ask, View::Closure)?)?;
    assert_eq!(result["boolean"], false);
    assert_eq!(Lab::new(&engine)?.version, lab.version);
    Ok(())
}

#[test]
fn unknown_identifiers_and_unbounded_completion_are_rejected() -> Result<()> {
    let engine = build()?;
    let mut lab = Lab::new(&engine)?;
    let panel = Some("DeliveryPanel.text");
    assert!(
        lab.evaluate(None, Some("missing"), &Flags::new(), false)
            .is_err()
    );
    assert!(
        lab.evaluate(panel, None, &Flags::from([("typo".into(), false)]), false)
            .is_err()
    );
    lab.flags.extend((0..6).map(|i| format!("extra{i}")));
    assert!(lab.evaluate(panel, None, &Flags::new(), false).is_err());
    Ok(())
}

// Independent expected fields for every complete assignment, from checkout.go.
// Quantify all 3^3 partial inputs, including every missing/false distinction.
#[test]
fn every_partial_input_partitions_the_eight_complete_assignments() -> Result<()> {
    let engine = build()?;
    let lab = Lab::new(&engine)?;
    let keys = ["partner", "aliasReady", "badge"];
    for code in 0..27 {
        let mut context = Flags::new();
        let mut rest = code;
        for key in keys {
            if rest % 3 != 0 {
                context.insert(key.into(), rest % 3 == 2);
            }
            rest /= 3;
        }
        let a = lab.evaluate(Some("DeliveryPanel.text"), None, &context, false)?;
        let mut expected = vec![];
        for i in 0..8 {
            let full: Flags = keys
                .iter()
                .enumerate()
                .map(|(bit, key)| ((*key).into(), i & (1 << bit) != 0))
                .collect();
            let covers = |m: &Flags| m.iter().all(|(k, v)| full[k] == *v);
            if !covers(&context) {
                continue;
            }
            let mut fields = if !full["partner"] {
                Names::from(["Order.city".into(), "Order.detail".into()])
            } else if full["aliasReady"] {
                Names::from(["Order.alias".into()])
            } else {
                Names::from(["Order.postcode".into()])
            };
            if full["badge"] {
                fields.insert("Campaign.badge".into());
            }
            let paths: Vec<_> = a
                .alternatives
                .iter()
                .filter(|w| covers(&w.requires))
                .collect();
            assert_eq!(paths.len(), 1, "{context:?} {full:?}");
            assert_eq!(paths[0].results, fields);
            expected.push(fields);
        }
        let all: Names = expected.iter().flatten().cloned().collect();
        let (certain, possible): (Names, Names) = all
            .into_iter()
            .partition(|f| expected.iter().all(|set| set.contains(f)));
        assert_eq!((a.certain, a.possible), (certain, possible), "{context:?}");
    }
    Ok(())
}

#[test]
fn treating_every_candidate_as_active_overstates_dependencies() -> Result<()> {
    let engine = build()?;
    let reply: Value = serde_json::from_slice(&engine.query(
        "PREFIX x: <urn:ontokiln:lab:> SELECT DISTINCT ?field WHERE {
        x:DeliveryPanel.text (x:input|x:candidate)+ ?field . ?field a x:SourceField }",
        View::Closure,
    )?)?;
    let naive = reply["results"]["bindings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| local(&row["field"]))
        .collect::<Result<Names>>()?;
    let mut counts = (0, 0, 0);
    for case in serde_json::from_str::<Vec<Case>>(include_str!("cases.json"))? {
        if matches!(case.id.as_str(), "V1" | "V2" | "V3" | "V4") {
            counts.0 += naive.intersection(&case.certain).count();
            counts.1 += naive.difference(&case.certain).count();
            counts.2 += case.certain.difference(&naive).count();
        }
    }
    assert_eq!(counts, (6, 14, 0));
    Ok(())
}
