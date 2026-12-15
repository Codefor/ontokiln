import crates.pack.src.v4.Iteration
import crates.pack.src.v4.RdfRows
import crates.pack.src.v4.matching_kernel.IndexProof
import crates.pack.src.v4.dataset_union

/-! The production graph-erasing iterator refines the independent default graph
projection, including termination and rejection of repeated triples. -/

open Aeneas Aeneas.Std Result ontokiln_pack.v4

namespace PackMatching.Source

open DatasetUnion (Triple adjacent spo)

private abbrev RawTriple := Aeneas.Std.Array U32 3#usize

private def decodeTriple (t : RawTriple) : Triple :=
  ⟨word (t.val[0]?.getD 0#u32), word (t.val[1]?.getD 0#u32), word (t.val[2]?.getD 0#u32)⟩

private theorem getWord {n : Usize} (a : Aeneas.Std.Array U32 n) (i : Usize)
    (inside : i.val < n.val) :
    Aeneas.Std.Array.index_usize a i = .ok (a.val[i.val]?.getD 0#u32) := by
  have hi : i.val < a.val.length := by simpa using inside
  simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hi]

private theorem same_triple_spec (previous : Option RawTriple) (current : RawTriple) :
    matching_kernel.same_triple previous current =
      .ok (decide (previous.map decodeTriple = some (decodeTriple current))) := by
  cases previous with
  | none => rfl
  | some p =>
    simp [matching_kernel.same_triple, getWord, decodeTriple, UScalar.eq_equiv, word, Fin.ext_iff]
    split_ifs <;> simp_all

private def rawProject (q : RawQuad) : RawTriple :=
  .make 3#usize [digit q 1, digit q 2, digit q 3]

private theorem project_correct (item : Item) (r : Row) (eq : decodeItem item = observe r) :
    decodeTriple (rawProject item.2) = spo r := by
  have h := congrArg Prod.snd eq
  change decodeQuad item.2 = r.quad at h
  simp [decodeTriple, rawProject, spo, ← h, decodeQuad]

private def pending (m : matching_kernel.Matches) (previous : Option RawTriple) : List Triple :=
  adjacent (previous.map decodeTriple) (((remaining m).filter (matchesRow (decodeQuery m.query))).map spo)

private abbrev loop :=
  matching_kernel.UnionTriples.Insts.CoreIterTraitsIteratorIteratorArrayU323.next_loop
private abbrev unionNext :=
  matching_kernel.UnionTriples.Insts.CoreIterTraitsIteratorIteratorArrayU323.next

private def IterValid (m : matching_kernel.Matches) : Prop :=
  InBounds m.quads m.permutation ∧ m.end.val ≤ m.permutation.val.length

private theorem union_loop (m : matching_kernel.Matches) (previous : Option RawTriple)
    (valid : IterValid m) :
    loop m previous ⦃ out =>
      IterValid out.2.1 ∧
      match out.1 with
      | none => pending m previous = []
      | some t => (remaining out.2.1).length < (remaining m).length ∧
          pending m previous = decodeTriple t :: pending out.2.1 out.2.2 ⦄ := by
  unfold loop
  rw [matching_kernel.UnionTriples.Insts.CoreIterTraitsIteratorIteratorArrayU323.next_loop.eq_def]
  apply Aeneas.Std.WP.spec_bind (next_correct m valid.1 valid.2)
  rintro ⟨out, after⟩ ⟨hquads, _, hindex, hlimit, hquery, observed⟩
  dsimp only at hquads hindex hlimit hquery observed
  have validAfter : IterValid after := by simpa [IterValid, hquads, hindex, hlimit] using valid
  have stepFacts := step_spec (matchesRow (decodeQuery m.query)) (remaining m)
  cases h : PackMatching.step (matchesRow (decodeQuery m.query)) (remaining m) with
  | none =>
    have noItem : out = none := by cases out <;> simp_all [stepObservation]
    rw [h] at stepFacts
    simp [noItem, validAfter, pending, stepFacts, adjacent]
  | some p =>
    rcases p with ⟨row, rest⟩
    rw [h] at stepFacts
    obtain ⟨small, filtered⟩ := stepFacts
    cases out with
    | none => simp [stepObservation, h] at observed
    | some item =>
      have ⟨itemEq, restEq⟩ : decodeItem item = observe row ∧ remaining after = rest := by
        simpa [stepObservation, h] using observed
      have consumes : (remaining after).length < (remaining m).length := by simpa [restEq] using small
      have projected := project_correct item row itemEq
      rcases item with ⟨id, quad⟩
      simp only [getWord _ _ (by decide : (1#usize).val < (4#usize).val),
        getWord _ _ (by decide : (2#usize).val < (4#usize).val),
        getWord _ _ (by decide : (3#usize).val < (4#usize).val),
        Aeneas.Std.bind_ok, same_triple_spec]
      change (if decide (previous.map decodeTriple = some (decodeTriple (rawProject quad)))
        then loop after previous
        else .ok (some (rawProject quad), after, some (rawProject quad))) ⦃ _ ⦄
      rw [projected]
      by_cases same : previous.map decodeTriple = some (spo row)
      · simp only [same, decide_true, ↓reduceIte]
        have pendingEq : pending m previous = pending after previous := by
          simp [pending, filtered, restEq, hquery, same, adjacent]
        apply Aeneas.Std.WP.spec_mono (union_loop after previous validAfter)
        rintro ⟨out, final, prev⟩ ⟨ok, spec⟩
        refine ⟨ok, ?_⟩
        cases out with
        | none => exact pendingEq.trans spec
        | some t => exact ⟨Nat.lt_trans spec.1 consumes, pendingEq.trans spec.2⟩
      · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte,
          Aeneas.Std.WP.spec_ok]
        exact ⟨validAfter, consumes, by simp [pending, filtered, restEq, hquery, adjacent, same, projected]⟩
termination_by (remaining m).length
decreasing_by exact consumes

private def drainUnion : Nat → matching_kernel.UnionTriples → Result (List Triple)
  | 0, _ => .fail .assertionFailure
  | fuel + 1, state => do
    let (item, after) ← unionNext state
    match item with
    | none => .ok []
    | some item => do
        let tail ← drainUnion fuel after
        .ok (decodeTriple item :: tail)

private theorem drain_union (fuel : Nat) (state : matching_kernel.UnionTriples)
    (valid : IterValid state.matches) (enough : (remaining state.matches).length < fuel) :
    drainUnion fuel state ⦃ ts => ts = pending state.matches state.previous ⦄ := by
  induction fuel generalizing state with
  | zero => omega
  | succ fuel ih =>
    unfold drainUnion unionNext
      matching_kernel.UnionTriples.Insts.CoreIterTraitsIteratorIteratorArrayU323.next
    simp only [Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (union_loop state.matches state.previous valid)
    rintro ⟨out, after, prev⟩ ⟨ok, spec⟩
    change Aeneas.Std.bind (.ok (out, (⟨after, prev⟩ : matching_kernel.UnionTriples)))
      (fun (item, after) => match item with
        | none => .ok []
        | some t => do
          let tail ← drainUnion fuel after
          .ok (decodeTriple t :: tail)) ⦃ _ ⦄
    rw [Aeneas.Std.bind_ok]
    cases out with
    | none =>
      rw [Aeneas.Std.WP.spec_ok]
      exact spec.symm
    | some t =>
      have small : (remaining after).length < (remaining state.matches).length := spec.1
      apply Aeneas.Std.WP.spec_bind (ih ⟨after, prev⟩ ok (by dsimp; omega))
      intro tail ht
      rw [Aeneas.Std.WP.spec_ok]
      exact (congrArg (List.cons (decodeTriple t)) ht).trans spec.2.symm

private def queryUnion (s p o : Option U32) (view : matching_kernel.View) :=
  (⟨s, p, o, none, view⟩ : matching_kernel.Query)

def runUnion (pack : ontokiln_pack.v4.PackV4) (s p o : Option U32) (view : matching_kernel.View) :
    Result (List Triple) := do
  let state ← ontokiln_pack.v4.PackV4.union_triples pack s p o view
  drainUnion (state.matches.permutation.val.length + 1) state

/-- Recover the actual Pack words consumed by the downstream Dataset.
This inverse is only used for observation, never for reading the Pack. -/
def rawOf (t : Triple) : Array U32 3#usize :=
  .make 3#usize [unword t.s, unword t.p, unword t.o]

private theorem raw_back (t : RawTriple) : rawOf (decodeTriple t) = t := by
  have back (n : U32) : unword (word n) = n := UScalar.eq_of_val_eq (unword_val _)
  apply Aeneas.Std.Array.ext
  have len : t.val.length = 3 := by simp
  obtain ⟨s,p,o,h⟩ := List.length_eq_three.mp len
  simp [rawOf, decodeTriple, h, back]

private theorem unbind {α β : Type} {m : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind m k = .ok y) : ∃ x, m = .ok x ∧ k x = .ok y := by
  cases m <;> simp_all

private theorem emitted (n : Nat) (m : matching_kernel.UnionTriples) (xs : List Triple)
    (h : drainUnion n m = .ok xs) :
    Iteration.Emits (fun s x t => unionNext s = .ok (x,t)) m (xs.map rawOf) := by
  induction n generalizing m xs with
  | zero => simp [drainUnion] at h
  | succ n ih =>
    rw [drainUnion] at h
    obtain ⟨⟨out, after⟩, one, rest⟩ := unbind h
    cases out with
    | none =>
      have eq : [] = xs := Result.ok_injective rest
      subst xs
      exact ⟨after, one⟩
    | some x =>
      obtain ⟨ys, tail, eq⟩ := unbind rest
      have e : decodeTriple x :: ys = xs := Result.ok_injective eq
      subst xs
      rw [List.map_cons, raw_back]
      exact ⟨after, one, ih after ys tail⟩

theorem union_emits (p : PackV4) (s pred o : Option U32) (v : matching_kernel.View)
    (xs : List Triple) (result : runUnion p s pred o v = .ok xs) :
    ∃ m, PackV4.union_triples p s pred o v = .ok m ∧
      Iteration.Emits (fun i x j =>
        matching_kernel.UnionTriples.Insts.CoreIterTraitsIteratorIteratorArrayU323.next i =
          .ok (x,j)) m (xs.map rawOf) := by
  unfold runUnion at result
  obtain ⟨m, start, h⟩ := unbind result
  exact ⟨m, start, emitted _ _ _ h⟩

theorem union_after_acceptance (pack : ontokiln_pack.v4.PackV4)
    (s p o : Option U32) (view : matching_kernel.View)
    (accepted : ontokiln_pack.v4.matching.PackV4.index_integrity pack = .ok .Valid) :
    runUnion pack s p o view ⦃ ts =>
      ts.Nodup ∧ ∀ t, t ∈ ts ↔ ∃ r ∈ (Storage.ofPack pack).model.physical,
        Eligible (decodeQuery (queryUnion s p o view)) r ∧ spo r = t ⦄ := by
  let store := Storage.ofPack pack
  let q := queryUnion s p o view
  have checked := index_integrity_establishes_validity pack
  rw [accepted, Aeneas.Std.WP.spec_ok] at checked
  have valid := checked rfl
  unfold runUnion ontokiln_pack.v4.PackV4.union_triples
    ontokiln_pack.v4.matching.PackV4.matching matching_kernel.UnionTriples.new
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (init_correct store q valid)
  intro m ⟨hq, _, hi, hquery, limit, rest⟩
  have iv : IterValid m := by
    refine ⟨?_, limit⟩
    rw [hq, hi]
    exact valid.2 _
  have enough : (remaining m).length < m.permutation.val.length + 1 := by
    apply Nat.lt_succ_of_le
    unfold remaining window
    calc
      _ ≤ ((resolved m.quads m.asserted m.permutation).drop m.cursor.val).length :=
        List.length_take_le' _ _
      _ ≤ (resolved m.quads m.asserted m.permutation).length :=
        (List.drop_sublist _ _).length_le
      _ = _ := by simp [resolved]
  apply Aeneas.Std.WP.spec_mono (drain_union _ ⟨m, none⟩ iv enough)
  intro ts ht
  have same : ts = DatasetUnion.unionTriples (decodeQuery q) store.model := by
    rw [ht]
    simp only [pending, Option.map_none, hquery, rest, DatasetUnion.unionTriples, matchingAll]
    rw [collect_eq_filter _ _ _ (Nat.le_succ _)]
    rfl
  rw [same]
  exact DatasetUnion.unionTriples_correct (decodeQuery q) store.model valid.1

/-- Enumerating all visible SPOs and decoding them returns exactly the RDF
default graph, once per triple. The two representation assumptions concern
physical rows only, never the output of the iterator. -/
theorem rdf_union_after_acceptance (pack : ontokiln_pack.v4.PackV4)
    (v : matching_kernel.View) (d : RdfRows.Dictionary)
    (accepted : ontokiln_pack.v4.matching.PackV4.index_integrity pack = .ok .Valid)
    (faithful : RdfRows.Faithful d (Storage.ofPack pack).model.physical) :
    runUnion pack none none none v ⦃ ts =>
      (ts.map (RdfRows.decode d)).Nodup ∧ ∀ t, t ∈ ts.map (RdfRows.decode d) ↔
        RDF.defaultGraph (RdfRows.interpret d (Storage.ofPack pack).model.physical)
          (RdfRows.view (decodeView v)) t ⦄ := by
  apply Aeneas.Std.WP.spec_mono (union_after_acceptance pack none none none v accepted)
  intro ts h
  exact RdfRows.decoded_union d _ faithful (decodeView v) ts h.1 h.2

/-- Both premises hold simultaneously on nonempty physical storage. -/
theorem rdf_union_witness (q : RawQuad) (d : RdfRows.Dictionary) :
    ∃ p : ontokiln_pack.v4.PackV4, p.quads.val = [q] ∧
      ontokiln_pack.v4.matching.PackV4.index_integrity p = .ok .Valid ∧
      RdfRows.Faithful d (Storage.ofPack p).model.physical := by
  obtain ⟨p, one, accepted⟩ := singleton_accepted q
  refine ⟨p, one, accepted, ?_⟩
  have one' : (Storage.ofPack p).quads.val = [q] := by simp [Storage.ofPack, alloc.vec.Vec.deref, one]
  constructor <;> simp [Storage.model, one', List.range_succ]

/-- info: 'PackMatching.Source.union_after_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms union_after_acceptance

end PackMatching.Source
