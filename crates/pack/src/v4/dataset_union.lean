import crates.pack.src.v4.matching

/-! Model the SPO projection and adjacent-row deduplication in
`PackV4::union_triples`. Physical graph and view filtering stay separate. -/
namespace DatasetUnion

open PackMatching

structure Triple where
  s : Word
  p : Word
  o : Word
  deriving BEq, DecidableEq

def spo (r : Row) : Triple := ⟨r.quad.subject, r.quad.predicate, r.quad.object⟩

private def rank3 (a b c : Word) : Nat :=
  (a.val * 4294967296 + b.val) * 4294967296 + c.val

private def tripleRank (order : Order) (t : Triple) : Nat :=
  match order with
  | .spo => rank3 t.s t.p t.o
  | .pos => rank3 t.p t.o t.s
  | .osp => rank3 t.o t.s t.p

private theorem rank3_inj {a b c x y z : Word} (eq : rank3 a b c = rank3 x y z) :
    a = x ∧ b = y ∧ c = z := by
  have hb := b.isLt
  have hc := c.isLt
  have hy := y.isLt
  have hz := z.isLt
  simp only [rank3, Nat.add_mul] at eq
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem tripleRank_inj (order : Order) {x y : Triple}
    (eq : tripleRank order x = tripleRank order y) : x = y := by
  cases x with
  | mk sx px ox =>
    cases y with
    | mk sy py oy =>
      cases order with
      | spo =>
        obtain ⟨rfl, rfl, rfl⟩ := rank3_inj eq
        rfl
      | pos =>
        obtain ⟨rfl, rfl, rfl⟩ := rank3_inj eq
        rfl
      | osp =>
        obtain ⟨rfl, rfl, rfl⟩ := rank3_inj eq
        rfl

private theorem rank_proj (order : Order) (r : Row) :
    rowRank order r = tripleRank order (spo r) * 4294967296 + r.quad.graph.val := by
  cases order <;> rfl

private theorem rank_proj_mono (order : Order) {a b : Row} (le : rowRank order a ≤ rowRank order b) :
    tripleRank order (spo a) ≤ tripleRank order (spo b) := by
  have ha := a.quad.graph.isLt
  have hb := b.quad.graph.isLt
  rw [rank_proj, rank_proj] at le
  omega

/-- Deduplicate only consecutive equal projected triples, like the iterator. -/
def adjacent : Option Triple → List Triple → List Triple
  | _, [] => []
  | previous, t :: rest =>
    if previous = some t then adjacent (some t) rest else t :: adjacent (some t) rest

private theorem adjacent_spec (order : Order) (xs : List Triple)
    (sorted : xs.Pairwise (fun a b => tripleRank order a ≤ tripleRank order b))
    (previous : Option Triple)
    (before : ∀ p, previous = some p → ∀ x ∈ xs, tripleRank order p ≤ tripleRank order x) :
    (adjacent previous xs).Nodup ∧
      ∀ x, x ∈ adjacent previous xs ↔ x ∈ xs ∧ previous ≠ some x := by
  induction xs generalizing previous with
  | nil => simp [adjacent]
  | cons head rest ih =>
    have restSpec := ih sorted.of_cons (some head) (by
      intro p equal x hx
      have hp := Option.some.inj equal
      subst p
      exact List.rel_of_pairwise_cons sorted hx)
    by_cases same : previous = some head
    · subst previous
      simp only [adjacent, ite_true]
      refine ⟨restSpec.1, fun x => ?_⟩
      rw [restSpec.2]
      constructor
      · rintro ⟨h, ne⟩
        exact ⟨List.mem_cons_of_mem _ h, ne⟩
      · rintro ⟨h, ne⟩
        rcases List.mem_cons.mp h with rfl | hRest
        · exact False.elim (ne rfl)
        · exact ⟨hRest, ne⟩
    · have noPreviousInRest : ∀ x ∈ rest, previous ≠ some x := by
        intro x hx equal
        have h1 := before x equal head (by simp)
        have h2 := List.rel_of_pairwise_cons sorted hx
        have h := tripleRank_inj order (Nat.le_antisymm h1 h2)
        exact same (h ▸ equal)
      simp only [adjacent, ite_eq_right same]
      refine ⟨List.nodup_cons.mpr ⟨fun h => (restSpec.2 head).mp h |>.2 rfl, restSpec.1⟩, ?_⟩
      intro x
      simp only [List.mem_cons, restSpec.2]
      constructor
      · rintro (rfl | ⟨hx, _⟩)
        · exact ⟨.inl rfl, same⟩
        · exact ⟨.inr hx, noPreviousInRest _ hx⟩
      · rintro ⟨rfl | hx, _⟩
        · exact .inl rfl
        · by_cases sameHead : head = x
          · exact .inl sameHead.symm
          · exact .inr ⟨hx, fun equal => sameHead (Option.some.inj equal)⟩

def unionTriples (q : Query) (pack : Pack) : List Triple :=
  adjacent none ((matchingAll { q with graph := none } pack).map spo)

/-- The selected index groups equal SPO triples even across distinct graphs.
The neighboring-row optimization therefore implements set projection. -/
theorem unionTriples_correct (q : Query) (pack : Pack) (valid : pack.Valid) :
    (unionTriples q pack).Nodup ∧
      ∀ t, t ∈ unionTriples q pack ↔ ∃ r ∈ pack.physical,
        Eligible { q with graph := none } r ∧ spo r = t := by
  let qAll := { q with graph := none }
  let order := selectOrder qAll
  have sortedRows : (matchingAll qAll pack).Pairwise (fun a b => rowRank order a ≤ rowRank order b) := by
    rw [matchingAll_eq_index_scan qAll pack valid]
    exact (valid.2 order).2.filter _
  have sortedTriples : ((matchingAll qAll pack).map spo).Pairwise
      (fun a b => tripleRank order a ≤ tripleRank order b) :=
    sortedRows.map spo (fun _ _ h => rank_proj_mono order h)
  have spec := adjacent_spec order ((matchingAll qAll pack).map spo) sortedTriples none
    (by intro p h; cases h)
  refine ⟨spec.1, ?_⟩
  intro t
  change t ∈ adjacent none ((matchingAll qAll pack).map spo) ↔ _
  rw [spec.2]
  have noneDiff : (none : Option Triple) ≠ some t := by intro h; cases h
  simp only [List.mem_map, matchingAll_iff_eligible qAll pack valid]
  exact ⟨fun ⟨⟨r, ⟨inPack, allowed⟩, eq⟩, _⟩ => ⟨r, inPack, allowed, eq⟩,
    fun ⟨r, inPack, allowed, eq⟩ => ⟨⟨r, ⟨inPack, allowed⟩, eq⟩, noneDiff⟩⟩

private def twoGraphs : Pack :=
  let rows : List Row := [⟨0, ⟨7, 1, 2, 3⟩, true⟩, ⟨1, ⟨maxWord, 1, 2, 3⟩, false⟩]
  ⟨rows, fun _ => rows⟩

#guard unionTriples {} twoGraphs == [⟨1, 2, 3⟩]
#guard unionTriples { view := .inferred } twoGraphs == [⟨1, 2, 3⟩]

end DatasetUnion
