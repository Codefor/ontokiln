import src.scenario.Check

/-! Can the caller ignore every input not listed in affects_results, even if
several vary together? A claim about the whole product, not just a pair. -/
namespace Scenario

def project (keys : List String) (w : World) : World :=
  w.filter fun kv => keys.contains kv.1

/-- Agreement on these inputs determines the complete observed multiset. -/
def Determines (out : Report) (keys : List String) : Prop :=
  ∀ a ∈ out.alternatives, ∀ b ∈ out.alternatives,
    project keys a.1 = project keys b.1 → a.2.Perm b.2

private theorem withoutKey {k : String} {keys : List String} {w v : World}
    (absent : k ∉ keys) (one : Only k w v) : project keys w = project keys v := by
  have skip (u : World) : project keys (u.filter (·.1 != k)) = project keys u := by
    unfold project
    rw [List.filter_filter]
    congr 1
    funext a
    by_cases h : a.1 = k <;> simp [h, absent]
  rw [← skip w, ← skip v, one.2]

-- The Cartesian domain lets us move one coordinate at a time, with every
-- intermediate completion still legal. This fails for arbitrary correlated
-- subsets of the product (for instance just 00 and 11).
private theorem connected (axes : List Axis) (keys : List String) (f : World → List Row)
    (step : ∀ a ∈ axes, a.known = none → a.name ∉ keys →
      ∀ w v, Legal axes w → Legal axes v → Only a.name w v → (f w).Perm (f v))
    (w v : World) (hw : Legal axes w) (hv : Legal axes v)
    (same : project keys w = project keys v) : (f w).Perm (f v) := by
  induction axes generalizing f w v with
  | nil =>
    cases w <;> cases v <;> simp_all [Legal]
  | cons a rest ih =>
    obtain _ | ⟨⟨k, x⟩, u⟩ := w
    · simp [Legal] at hw
    obtain _ | ⟨⟨l, y⟩, t⟩ := v
    · simp [Legal] at hv
    obtain ⟨rfl, dx, fx, hu⟩ := (show k = a.name ∧ _ from hw)
    obtain ⟨rfl, dy, fy, ht⟩ := (show l = a.name ∧ _ from hv)
    have middle : Legal (a :: rest) ((a.name, y) :: u) := ⟨rfl, dy, fy, hu⟩
    have first : (f ((a.name, x) :: u)).Perm (f ((a.name, y) :: u)) := by
      by_cases eq : x = y
      · rw [eq]
      have absent : a.name ∉ keys := by
        intro present
        simp [project, present, eq] at same
      have free : a.known = none := by grind
      exact step a (by simp) free absent _ _ ⟨rfl, dx, fx, hu⟩ middle
        (by simp [Only, eq])
    apply first.trans
    apply ih (fun suffix => f ((a.name, y) :: suffix)) _ u t hu ht
    · by_cases present : a.name ∈ keys <;>
        simp [project, present] at same ⊢ <;> grind
    · intro b hb free absent s r hs hr one
      exact step b (by simp [hb]) free absent _ _ ⟨rfl, dy, fy, hs⟩ ⟨rfl, dy, fy, hr⟩
        ⟨by simp [one.1], by simp only [List.filter_cons, one.2]⟩

/-- The listed inputs are the least sufficient set, by inclusion, for the
reported answers. No assumption about the correctness of the query engine. -/
theorem least_inputs {p : Problem} {out : Report} (ok : Correct p out) (keys : List String) :
    Determines out keys ↔ ∀ k ∈ out.affects, k ∈ keys := by
  obtain ⟨_, coverage, answers, _, _, _, affects, _⟩ := ok
  have legal (a : World × List Row) (ha : a ∈ out.alternatives) : Legal p.axes a.1 :=
    (coverage.2 _).mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have seen (w : World) (hw : Legal p.axes w) : ∃ rows, (w, rows) ∈ out.alternatives := by
    obtain ⟨⟨_, rows⟩, mem, rfl⟩ := List.mem_map.mp ((coverage.2 w).mpr hw)
    exact ⟨rows, mem⟩
  constructor
  · intro determines k hk
    obtain ⟨r, _, _, w, hw, v, hv, one, different⟩ := (affects.2 k).mp hk
    obtain ⟨a, ha⟩ := seen w hw
    obtain ⟨b, hb⟩ := seen v hv
    apply Classical.byContradiction
    intro absent
    have equal := List.perm_iff_count.mp (determines _ ha _ hb (withoutKey absent one)) r
    exact different ((answers _ ha r).symm.trans (equal.trans (answers _ hb r)))
  · intro includes a ha b hb agree
    apply (List.perm_iff_count.mpr (answers _ ha)).trans
    refine List.Perm.trans ?_ (List.perm_iff_count.mpr (answers _ hb)).symm
    apply connected p.axes keys p.answer _ a.1 b.1 (legal a ha) (legal b hb) agree
    intro axis member free absent w v hw hv one
    apply List.perm_iff_count.mpr
    intro r
    apply Classical.byContradiction
    intro different
    have occurs : Occurs p r := by
      by_cases x : r ∈ p.answer w
      · exact ⟨w, hw, x⟩
      by_cases y : r ∈ p.answer v
      · exact ⟨v, hv, y⟩
      exact False.elim (different ((List.count_eq_zero_of_not_mem x).trans
        (List.count_eq_zero_of_not_mem y).symm))
    exact absent (includes _ ((affects.2 _).mpr
      ⟨r, occurs, ⟨axis, member, free, rfl⟩, w, hw, v, hv, one, different⟩))

/-- Without a separate answer key, audit coverage and summary against the
reported alternatives themselves. This does not establish query correctness. -/
def checkSummary (axes : List Axis) (ask : Bool) (out : Report) : Bool :=
  check ⟨axes, fun w => (out.alternatives.lookup w).getD [], ask⟩ out

theorem summary_sound {axes : List Axis} {ask : Bool} {out : Report}
    (h : checkSummary axes ask out = true) :
    Correct ⟨axes, fun w => (out.alternatives.lookup w).getD [], ask⟩ out ∧
    ∀ keys, Determines out keys ↔ ∀ k ∈ out.affects, k ∈ keys := by
  have ok := (check_iff _ _).mp h
  exact ⟨ok, least_inputs ok⟩

end Scenario
