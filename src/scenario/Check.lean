import src.scenario.Contract

/-! Independent exhaustive checker for small finite scenarios. No production
code is trusted for enumeration, reference counts, extrema or sensitivity. -/
namespace Scenario

def worlds : List Axis → List World
  | [] => [[]]
  | a :: rest =>
    let tail := worlds rest
    (a.domain.filter fun v => a.known == none || a.known == some v).flatMap fun v =>
      tail.map fun w => (a.name, v) :: w

theorem worlds_exact (axes : List Axis) (w : World) : w ∈ worlds axes ↔ Legal axes w := by
  induction axes generalizing w with
  | nil => cases w <;> simp [worlds, Legal]
  | cons a rest ih =>
    cases w with
    | nil => simp [worlds, Legal]
    | cons kv tail =>
      obtain ⟨k, v⟩ := kv
      simp [worlds, Legal, ih]
      grind

def exact [DecidableEq α] (xs ys : List α) : Bool :=
  decide (xs.Nodup ∧ (∀ x ∈ xs, x ∈ ys) ∧ ∀ y ∈ ys, y ∈ xs)

theorem exact_iff [DecidableEq α] {xs ys : List α} {P : α → Prop}
    (h : ∀ x, x ∈ ys ↔ P x) : exact xs ys = true ↔ Exact xs P := by
  simp only [exact, decide_eq_true_eq, Exact, ← h]
  grind

def unknowns (p : Problem) :=
  (p.axes.filter fun a => a.known == none).map Axis.name

theorem unknowns_exact (p : Problem) (k : String) : k ∈ unknowns p ↔ Unknown p k := by
  simp [unknowns, Unknown, and_assoc]

def support (p : Problem) := ((worlds p.axes).flatMap p.answer).eraseDups

theorem support_exact (p : Problem) (r : Row) : r ∈ support p ↔ Occurs p r := by
  simp [support, Occurs, worlds_exact]

def causes (p : Problem) (r : Row) :=
  let ws := worlds p.axes
  (unknowns p).filter fun k => ws.any fun w => ws.any fun v =>
    decide (Only k w v ∧ (p.answer w).count r ≠ (p.answer v).count r)

theorem causes_exact (p : Problem) (r : Row) (k : String) :
    k ∈ causes p r ↔ Sensitive p r k := by
  simp only [causes, List.mem_filter, unknowns_exact, List.any_eq_true, worlds_exact,
    decide_eq_true_eq, Sensitive]

theorem affected_exact (p : Problem) (k : String) :
    k ∈ (support p).flatMap (causes p) ↔ ∃ r, Occurs p r ∧ Sensitive p r k := by
  simp only [List.mem_flatMap, support_exact, causes_exact]

def checkPair (alts : Answers) (r : Row) (e : Witness) : Bool :=
  match alts[e.left]?, alts[e.right]? with
  | some a, some b => decide (Only e.key a.1 b.1 ∧ a.2.count r ≠ b.2.count r)
  | _, _ => false

theorem pair_exact (alts : Answers) (r : Row) (e : Witness) :
    checkPair alts r e = true ↔ Exhibits alts r e := by
  unfold checkPair Exhibits
  cases alts[e.left]? <;> cases alts[e.right]? <;> simp

def checkRow (p : Problem) (alts : Answers) (c : Claim) : Bool :=
  let ws := worlds p.axes
  let n := fun w => (p.answer w).count c.row
  ws.all (fun w => decide (c.lo ≤ n w ∧ n w ≤ c.hi)) &&
  ws.any (fun w => n w == c.lo) && ws.any (fun w => n w == c.hi) &&
  (c.certain == decide (0 < c.lo)) &&
  exact (c.witnesses.map Witness.key) (causes p c.row) &&
  c.witnesses.all (checkPair alts c.row)

theorem row_exact (p : Problem) (alts : Answers) (c : Claim) :
    checkRow p alts c = true ↔ CorrectRow p alts c := by
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    worlds_exact, decide_eq_true_eq, beq_iff_eq, exact_iff (causes_exact p c.row),
    pair_exact, CorrectRow, and_assoc]
  apply and_congr_right
  intro bounds
  apply and_congr_right
  rintro ⟨w, hw, attains⟩
  have certain : (0 < c.lo) ↔ ∀ v, Legal p.axes v → c.row ∈ p.answer v := by
    constructor
    · exact fun pos v hv => List.count_pos_iff.mp (Nat.lt_of_lt_of_le pos (bounds v hv).1)
    · intro all
      rw [← attains]
      exact List.count_pos_iff.mpr (all w hw)
  rw [← certain, Bool.eq_iff_iff (a := c.certain) (b := decide (0 < c.lo)), decide_eq_true_eq]

def checkAsk (p : Problem) (result : Option Verdict) : Bool :=
  let ws := worlds p.axes
  if p.isAsk then
    match result with
    | none => false
    | some .always => ws.all fun w => decide ("true" ∈ p.answer w)
    | some .never => ws.all fun w => decide ("true" ∉ p.answer w)
    | some .mixed => (ws.any fun w => decide ("true" ∈ p.answer w)) &&
                      (ws.any fun w => decide ("true" ∉ p.answer w))
  else result.isNone

theorem ask_exact (p : Problem) (result : Option Verdict) :
    checkAsk p result = true ↔ CorrectAsk p result := by
  cases result with
  | none => cases h : p.isAsk <;> simp [checkAsk, CorrectAsk, h]
  | some v => cases v <;> cases h : p.isAsk <;>
    simp [checkAsk, CorrectAsk, h, List.all_eq_true, List.any_eq_true, worlds_exact]

def check (p : Problem) (out : Report) : Bool :=
  decide (out.alternatives ≠ []) &&
  exact (out.alternatives.map Prod.fst) (worlds p.axes) &&
  out.alternatives.all (fun a => decide (a.2.Perm (p.answer a.1))) &&
  exact (out.rows.map Claim.row) (support p) &&
  out.rows.all (checkRow p out.alternatives) &&
  exact out.unknown (unknowns p) &&
  exact out.affects ((support p).flatMap (causes p)) &&
  checkAsk p out.ask

/-- Both directions: reject every wrong observation, accept every correct one. -/
theorem check_iff (p : Problem) (out : Report) : check p out = true ↔ Correct p out := by
  simp only [check, Bool.and_eq_true,
    exact_iff (worlds_exact p.axes), List.all_eq_true, decide_eq_true_eq, List.perm_iff_count,
    exact_iff (support_exact p), row_exact, exact_iff (unknowns_exact p),
    exact_iff (affected_exact p), ask_exact, Correct, and_assoc]

/-- Offline use with a caller-supplied table. Missing answers (even empty ones)
and duplicate answers are errors. -/
def certify (axes : List Axis) (ask : Bool) (table : Answers) (out : Report) : Bool :=
  exact (table.map Prod.fst) (worlds axes) &&
    check ⟨axes, fun w => (table.lookup w).getD [], ask⟩ out

attribute [local congr] and_congr_right
/-- Faithfulness concerns only entries actually supplied by the caller.
Completeness of the table and report is checked, not assumed. -/
theorem certify_iff (p : Problem) (table : Answers) (out : Report)
    (faithful : ∀ a ∈ table, a.2 = p.answer a.1) :
    certify p.axes p.isAsk table out = true ↔
      Exact (table.map Prod.fst) (Legal p.axes) ∧ Correct p out := by
  rw [certify, Bool.and_eq_true, exact_iff (worlds_exact _), check_iff]
  apply and_congr_right
  intro coverage
  have eq (w : World) (hw : Legal p.axes w) : (table.lookup w).getD [] = p.answer w := by
    cases h : table.lookup w with
    | none =>
      obtain ⟨a, ha, hk⟩ := List.mem_map.mp ((coverage.2 w).mpr hw)
      have := List.lookup_eq_none_iff.mp h a ha
      simp [hk] at this
    | some rows =>
      obtain ⟨l, r, append, _⟩ := List.lookup_eq_some_iff.mp h
      exact faithful (w, rows) (by rw [append]; simp)
  let q : Problem := ⟨p.axes, fun w => (table.lookup w).getD [], p.isAsk⟩
  change Correct q out ↔ Correct p out
  unfold Correct
  apply and_congr_right
  intro _
  apply and_congr_right
  intro reported
  have each (a : World × List Row) (ha : a ∈ out.alternatives) : Legal p.axes a.1 :=
    (reported.2 _).mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have occurs : Occurs q = Occurs p := by
    funext r
    simp (config := {contextual := true}) only [q, Occurs, eq]
  have sensitive (r : Row) : Sensitive q r = Sensitive p r := by
    funext k
    simp (config := {contextual := true}) only [q, Sensitive, Unknown, eq]
  have row (c : Claim) : CorrectRow q out.alternatives c ↔ CorrectRow p out.alternatives c := by
    rw [CorrectRow, CorrectRow, sensitive]
    simp (config := {contextual := true}) only [q, eq]
  have ask : CorrectAsk q out.ask ↔ CorrectAsk p out.ask := by
    cases out.ask with
    | none => rfl
    | some v => cases v <;> simp (config := {contextual := true}) only [q, CorrectAsk, eq]
  have unknown : Unknown q = Unknown p := rfl
  have bags (a : World × List Row) (h : a ∈ out.alternatives) :
      q.answer a.1 = p.answer a.1 := eq _ (each a h)
  simp (config := {contextual := true}) only [occurs, sensitive, unknown, row, ask, bags]

end Scenario
