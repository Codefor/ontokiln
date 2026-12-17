import src.shacl.RdfValidation

/-! SHACL report semantics. Preserve RDF term identity for focus and value.
Failure is observable at the whole request, even after earlier violations.
Only identical results collapse under the engine's report policy. -/
namespace RDF.Validation

def atNode (base : Violation) (focus value : Term) : Violation :=
  { base with focus, value := some value }

theorem identity (base : Violation) (f v g w : Term) :
    atNode base f v = atNode base g w ↔ f = g ∧ v = w := by
  simp [atNode]

theorem map_failure {α β : Type} (xs : List α) (f : α → Option β) :
    xs.mapM f = none ↔ ∃ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x <;> cases t : xs.mapM f <;> simp [h, ← ih, t]

theorem qualified_failure (lookup : Term → Shape) (child : Term) (disjoint : Bool)
    (children : List Term) (lo : Nat) (hi : Option Nat) (g : Graph) (x : Term) (vs : List Term) :
    qualified lookup child disjoint children lo hi g x vs = none ↔
      ∃ v ∈ vs, lookup child g v = none ∨
        ∃ other ∈ siblings child disjoint children, lookup other g v = none := by
  let test := fun v => (lookup child g v).bind fun passed =>
    qualifies passed (siblings child disjoint children) (fun id => lookup id g v)
  have fail (v) : test v = none ↔ lookup child g v = none ∨
      ∃ other ∈ siblings child disjoint children, lookup other g v = none := by
    cases h : lookup child g v <;> simp [test,h,qualifies_failure]
  have aux (acc : List Term) : List.filterAuxM test vs acc = none ↔ ∃ v ∈ vs, test v = none := by
    induction vs generalizing acc with
    | nil => simp [List.filterAuxM]
    | cons v vs ih =>
      cases h : test v <;> simp [List.filterAuxM,h,ih]
  have all : vs.filterM test = none ↔ ∃ v ∈ vs, test v = none := by
    rw [← aux []]
    unfold List.filterM
    cases List.filterAuxM test vs [] <;> simp
  change ((vs.filterM test).bind (cardinality lo hi g x)) = none ↔ _
  simp only [fail] at all
  rw [← all]
  cases vs.filterM test <;> simp [cardinality]

theorem shape_failure (path : Option Paths.Path) (checks : List Constraint) (g : Graph) (x : Term) :
    shape path checks g x = none ↔ ∃ c ∈ checks,
      c g x (match path with | none => [x] | some p => Paths.values g x p) = none := by
  let vs := match path with | none => [x] | some p => Paths.values g x p
  change ((checks.mapM (fun (c : Constraint) => c g x vs)).bind fun outcomes => some (outcomes.all id)) = none ↔
    ∃ c ∈ checks, c g x vs = none
  rw [← map_failure checks (fun c => c g x vs)]
  cases checks.mapM (fun c => c g x vs) <;> simp

/-- A failed target or a failed visit in any group vetoes publication. -/
theorem report_failure (g : Graph) (selected : List Job) (focus : Option Term) :
    report g selected focus = none ↔ ∃ job ∈ selected,
      foci g job.targets focus = none ∨
      ∃ ns, foci g job.targets focus = some ns ∧ ∃ x ∈ ns, job.visit g x = none := by
  let batch := fun job : Job => do
    let ns ← foci g job.targets focus
    let rows ← ns.mapM (job.visit g)
    return ((job.shape,ns),rows.flatten)
  have veto (job : Job) : batch job = none ↔ foci g job.targets focus = none ∨
      ∃ ns, foci g job.targets focus = some ns ∧ ∃ x ∈ ns, job.visit g x = none := by
    cases h : foci g job.targets focus with
    | none => simp [batch,h]
    | some ns =>
      cases k : ns.mapM (job.visit g) <;> simp [batch,h,← map_failure,k]
  have failed := map_failure selected batch
  simp only [veto] at failed
  rw [← failed]
  change ((selected.mapM batch).bind (fun groups =>
    some (Report.mk (groups.map Prod.fst) (distinct (groups.flatMap Prod.snd))))) = none ↔ _
  cases selected.mapM batch <;> simp

abbrev Coverage := List (Term × List Term)
abbrev Inspect := Term → Term → Option (List Violation)

def work (groups : Coverage) := groups.flatMap fun (s,ns) => ns.map (s, ·)

def trace (visit : Inspect) : List (Term × Term) → Option (List Violation)
  | [] => some []
  | (s,n) :: todo => do
    let rows ← visit s n
    return rows ++ (← trace visit todo)

/-- The groups describe the selected jobs, including those with zero
targets. Require only the result of one local visit at each scheduled node. -/
inductive Prepared (g : Graph) (focus : Option Term) (visit : Inspect) :
    List Job → Coverage → Prop where
  | nil : Prepared g focus visit [] []
  | cons {job : Job} {group : Term × List Term} {js : List Job} {gs : Coverage}
      (ok : job.shape = group.1 ∧ foci g job.targets focus = some group.2 ∧
        ∀ n ∈ group.2, job.visit g n = visit group.1 n)
      (tail : Prepared g focus visit js gs) : Prepared g focus visit (job :: js) (group :: gs)

private theorem block (visit : Inspect) (s : Term) (localVisit : Term → Option (List Violation))
    (ns : List Term) (todo : List (Term × Term)) (ok : ∀ n ∈ ns, localVisit n = visit s n) :
    trace visit (ns.map (s, ·) ++ todo) =
      ((ns.mapM localVisit).bind fun rows => (trace visit todo).map (rows.flatten ++ ·)) := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.map_cons,List.cons_append,trace,List.mapM_cons,ok _ List.mem_cons_self,
      ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))]
    cases visit s n <;> cases ns.mapM localVisit <;> cases trace visit todo <;> simp

/-- Flattening the nested reference evaluation preserves the complete
report, including failure before deduplication. -/
theorem report_trace {g : Graph} {focus : Option Term} {visit : Inspect}
    {selected : List Job} {groups : Coverage} (ok : Prepared g focus visit selected groups) :
    report g selected focus = (trace visit (work groups)).map (fun xs => ⟨groups,distinct xs⟩) := by
  let one := fun job : Job => do
    let ns ← foci g job.targets focus
    let rows ← ns.mapM (job.visit g)
    return ((job.shape,ns),rows.flatten)
  have aux : (selected.mapM one).map (fun ys => (ys.map Prod.fst,ys.flatMap Prod.snd)) =
      (trace visit (work groups)).map (fun xs => (groups,xs)) := by
    induction ok with
    | nil => rfl
    | @cons j a js gs h _ ih =>
      obtain ⟨shape,targets,eq⟩ := h
      rw [List.mapM_cons]
      rcases a with ⟨s,ns⟩
      change _ = (trace visit (ns.map (s, ·) ++ work gs)).map _
      rw [block visit s (j.visit g) ns _ eq]
      have start : one j = (ns.mapM (j.visit g)).map (fun rows => ((s,ns),rows.flatten)) := by
        simp [one,targets,shape]
        cases ns.mapM (j.visit g) <;> rfl
      rw [start]
      cases left : js.mapM one <;> cases right : trace visit (work gs) <;>
        simp [left,right] at ih
      · cases ns.mapM (j.visit g) <;> rfl
      · cases ns.mapM (j.visit g) <;> simp [ih.1,ih.2]
  have done := congrArg (Option.map (fun (pair : Coverage × List Violation) =>
    Report.mk pair.1 (distinct pair.2))) aux
  simp only [Option.map_map,Function.comp_def] at done
  change ((selected.mapM one).bind (fun gs => some (Report.mk (gs.map Prod.fst)
    (distinct (gs.flatMap Prod.snd))))) = _
  rw [← done]
  cases selected.mapM one <;> rfl

end RDF.Validation
