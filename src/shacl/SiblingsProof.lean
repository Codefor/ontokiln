import crates.pack.src.v4.RdfWire
import DecisionRust
import src.engine.ReadContract
import src.engine.ContractDecisions
import src.shacl.budget

namespace CoreV4.AP09

theorem follow (p disjoint : Nat) (v : String) :
    Captured.followSibling p disjoint v =
      ContractDecisions.followSibling (decide (p = disjoint)) (decide (v = "true")) := by
  simp [Captured.followSibling, ContractDecisions.followSibling]

/-- The whole sibling set can be shared by multiple parents. -/
theorem reachable (p disjoint : Nat) (v : String) (seen links : List Nat) (child : Nat) :
    child ∈ (if Captured.followSibling p disjoint v then seen ++ links else seen) ↔
      child ∈ seen ∨ (p = disjoint ∧ v = "true" ∧ child ∈ links) := by
  simp [Captured.followSibling]
  split <;> simp_all <;> grind

theorem counter09 : Captured.followSibling 1 1 "true" = true := by decide

/-- The JSON envelope keeps the aggregate's entire violation sequence.
Constructing a JSON array from owned values is the Rust library boundary. -/
theorem violation_rows {R : Type} (rows coverage : List R) :
    Captured.shaclViolationRows rows coverage = rows := by rfl

theorem counter09report :
    Captured.shaclViolationRows [3, 1, 2, 1] [9] = ([3, 1, 2, 1] : List Nat) := by decide

/-- The Rust sort uses fresh compact UTF-8 bytes for each side of each
comparison. The source check fixes buffer clearing and serializer inputs.
The pinned JSON serializer and stable slice sort are library boundaries. -/
theorem violation_order {R : Type} (encode : R → List UInt8) (rows : List R) :
    rows.mergeSort (fun a b => (Captured.shaclViolationOrder (encode a) (encode b)).isLE) =
      rows.mergeSort (fun a b => (ContractDecisions.violationOrder (encode a) (encode b)).isLE) := by rfl

theorem counter09sort :
    Captured.shaclViolationOrder [92, 34] [92, 92] = .lt := by decide

private theorem compare_after_header (head left right : List UInt8) :
    compare (head ++ left) (head ++ right) = compare left right := by
  induction head with
  | nil => rfl
  | cons b head ih => simp [Ordering.then, ih]

private theorem compare_with_suffix (left right leftTail rightTail : List UInt8)
    (notLeft : ¬ left <+: right) (notRight : ¬ right <+: left) :
    compare (left ++ leftTail) (right ++ rightTail) = compare left right := by
  induction left generalizing right with
  | nil => exact False.elim (notLeft List.nil_prefix)
  | cons a left ih =>
    cases right with
    | nil => exact False.elim (notRight List.nil_prefix)
    | cons b right =>
      have h : (compare a b == .eq) = true → a = b := by simp
      simp only [List.cons_append, List.compare_eq_compareLex, List.compareLex_cons_cons]
      cases eq : compare a b with
      | lt => rfl
      | gt => rfl
      | eq =>
        have same : a = b := h (by simp [eq])
        subst b
        exact congrArg (Ordering.eq.then) (ih right
          (fun p => notLeft (List.cons_prefix_cons.mpr ⟨rfl, p⟩))
          (fun p => notRight (List.cons_prefix_cons.mpr ⟨rfl, p⟩)))

/-- The first string field contributes a shared header and the encoded
focus bytes. A differing byte before either value ends fixes the entire
comparison, irrespective of the fields that follow. -/
theorem focus_order (head left right leftTail rightTail scratchLeft scratchRight : List UInt8) :
    Captured.shaclReportOrder (some (left, right))
      (head ++ (left ++ leftTail)) (head ++ (right ++ rightTail)) scratchLeft scratchRight =
    ContractDecisions.violationOrder (head ++ (left ++ leftTail)) (head ++ (right ++ rightTail)) := by
  simp only [Captured.shaclReportOrder, Captured.shaclFocusPrefixSafe, Captured.shaclUseWholeRow,
    Captured.shaclViolationOrder, ContractDecisions.violationOrder]
  by_cases a : left.isPrefixOf right = true
  · simp [a]
  by_cases b : right.isPrefixOf left = true
  · simp [b]
  have af : left.isPrefixOf right = false := by cases h : left.isPrefixOf right <;> simp_all
  have bf : right.isPrefixOf left = false := by cases h : right.isPrefixOf left <;> simp_all
  simp [af, bf]
  rw [compare_after_header, compare_with_suffix left right leftTail rightTail
    (fun p => a (List.isPrefixOf_iff_prefix.mpr p))
    (fun p => b (List.isPrefixOf_iff_prefix.mpr p))]

theorem focus_fallback (left right scratchLeft scratchRight : List UInt8) :
    Captured.shaclReportOrder none left right scratchLeft scratchRight =
      ContractDecisions.violationOrder left right := by rfl

theorem counter09focus :
    Captured.shaclReportOrder (some ([1], [1])) [1, 3] [1, 2] [] [] = .gt ∧
    Captured.shaclReportOrder none [2] [1] [0] [0] = .gt := by decide

open ShaclBudget.Memo in
/-- Once the request check passes, reading a cached sequence without
cloning it gives the result and state of the original budgeted visit. -/
theorem cached_conforms {K R E : Type} [DecidableEq K]
    (errors : Errors E) (depth work : Nat) (body : Body K (List R) E)
    (s : State K (List R)) (k : K) (rows : List R) (hit : s.cache k = some rows) :
    (Except.ok (Captured.cachedShaclConforms rows.isEmpty), s) =
      ((run errors depth work body s k).1.map List.isEmpty, (run errors depth work body s k).2) := by
  simp [run, hit, Captured.cachedShaclConforms, Except.map]

theorem counter09cache :
    Captured.cachedShaclConforms true = true ∧ Captured.cachedShaclConforms false = false := by decide

/-- The two borrowed lookups select the same ordered pair as the owned key. -/
theorem cached_visit_key {R : Type} (shape focus : Nat) (entries : Nat × Nat → Option R) :
    entries (Captured.shaclCacheKey shape focus) = entries (shape, focus) := by rfl

theorem counter09cache_key : Captured.shaclCacheKey 3 7 = (3, 7) := by decide

open ShaclBudget.Memo in
/-- Forwarding an owned report on a cache hit preserves every row, the
original work counter and all other visit state. The native Vec and Value
clone operations are the copy boundary. -/
theorem cached_report {K R E : Type} [DecidableEq K]
    (errors : Errors E) (depth work : Nat) (body : Body K (List R) E)
    (s : State K (List R)) (k : K) (rows : List R) (hit : s.cache k = some rows) :
    (Except.ok (Captured.cachedShaclReport rows), s) = run errors depth work body s k := by
  simp [run, hit, Captured.cachedShaclReport]

theorem counter09cache_report :
    Captured.cachedShaclReport [3, 1, 3] = ([3, 1, 3] : List Nat) := by decide

open RDF RDF.Paths

theorem direct_only (wrong closed reified nested empty allLocal : Bool) :
    Captured.wholeGraph wrong closed reified nested empty allLocal = false ↔
      ¬wrong ∧ ¬closed ∧ ¬reified ∧ ¬nested ∧ ¬empty ∧ allLocal := by
  simp [Captured.wholeGraph, and_assoc]

theorem path_order (v : List Term) (edge : String → Rel) (ps : List Path)
    (rev : Bool) (x y : Term) :
    let children := ps.map (fun p => orient p rev)
    follows v edge (if Captured.reversePath rev then children.reverse else children) x y ↔
      (if rev then follows v edge ps y x else follows v edge ps x y) := by
  exact (nativeSteps_exact v edge ps rev).2 _ _

theorem link_set :
    Captured.links = ["property","target","node","not","and","or","xone",
      "qualifiedValueShape","path","inversePath","alternativePath","zeroOrMorePath",
      "oneOrMorePath","zeroOrOnePath","in","languageIn","ignoredProperties","sparql",
      "prefixes","declare","targetType","parameter","validator"] := by decide

/-- One step represents one pop and all its discovered children. 'todo'
is the not-yet-visited stack. A node already on the stack is not lost
when reached again via a logical list, blank node or sibling dependency. -/
inductive Scan (next : Nat → List Nat) : List Nat → List Nat → List Nat → Prop
  | stop (done : List Nat) : Scan next done [] done
  | pop {done todo out : List Nat} {x : Nat} :
      Scan next (x::done) (((next x).filter fun z => decide (z ∉ x::done ++ todo)) ++ todo)
        out → Scan next done (x::todo) out

def Invariant (next : Nat → List Nat) (done todo : List Nat) :=
  ∀ x ∈ done, ∀ y ∈ next x, y ∈ done ++ todo

theorem dependency_closure (next : Nat → List Nat) (done todo out : List Nat)
    (run : Scan next done todo out) (inv : Invariant next done todo) :
    (∀ x ∈ done ++ todo, x ∈ out) ∧ Invariant next out [] ∧
    (∀ keep : Nat → Prop, (∀ x ∈ done ++ todo, keep x) →
      (∀ x, keep x → ∀ y ∈ next x, keep y) → ∀ x ∈ out, keep x) := by
  induction run with
  | stop done => simp_all
  | @pop seen pending result x _ ih =>
    let more := ((next x).filter fun z => decide (z ∉ x::seen ++ pending)) ++ pending
    have old : ∀ z ∈ seen ++ x::pending, z ∈ (x::seen) ++ more := by
      simp [more]; grind
    have fresh : Invariant next (x::seen) more := by
      intro a ha y hy
      rcases List.mem_cons.mp ha with rfl | prior
      · simp [more]; grind
      exact old _ (inv a prior y hy)
    obtain ⟨preserve, closed, least⟩ := ih fresh
    refine ⟨fun z hz => preserve _ (old _ hz),closed,fun keep init step => least keep ?_ step⟩
    intro z hz
    have root := init x (by simp)
    simp at hz
    by_cases extra : z ∈ next x
    · exact step x root z extra
    apply init
    simp
    grind

theorem local_values (g : List Triple) (focus : Resource) (pred : String) (o : Term) :
    o ∈ (g.filterMap fun t =>
      if t.subject = focus ∧ t.predicate = pred then some t.object else none) ↔
      (⟨focus,pred,o⟩ : Triple) ∈ g := by
  simp
  constructor
  · rintro ⟨⟨s,p,v⟩,h,ok⟩
    simp at ok
    grind
  · exact fun h => ⟨_,h,by simp⟩

theorem key_injective (a b : List (List UInt8)) :
    a.map Captured.framed = b.map Captured.framed ↔ a = b := by
  constructor
  · intro h
    simpa [List.map_map, Function.comp_def, Captured.framed] using
      congrArg (List.map Prod.snd) h
  · exact fun h => by rw [h]

theorem fail_closed (g : Validation.Graph) (jobs : List Validation.Job) (focus : Option Term)
    (n : Nat) :
    (if Captured.depth n then Validation.report g jobs focus else none) = none ↔
      n = 0 ∨ ∃ j ∈ jobs, Validation.foci g j.targets focus = none ∨
        ∃ ns, Validation.foci g j.targets focus = some ns ∧ ∃ x ∈ ns, j.visit g x = none := by
  cases n <;> simp [Captured.depth, Product.report_failure]

open RDF.Wire

def keyBytes : List Bytes → Bytes
  | [] => []
  | x :: xs => le 8 (Captured.framed x).1 ++ (Captured.framed x).2 ++ keyBytes xs

/-- A length prefix disambiguates adjacent terms even when the content
contains zero bytes, separators, or the encoding of another prefix. -/
theorem framed_key (a b : List Bytes) (ha : ∀ x ∈ a, x.length < 256^8)
    (hb : ∀ x ∈ b, x.length < 256^8) (same : keyBytes a = keyBytes b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp [keyBytes,le] at same
  | cons x xs ih =>
    cases b with
    | nil => simp [keyBytes,le] at same
    | cons y ys =>
      simp only [keyBytes,Captured.framed,List.append_assoc] at same
      have front := congrArg (List.take 8) same
      have take8 (n : Nat) (s : Bytes) : (le 8 n ++ s).take 8 = le 8 n :=
        by simpa only [le_length] using List.take_left (l₁ := le 8 n) (l₂ := s)
      rw [take8,take8] at front
      have h := congrArg number front
      rw [number_le _ _ (ha x (by simp)), number_le _ _ (hb y (by simp))] at h
      rw [h] at same
      have rest := List.append_cancel_left same
      have v := congrArg (List.take x.length) rest
      rw [List.take_left, h, List.take_left] at v
      subst y
      exact congrArg _ (ih ys (fun z hz => ha z (by simp [hz]))
        (fun z hz => hb z (by simp [hz])) (List.append_cancel_left rest))

end CoreV4.AP09
