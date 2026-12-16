import ManifestRust
import src.query.Derived
import crates.reasoner.src.v4.Probes

/-! Q2. The visitor in query_with_derived calls charge_derived exactly once
per successful row. The reference counts all occurrences and the cardinality
of their union. No order is imposed on the concrete set. -/
open Aeneas Aeneas.Std ontokiln.engine
open scoped Aeneas
open RDF RDF.Derived RDF.Algebra

namespace DerivedBudget
variable {S : Type} {api : DerivedFacts S Triple} {view : S → List Triple}

/-- Operations of the request-local set. Size is requested only for a
representable set. Insertion is used only when there is room. -/
structure SetLaw (api : DerivedFacts S Triple) (view : S → List Triple) : Prop where
  size : ∀ s, (view s).length ≤ U64.max →
    ∃ n, api.size s = .ok n ∧ n.val = (view s).length
  known : ∀ s x, api.known s x = .ok (decide (x ∈ view s))
  insert : ∀ s x, (view s).Nodup → (view s).length < U64.max →
    ∃ t, api.remember s x = .ok (decide (x ∉ view s), t) ∧ Enumeration (x :: view s) (view t)

def listSet : DerivedFacts (List Triple) Triple where
  size s := if h : s.length < 2^64 then .ok (U64.ofNatCore s.length h) else .fail .panic
  known s x := .ok (decide (x ∈ s))
  remember s x := if x ∈ s then .ok (false,s) else .ok (true,x :: s)

theorem list_law : SetLaw listSet id := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · intro s cap
    have h : s.length < 2^64 := by simpa [U64.max_eq, Nat.lt_succ_iff] using cap
    exact ⟨_, by simp only [listSet, h, ↓reduceDIte], U64.ofNatCore_val_eq h⟩
  · intro s x nd _
    by_cases mem : x ∈ s
    · exact ⟨s, by simp [listSet, mem], nd, by simp [mem], List.subset_cons_of_subset x (by simp)⟩
    · exact ⟨x :: s, by simp [listSet, mem], List.nodup_cons.mpr ⟨mem,nd⟩, by simp, by simp⟩

def observe : DerivedCharge → Charge
  | .Overflow => .overflow
  | .Rows => .rows
  | .Facts => .facts
  | .Accept n emit => .accept n.val emit

def limits (r f : U64) : Limits := ⟨r.val, f.val⟩

private theorem enum_mem {xs ys : List Triple} (e : Enumeration xs ys) (t : Triple) :
    t ∈ ys ↔ t ∈ xs := ⟨fun h => e.2.2 h, fun h => e.2.1 h⟩

private theorem extend {xs ys zs : List Triple} {x : Triple}
    (a : Enumeration xs ys) (b : Enumeration (x :: ys) zs) : Enumeration (x :: xs) zs := by
  have iff (t : Triple) : t ∈ zs ↔ t ∈ x :: xs := by simp [enum_mem b, enum_mem a]
  exact ⟨b.1, fun {_} h => (iff _).mpr h, fun {_} h => (iff _).mp h⟩

private theorem again {xs ys : List Triple} {x : Triple} (a : Enumeration xs ys)
    (m : x ∈ xs) : Enumeration (x :: xs) ys := by
  exact ⟨a.1, List.cons_subset.mpr ⟨a.2.1 m,a.2.1⟩, List.subset_cons_of_subset x a.2.2⟩

/-- Includes the error category and the state left after a rejected row. -/
theorem charge_exact (law : SetLaw api view) (r f visited : U64)
    (xs : List Triple) (x : Triple) (s : S) (seen : Enumeration xs (view s))
    (room : (distinct xs).length ≤ f.val) :
    charge_derived api s x visited r f ⦃ p =>
      observe p.1 = charge (limits r f) visited.val xs x ∧
      match p.1 with
      | .Accept _ _ => Enumeration (x :: xs) (view p.2)
      | _ => p.2 = s ⦄ := by
  have len := ((enumeration_iff _ _).mp seen).length_eq
  have maxf : f.val ≤ U64.max := by scalar_tac
  have add := U64.checked_add_bv_spec visited 1#u64
  have one : (1#u64).val = 1 := by decide
  unfold charge_derived
  cases eq : U64.checked_add visited 1#u64 with
  | none =>
    rw [eq, one, U64.max_eq] at add
    have big : visited.val + 1 ≥ 2^64 := by omega
    simp only [charge, big, ↓reduceIte]
    simp [lift, observe]
  | some n =>
    rw [eq] at add
    have inc : n.val = visited.val + 1 := add.2.1.trans (by rw [one])
    have small : ¬ visited.val + 1 ≥ 2^64 := by
      have h := add.1
      rw [one, U64.max_eq] at h
      omega
    obtain ⟨i, size, count⟩ := law.size s (by omega)
    simp only [lift, Aeneas.Std.bind_ok, size, UScalar.le_equiv, UScalar.lt_equiv, count,
      len, inc, charge, limits, ite_eq_right small]
    by_cases fit : visited.val + 1 ≤ r.val
    · simp only [ite_eq_left fit]
      by_cases free : (distinct xs).length < f.val
      · obtain ⟨t,ins,next⟩ := law.insert s x seen.1 (by omega)
        have ok : (distinct (x :: xs)).length ≤ f.val := by
          rw [distinct]
          split
          · exact room
          · rw [List.length_cons]; omega
        simp [free, ins, observe, inc, enum_mem seen, Nat.not_lt.mpr ok, extend seen next]; omega
      · rw [ite_eq_right free, law.known]
        by_cases mem : x ∈ xs
        · simp [enum_mem seen, mem, distinct, Nat.not_lt.mpr room, observe, inc, again seen mem]; omega
        · have full : f.val < (distinct xs).length + 1 := by omega
          simp [enum_mem seen, mem, distinct, full, observe]; omega
    · simp [fit, Nat.lt_of_not_ge fit, observe]


/-- Replay the extracted charge on a visitor trace, stopping at the first
failure. The list traversal and the append model the Rust visitor adapter. -/
def consume (api : DerivedFacts S Triple) (r f : U64) :
    List Triple → S → U64 → List Triple → Result (Option (List Triple))
  | [], _, _, out => .ok (some out)
  | x :: xs, s, visited, out => do
    let (decision, next) ← charge_derived api s x visited r f
    match decision with
    | .Accept n emit => consume api r f xs next n (if emit then out ++ [x] else out)
    | _ => .ok none

def Fits (r f : U64) (xs : List Triple) :=
  xs.length ≤ r.val ∧ (distinct xs).length ≤ f.val

def Outcome (r f : U64) (xs : List Triple) : Option (List Triple) → Prop
  | none => ¬ Fits r f xs
  | some out => Fits r f xs ∧ Enumeration xs out

private theorem suffix_fits {r f : U64} {xs ys : List Triple} (ok : Fits r f (ys ++ xs)) :
    Fits r f xs := by
  have nr := ok.1
  rw [List.length_append] at nr
  refine ⟨by omega, Nat.le_trans ((distinct_nodup xs).length_le_of_subset ?_) ok.2⟩
  intro t ht
  simp [(mem_distinct t xs).mp ht]

private theorem push {xs out : List Triple} (x : Triple) (e : Enumeration xs out) :
    Enumeration (x :: xs) (if decide (x ∉ xs) then out ++ [x] else out) := by
  by_cases mem : x ∈ xs
  · simpa [mem] using again e mem
  simp only [mem, not_false_eq_true, decide_true, ↓reduceIte]
  have fresh : x ∉ out := fun h => mem (e.2.2 h)
  have iff (t : Triple) : t ∈ out ++ [x] ↔ t ∈ x :: xs := by simp [enum_mem e, or_comm]
  exact ⟨List.nodup_append.mpr ⟨e.1, by simp, by simp; grind⟩,
    fun {_} h => (iff _).mpr h, fun {_} h => (iff _).mp h⟩

private theorem charge_of_fits {r f : U64} {xs : List Triple} {x : Triple}
    (ok : Fits r f (x :: xs)) :
    charge (limits r f) xs.length xs x =
      .accept (xs.length + 1) (decide (x ∉ xs)) := by
  have bound : r.val ≤ U64.max := by scalar_tac
  have small : ¬xs.length + 1 ≥ 2^64 := by
    have n := ok.1
    rw [List.length_cons] at n
    rw [U64.max_eq] at bound
    omega
  have n := ok.1
  rw [List.length_cons] at n
  have rows : ¬ xs.length + 1 > (limits r f).rows := Nat.not_lt.mpr n
  have facts : ¬ (distinct (x :: xs)).length > (limits r f).facts := Nat.not_lt.mpr ok.2
  simp only [charge, ite_eq_right small, ite_eq_right rows, ite_eq_right facts]

private theorem accepted {r f n : U64} {xs : List Triple} {x : Triple} {emit : Bool}
    (decision : Charge.accept n.val emit = charge (limits r f) xs.length xs x) :
    Fits r f (x :: xs) ∧ n.val = (x :: xs).length ∧ emit = decide (x ∉ xs) := by
  unfold charge limits at decision
  simp only at decision
  split at decision
  · contradiction
  split at decision
  · contradiction
  split at decision
  · contradiction
  obtain ⟨a,b⟩ := Charge.accept.inj decision
  unfold Fits
  simp only [List.length_cons]
  exact ⟨⟨by omega, by omega⟩, a, b⟩

private theorem consume_aux (law : SetLaw api view) (r f : U64) (rows : List Triple)
    (prior : List Triple) (s : S) (n : U64) (out : List Triple)
    (ok : Fits r f prior) (count : n.val = prior.length)
    (seen : Enumeration prior (view s)) (emitted : Enumeration prior out) :
    consume api r f rows s n out ⦃ result => Outcome r f (rows.reverse ++ prior) result ⦄ := by
  induction rows generalizing prior s n out with
  | nil => simpa [consume, Outcome] using And.intro ok emitted
  | cons x xs ih =>
    rw [consume, List.reverse_cons, List.append_assoc, List.singleton_append]
    apply Aeneas.Std.WP.spec_bind (charge_exact law r f n prior x s seen ok.2)
    rintro ⟨d,t⟩ ⟨dec, state⟩
    rw [count] at dec
    cases d with
    | Accept i flag =>
      obtain ⟨valid,inc,emit⟩ := accepted dec
      rw [emit]
      exact ih _ t i _ valid inc state (push x emitted)
    | Overflow | Rows | Facts =>
      change Result.ok none ⦃ result => Outcome r f (xs.reverse ++ x :: prior) result ⦄
      rw [Aeneas.Std.WP.spec_ok]
      intro fits
      rw [charge_of_fits (suffix_fits fits)] at dec
      contradiction

theorem stream_exact (law : SetLaw api view) (r f : U64) (rows : List Triple)
    (s : S) (empty : view s = []) :
    consume api r f rows s 0#u64 [] ⦃ result => Outcome r f rows result ⦄ := by
  have init : Enumeration ([] : List Triple) [] := by simp [Enumeration]
  have h := consume_aux law r f rows [] s 0#u64 [] (by simp [Fits, distinct])
    (by decide) (by simpa [empty] using init) init
  rw [List.append_nil] at h
  have perm : (distinct rows.reverse).Perm (distinct rows) := by
    apply (List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr
    simp
  apply Aeneas.Std.WP.spec_mono h
  rintro (_ | out) <;> simp [Outcome, Fits, perm.length_eq, enumeration_iff]
  exact fun a b e => ⟨a,b,e.trans perm⟩


/-- Given the rows produced by the reference assets and an actual visitor
trace with the same multiplicities, relate the streaming decisions to the
independent final-cardinality check. Neither list must be duplicate-free. -/
theorem request_result (law : SetLaw api view) (s : S) (empty : view s = [])
    (r f : U64) (seed closed : List RDF.Quad) (v : RDF.View) (assets : List Asset)
    (admitted : assets.length ≤ 32) (rows visits : List Triple)
    (produced : steps seed closed v [] assets = some rows) (trace : visits.Perm rows) :
    consume api r f visits s 0#u64 [] ⦃ result =>
      match result with
      | none => request seed closed v assets (limits r f) = none
      | some out => Enumeration rows out ∧
          request seed closed v assets (limits r f) = some (data seed closed v rows) ⦄ := by
  have same : Fits r f visits ↔
      rows.length ≤ (limits r f).rows ∧ (distinct rows).length ≤ (limits r f).facts := by
    simp only [Fits, trace.length_eq, (distinct_perm trace).length_eq, limits]
  apply Aeneas.Std.WP.spec_mono (stream_exact law r f visits s empty)
  intro result h
  unfold request
  rw [ite_eq_right (show ¬assets.length > 32 by omega), produced]
  cases result with
  | none =>
    have no := mt same.mpr h
    simp only [Option.bind_some, ite_eq_right no]
  | some out =>
    have yes := same.mp h.1
    have perm := (enumeration_iff _ _).mp h.2
    exact ⟨(enumeration_iff _ _).mpr (perm.trans (distinct_perm trace)), by
      simp only [Option.bind_some, ite_eq_left yes]⟩


/-- A rejected prefix stays rejected regardless of future rows. This
property does not assume any set laws or the completion of later assets. -/
theorem stop (api : DerivedFacts S Triple) (r f : U64) (rows rest : List Triple)
    (s : S) (n : U64) (out : List Triple)
    (failed : consume api r f rows s n out = .ok none) :
    consume api r f (rows ++ rest) s n out = .ok none := by
  induction rows generalizing s n out with
  | nil => simp [consume] at failed
  | cons x xs ih =>
    rw [consume] at failed
    rw [List.cons_append, consume]
    cases h : charge_derived api s x n r f with
    | ret pair =>
      obtain ⟨d,t⟩ := pair
      rw [h, Aeneas.Std.bind_ok] at failed
      rw [Aeneas.Std.bind_ok]
      cases d with
      | Accept i emit => exact ih t i (if emit then out ++ [x] else out) failed
      | _ => rfl
    | _ => simp [h] at failed

/-- Keep the set and row count across queries, but buffer only this query's
new facts. Unlike consume, the next query needs the returned state. -/
def batch (api : DerivedFacts S Triple) (r f : U64) :
    List Triple → S → U64 → List Triple → Result (Option (S × U64 × List Triple))
  | [], s, n, out => .ok (some (s,n,out))
  | x :: xs, s, n, out => do
    let (decision, next) ← charge_derived api s x n r f
    match decision with
    | .Accept i emit => batch api r f xs next i (if emit then out ++ [x] else out)
    | _ => .ok none

structure Prefix (view : S → List Triple) (r f : U64) (prior : List Triple)
    (s : S) (n : U64) (visible : List Triple) : Prop where
  fits : Fits r f prior
  count : n.val = prior.length
  seen : Enumeration prior (view s)
  emitted : Enumeration prior visible

def BatchResult (view : S → List Triple) (r f : U64) (allRows visible : List Triple) :
    Option (S × U64 × List Triple) → Prop
  | none => ¬ Fits r f allRows
  | some (s,n,more) => Prefix view r f allRows s n (visible ++ more)

private theorem batch_aux (law : SetLaw api view) (r f : U64)
    (xs prior visible : List Triple) (s : S) (n : U64) (out : List Triple)
    (h : Prefix view r f prior s n (visible ++ out)) :
    batch api r f xs s n out ⦃ result =>
      BatchResult view r f (xs.reverse ++ prior) visible result ⦄ := by
  induction xs generalizing prior s n out with
  | nil => simpa [batch, BatchResult] using h
  | cons x xs ih =>
    rw [batch, List.reverse_cons, List.append_assoc, List.singleton_append]
    apply Aeneas.Std.WP.spec_bind (charge_exact law r f n prior x s h.seen h.fits.2)
    rintro ⟨d,t⟩ ⟨dec, state⟩
    rw [h.count] at dec
    cases d with
    | Accept i flag =>
      obtain ⟨valid,inc,emit⟩ := accepted dec
      rw [emit]
      apply ih
      refine ⟨valid,inc,state,?_⟩
      have e := push x h.emitted
      by_cases mem : x ∈ prior <;> simpa [mem, List.append_assoc] using e
    | Overflow | Rows | Facts =>
      change Result.ok none ⦃ result => BatchResult view r f (xs.reverse ++ x :: prior) visible result ⦄
      rw [Aeneas.Std.WP.spec_ok]
      intro fits
      rw [charge_of_fits (suffix_fits fits)] at dec
      contradiction

/-- Per-query reordering preserves row counts and set membership. The
visible slice is exactly the earlier overlay followed by this batch. -/
theorem batch_exact (law : SetLaw api view) {r f n : U64} {s : S}
    {prior visible xs rows : List Triple} (h : Prefix view r f prior s n visible)
    (same : xs.Perm rows) :
    batch api r f xs s n [] ⦃ result =>
      BatchResult view r f (prior ++ rows) visible result ⦄ := by
  have p : (xs.reverse ++ prior).Perm (prior ++ rows) :=
    List.perm_append_comm.trans (((List.reverse_perm xs).trans same).append_left _)
  have fit : Fits r f (xs.reverse ++ prior) ↔ Fits r f (prior ++ rows) := by
    simp only [Fits, p.length_eq, (distinct_perm p).length_eq]
  have transfer (ys) (e : Enumeration (xs.reverse ++ prior) ys) : Enumeration (prior ++ rows) ys :=
    (enumeration_iff _ _).mpr (((enumeration_iff _ _).mp e).trans (distinct_perm p))
  apply Aeneas.Std.WP.spec_mono (batch_aux law r f xs prior visible s n [] (by simpa using h))
  rintro (_ | ⟨t,i,more⟩) result
  · exact mt fit.mpr result
  · obtain ⟨ok,count,seen,output⟩ := result
    exact ⟨fit.mp ok, count.trans p.length_eq, transfer _ seen, transfer _ output⟩


end DerivedBudget
