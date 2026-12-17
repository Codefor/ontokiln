import src.shacl.ConstraintsProof

open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas

namespace Constraints.Source

variable {R E C B Q : Type}

def reports : core.result.Result (alloc.vec.Vec R) E → Except E (List R)
  | .Ok v => .ok v.val
  | .Err e => .error e

theorem native_correct (api : evaluation.Core C R E) (c : C)
    (call : Str → Except E (List R)) (law : ∀ t, api.validate c t ⦃ r => reports r = call t ⦄)
    (closed components properties : Bool) (focus : Str) :
    evaluation.native api closed components properties focus c ⦃ r =>
      reports r = native closed components properties call focus ⦄ := by
  cases closed <;> cases components <;> cases properties <;>
    simp [evaluation.native, native] <;> first | exact law focus | rfl

variable {map : evaluation.Bindings B} {set : B → String → Str → B}
    {api : evaluation.Queries Q B R E} {q : Q} {row : R}

def Put (map : evaluation.Bindings B) (set : B → String → Str → B) :=
  ∀ b (s : String) (h : s.toByteArray.size ≤ U32.max) t,
    map.set b (toStr s h) t = .ok (set b s t)

theorem scope_correct (put : Put map set) (b : B) (focus shape : Str) :
    evaluation.scope map b focus shape = .ok (scope set b focus shape) := by
  unfold Put at put
  simp [evaluation.scope, scope, put]

private theorem replicate_rows (make : api.direct_report q ⦃ x => x = row ⦄)
    (n : Usize) (xs : alloc.vec.Vec R) (room : xs.val.length + n.val ≤ Usize.max) :
    evaluation.direct_loop api q n xs ⦃ out => out.val = xs.val ++ List.replicate n.val row ⦄ := by
  rw [evaluation.direct_loop.eq_def]
  split
  · have positive : 0 < n.val := by scalar_tac
    apply Aeneas.Std.WP.spec_bind make
    intro x eq
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec xs x (by omega))
    intro ys added
    step as ⟨j, next⟩
    apply Aeneas.Std.WP.spec_mono (replicate_rows make j ys (by
      rw [added, List.length_append, List.length_singleton]; omega))
    intro out h
    rw [h, added, eq, show n.val = j.val + 1 by omega, List.replicate_succ, List.append_assoc]
    rfl
  · have zero : n.val = 0 := by scalar_tac
    simp [zero]
termination_by n.val
decreasing_by scalar_decr_tac

theorem direct_correct (selectRows : Str → Str → Except E Nat)
    (run : ∀ text focus, api.select q text focus ⦃ r => count r = selectRows text focus ⦄)
    (make : api.direct_report q ⦃ x => x = row ⦄) (text focus : Str) :
    evaluation.direct api q text focus ⦃ r => reports r = direct selectRows text focus row ⦄ := by
  unfold evaluation.direct direct
  apply Aeneas.Std.WP.spec_bind (run text focus)
  intro r answered
  rw [← answered]
  cases r with
  | Err => simp [count, reports, Except.map, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok n =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    have empty : (alloc.vec.Vec.new R).val = [] := rfl
    apply Aeneas.Std.WP.spec_bind (replicate_rows make n _ (by rw [empty]; simp; scalar_tac))
    intro out h
    simp [reports, h, empty, count, Except.map]

def reply : core.result.Result (Option Bool × Usize) E → Except E (Option Bool × Nat)
  | .Ok (b, n) => .ok (b, n.val)
  | .Err e => .error e

def output : core.result.Result (Option R) E → Except E (Option R)
  | .Ok r => .ok r
  | .Err e => .error e

theorem check_correct (put : Put map set)
    (query : Str → B → Except E (Option Bool × Nat)) (invalid : Form → E) (report : Str → Str → R)
    (run : ∀ text b, api.query q text b ⦃ r => reply r = query text b ⦄)
    (bad : ∀ k, api.invalid k = .ok (invalid (form k)))
    (make : ∀ c v, api.report q c v = .ok (report c v))
    (b : B) (k : constraints.Form) (text component value : Str) :
    evaluation.check map api q b k text component value ⦃ p =>
      (output p.1, p.2) = check set query invalid report b (form k) text component value ⦄ := by
  unfold Put at put
  simp [evaluation.check, put, check]
  apply Aeneas.Std.WP.spec_bind (run text _)
  intro r h
  rw [← h]
  cases r with
  | Err => simp [reply, output, Bind.bind, Except.bind, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok pair =>
    rcases pair with ⟨boolean, rows⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply Aeneas.Std.WP.spec_bind (violation_correct k boolean rows)
    intro verdict eq
    simp [reply, Bind.bind, Except.bind, ← eq]
    cases verdict with
    | none => simp [bad, output]; rfl
    | some failed => cases failed <;> simp [make, output, Pure.pure, Except.pure]

section
variable {T : Type} {params : evaluation.Parameter B T E}
    {insert : B → T → Except E B} {key : Str} {overflow : E}

def mapped : core.result.Result B E → Except E B
  | .Ok b => .ok b
  | .Err e => .error e

structure Parameters (params : evaluation.Parameter B T E) (key : Str)
    (insert : B → T → Except E B) (overflow : E) : Prop where
  put : ∀ b t, params.with_term b key t ⦃ r => mapped r = insert b t ⦄
  full : params.overflow = .ok overflow

private theorem extend_correct (law : Parameters params key insert overflow)
    (out : alloc.vec.Vec B) (b : B) (ts : Slice T) (limit j : Usize) (rest : List (B × T)) :
    evaluation.extend_loop params out b key ts limit j ⦃ r =>
      (reports r).bind (fun acc => assign insert limit.val overflow acc rest) =
      assign insert limit.val overflow out.val (((ts.val.drop j.val).map (b, ·)) ++ rest) ⦄ := by
  rw [evaluation.extend_loop.eq_def]
  dsimp only
  split
  · have inside : j.val < ts.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, List.map_cons, List.cons_append, assign]
    split
    · have full : limit.val ≤ out.val.length := by scalar_tac
      simp [law.full, full, reports, Except.bind]
    · have room : out.val.length < limit.val := by scalar_tac
      rw [ite_eq_right (by omega)]
      apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec ts j inside)
      intro t same
      rw [← same]
      apply Aeneas.Std.WP.spec_bind (law.put b t)
      intro r h
      rw [← h]
      cases r with
      | Err => simp [reports, mapped, Except.bind]
      | Ok next =>
        apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec out next (by scalar_tac))
        intro more added
        step as ⟨n, advance⟩
        apply Aeneas.Std.WP.spec_mono (extend_correct law more b ts limit n rest)
        intro a ok
        rw [ok, added, advance]
        rfl
  · have done : ts.val.length ≤ j.val := by scalar_tac
    simp [List.drop_of_length_le done, reports, Except.bind]
termination_by ts.val.length - j.val
decreasing_by scalar_decr_tac

private theorem product_loop (law : Parameters params key insert overflow)
    (bs : Slice B) (ts : Slice T) (limit : Usize) (out : alloc.vec.Vec B) (i : Usize) :
    evaluation.product_loop params bs key ts limit out i ⦃ r =>
      reports r = assign insert limit.val overflow out.val
        ((bs.val.drop i.val).flatMap (fun b => ts.val.map (b, ·))) ⦄ := by
  rw [evaluation.product_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < bs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, List.flatMap_cons]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec bs i inside)
    intro b same
    rw [← same]
    apply Aeneas.Std.WP.spec_bind (extend_correct law out b ts limit 0#usize
      ((bs.val.drop (i.val + 1)).flatMap (fun x => ts.val.map (x, ·))))
    intro r eq
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at eq
    rw [← eq]
    cases r with
    | Err => simp [reports, Except.bind, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok more =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, reports, Except.bind]
      step as ⟨n, advance⟩
      apply Aeneas.Std.WP.spec_mono (product_loop law bs ts limit more n)
      intro a ok
      rw [advance] at ok
      exact ok
  · have done : bs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le done, assign, reports]
termination_by bs.val.length - i.val
decreasing_by scalar_decr_tac

theorem product_correct (law : Parameters params key insert overflow)
    (bs : Slice B) (ts : Slice T) (limit : Usize) :
    evaluation.product params bs key ts limit ⦃ r =>
      reports r = product insert limit.val overflow bs.val ts.val ⦄ := by
  exact product_loop law bs ts limit (alloc.vec.Vec.new B) 0#usize
end

section
variable {T A : Type} {adapter : evaluation.Solution A T R E}
    {ctx : A} {fails : T → Bool} {render : T → R} {error : E}

structure SolutionLaw (api : evaluation.Solution A T R E) (ctx : A)
    (fails : T → Bool) (render : T → R) (error : E) : Prop where
  test : ∀ t, api.failed t = .ok (fails t)
  failure : api.failure = .ok error
  row : ∀ t, api.render ctx t = .ok (render t)

theorem solution_witness (fails : T → Bool) (render : T → R) (error : E) :
    ∃ api : evaluation.Solution Unit T R E, SolutionLaw api () fails render error := by
  exact ⟨⟨fun t => .ok (fails t), .ok error, fun _ t => .ok (render t)⟩,
    fun _ => rfl, rfl, fun _ => rfl⟩

private theorem solutions_loop (law : SolutionLaw adapter ctx fails render error)
    (xs : Slice T) (out : alloc.vec.Vec R) (i : Usize) (size : out.val.length = i.val) :
    evaluation.solutions_loop adapter ctx xs out i ⦃ r =>
      reports r = (solutions fails render error (xs.val.drop i.val)).map (out.val ++ ·) ⦄ := by
  rw [evaluation.solutions_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < xs.val.length := by scalar_tac
    have room : out.val.length < Usize.max := by
      have max := Slice.length_ineq xs
      omega
    rw [List.drop_eq_getElem_cons inside]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i inside)
    intro t same
    rw [← same, law.test]
    cases h : fails t with
    | true => simp [law.failure, solutions, h, reports, Except.map]
    | false =>
      simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ↓reduceIte, law.row]
      apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec out (render t) room)
      intro more added
      step as ⟨j, next⟩
      apply Aeneas.Std.WP.spec_mono (solutions_loop law xs more j (by simp [added, next, size]))
      intro r result
      rw [result, added, next]
      simp [solutions, h]
      split <;> simp [Except.map]
  · have done : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le done, reports, solutions, Except.map]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

/-- Preserve every solution in order, including duplicates. An explicit
failure anywhere prevents even the successful prefix from escaping. -/
theorem solutions_correct (law : SolutionLaw adapter ctx fails render error) (xs : Slice T) :
    evaluation.solutions adapter ctx xs ⦃ r =>
      reports r = solutions fails render error xs.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (solutions_loop law xs (alloc.vec.Vec.new R) 0#usize rfl)
  intro r result
  have empty : (alloc.vec.Vec.new R).val = [] := rfl
  simp [empty] at result
  rw [result]
  cases solutions fails render error xs.val <;> rfl
end

open Lean in
run_cmd do
  for n in [``scope_correct, ``native_correct, ``direct_correct, ``check_correct, ``product_correct,
      ``solution_witness, ``solutions_correct] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end Constraints.Source
