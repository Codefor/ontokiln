import Lean.Util.CollectAxioms
import Lean.Elab.Command
import QueryRust
import src.query.request

open Aeneas Aeneas.Std ontokiln.query
open scoped Aeneas

namespace Request.Source

def mode : request.Mode → Mode
  | .Public => .publicQuery
  | .SelectOnly => .selectOnly
  | .Derived => .derived

def kind : request.Kind → Kind
  | .Select => .select
  | .Ask => .ask
  | .Construct => .construct
  | .Describe => .describe

theorem accepted_correct (m : request.Mode) (k : request.Kind) (dataset : Bool) :
    request.accepted m k dataset ⦃ b => b = true ↔ accepted (mode m) (kind k) dataset ⦄ := by
  cases m <;> cases k <;> cases dataset <;> simp [mode, kind, accepted, request.accepted]

variable {T S K R E : Type}
section
variable {api : request.Lexeme T S} {source : S} {keyword qualified : T → Bool}

private theorem tokens_loop
    (kw : ∀ t, api.keyword t ⦃ b => b = keyword t ⦄)
    (qual : ∀ t, api.qualified t source ⦃ b => b = qualified t ⦄)
    (xs : Slice T) (i : Usize) :
    request.local_tokens_loop api source xs i ⦃ b =>
      b = true ↔ localTokens keyword qualified (xs.val.drop i.val) ⦄ := by
  rw [request.local_tokens_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i inside)
    intro t same
    rw [← same]
    apply Aeneas.Std.WP.spec_bind (kw t)
    intro b eq
    rw [eq]
    split
    · rename_i yes
      apply Aeneas.Std.WP.spec_bind (qual t)
      intro q sameQ
      rw [sameQ]
      split
      · rename_i good
        step as ⟨j, next⟩
        apply Aeneas.Std.WP.spec_mono (tokens_loop kw qual xs j)
        intro r h
        simp [h, next, localTokens, good]
      · rename_i bad
        simp [localTokens, yes, bad]
    · rename_i no
      step as ⟨j, next⟩
      apply Aeneas.Std.WP.spec_mono (tokens_loop kw qual xs j)
      intro r h
      simp [h, next, localTokens, no]
  · have done : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le done, localTokens]
termination_by xs.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem local_correct
    (kw : ∀ t, api.keyword t ⦃ b => b = keyword t ⦄)
    (qual : ∀ t, api.qualified t source ⦃ b => b = qualified t ⦄)
    (xs : Slice T) :
    request.local_tokens api source xs ⦃ b => b = true ↔ localTokens keyword qualified xs.val ⦄ := by
  simpa [request.local_tokens] using tokens_loop kw qual xs 0#usize
end

def result (row : R) : core.result.Result Unit E → Except E R
  | .Ok _ => .ok row
  | .Err e => .error e

def prepend (xs : List R) : Except E (List R) → Except E (List R)
  | .ok ys => .ok (xs ++ ys)
  | .error e => .error e

variable {rowsApi : request.Row R K E} {keep : K} {restrict : R → Except E R}

private theorem projection_loop
    (law : ∀ row, rowsApi.restrict row keep ⦃ p => result p.2 p.1 = restrict row ⦄)
    (rows : Slice R) (i : Usize) :
    request.project_loop rowsApi rows keep i ⦃ p =>
      result p.2.val p.1 = prepend (rows.val.take i.val) (project restrict (rows.val.drop i.val)) ⦄ := by
  rw [request.project_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < rows.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, project]
    apply Aeneas.Std.WP.spec_bind (Slice.index_mut_usize_spec rows i inside)
    rintro ⟨row, back⟩ ⟨same, update⟩
    change row = rows.val[i.val] at same
    change back = Slice.set rows i at update
    rw [← same, update]
    apply Aeneas.Std.WP.spec_bind (law row)
    rintro ⟨answer, next⟩ h
    change result next answer = restrict row at h
    rw [← h]
    cases answer with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, result, prepend, Bind.bind, Except.bind,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨j, advance⟩
      apply Aeneas.Std.WP.spec_mono (projection_loop law (rows.set i next) j)
      intro p recEq
      rw [recEq, advance]
      have len : i.val < (rows.val.set i.val next).length := by simpa using inside
      simp only [Slice.set_val_eq, List.drop_set_of_lt (Nat.lt_succ_self _),
        List.take_succ_eq_append_getElem len, List.getElem_set_self, List.take_set_of_le le_rfl]
      cases project restrict (rows.val.drop (i.val + 1)) <;>
        simp [result, prepend, Bind.bind, Except.bind]
  · have done : rows.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le done, List.take_of_length_le done, project, result, prepend]
termination_by rows.val.length - i.val
decreasing_by simp [Slice.set_val_eq]; scalar_decr_tac

theorem project_correct
    (law : ∀ row, rowsApi.restrict row keep ⦃ p => result p.2 p.1 = restrict row ⦄)
    (rows : Slice R) :
    request.project rowsApi rows keep ⦃ p => result p.2.val p.1 = project restrict rows.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (projection_loop law rows 0#usize)
  intro p h
  rw [h]
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, List.take_zero]
  cases project restrict rows.val <;> simp [prepend]

variable {A Q B C D : Type}

def embed {X : Type} : Except E X → core.result.Result X E
  | .ok x => .Ok x
  | .error e => .Err e

structure Operations (api : request.Execution A Q B C D E) (a : A) (p : Plan Q B C D E) : Prop where
  prepare : api.prepare a = .ok (embed p.prepare)
  has : api.has_bindings a = .ok p.hasBindings
  select : ∀ q, api.select q = .ok (p.select q)
  expose : ∀ q, api.expose a q = .ok (embed (p.expose q))
  terms : api.terms a = .ok (embed p.terms)
  execute : ∀ q b, api.execute a q b = .ok (embed (p.execute q b))
  restrict : ∀ d c, api.restrict d c = .ok (embed (p.restrict d c))

set_option maxHeartbeats 1200000 in
theorem run_correct {api : request.Execution A Q B C D E} {a : A} {p : Plan Q B C D E}
    (ops : Operations api a p) : request.run api a = .ok (embed (run p)) := by
  unfold request.run run
  simp only [ops.prepare, ops.has, ops.select, ops.expose, ops.terms, ops.execute, ops.restrict]
  cases h : p.prepare with
  | error => simp [embed, Bind.bind, Except.bind, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | ok q =>
    cases hb : p.hasBindings <;> cases hs : p.select q <;>
      simp [hs, embed, Bind.bind, Except.bind, Pure.pure, Except.pure,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    case true.true =>
      cases p.expose q with
      | error => simp
      | ok pair =>
        rcases pair with ⟨internal, keep⟩
        cases p.terms with
        | error => simp
        | ok b =>
          simp
          cases p.execute internal b <;> cases keep <;> simp
    all_goals
      cases p.terms with
      | error => simp
      | ok b => simp; cases p.execute q b <;> simp

theorem derived_columns_correct {C : Type} (api : request.Columns C) (cols : C)
    (has : String → Bool)
    (law : ∀ (s : String) (h : s.toByteArray.size ≤ U32.max),
      api.has cols (toStr s h) = .ok (has s)) :
    request.derived_columns api cols ⦃ b => b = true ↔ derivedColumns has ⦄ := by
  simp [request.derived_columns, law, derivedColumns]
  cases has "s" <;> cases has "p" <;> simp

open Lean in
run_cmd do
  for n in [``accepted_correct, ``local_correct, ``project_correct, ``run_correct, ``derived_columns_correct] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end Request.Source
