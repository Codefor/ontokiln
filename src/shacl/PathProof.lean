import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ShaclRust
import src.shacl.path

open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas

namespace ShapePath.Source

variable {T G E : Type}

def op : path.Op → Op
  | .Inverse => .inverse
  | .Star => .star
  | .Plus => .plus
  | .Optional => .optional
  | .Alternative => .alternative
  | .Sequence => .sequence

def node : core.result.Result (path.Node T) E → Except E (Node T)
  | .Ok .Iri => .ok .iri
  | .Ok (.Apply k ts) => .ok (.apply (op k) ts.val)
  | .Err e => .error e

def outcome (text : T → String) : core.result.Result T E → Except E String
  | .Ok t => .ok (text t)
  | .Err e => .error e

structure Reads (api : path.Graph G T E) (graph : G) (get : T → Except E (Node T))
    (text : T → String) (limit : E) : Prop where
  read : ∀ t, api.get_path graph t ⦃ r => node r = get t ⦄
  copy : ∀ t, api.copy t ⦃ r => text r = text t ⦄
  limitError : api.limit ⦃ e => e = limit ⦄
  join : ∀ (l sep r : String) (ts : alloc.vec.Vec T)
    (hl : l.toByteArray.size ≤ U32.max) (hs : sep.toByteArray.size ≤ U32.max)
    (hr : r.toByteArray.size ≤ U32.max),
    api.join (toStr l hl) (toStr sep hs) (toStr r hr) ts ⦃ v =>
      text v = l ++ String.intercalate sep (ts.val.map text) ++ r ⦄

variable {api : path.Graph G T E} {graph : G} {get : T → Except E (Node T)}
    {text : T → String} {limit : E}

theorem format_correct (law : Reads api graph get text limit) (k : path.Op)
    (parts : alloc.vec.Vec T) :
    path.format api k parts ⦃ t => text t = format (op k) (parts.val.map text) ⦄ := by
  cases k
  · apply Aeneas.Std.WP.spec_mono (law.join "^(" "" ")" parts
      (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide))
    intro v eq
    rw [eq, show "^(" = "^" ++ "(" by decide]
    simp only [op, format, String.append_assoc]
  · simpa [path.format, op, format, String.append_assoc] using law.join "(" "" ")*" parts (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)
  · simpa [path.format, op, format, String.append_assoc] using law.join "(" "" ")+" parts (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)
  · simpa [path.format, op, format, String.append_assoc] using law.join "(" "" ")?" parts (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)
  · exact law.join "(" "|" ")" parts (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)
  · exact law.join "(" "/" ")" parts (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)

private theorem siblings (law : Reads api graph get text limit) (fuel : Usize)
    (left : Nat) (enough : fuel.val = left + 1)
    (child : ∀ (t : T) (n : Usize), n.val = left →
      path.render api graph t n ⦃ r => outcome text r = render get text limit left t ⦄)
    (k : path.Op) (keys : Slice T) (parts : alloc.vec.Vec T) (i : Usize)
    (room : parts.val.length + (keys.val.drop i.val).length ≤ Usize.max) :
    path.render_loop api graph fuel k keys parts i ⦃ r =>
      outcome text r = (traverse (render get text limit left) (keys.val.drop i.val)).map
        (fun tail => format (op k) (parts.val.map text ++ tail)) ⦄ := by
  rw [path.render_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < keys.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside] at room ⊢
    simp only [List.length_cons] at room
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec keys i inside)
    intro t same
    rw [← same, traverse]
    step as ⟨n, smaller⟩
    apply Aeneas.Std.WP.spec_bind (child t n (by omega))
    intro r result
    rw [← result]
    cases r with
    | Err => simp [outcome, Except.map]
    | Ok v =>
      apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec parts v (by omega))
      intro longer appended
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono (siblings law fuel left enough child k keys longer j (by
        rw [appended, advanced]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega))
      intro res valid
      rw [valid, advanced, appended]
      cases traverse (render get text limit left) (keys.val.drop (i.val + 1)) <;>
        simp [outcome, Except.map]
  · have past : keys.val.length ≤ i.val := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (format_correct law k parts)
    intro s eq
    simp [List.drop_of_length_le past, traverse, outcome, eq, Except.map]
termination_by keys.val.length - i.val
decreasing_by scalar_decr_tac

theorem render_correct (law : Reads api graph get text limit) (depth : Nat) (key : T)
    (fuel : Usize) (same : fuel.val = depth) :
    path.render api graph key fuel ⦃ r => outcome text r = render get text limit depth key ⦄ := by
  induction depth generalizing key fuel with
  | zero =>
    rw [path.render.eq_def]
    have zero : fuel = 0#usize := by scalar_tac
    simp only [zero, ↓reduceIte]
    apply Aeneas.Std.WP.spec_bind law.limitError
    intro e h
    simp [outcome, render, h]
  | succ d ih =>
    rw [path.render.eq_def]
    have enough : fuel ≠ 0#usize := by scalar_tac
    simp only [enough, ↓reduceIte]
    apply Aeneas.Std.WP.spec_bind (law.read key)
    intro r observed
    rw [render, ← observed]
    cases r with
    | Err =>
      simp [node, outcome, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok n =>
      cases n with
      | Iri =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, node]
        apply Aeneas.Std.WP.spec_bind (law.copy key)
        intro t eq
        simp [outcome, eq]
      | Apply k ts =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, node]
        have empty : (alloc.vec.Vec.new T).val = [] := rfl
        simpa [empty, alloc.vec.Vec.deref, Slice.from_val] using
          siblings law fuel d same ih k (alloc.vec.Vec.deref ts) (alloc.vec.Vec.new T) 0#usize
            (by simp [empty])

open Lean in
run_cmd do
  for n in [``render_correct, ``format_correct] do
    for ax in ← Lean.collectAxioms n do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {ax}"

end ShapePath.Source
