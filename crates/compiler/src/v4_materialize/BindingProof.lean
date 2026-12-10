import RuleRust
import crates.compiler.src.v4_materialize.binding

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
namespace RuleBinding.Source

abbrev Slots := Slice (Option U32)
abbrev Atom := Aeneas.Std.Array binding.Cell 4#usize
abbrev Quad := Aeneas.Std.Array U32 4#usize
abbrev Trail := Aeneas.Std.Array (Option Usize) 4#usize

def envOf (env : Slots) : Env Usize U32 := fun i => env.val[i.val]?.join

def decode : binding.Cell → Cell Usize U32
  | .Fixed x => .fixed x
  | .Var i => .var i

def bound (cell : binding.Cell) (env : Slots) : Prop :=
  match cell with
  | .Fixed _ => True
  | .Var i => i.val < env.val.length

theorem resolve_correct (cell : binding.Cell) (env : Slots) (valid : bound cell env) :
    binding.resolve cell env ⦃ actual =>
      actual = match decode cell with
        | .fixed id => some id
        | .var i => envOf env i ⦄ := by
  cases cell with
  | Fixed _ => simp [binding.resolve, decode]
  | Var i =>
    have inside : i.val < env.val.length := valid
    simpa [binding.resolve, decode, envOf, List.getElem?_eq_getElem inside] using
      (Slice.index_usize_spec env i inside)

theorem read_set (env : Slots) (i : Usize) (x : Option U32) (inside : i.val < env.val.length) (j : Usize) :
    envOf (env.set i x) j = if j = i then x else envOf env j := by
  by_cases equal : j = i
  · subst j
    simp [envOf, List.getElem?_set_self inside]
  · have different : i.val ≠ j.val := by
      intro h
      apply equal
      simpa only [UScalar.eq_equiv] using h.symm
    simp [envOf, equal, List.getElem?_set_ne different]

def CellPost (cell : binding.Cell) (x : U32) (env : Slots)
    (r : binding.Binding × Slots) : Prop :=
  r.2.val.length = env.val.length ∧
  match r.1 with
  | .Conflict => r.2 = env ∧ ¬ Unifiable (envOf env) [(decode cell, x)]
  | .Existing => r.2 = env ∧ Covers (envOf env) (decode cell, x)
  | .Assigned i => cell = .Var i ∧ envOf env i = none ∧
      r.2 = env.set i (some x)

theorem bind_cell_correct (cell : binding.Cell) (x : U32) (env : Slots)
    (valid : bound cell env) :
    binding.bind_cell cell x env ⦃ r => CellPost cell x env r ⦄ := by
  cases cell with
  | Fixed id =>
    by_cases h : id = x <;>
      simp [binding.bind_cell, h, CellPost, Covers, Unifiable, decode]
  | Var i =>
    have inside : i.val < env.val.length := valid
    unfold binding.bind_cell
    apply Aeneas.Std.WP.spec_bind (resolve_correct (.Var i) env valid)
    intro actual h
    change actual = envOf env i at h
    subst actual
    split
    · rename_i empty
      apply Aeneas.Std.WP.spec_bind (Slice.update_spec env i (some x) inside)
      intro after eq
      simp [CellPost, eq, empty]
    · rename_i id known
      split <;> rename_i eq
      · simp [CellPost, Covers, decode, known, eq]
      · simp only [Aeneas.Std.WP.spec_ok, CellPost]

        refine ⟨trivial, trivial, ?_⟩
        rintro ⟨result, extend, cover⟩
        have agrees : result i = some x := cover _ List.mem_cons_self
        exact eq (Option.some.inj ((extend i id known).symm.trans agrees))

def coordinates (atom : Atom) (quad : Quad) :=
  (atom.val.map decode).zip quad.val

def Valid (atom : Atom) (env : Slots) := ∀ c ∈ atom.val, bound c env

abbrev Pattern := Aeneas.Std.Array (Option U32) 4#usize

def atBinding (pat : Pattern) (i : Nat) : Option U32 := pat.val[i]?.join

def atCell (atom : Atom) (i : Nat) : binding.Cell :=
  atom.val[i]?.getD (.Fixed 0#u32)

def valueOf (env : Slots) (cell : binding.Cell) : Option U32 :=
  match decode cell with
  | .fixed id => some id
  | .var i => envOf env i

private theorem cell_at (atom : Atom) (i : Usize) (inside : i.val < 4) :
    Aeneas.Std.Array.index_usize atom i = .ok (atCell atom i.val) := by
  have hi : i.val < atom.val.length := by simpa using inside
  simp [Aeneas.Std.Array.index_usize, atCell, List.getElem?_eq_getElem hi]

private theorem at_cell_mem (atom : Atom) (i : Nat) (inside : i < 4) :
    atCell atom i ∈ atom.val := by
  have hi : i < atom.val.length := by simpa using inside
  simp [atCell, List.getElem?_eq_getElem hi]

theorem atom_pattern_correct (atom : Atom) (env : Slots) (valid : Valid atom env) :
    binding.atom_pattern atom env ⦃ pat => ∀ i : Fin 4, atBinding pat i.val = valueOf env (atCell atom i.val) ⦄ := by
  unfold binding.atom_pattern
  simp only [cell_at _ _ (by decide : (0#usize).val < 4),
    cell_at _ _ (by decide : (1#usize).val < 4),
    cell_at _ _ (by decide : (2#usize).val < 4),
    cell_at _ _ (by decide : (3#usize).val < 4), Aeneas.Std.bind_ok]
  have ready (i : Nat) (hi : i < 4) := valid (atCell atom i) (at_cell_mem atom i hi)
  apply Aeneas.Std.WP.spec_bind (resolve_correct _ _ (ready 0 (by decide)))
  intro a ha
  apply Aeneas.Std.WP.spec_bind (resolve_correct _ _ (ready 1 (by decide)))
  intro b hb
  apply Aeneas.Std.WP.spec_bind (resolve_correct _ _ (ready 2 (by decide)))
  intro c hc
  apply Aeneas.Std.WP.spec_bind (resolve_correct _ _ (ready 3 (by decide)))
  intro d hd
  rw [Aeneas.Std.WP.spec_ok]
  rintro ⟨i, hi⟩
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases casesI with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem exact_existing {e : Env Usize U32} {c : Cell Usize U32} {x : U32}
    (h : Covers e (c, x)) : Exact e e [(c, x)] :=
  ⟨fun _ _ h => h, by simpa, fun _ _ h => .inl h⟩

private theorem exact_assign (env : Slots) (i : Usize) (x : U32)
    (inside : i.val < env.val.length) (fresh : envOf env i = none) :
    Exact (envOf env) (envOf (env.set i (some x))) [(.var i, x)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro v t ht
    rw [read_set _ _ _ inside]
    by_cases eq : v = i
    · subst v; simp [fresh] at ht
    · simp [eq, ht]
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    simp [Covers, read_set _ _ _ inside]
  · intro v t ht
    rw [read_set _ _ _ inside] at ht
    by_cases eq : v = i
    · subst v
      simp at ht
      subst t
      exact .inr (by simp)
    · exact .inl (by simpa [eq] using ht)

private theorem suffix_failure {a b : Env Usize U32} {p s : List (Cell Usize U32 × U32)}
    (prefixExact : Exact a b p) (unmatched : ¬Unifiable b s) :
    ¬Unifiable a (p ++ s) := by
  rintro ⟨r, keeps, covers⟩
  apply unmatched
  refine ⟨r, ?_, fun c h => covers c (List.mem_append_right _ h)⟩
  intro v t h
  rcases prefixExact.2.2 v t h with known | bound
  · exact keeps v t known
  · exact covers (Cell.var v, t) (List.mem_append_left _ bound)

private theorem no_first {e : Env Usize U32} {c : Cell Usize U32 × U32}
    {cs : List (Cell Usize U32 × U32)} (h : ¬Unifiable e [c]) :
    ¬Unifiable e (c :: cs) := by
  rintro ⟨r, ext, covers⟩
  exact h ⟨r, ext, fun d hd => covers d (List.mem_cons.mpr (.inl (List.mem_singleton.mp hd)))⟩

private theorem coordinates_cons (atom : Atom) (quad : Quad) (i : Usize)
    (h : i.val < 4) :
    (coordinates atom quad).drop i.val =
      (decode (getElem atom.val i.val (by simpa using h)), getElem quad.val i.val (by simpa using h)) :: (coordinates atom quad).drop (i.val + 1) := by
  have inZip : i.val < (coordinates atom quad).length := by
    simpa [coordinates] using h
  rw [List.drop_eq_getElem_cons inZip]
  simp [coordinates]

def AtomPost (before after : Slots) (coords : List (Cell Usize U32 × U32))
    (accepted : Bool) : Prop :=
  (accepted = true ↔ Unifiable (envOf before) coords) ∧
  (accepted = true → Exact (envOf before) (envOf after) coords)

private theorem atom_step {before middle after : Slots} {c : Cell Usize U32 × U32}
    {rest : List (Cell Usize U32 × U32)} {accepted : Bool}
    (head : Exact (envOf before) (envOf middle) [c])
    (tail : AtomPost middle after rest accepted) :
    AtomPost before after (c :: rest) accepted := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro yes
    have exact := exact_append head (tail.2 yes)
    exact ⟨envOf after, exact.1, exact.2.1⟩
  · intro solution
    apply tail.1.mpr
    by_contra no
    exact (suffix_failure head no) solution
  · intro yes
    exact exact_append head (tail.2 yes)

private theorem bind_loop (atom : Atom) (quad : Quad) (env : Slots) (trail : Trail) (i : Usize)
    (valid : Valid atom env) :
    binding.bind_atom_loop atom quad env trail i ⦃ r =>
      AtomPost env r.2.2 ((coordinates atom quad).drop i.val) r.1 ⦄ := by
  rw [binding.bind_atom_loop.eq_def]
  split
  · rename_i more
    have hi : i.val < 4 := by scalar_tac
    have ha : i.val < atom.val.length := by simpa using hi
    have hq : i.val < quad.val.length := by simpa using hi
    rw [coordinates_cons atom quad i hi]
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec atom i (by simpa using hi))
    intro cell cellEq
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec quad i (by simpa using hi))
    intro value valueEq
    have hc := valid cell (cellEq ▸ List.getElem_mem ha)
    apply Aeneas.Std.WP.spec_bind (bind_cell_correct cell value env hc)
    rintro ⟨decision, middle⟩ ⟨len, spec⟩
    have mv : Valid atom middle := by
      intro c mem
      have := valid c mem
      cases c with
      | Fixed _ => trivial
      | Var _ => simpa [bound, len] using this
    have advance (t : Trail) (h : Exact (envOf env) (envOf middle) [(decode cell, value)]) :
        (do
          let next ← i + 1#usize
          binding.bind_atom_loop atom quad middle t next) ⦃ r =>
            AtomPost env r.2.2 ((decode (getElem atom.val i.val ha), getElem quad.val i.val hq) ::
              (coordinates atom quad).drop (i.val + 1)) r.1 ⦄ := by
      step as ⟨next, nextEq⟩
      apply Aeneas.Std.WP.spec_mono (bind_loop atom quad middle t next mv)
      intro r tail
      rw [nextEq] at tail
      rw [← cellEq, ← valueEq]
      exact atom_step h tail
    cases decision with
    | Conflict =>
      obtain ⟨_, rejects⟩ := spec
      change (Result.ok (false, trail, middle)) ⦃ _ ⦄
      rw [← cellEq, ← valueEq, Aeneas.Std.WP.spec_ok]
      constructor
      · constructor
        · intro no
          cases no
        · intro yes
          exact (no_first rejects yes).elim
      · intro no
        cases no
    | Existing =>
      obtain ⟨eq, covers⟩ := spec
      have imm : middle = env := eq
      have st : Exact (envOf env) (envOf middle) [(decode cell, value)] := by
        rw [imm]
        exact exact_existing covers
      exact advance trail st
    | Assigned var =>
      obtain ⟨shape, fresh, written⟩ := spec
      have within : var.val < env.val.length := by simpa [shape, bound] using hc
      apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.update_spec trail i (some var) (by simpa using hi))
      intro t _
      apply advance t
      have wen : middle = env.set var (some value) := written
      rw [shape, wen]
      exact exact_assign env var value within fresh
  · rename_i done
    have suffice : (coordinates atom quad).length ≤ i.val := by
      simp only [coordinates, List.length_zip, List.length_map]
      scalar_tac
    rw [List.drop_of_length_le suffice]
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨⟨fun _ => ⟨envOf env, (exact_nil _).1, (exact_nil _).2.1⟩, fun _ => rfl⟩,
      fun _ => exact_nil _⟩
termination_by 4 - i.val
decreasing_by scalar_decr_tac

/-- Actual production unification accepts iff all four coordinates have
a simultaneous extension. On success it produces the unique minimal extension. -/
theorem bind_atom_correct (atom : Atom) (quad : Quad) (env : Slots) (valid : Valid atom env) :
    binding.bind_atom atom quad env ⦃ r =>
      AtomPost env r.2 (coordinates atom quad) r.1.1 ⦄ := by
  unfold binding.bind_atom
  dsimp only
  apply Aeneas.Std.WP.spec_bind (bind_loop atom quad env _ 0#usize valid)
  rintro ⟨accepted, t, after⟩ h
  simpa using h

def mask (env : Slots) (pending : List (Option Usize)) : Env Usize U32 :=
  fun j => if some j ∈ pending then none else envOf env j

def TrailValid (trace : Trail) (env : Slots) :=
  ∀ j, some j ∈ trace.val → j.val < env.val.length

private theorem undo_loop_correct (trace : Trail) (env : Slots) (i : Usize)
    (valid : TrailValid trace env) :
    binding.undo_loop trace env i ⦃ after =>
      after.val.length = env.val.length ∧ envOf after = mask env (trace.val.drop i.val) ⦄ := by
  rw [binding.undo_loop.eq_def]
  split
  · rename_i more
    have hi : i.val < trace.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi]
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec trace i (by exact hi))
    intro entry entryEq
    rw [← entryEq]
    have advance (now : Slots) (hLen : now.val.length = env.val.length)
        (hMask : mask now (trace.val.drop (i.val + 1)) =
          mask env (entry :: trace.val.drop (i.val + 1))) :
        (do
          let next ← i + 1#usize
          binding.undo_loop trace now next) ⦃ after =>
            after.val.length = env.val.length ∧
              envOf after = mask env (entry :: List.drop (i.val + 1) trace.val) ⦄ := by
      step as ⟨next, hn⟩
      have newValid : TrailValid trace now := by simpa [TrailValid, hLen] using valid
      apply Aeneas.Std.WP.spec_mono (undo_loop_correct trace now next newValid)
      rintro after ⟨hlen, hm⟩
      rw [hn] at hm
      exact ⟨hlen.trans hLen, hm.trans hMask⟩
    cases entry with
    | none =>
      rw [Aeneas.Std.bind_ok]
      apply advance env rfl
      funext v
      simp [mask]
    | some j =>
      have present : some j ∈ trace.val := by simpa [← entryEq] using
        (List.getElem_mem hi)
      have inside := valid j present
      unfold binding.clear
      apply Aeneas.Std.WP.spec_bind (Slice.update_spec env j none inside)
      intro now hn
      subst now
      apply advance (env.set j none) (by simp)
      funext v
      by_cases he : v = j <;> simp [mask, read_set _ _ _ inside, he]
  · rename_i done
    rw [List.drop_of_length_le (by scalar_tac)]
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨rfl, ?_⟩
    funext v
    simp [mask]
termination_by 4 - i.val
decreasing_by scalar_decr_tac

theorem undo_correct (trace : Trail) (env : Slots) (valid : TrailValid trace env) :
    binding.undo trace env ⦃ after =>
      after.val.length = env.val.length ∧ envOf after = mask env trace.val ⦄ := by
  simpa [binding.undo] using undo_loop_correct trace env 0#usize valid

private def Fresh (t : Trail) (i : Nat) : Prop :=
  ∀ j, i ≤ j → j < 4 → t.val[j]? = some none

private theorem trail_set_mem (t : Trail) (i v j : Usize) (inside : i.val < 4)
    (empty : t.val[i.val]? = some none) :
    some j ∈ (t.set i (some v)).val ↔ j = v ∨ some j ∈ t.val := by
  have hi : i.val < t.val.length := by simpa using inside
  rw [Aeneas.Std.Array.set_val_eq]
  constructor
  · intro present
    rcases List.mem_or_eq_of_mem_set present with old | eq
    · exact .inr old
    · exact .inl (Option.some.inj eq)
  · rintro (rfl | old)
    · exact List.mem_set hi _
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp old
      have different : i.val ≠ k := by
        intro eq
        rw [← eq, empty] at hk
        cases hk
      exact List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_set_ne different, hk]⟩

private def Frame (t : Trail) (e : Slots) (t' : Trail) (e' : Slots) : Prop :=
  TrailValid t' e' ∧ e'.val.length = e.val.length ∧ mask e' t'.val = mask e t.val

private theorem frame_trans {a b c : Trail} {x y z : Slots}
    (ab : Frame a x b y) (bc : Frame b y c z) : Frame a x c z :=
  ⟨bc.1, bc.2.1.trans ab.2.1, bc.2.2.trans ab.2.2⟩

private theorem frame_assign (t : Trail) (e : Slots) (i var : Usize) (x : U32)
    (safe : TrailValid t e) (openSlot : t.val[i.val]? = some none) (col : i.val < 4)
    (inside : var.val < e.val.length) (fresh : envOf e var = none) :
    Frame t e (t.set i (some var)) (e.set var (some x)) := by
  refine ⟨?_, by simp, ?_⟩
  · intro j h
    rcases (trail_set_mem t i var j col openSlot).mp h with rfl | old
    · simpa using inside
    · simpa using safe j old
  · funext j
    simp only [mask, trail_set_mem t i var j col openSlot, read_set _ _ _ inside]
    by_cases eq : j = var
    · subst j; simp [fresh]
    · simp [eq]

private theorem bind_loop_frame (atom : Atom) (quad : Quad) (env : Slots)
    (trail : Trail) (i : Usize) (valid : Valid atom env)
    (safe : TrailValid trail env) (fresh : Fresh trail i.val) :
    binding.bind_atom_loop atom quad env trail i ⦃ r => Frame trail env r.2.1 r.2.2 ⦄ := by
  rw [binding.bind_atom_loop.eq_def]
  split
  · rename_i more
    have hi : i.val < 4 := by scalar_tac
    have ha : i.val < atom.val.length := by simpa using hi
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec atom i (by simpa using hi))
    intro cell hc
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec quad i (by simpa using hi))
    intro x _
    have ok := valid cell (hc ▸ List.getElem_mem ha)
    apply Aeneas.Std.WP.spec_bind (bind_cell_correct cell x env ok)
    rintro ⟨b, mid⟩ ⟨len, desc⟩
    have vm : Valid atom mid := by
      intro c present
      have := valid c present
      cases c with
      | Fixed _ => trivial
      | Var _ => simpa [bound, len] using this
    have advance (t : Trail) (f : Frame trail env t mid) (empty : Fresh t (i.val + 1)) :
        (do
          let next ← i + 1#usize
          binding.bind_atom_loop atom quad mid t next) ⦃ r => Frame trail env r.2.1 r.2.2 ⦄ := by
      step as ⟨next, hn⟩
      apply Aeneas.Std.WP.spec_mono (bind_loop_frame atom quad mid t next vm f.1 (by simpa [hn] using empty))
      intro _ hframe
      exact frame_trans f hframe
    cases b with
    | Conflict =>
      have eq : mid = env := desc.1
      change (Result.ok (false, trail, mid)) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok, eq]
      exact ⟨safe, rfl, rfl⟩
    | Existing =>
      have eq : mid = env := desc.1
      have stay : Frame trail env trail mid := by
        rw [eq]
        exact ⟨safe, rfl, rfl⟩
      exact advance trail stay (fun j hj h => fresh j (by omega) h)
    | Assigned var =>
      obtain ⟨isVar, unbound, affected⟩ := desc
      have written : mid = env.set var (some x) := affected
      have inside : var.val < env.val.length := by simpa [isVar, bound] using ok
      apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.update_spec trail i (some var) (by simpa using hi))
      intro newTrail updated
      have moved : Frame trail env newTrail mid := by
        rw [written, updated]
        exact frame_assign trail env i var x safe (fresh _ (by omega) hi) hi inside unbound
      have free : Fresh newTrail (i.val + 1) := by
        intro j hj h
        rw [updated, Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne (by omega)]
        exact fresh j (by omega) h
      exact advance newTrail moved free
  · rw [Aeneas.Std.WP.spec_ok]
    exact ⟨safe, rfl, rfl⟩
termination_by 4 - i.val
decreasing_by scalar_decr_tac

/-- The trail is valid, preserves slot count, and masks exactly the writes
    made by the current call, including those made before a conflict. -/
theorem bind_frame (atom : Atom) (quad : Quad) (env : Slots) (valid : Valid atom env) :
    binding.bind_atom atom quad env ⦃ r =>
      TrailValid r.1.2 r.2 ∧ r.2.val.length = env.val.length ∧
        mask r.2 r.1.2.val = envOf env ⦄ := by
  unfold binding.bind_atom
  dsimp only
  let start : Trail := Aeneas.Std.Array.repeat 4#usize none
  have noneListed (j : Usize) : some j ∉ start.val := by simp [start, Aeneas.Std.Array.repeat]
  have safe : TrailValid start env := fun j h => (noneListed j h).elim
  have fresh : Fresh start 0 := by
    intro j _ hj
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases casesJ with rfl | rfl | rfl | rfl <;> rfl
  apply Aeneas.Std.WP.spec_bind (bind_loop_frame atom quad env start 0#usize valid safe fresh)
  rintro ⟨accepted, trace, after⟩ ⟨safe, len, hm⟩
  change (Result.ok ((accepted, trace), after)) ⦃ _ ⦄
  rw [Aeneas.Std.WP.spec_ok]
  refine ⟨safe, len, hm.trans ?_⟩
  funext j
  simp [mask, noneListed]

/-- Undoing the actual trail restores the original variable environment
after either outcome. The evaluator can try another candidate independently. -/
theorem bind_then_undo_correct (atom : Atom) (quad : Quad) (env : Slots) (valid : Valid atom env) :
    (do
      let ((_, trace), after) ← binding.bind_atom atom quad env
      binding.undo trace after) ⦃ restored =>
        restored.val.length = env.val.length ∧ envOf restored = envOf env ⦄ := by
  apply Aeneas.Std.WP.spec_bind (bind_frame atom quad env valid)
  rintro ⟨⟨_, trace⟩, after⟩ ⟨safe, len, hm⟩
  apply Aeneas.Std.WP.spec_mono (undo_correct trace after safe)
  rintro restored ⟨hLen, eq⟩
  exact ⟨hLen.trans len, eq.trans hm⟩

theorem slots_eq {a b : Slots} (size : a.val.length = b.val.length)
    (bindings : envOf a = envOf b) : a = b := by
  apply (Slice.eq_iff _ _).mpr
  apply List.ext_getElem size
  intro i ha hb
  have room : i < Usize.max := by have := Slice.length_ineq a; omega
  have below : i < 2^UScalarTy.Usize.numBits := by
    rw [Usize.max_def, Usize.numBits_def] at room
    omega
  let j : Usize := Usize.ofNatCore i below
  have ji : j.val = i := Usize.ofNatCore_val_eq below
  simpa only [envOf, ji, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    Option.join_some] using congrFun bindings j

/-- info: 'RuleBinding.Source.bind_atom_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bind_atom_correct
/-- info: 'RuleBinding.Source.undo_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms undo_correct
/-- info: 'RuleBinding.Source.bind_then_undo_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bind_then_undo_correct

end RuleBinding.Source
