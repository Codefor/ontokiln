import crates.compiler.src.v4_materialize.RdfCodecProof
import crates.compiler.src.v4_materialize.RulePlanProof
import crates.compiler.src.v4_materialize.RdfSaturationProof

/-! Link extracted slot allocation, filter resolution and lowering to
named RDF rules. Strings represent borrowed canonical text by value.
The adapters for parsing, interning and the orchestration of the calls
in v4_materialize.rs are not part of this extraction. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RDF.Datalog
open RuleIR.Source

namespace RdfRefinement.Plan

abbrev Spell := RDF.Term → String
def variableName (x : String) := "?" ++ x

def token (spell : Spell) : Cell → rule_ir.Token String
  | .fixed none => .Default
  | .fixed (some t) => .Constant (spell t)
  | .var x => .Variable (variableName x)

def tokens (spell : Spell) (a : Atom) : Input String :=
  Aeneas.Std.Array.make 4#usize [token spell a.graph, token spell a.s, token spell a.p, token spell a.o]

def flat (spell : Spell) (r : Rule) :=
  r.body.flatMap fun a => (tokens spell a).val

def index (xs : Slice String) (x : String) : Usize :=
  Usize.ofNatCore (xs.val.idxOf (variableName x)) (by
    have h := List.idxOf_le_length (a := variableName x) (l := xs.val)
    have cap := Slice.length_ineq xs
    have positive : 0 < 2^UScalarTy.Usize.numBits := Nat.two_pow_pos _
    rw [Usize.max_def, Usize.numBits_def] at cap
    omega)

theorem index_val (xs : Slice String) (x : String) :
    (index xs x).val = xs.val.idxOf (variableName x) := Usize.ofNatCore_val_eq _

structure Slots (xs : Slice String) (r : Rule) : Prop where
  unique : xs.val.Nodup
  present : ∀ x ∈ vars r, variableName x ∈ xs.val

variable {E D : Type} {eq : slot_plan.Equality E String} {voc : rule_ir.Vocabulary D String}
  {r : Rule} {xs : Slice String} {seed : List RDF.Quad} {rs : List Rule}
  {spell : Spell} {v : Vocabulary} {dict : String → Option U32}

theorem slots (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (r : Rule) (spell : Spell) (fits : (flat spell r).length ≤ Usize.max) :
    rule_plan.slots cp eq (Slice.from (flat spell r) fits) ⦃ out =>
      Slots (alloc.vec.Vec.deref out) r ⦄ := by
  apply Aeneas.Std.WP.spec_mono (slots_correct same cp _)
  rintro out ⟨_, nd, present⟩
  refine ⟨by simpa [alloc.vec.Vec.deref] using nd, ?_⟩
  intro x hx
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  apply (present _).mpr
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp ((RDF.mem_distinct _ _).mp hx)
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp h
  cases c with
  | fixed => contradiction
  | var y =>
    change some y = some x at e
    obtain rfl := Option.some.inj e
    rw [Slice.from_val, flat]
    apply List.mem_flatMap.mpr
    refine ⟨a, ha, ?_⟩
    simpa [tokens, token, cells] using List.mem_map_of_mem (f := token spell) hc

private theorem at_index (s : Slots xs r) {x : String} (h : x ∈ vars r) :
    xs.val[(index xs x).val]? = some (variableName x) := by
  rw [index_val, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr (s.present x h)),
    List.getElem_idxOf]

private theorem found (s : Slots xs r) {x : String} (h : x ∈ vars r)
    {a : Option Usize} (look : SlotPlan.Lookup xs.val (variableName x) 0 a) :
    a = some (index xs x) := by
  cases a with
  | none => exact (look _ (Nat.zero_le _) (at_index s h)).elim
  | some i =>
    have bound : (index xs x).val < xs.val.length := by
      rw [index_val]
      exact List.idxOf_lt_length_iff.mpr (s.present x h)
    have eqn := (s.unique.getElem?_inj bound).mp ((at_index s h).trans look.2.1.symm)
    exact congrArg some (by simpa only [UScalar.eq_equiv] using eqn.symm)

def op : Kind → String
  | .iri => "isIRI"
  | .resource => "isResource"
  | .literal => "isLiteral"

def resolve (cp : core.marker.Copy String) (eq : slot_plan.Equality E String)
    (xs : Slice String) (f : String × Kind) : Result (filters.Check × Usize) := do
  let lowered ← rule_plan.resolve cp eq xs (variableName f.1) (op f.2) "isIRI" "isResource" "isLiteral"
  match lowered with
  | .Ok e => .ok e
  | .Err _ => .fail .panic

theorem resolved (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (s : Slots xs r) (f : String × Kind) (bound : f.1 ∈ vars r) :
    resolve cp eq xs f ⦃ out => out = entry (index xs) f ⦄ := by
  unfold resolve
  apply Aeneas.Std.WP.spec_bind (resolve_correct same cp xs (variableName f.1) (op f.2) "isIRI" "isResource" "isLiteral")
  rintro (⟨k,i⟩ | e) h
  · obtain ⟨look, check⟩ := h
    have id := Option.some.inj (found s bound look)
    have sameKind : k = kind f.2 := by
      cases k <;> cases hf : f.2 <;> rw [hf] at check <;> simp [RuleNames.FilterOf, op, kind] at check ⊢
    rw [Aeneas.Std.WP.spec_ok]
    rw [id, sameKind]; rfl
  · cases e with
    | Unbound => exact (h (s.present _ bound)).elim
    | Unsupported =>
      have no := h.2
      cases hf : f.2 <;> rw [hf] at no <;> simp [RuleNames.FilterOf, op] at no

def Keys (v : Vocabulary) (spell : Spell) (dict : String → Option U32) :=
  ∀ t ∈ v.terms, dict (spell t) = some (v.number t)

private theorem exact_cell (s : Slots xs r) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (hr : r ∈ rs) {a : Atom} (ha : a ∈ r.head :: r.body) (bound : names a ⊆ vars r)
    (c : Cell) (hc : c ∈ cells a) {y : Option binding.Cell}
    (h : Encodes xs.val dict RuleHead.defaultGraph (token spell c) y) :
    y = some (cell v.code (index xs) c) := by
  rcases c with (_ | t) | x
  · exact h
  · change y = (dict (spell t)).map binding.Cell.Fixed at h
    rw [keys t (cover t (fixed_inside seed hr ha hc))] at h
    exact h
  · obtain ⟨j, look, rfl⟩ := h
    rw [found s (bound (List.mem_filterMap.mpr ⟨_, hc, rfl⟩)) look]
    rfl

private theorem exact_atom (s : Slots xs r) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (ok : valid rs) (hr : r ∈ rs) {a : Atom} (ha : a ∈ r.head :: r.body)
    {y : Option Output}
    (h : Encoded xs dict RuleHead.defaultGraph (tokens spell a) y) :
    y = some (patternOf v.code (index xs) a) := by
  have bound : names a ⊆ vars r := by
    rcases List.mem_cons.mp ha with rfl | hb
    · exact (safe_rule ok hr).2.1
    · exact body_vars hb
  have atCell := exact_cell s keys cover hr ha bound
  obtain ⟨g, z, p, o, hg, hz, hp, ho, out⟩ := h
  rw [atCell a.graph (by simp [cells]) hg, atCell a.s (by simp [cells]) hz,
    atCell a.p (by simp [cells]) hp, atCell a.o (by simp [cells]) ho] at out
  cases y with
  | none => contradiction
  | some b =>
    apply congrArg some
    apply (Aeneas.Std.Array.eq_iff _ _).mpr
    exact Option.some.inj out

private theorem body_exact (s : Slots xs r) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (ok : valid rs) (hr : r ∈ rs) (as' : List Atom) (sub : as' ⊆ r.body)
    (ys : List Output)
    (h : RuleIR.Paired (fun a y => Encoded xs dict RuleHead.defaultGraph a (some y))
      (as'.map (tokens spell)) ys) :
    ys = as'.map (patternOf v.code (index xs)) := by
  induction as' generalizing ys with
  | nil => cases h; rfl
  | cons a rest ih =>
    cases h with
    | cons matchHead matchTail =>
      have ha : a ∈ r.head :: r.body := List.mem_cons_of_mem _ (sub List.mem_cons_self)
      rw [List.map_cons, Option.some.inj (exact_atom s keys cover ok hr ha matchHead)]
      exact congrArg _ (ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)) _ matchTail)

theorem lower_layout (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (terms : D) (law : DictionaryLaw (vocab := voc) terms dict) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (ok : valid rs) (hr : r ∈ rs) (s : Slots xs r)
    (body : Slice (Input String)) (hb : body.val = r.body.map (tokens spell))
    (checks : alloc.vec.Vec (filters.Check × Usize))
    (hc : checks.val = r.filters.map (entry (index xs))) :
    rule_plan.lower cp eq voc terms xs (tokens spell r.head) body checks RuleHead.defaultGraph
      ⦃ out => ∃ p, out = some p ∧ Layout v.code (index xs) r p ⦄ := by
  apply Aeneas.Std.WP.spec_mono (lower_correct same cp terms dict law xs _ _ _ _)
  intro out h
  cases out with
  | none =>
    obtain ⟨a, ha, failed⟩ := h
    rw [hb, ← List.map_cons] at ha
    obtain ⟨a, hb2, rfl⟩ := List.mem_map.mp ha
    cases exact_atom s keys cover ok hr hb2 failed
  | some p =>
    obtain ⟨head, rows, filtersEq, len⟩ := h
    rw [hb] at rows
    refine ⟨p, rfl, ?_, ?_, Option.some.inj (exact_atom s keys cover ok hr List.mem_cons_self head),
      body_exact s keys cover ok hr _ (List.Subset.refl _) _ rows, by rw [filtersEq, hc]⟩
    · intro x hx y hy he
      have h1 := at_index s hx
      rw [he, at_index s hy] at h1
      simpa [variableName] using (Option.some.inj h1).symm
    · intro x hx
      rw [len, index_val]
      exact List.idxOf_lt_length_iff.mpr (s.present x hx)

/-- Lean orchestration of the extracted calls. Out-of-range adapters and
unexpected failures are observable as failure of the total-correctness goal. -/
def asSlice {α : Type} (xs : List α) : Result (Slice α) :=
  if h : xs.length ≤ Usize.max then .ok (Slice.from xs h) else .fail .panic

def each {α β : Type} (step : α → Result β) : List α → Result (List β)
  | [] => .ok []
  | x :: rest => do
    let y ← step x
    let ys ← each step rest
    .ok (y :: ys)

private theorem each_correct {α β : Type} {step : α → Result β} {rel : α → β → Prop}
    (xs : List α) (h : ∀ x ∈ xs, step x ⦃ y => rel x y ⦄) :
    each step xs ⦃ ys => RuleIR.Paired rel xs ys ⦄ := by
  induction xs with
  | nil => rw [each, Aeneas.Std.WP.spec_ok]; exact .nil
  | cons x rest ih =>
    rw [each]
    apply Aeneas.Std.WP.spec_bind (h x List.mem_cons_self)
    intro y hy
    apply Aeneas.Std.WP.spec_bind (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
    intro ys tail
    rw [Aeneas.Std.WP.spec_ok]
    exact .cons hy tail

def compile (cp : core.marker.Copy String) (eq : slot_plan.Equality E String)
    (voc : rule_ir.Vocabulary D String) (terms : D) (spell : Spell) (r : Rule) : Result Program := do
  let all ← asSlice (flat spell r)
  let names ← rule_plan.slots cp eq all
  let table := alloc.vec.Vec.deref names
  let fs ← each (resolve cp eq table) r.filters
  let checks ← asSlice fs
  let body ← asSlice (r.body.map (tokens spell))
  let lowered ← rule_plan.lower cp eq voc terms table (tokens spell r.head) body ⟨checks⟩ RuleHead.defaultGraph
  match lowered with
  | none => .fail .panic
  | some p => .ok p

private theorem room (ok : valid rs) (hr : r ∈ rs) (spell : Spell) :
    (flat spell r).length ≤ Usize.max ∧ (r.body.map (tokens spell)).length ≤ Usize.max := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 r hr
  simp only [validRule, Bool.and_eq_true, decide_eq_true_eq] at h
  have small := h.1.1.1.2
  have len (l : List Atom) : (l.flatMap fun a => (tokens spell a).val).length = l.length * 4 := by
    induction l with
    | nil => simp
    | cons a tail ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [flat, len, List.length_map]
  constructor <;> scalar_tac

private theorem paired_map {α β : Type} {xs : List α} {ys : List β} {f : α → β}
    (h : RuleIR.Paired (fun x y => y = f x) xs ys) : ys = xs.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, h, ih]

theorem compile_layout (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (terms : D) (law : DictionaryLaw (vocab := voc) terms dict) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (ok : valid rs) (hr : r ∈ rs) (fits : r.filters.length ≤ Usize.max) :
    compile cp eq voc terms spell r ⦃ p => ∃ slot, Layout v.code slot r p ⦄ := by
  obtain ⟨hf, hb⟩ := room ok hr spell
  unfold compile
  simp only [asSlice, dite_eq_left hf, dite_eq_left hb, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (slots same cp r spell hf)
  intro names s
  let table := alloc.vec.Vec.deref names
  apply Aeneas.Std.WP.spec_bind (each_correct (step := resolve cp eq table)
    (rel := fun f y => y = entry (index table) f) r.filters
    (fun f h => resolved same cp s f ((safe_rule ok hr).2.2 f h)))
  intro fs linked
  have checks : fs = r.filters.map (entry (index table)) := paired_map linked
  have hfs : fs.length ≤ Usize.max := by simpa [checks] using fits
  simp only [dite_eq_left hfs, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (lower_layout same cp terms law keys cover ok hr s
    (Slice.from _ hb) (by simp) ⟨Slice.from fs hfs⟩ (by simpa [alloc.vec.Vec.val] using checks))
  rintro _ ⟨p, rfl, layout⟩
  rw [Aeneas.Std.WP.spec_ok]
  exact ⟨_, layout⟩

private theorem linked_program {code : Code} {program : List Program}
    (h : RuleIR.Paired (fun r p => ∃ slot, Layout code slot r p) rs program) :
    Compiled code rs program := by
  induction h with
  | nil => simp [Compiled]
  | cons layout _ ih =>
    constructor
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self, layout⟩
      obtain ⟨p, hp, l⟩ := ih.1 r hr
      exact ⟨p, List.mem_cons_of_mem _ hp, l⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, List.mem_cons_self, layout⟩
      obtain ⟨r, hr, l⟩ := ih.2 p hp
      exact ⟨r, List.mem_cons_of_mem _ hr, l⟩

/-- A left inverse on the finite vocabulary suffices to implement all
string adapters, including the lookup for head-only constants. -/
theorem adapter_witness (v : Vocabulary) (spell : Spell) (parse : String → Option RDF.Term)
    (back : ∀ t ∈ v.terms, parse (spell t) = some t) :
    ∃ (eq : slot_plan.Equality Unit String)
      (voc : rule_ir.Vocabulary (String → Option U32) String) (dict : String → Option U32),
      SlotPlan.EqualityLaw eq ∧ DictionaryLaw (vocab := voc) dict dict ∧ Keys v spell dict := by
  refine ⟨⟨fun x y => .ok (decide (x = y))⟩, ⟨fun d key => .ok (d key)⟩,
    fun key => (parse key).map v.number, ?_, ?_, ?_⟩
  · intro x y
    simp
  · intro x
    simp
  · intro t h
    simp [back t h]

theorem compile_program (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (terms : D) (law : DictionaryLaw (vocab := voc) terms dict) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (ok : valid rs) (filtersFit : ∀ r ∈ rs, r.filters.length ≤ Usize.max)
    (rulesFit : rs.length ≤ Usize.max) :
    each (compile cp eq voc terms spell) rs ⦃ ps =>
      ps.length ≤ Usize.max ∧ Compiled v.code rs ps ⦄ := by
  apply Aeneas.Std.WP.spec_mono (each_correct (step := compile cp eq voc terms spell)
    (rel := fun r p => ∃ slot, Layout v.code slot r p) rs
    (fun r h => compile_layout same cp terms law keys cover ok h (filtersFit r h)))
  intro ps linked
  have length : rs.length = ps.length := by
    clear filtersFit rulesFit ok cover
    induction linked <;> simp_all only [List.length_cons, List.length_nil]
  exact ⟨length ▸ rulesFit, linked_program linked⟩

theorem compile_checked {I F S P : Type} {api : frontier.FactSet F I}
    {members : F → Row → Prop} {pending : I → List Row}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {one : S → U32 → List Nat} {two : P → RuleRelation.Pair → List Nat}
    (facts : RuleFrontier.FactsContract api members pending)
    (single : RuleRelation.StoreContract m one) (pair : RuleRelation.StoreContract n two)
    (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (terms : D) (law : DictionaryLaw (vocab := voc) terms dict) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (ok : valid rs) (filtersFit : ∀ r ∈ rs, r.filters.length ≤ Usize.max)
    (rulesFit : rs.length ≤ Usize.max) (inputFit : seed.length ≤ Usize.max)
    (capacity : (closure seed rs).length ≤ Usize.max) :
    let initial := seed.map (encode v.code)
    (do
      let ps ← each (compile cp eq voc terms spell) rs
      let program ← asSlice ps
      let rows ← asSlice initial
      saturation.checked api m n program v.tags rows) ⦃ out =>
        match out with
        | none => False
        | some result => Exact seed rs v.code initial result.1.status result.1.inferred.val ⦄ := by
  dsimp only
  apply Aeneas.Std.WP.spec_bind (compile_program same cp terms law keys cover ok filtersFit rulesFit)
  rintro ps ⟨psFit, compiled⟩
  have rowsFit : (seed.map (encode v.code)).length ≤ Usize.max := by simpa using inputFit
  simp only [asSlice, dite_eq_left psFit, dite_eq_left rowsFit, Aeneas.Std.bind_ok]
  have result := checked_exact facts single pair (Slice.from ps psFit) v.tags
    (Slice.from (seed.map (encode v.code)) rowsFit) seed rs v.code ok
    (v.codec _ cover) (by rw [Slice.from_val]; exact compiled)
      (fun _ => by rw [Slice.from_val]) capacity
  simp only [Slice.from_val] at result
  exact result

end RdfRefinement.Plan
