import crates.compiler.src.v4_materialize.RdfSubstitution
import crates.compiler.src.v4_materialize.RoundProof

/-! Link named RDF substitutions to the concrete variable slots of the
extracted join. A code is required to be faithful only on the active
domain. The default graph is a bound value, distinct from an empty slot. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Slots envOf coordinates valueOf)
open RDF.Datalog
namespace RdfRefinement

abbrev Row := RuleBinding.Source.Quad
abbrev Pattern := RuleBinding.Source.Atom
abbrev Register := RuleBinding.Env Usize U32
abbrev Code := Value → U32
abbrev Index := String → Usize

def kind : Kind → filters.Check
  | .iri => .Iri
  | .resource => .Resource
  | .literal => .Literal

structure Codec (d : List Value) (tags : Slice U8) (code : Code) : Prop where
  sentinel : code none = RuleHead.defaultGraph
  inject : ∀ x ∈ d, ∀ y ∈ d, code x = code y → x = y
  typed : ∀ v ∈ d, ∀ k : Kind,
    MaterializationFilters.Holds (MaterializationFilters.decode (kind k))
      (MaterializationFilters.tagOf tags (code v)).val ↔ holds k v = true

def encode (code : Code) (q : RDF.Quad) : Row :=
  let t := RDF.flatten q
  Aeneas.Std.Array.make 4#usize
    [code t.graph, code (some t.subject), code (some t.predicate), code (some t.object)]

def cell (code : Code) (slot : Index) : Cell → binding.Cell
  | .fixed v => .Fixed (code v)
  | .var x => .Var (slot x)

def patternOf (code : Code) (slot : Index) (a : Atom) : Pattern :=
  Aeneas.Std.Array.make 4#usize
    [cell code slot a.graph, cell code slot a.s, cell code slot a.p, cell code slot a.o]

def entry (slot : Index) (f : String × Kind) := (kind f.2, slot f.1)

/-- Structural interface to the compiler. No condition on joins, rule
outputs, closure, or the order chosen for variable numbering. -/
structure Layout (code : Code) (slot : Index) (r : Rule) (p : Program) : Prop where
  distinct : ∀ x ∈ vars r, ∀ y ∈ vars r, slot x = slot y → x = y
  range : ∀ x ∈ vars r, (slot x).val < p.variables.val
  head : p.head = patternOf code slot r.head
  body : p.body.val = r.body.map (patternOf code slot)
  checks : p.filters.val = r.filters.map (entry slot)

def Compiled (code : Code) (rs : List Rule) (program : List Program) : Prop :=
  (∀ r ∈ rs, ∃ p ∈ program, ∃ slot, Layout code slot r p) ∧
  (∀ p ∈ program, ∃ r ∈ rs, ∃ slot, Layout code slot r p)

variable {d : List Value} {tags : Slice U8} {code : Code} {slot : Index}
  {r : Rule} {p : Program} {rs : List Rule} {seed : List RDF.Quad}

theorem encode_inj (law : Codec d tags code) {q t : RDF.Quad} (x : Inside d q) (y : Inside d t)
    (eq : encode code q = encode code t) : q = t := by
  have h := congrArg Aeneas.Std.Array.val eq
  simp only [encode, Aeneas.Std.Array.make_val, List.cons.injEq] at h
  have g := law.inject _ x.1 _ y.1 h.1
  have s := Option.some.inj (law.inject _ x.2.1 _ y.2.1 h.2.1)
  have pred := Option.some.inj (law.inject _ x.2.2.1 _ y.2.2.1 h.2.2.1)
  have o := Option.some.inj (law.inject _ x.2.2.2 _ y.2.2.2 h.2.2.2.1)
  have same : RDF.flatten q = RDF.flatten t := by
    simp only [RDF.flatten] at g s pred o ⊢
    rw [g, s, pred, o]
  exact Option.some.inj (((RDF.check_exact _ _).mpr (rfl : RDF.flatten q = _)).symm.trans
    ((RDF.check_exact _ _).mpr same))

theorem valid_program (ok : valid rs) {program : List Program} (hc : Compiled code rs program)
    (hp : p ∈ program) : RuleRound.ValidRule p := by
  obtain ⟨r, hr, slot, l⟩ := hc.2 p hp
  obtain ⟨nonempty, hs, fs⟩ := safe_rule ok hr
  have fits (x : String) (hx : x ∈ vars r) :
      (slot x).val < (RuleRound.initialSlots p).val.length := by
    simpa [RuleRound.initialSlots] using l.range x hx
  have bound (a : Atom) (ha : names a ⊆ vars r) :
      RuleBinding.Source.Valid (patternOf code slot a) (RuleRound.initialSlots p) := by
    intro c h
    have hm : c ∈ (cells a).map (cell code slot) := by
      simpa [patternOf, cells] using h
    obtain ⟨v | x, present, rfl⟩ := List.mem_map.mp hm
    · trivial
    · exact fits _ (ha (List.mem_filterMap.mpr ⟨.var x, present, rfl⟩))
  rw [RuleRound.ValidRule, l.body, l.head, l.checks]
  refine ⟨by simpa using nonempty, bound _ hs, ?_, ?_⟩
  · intro a h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact bound _ (body_vars hb)
  · intro f h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact fits _ (fs _ hb)

/-- A predicate on final slot values only. Each chosen row must match all
four coordinates. No intermediate trail or traversal order is prescribed. -/
def Match (code : Code) (slot : Index) (env : Register) (a : Atom) (q : RDF.Quad) :=
  ∀ c ∈ coordinates (patternOf code slot a) (encode code q), RuleBinding.Covers env c

def Trace (code : Code) (slot : Index) (known : List RDF.Quad) (env : Register) :
    List Atom → Prop
  | [] => True
  | a :: rest => ∃ q ∈ known, Match code slot env a q ∧ Trace code slot known env rest

theorem trace_of_reaches (known : List RDF.Quad) (atoms : List Atom) (start final : Slots)
    (i : Nat) (h : RuleJoin.Reaches (fun _ => known.map (encode code))
      (atoms.map (patternOf code slot)) i start final) :
    RuleBinding.Extends (envOf start) (envOf final) ∧ Trace code slot known (envOf final) atoms := by
  induction atoms generalizing start i with
  | nil =>
    change final = start at h
    exact ⟨by subst start; exact fun _ _ he => he, trivial⟩
  | cons a rest ih =>
    obtain ⟨row, member, mid, binds, tail⟩ := h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp member
    obtain ⟨ext, tr⟩ := ih mid (i+1) tail
    refine ⟨fun j t hj => ext j t (binds.2.1 j t hj), q, hq, ?_, tr⟩
    intro c hc
    have ok := binds.2.2.1 c hc
    rcases c with ⟨_ | v,t⟩
    · exact ok
    · exact ext v t ok

theorem reaches_of_trace (known : List RDF.Quad) (atoms : List Atom) (start : Slots) (i : Nat)
    (hv : ∀ a ∈ atoms, RuleBinding.Source.Valid (patternOf code slot a) start)
    (target : Register) (extendsTarget : RuleBinding.Extends (envOf start) target)
    (tr : Trace code slot known target atoms) :
    ∃ final, RuleJoin.Reaches (fun _ => known.map (encode code))
      (atoms.map (patternOf code slot)) i start final ∧ RuleBinding.Extends (envOf final) target := by
  induction atoms generalizing start i with
  | nil => exact ⟨start, rfl, extendsTarget⟩
  | cons a rest ih =>
    obtain ⟨q, hq, matched, tail⟩ := tr
    have bound := hv a List.mem_cons_self
    obtain ⟨ret, post, frame⟩ := Aeneas.Std.WP.spec_exists (Aeneas.Std.WP.spec_and
      (RuleBinding.Source.bind_atom_correct _ (encode code q) start bound)
      (RuleBinding.Source.bind_frame _ (encode code q) start bound))
    have exactBind := post.2 (post.1.mpr ⟨target, extendsTarget, matched⟩)
    have ext : RuleBinding.Extends (envOf ret.2) target := by
      intro j t hj
      rcases exactBind.2.2 j t hj with old | seen
      · exact extendsTarget _ _ old
      · exact matched _ seen
    have validRest : ∀ b ∈ rest, RuleBinding.Source.Valid (patternOf code slot b) ret.2 := by
      intro b hb c hc
      have earlier := hv b (List.mem_cons_of_mem _ hb) c hc
      cases c with
      | Fixed => trivial
      | Var => simpa [RuleBinding.Source.bound, frame.2.1] using earlier
    obtain ⟨final, path, sub⟩ := ih ret.2 (i+1) validRest ext tail
    exact ⟨final, ⟨_, List.mem_map.mpr ⟨q,hq,rfl⟩, ret.2, ⟨frame.2.1, exactBind⟩, path⟩, sub⟩

end RdfRefinement
