import crates.reasoner.src.v4.DispatchProof
import crates.reasoner.src.v4.InputProof
import crates.reasoner.src.v4.CursorProof

/-! Q4. Use the same Dataset translation for term conversion, view selection,
planning, dispatch, overlay construction and pulls. The set/dictionary laws and
the faithful enumeration of the three graph directories are adapter contracts.
The query evaluator still chooses which bound patterns to ask for. -/
open Aeneas Aeneas.Std ontokiln_pack.v4 ontokiln_reasoner.v4
open scoped Aeneas
open PackMatching PackMatching.Source RDF.Algebra RDF.Image
namespace DatasetRoute.Routed
open Extra
open DatasetRoute.Dynamic (issue mode entries)
open Pull (Reader Reads)

variable {D E S A : Type} {tab : Tables} {p : PackV4} {dict : D}
  {api : overlay.Terms D RDF.Term E} {ops : overlay.Rows S RDF.Term}
  {member : S → CodedRow → Prop} {input : List RDF.Occurrence} {closed : List RDF.Quad}

structure Names where
  asserted : Slice U32
  inferred : Slice U32
  closure : Slice U32

def Faithful (p : PackV4) (ns : Names) :=
  (∀ k, k ∈ ns.asserted.val ↔ Listed (entries p) 4294967295#u32 k (some true)) ∧
  (∀ k, k ∈ ns.inferred.val ↔ Listed (entries p) 4294967295#u32 k (some false)) ∧
  (∀ k, k ∈ ns.closure.val ↔ k ∈ ns.asserted.val ∨ k ∈ ns.inferred.val)

/-- Register in scan order. The set adapter only has to enumerate its members,
including the union used for closure. No physical row ordering is assumed. -/
theorem registered (p : PackV4) {N : Type} {insert : delivery.Names N}
    {has : N → U32 → Prop} (law : Delivery.NameLaw (api := insert) has)
    (empty : N) (init : ∀ k, ¬ has empty k) (xs : List (U32 × Bool))
    (scan : xs.Perm (entries p)) :
    Delivery.catalog insert 4294967295#u32 empty empty xs ⦃ sets =>
      ∀ ns : Names,
        (∀ k, k ∈ ns.asserted.val ↔ has sets.1 k) →
        (∀ k, k ∈ ns.inferred.val ↔ has sets.2 k) →
        (∀ k, k ∈ ns.closure.val ↔ has sets.1 k ∨ has sets.2 k) →
        Faithful p ns ⦄ := by
  apply Aeneas.Std.WP.spec_mono (Delivery.catalog_correct law _ _ _ _)
  intro sets h ns ha hb hc
  have same (k : U32) (v : Option Bool) :
      Listed xs 4294967295#u32 k v ↔ Listed (entries p) 4294967295#u32 k v := by
    simp only [Listed, scan.mem_iff]
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [ha, (h k).1, same, or_iff_right (init k)]
  · rw [hb, (h k).2, same, or_iff_right (init k)]
  · rw [hc, ha, hb]

private def names (p : PackV4) (v : Option Bool) : Slice U32 :=
  let xs := entries p
  let keep := fun r : U32 × Bool => r.1 != 4294967295#u32 && (v.isNone || v == some r.2)
  Slice.from ((xs.filter keep).map Prod.fst) (by
    rw [List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    simp [xs, entries, Storage.model])

private theorem listed (p : PackV4) (v : Option Bool) (k : U32) :
    k ∈ (names p v).val ↔ Listed (entries p) 4294967295#u32 k v := by
  simp [names, Listed, List.mem_map, List.mem_filter]
  grind

theorem directories (p : PackV4) : ∃ ns, Faithful p ns := by
  exact ⟨⟨names p (some true), names p (some false), names p none⟩,
    listed p _, listed p _, fun k => by simp [listed, catalog_union]⟩

def slot (api : overlay.Terms D RDF.Term E) (dict : D) : Slot → Result (Option Code)
  | .var _ => .ok none
  | .fixed t => do let c ← overlay.internalize api dict t; .ok (some c)

private theorem slot_ok (tl : Overlay.TermLaw (api := api) dict (Input.lookup tab)) (s : Slot) :
    slot api dict s = .ok (Indexed.encode tab s) := by
  cases s with
  | var => rfl
  | fixed t =>
    have enc : Indexed.encode tab (.fixed t) = some (Extra.code tab t) := by
      simp only [Extra.code, Indexed.encode]
      split <;> rfl
    rw [enc, slot]
    have h := Overlay.internalize_correct tl t
    cases eq : overlay.internalize api dict t <;> simp [eq, Input.encoded] at h ⊢
    exact h

def scope (api : overlay.Terms D RDF.Term E) (dict : D) :
    Option Slot → Result (Option (Option Code))
  | none => .ok (some none)
  | some g => do let c ← slot api dict g; .ok (c.map some)

def target (p : PackV4) (tab : Tables) (v : matching_kernel.View) (q : Pattern) :=
  issue p v (Indexed.keys tab q) (q.graph.map (Indexed.key tab))

variable {F B R : Type}

def launch (api : overlay.Terms D RDF.Term E) (dict : D) (ns : Names)
    (v : matching_kernel.View) (q : Pattern) (streams : delivery.Streams F B R)
    (receiver : F) (extra : B) : Result R := do
  let view := Delivery.toView (mode v)
  let selected ← delivery.names_for view ns.asserted ns.inferred ns.closure
  let s ← slot api dict q.s
  let pred ← slot api dict q.p
  let o ← slot api dict q.o
  let graph ← scope api dict q.graph
  let scan ← delivery.plan selected s pred o graph
  delivery.dispatch streams receiver scan view extra

private theorem phys (tab : Tables) (s : Slot) :
    Delivery.physical (Indexed.encode tab s) = Indexed.key tab s := by
  unfold Indexed.key
  rcases Indexed.encode tab s with _ | (_ | _) <;> rfl

private theorem graph (tl : Overlay.TermLaw (api := api) dict (Input.lookup tab))
    (g : Option Slot) :
    ∃ x, scope api dict g = .ok x ∧ Delivery.graphKey x = g.map (Indexed.key tab) := by
  cases g with
  | none => exact ⟨some none, rfl, rfl⟩
  | some s =>
    refine ⟨(Indexed.encode tab s).map some, by simp [scope, slot_ok tl], ?_⟩
    rw [Option.map_some, ← phys]
    cases Indexed.encode tab s <;> rfl

/-- Equality holds for any receiver, extra iterator and callbacks, including
callbacks that fail. No assumed stream result is required to justify the call. -/
theorem route (tl : Overlay.TermLaw (api := api) dict (Input.lookup tab))
    {ns : Names} (valid : Faithful p ns) (v : matching_kernel.View) (q : Pattern)
    (streams : delivery.Streams F B R) (receiver : F) (extra : B) :
    launch api dict ns v q streams receiver extra =
      Delivery.invoke streams receiver extra (target p tab v q) := by
  obtain ⟨g, h, hg⟩ := graph tl q.graph
  let view := Delivery.toView (mode v)
  have back : Delivery.origin view = mode v := by cases v <;> rfl
  have exactCall := Delivery.at_view _ _ _ _ _ valid.1 valid.2.1 valid.2.2 view
    (Indexed.encode tab q.s) (Indexed.encode tab q.p) (Indexed.encode tab q.o) g
  rw [hg, phys, phys, phys, back] at exactCall
  unfold launch
  simp only [slot_ok tl, h, Aeneas.Std.bind_ok]
  cases namesEq : delivery.names_for view ns.asserted ns.inferred ns.closure <;>
    simp only [view] at namesEq <;> simp [namesEq, view] at exactCall ⊢
  next ns' =>
    cases scanEq : delivery.plan ns' (Indexed.encode tab q.s) (Indexed.encode tab q.p)
        (Indexed.encode tab q.o) g <;> simp [scanEq] at exactCall ⊢
    next scan =>
      rw [Delivery.replay]
      cases r : delivery.dispatch Delivery.record () scan (Delivery.toView (mode v)) () <;>
        simp [r] at exactCall ⊢
      rw [exactCall]
      rfl

/-- The same request selects the callbacks and initializes the cursors. -/
def Supplied (api : overlay.Terms D RDF.Term E) (dict : D) (ns : Names)
    (p : PackV4) (tab : Tables) (v : matching_kernel.View) (ops : overlay.Rows S RDF.Term)
    (bag : S) (read : Reader A CodedRow) (a : A) (pat : Pattern) (left : RDF.Algebra.Row)
    (out : Bag) : Prop :=
  let q := specialize left pat
  ∃ req, launch api dict ns v q Delivery.record () () = .ok req ∧
    (∀ {F B R : Type} (streams : delivery.Streams F B R) (d : F) (b : B),
      launch api dict ns v q streams d b = Delivery.invoke streams d b req) ∧
    match pat.graph with
    | none => ∃ ts, Cursor.BuiltTrace ops bag p tab read a q req ts ∧
        out = pairs left (ts.filterMap (matchTriple pat []))
    | some g => ∃ xs, Cursor.NamedTrace p tab req xs ∧
        out = pairs left (xs.filterMap (matchNamed pat g))

private theorem replay_record (req : Request) :
    Delivery.invoke Delivery.record () () req = .ok req := by
  cases req with
  | empty | added => rfl
  | union _ _ _ v | named _ _ _ _ v => rcases v with _ | (_ | _) <;> rfl

private theorem unbind {α β : Type} {m : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind m k = .ok y) : ∃ x, m = .ok x ∧ k x = .ok y := by
  cases m <;> simp_all

private theorem result {X : Type} {m : Result X} {P : X → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all

private theorem nodup_distinct {ts : List RDF.Triple} (nd : ts.Nodup) :
    RDF.distinct ts = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨no, rest⟩ := List.nodup_cons.mp nd
    simp [RDF.distinct, no, ih rest]

theorem step (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (tl : Overlay.TermLaw (api := api) dict (Input.lookup tab))
    (sl : Overlay.SetLaw (rows := ops) member) {bag : S} {order : List RDF.Triple}
    (nd : order.Nodup) (visit : Input.Visits member bag (order.map (triple tab)))
    (read : Reader A CodedRow) (a : A) (emits : Reads read.next a (order.map (triple tab)))
    {ns : Names} (valid : Faithful p ns) (v : matching_kernel.View)
    (pat : Pattern) (left : RDF.Algebra.Row) :
    Dynamic.stepRow p tab v order pat left ⦃ out =>
      Supplied api dict ns p tab v ops bag read a pat left out ∧
      out.Perm (pairs left (scan (snapshotData input closed v order) pat)) ⦄ := by
  obtain ⟨out, r, h⟩ := result (Dynamic.step_exact accepted cover stored v order pat left)
  rw [r, Aeneas.Std.WP.spec_ok]
  let q := specialize left pat
  refine ⟨⟨target p tab v q, ?_, fun sinks d b => route tl valid v q sinks d b, ?_⟩, h⟩
  · rw [route tl valid, replay_record]
  have keys : Indexed.readKeys tab q = .ok (Indexed.keys tab q) := by
    simp [Indexed.readKeys, Indexed.bind_slot, Indexed.keys]
  unfold Dynamic.stepRow at r
  dsimp only at r ⊢
  rw [keys, Aeneas.Std.bind_ok] at r
  have graphEq : q.graph = pat.graph.map (resolve left) := rfl
  cases g : pat.graph <;> rw [g] at r <;> simp only [target, graphEq, g, Option.map]
  · obtain ⟨ts, plain, eq⟩ := unbind r
    have same (x : CodedRow) : ops.contains_row bag x =
        rows.contains_row (order.map (triple tab)) x := by
      have mem := sl.contains bag x
      obtain ⟨b, eq, yes⟩ := result mem
      have iff := yes.trans (visit.2 x).symm
      rw [eq]
      simp [rows, ← iff]
    have enum : Reads read.next a ((RDF.distinct order).map (triple tab)) := by
      rw [nodup_distinct nd]
      exact emits
    exact ⟨ts, Cursor.plain_using accepted cover stored read a order q ops bag same enum _ ts plain,
      (Result.ok_injective eq).symm⟩
  · obtain ⟨xs, call, eq⟩ := unbind r
    exact ⟨xs, Cursor.named_trace _ xs call, (Result.ok_injective eq).symm⟩

/-- Each actual set traversal determines an order for the interpreter.
Match rows in that order and compare the whole BGP with the original,
possibly repeated input facts. Do not assume the input is already a set. -/
def Connected (p : PackV4) (tab : Tables) (input : List RDF.Occurrence)
    (closed : List RDF.Quad) : Prop :=
  ∀ {D E S : Type} (api : overlay.Terms D RDF.Term E) (dict : D)
    (ops : overlay.Rows S RDF.Term) (member : S → CodedRow → Prop),
    Overlay.TermLaw (api := api) dict (Input.lookup tab) →
    Overlay.SetLaw (rows := ops) member →
    ∀ (supplied : List RDF.Triple) (fits : supplied.length ≤ Usize.max),
    overlay.build api ops dict (Input.source supplied fits) ⦃ bag =>
      Input.Visits member bag ((RDF.distinct supplied).map (triple tab)) ∧
      ∀ items, Input.Visits member bag items →
      ∃ order, Enumeration supplied order ∧ items = order.map (triple tab) ∧
      (∀ {A : Type} (read : Reader A CodedRow) (a : A), Reads read.next a items →
        ∀ ns, Faithful p ns → ∀ v pat left,
        Dynamic.stepRow p tab v order pat left ⦃ out =>
          Supplied api dict ns p tab v ops bag read a pat left out ⦄) ∧
      ∀ v ps initial cols unique,
        Dynamic.evaluate p tab v order ps initial cols unique ⦃ out =>
          out.Perm (select (bgp (snapshotData input closed v supplied) ps initial) cols unique) ⦄ ⦄

theorem connected (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical) :
    Connected p tab input closed := by
  intro D E S api dict ops member tl sl supplied fits
  apply Aeneas.Std.WP.spec_mono (Input.build tl sl supplied fits)
  intro bag built
  refine ⟨Input.visit_witness built, ?_⟩
  intro items visit
  obtain ⟨order, enum, rfl⟩ := Input.enumeration built visit
  refine ⟨order, enum, rfl, ?_, ?_⟩
  · intro A read a emits ns valid v pat left
    apply Aeneas.Std.WP.spec_mono
      (step accepted cover stored tl sl enum.1 visit read a emits valid v pat left)
    exact fun _ h => h.1
  · intro v ps initial cols unique
    have same (t : RDF.Triple) : t ∈ order ↔ t ∈ supplied :=
      ⟨fun h => enum.2.2 h, fun h => enum.2.1 h⟩
    have both : (snapshotData input closed v order).graph.Perm
        (snapshotData input closed v supplied).graph := by
      apply (List.perm_ext_iff_of_nodup (RDF.distinct_nodup _) (RDF.distinct_nodup _)).mpr
      intro t
      simp [same]
    apply Aeneas.Std.WP.spec_mono
      (Dynamic.evaluate_exact accepted cover stored v order ps initial cols unique)
    intro out h
    exact h.trans (answers_perm both (.refl _) ps initial cols unique)

end DatasetRoute.Routed
