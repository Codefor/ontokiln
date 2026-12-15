import GraphProjectionRust
import crates.pack.src.v4.matching_kernel.RdfQueryProof

/-! Q4. Compose the Pack scan with the Rust named-row projection.
The iterator adapter is modelled as a list traversal. In particular a
stored default row must not reach GRAPH even if it shares an SPO. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
open PackMatching PackMatching.Source RDF.Algebra RDF.Image
namespace DatasetRoute.Graph

abbrev NamedTriple := RDF.Resource × RDF.Triple

def arrayOf (q : PackMatching.Quad) : RawQuad :=
  .make 4#usize [unword q.graph, unword q.subject, unword q.predicate, unword q.object]

private theorem word_back (w : Word) : word (unword w) = w :=
  Fin.ext (unword_val _)

/-- The iterator observation is lossless. Repacking it supplies the very
same four words to the separately captured reasoner code. -/
theorem repack (q : RawQuad) : arrayOf (decodeQuad q) = q := by
  have back (n : U32) : unword (word n) = n := UScalar.eq_of_val_eq (unword_val _)
  apply Aeneas.Std.Array.ext
  have len : q.val.length = 4 := by simp
  obtain ⟨g,s,p,o,eq⟩ := List.length_eq_four.mp len
  simp [arrayOf, decodeQuad, digit, eq, back]

def emit (d : RdfRows.Dictionary) (q : PackMatching.Quad) : Result (Option NamedTriple) := do
  let projected ← ontokiln_reasoner.v4.delivery.project Unit (arrayOf q) 4294967295#u32
  match projected with
  | none => .ok none
  | some (t, .Stored g) =>
    match t.val with
    | [.Stored s, .Stored p, .Stored o] =>
      .ok (some (d.resource (word g), RdfRows.decode d ⟨word s, word p, word o⟩))
    | _ => .fail .panic
  | _ => .fail .panic

def namedPart (q : RDF.Quad) : Option NamedTriple := q.graph.map (·, q.triple)

def interpret (d : RdfRows.Dictionary) (x : Nat × PackMatching.Quad) :=
  RdfRows.quad d ⟨x.1,x.2,false⟩

theorem emit_exact (d : RdfRows.Dictionary) (x : Nat × PackMatching.Quad) :
    emit d x.2 = .ok (namedPart (interpret d x)) := by
  have sentinel (w : Word) : unword w = 4294967295#u32 ↔ w = maxWord := by
    constructor
    · intro e
      exact Fin.ext ((unword_val w).symm.trans (congrArg UScalar.val e))
    · rintro rfl
      rfl
  simp [emit, arrayOf, ontokiln_reasoner.v4.delivery.project, Slice.index_usize, lift,
    sentinel, namedPart, interpret, RdfRows.quad, DatasetUnion.spo]
  split <;> simp_all [word_back]

def collect (d : RdfRows.Dictionary) : List (Nat × PackMatching.Quad) → Result (List NamedTriple)
  | [] => .ok []
  | x :: xs => do
    let row ← emit d x.2
    let tail ← collect d xs
    .ok (row.toList ++ tail)

private theorem collected (d : RdfRows.Dictionary) (xs : List (Nat × PackMatching.Quad)) :
    collect d xs = .ok ((xs.map (interpret d)).filterMap namedPart) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, emit_exact d x, ih]
    cases h : namedPart (interpret d x) <;> simp [h]

def runNamed (pack : PackV4) (v : matching_kernel.View) (tab : Tables) := do
  let xs ← runPack pack ⟨none, none, none, none, v⟩
  collect (Delivery.dictionary tab) xs

theorem named_after_acceptance (pack : PackV4) (v : matching_kernel.View)
    (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad)
    (accepted : matching.PackV4.index_integrity pack = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack pack).model.physical) :
    runNamed pack v tab ⦃ xs =>
      xs.Perm (data (input.map Prod.snd) closed (RdfRows.view (decodeView v))).named ⦄ := by
  unfold runNamed
  apply Aeneas.Std.WP.spec_bind (matching_after_acceptance pack _ accepted)
  intro xs order
  rw [collected, Aeneas.Std.WP.spec_ok]
  apply List.Perm.filterMap namedPart
  apply List.Perm.trans (order.map (interpret (Delivery.dictionary tab)))
  rw [List.map_map]
  exact Delivery.visible_rows cover stored (decodeView v)

/-- Both streams are consumed in the proof only. Query execution stays lazy. -/
def scanData (pack : PackV4) (v : matching_kernel.View) (tab : Tables) : Result Data := do
  let base ← runUnion pack none none none v
  let graphs ← runNamed pack v tab
  .ok ⟨base.map (RdfRows.decode (Delivery.dictionary tab)), graphs⟩

def Equivalent (actual expected : Data) : Prop :=
  actual.graph.Perm expected.graph ∧ actual.named.Perm expected.named ∧
  (∀ slot, (graphBindings actual slot).Perm (graphBindings expected slot)) ∧
  (∀ ps initial cols unique, (select (bgp actual ps initial) cols unique).Perm
    (select (bgp expected ps initial) cols unique))

theorem mixed_after_acceptance (pack : PackV4) (v : matching_kernel.View)
    (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad)
    (accepted : matching.PackV4.index_integrity pack = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack pack).model.physical) :
    scanData pack v tab ⦃ seen =>
      Equivalent seen (data (input.map Prod.snd) closed (RdfRows.view (decodeView v))) ⦄ := by
  unfold scanData
  apply Aeneas.Std.WP.spec_bind (rdf_observations pack v tab input closed accepted cover stored)
  rintro base ⟨plain, _⟩
  apply Aeneas.Std.WP.spec_bind (named_after_acceptance pack v tab input closed accepted cover stored)
  intro graphs named
  rw [Aeneas.Std.WP.spec_ok]
  let view := RdfRows.view (decodeView v)
  have same : (base.map (RdfRows.decode (Delivery.dictionary tab))).Perm
      (data (input.map Prod.snd) closed view).graph := by
    apply plain.trans
    apply (List.perm_ext_iff_of_nodup (RDF.union_exact _ _ _).1 (RDF.distinct_nodup _)).mpr
    intro t
    simp [view]
  exact ⟨same, named, bindings_perm named, answers_perm same named⟩

end DatasetRoute.Graph
