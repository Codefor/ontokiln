import crates.reasoner.src.v4.RequestOverlayProof
import crates.reasoner.src.v4.ScanRequest

/-! Q4. Consume the same stream requests checked in DispatchProof. For
each left solution specialize only the scan, then unify the original slots
and merge compatible bindings. The graph catalog is its visible-row model.
No optimizer choices or iterator scheduling are assumed. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
open PackMatching PackMatching.Source RDF.Algebra RDF.Image
namespace DatasetRoute.Dynamic
open Indexed Extra
open Graph (NamedTriple)

abbrev View := matching_kernel.View

def mode : View → Option Bool
  | .Asserted => some true
  | .Inferred => some false
  | .Closure => none

def fromMode : Option Bool → View
  | some true => .Asserted
  | some false => .Inferred
  | none => .Closure

@[simp] theorem mode_back (v : View) : fromMode (mode v) = v := by cases v <;> rfl

def entries (p : PackV4) :=
  (Storage.ofPack p).model.physical.map fun r => (unword r.quad.graph, r.asserted)

def catalog (p : PackV4) (v : View) (id : U32) :=
  word id != maxWord && (visibleRows p v).any fun r => word id == r.quad.graph

theorem directory (p : PackV4) (v : View) :
    admitted (entries p) 4294967295#u32 (mode v) = catalog p v := by
  funext id
  have bound : id = 4294967295#u32 ↔ word id = maxWord := by
    constructor
    · rintro rfl; rfl
    · intro eq; exact UScalar.eq_of_val_eq (congrArg Fin.val eq)
  have same (w : Word) : unword w = id ↔ word id = w := by
    constructor
    · rintro rfl; exact Fin.ext (unword_val _)
    · intro eq; exact UScalar.eq_of_val_eq ((unword_val w).trans (congrArg Fin.val eq.symm))
  apply Bool.eq_iff_iff.mpr
  cases v <;> simp only [admitted, entries, catalog, visibleRows, mode, List.any_eq_true,
    List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, matchesRow,
    decodeView, PackMatching.visible, permits] <;> simp [same] <;> grind

def issue (p : PackV4) (v : View) (k : Keys) (g : Option Indexed.Key) :=
  request (admitted (entries p) 4294967295#u32 (mode v)) (mode v) k.s k.p k.o g

noncomputable def plain (p : PackV4) (tab : Tables) (extra : List RDF.Triple) (pat : Pattern) :
    Request → Result (List RDF.Triple)
  | .added => added tab pat (RDF.distinct extra)
  | .union s pred o v => do
    let ts ← runUnion p s pred o (fromMode v)
    combined tab extra pat ts
  | _ => .fail .panic

def named (p : PackV4) (tab : Tables) : Request → Result (List NamedTriple)
  | .empty => .ok []
  | .named s pred o g v => do
    let xs ← runPack p ⟨s,pred,o,g,fromMode v⟩
    Graph.collect (Delivery.dictionary tab) xs
  | _ => .fail .panic

private theorem plain_call (p : PackV4) (tab : Tables) (v : View)
    (extra : List RDF.Triple) (pat : Pattern) (k : Keys) :
    plain p tab extra pat (issue p v k none) =
      (do let ts ← readDefault p v k
          combined tab extra pat ts) := by
  rcases k with ⟨_ | s, _ | pred, _ | o⟩ <;>
    simp [plain, issue, request, readDefault, combined, retain, added_exact]

private theorem graph_id {tab : Tables} {g : Slot} {id : U32}
    (h : key tab g = some (some id)) : word id ≠ maxWord := by
  cases g with
  | var => simp [Indexed.key,encode] at h
  | fixed t =>
    simp only [Indexed.key,encode] at h
    split_ifs at h
    · rename_i used
      simp at h
      subst id
      intro eq
      have bad := congrArg Fin.val eq
      simp only [word, U32.ofNatCore_val_eq] at bad
      exact Nat.ne_of_lt used.2 bad

variable {p : PackV4} {tab : Tables} {input : List RDF.Occurrence} {closed : List RDF.Quad}

theorem absent (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (v : View) (k : Keys) (id : U32) (valid : word id ≠ maxWord) (miss : catalog p v id = false) :
    readNamed p v k (some (some id)) ⦃ xs => xs = [] ⦄ := by
  apply Aeneas.Std.WP.spec_mono (named_keys accepted v k (some (some id)))
  intro xs order
  simp [catalog, valid] at miss
  have empty : ((visibleRows p v).filter fun r =>
      matchesTriple k (DatasetUnion.spo r) && allows (some (some id)) r.quad.graph) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [allows, permits, miss r hr]
  rw [empty] at order
  simpa using order

private theorem named_call (p : PackV4) (tab : Tables) (v : View) (k : Keys) (g : Indexed.Key)
    (present : ∀ id, g = some (some id) → catalog p v id = true) :
    named p tab (issue p v k (some g)) =
      (do let xs ← readNamed p v k g
          Graph.collect (Delivery.dictionary tab) xs) := by
  rcases k with ⟨_ | s, _ | pred, _ | o⟩ <;>
    rcases g with _ | (_ | id) <;>
    simp_all [named, issue, directory, request, readNamed, Graph.collect]

theorem plain_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : View) (extra : List RDF.Triple) (pat : Pattern) :
    plain p tab extra pat (issue p v (keys tab pat) none) ⦃ ts =>
      ts.Perm ((snapshotData input closed v extra).graph.filter (acceptsTriple pat)) ⦄ := by
  rw [plain_call]
  exact combined_exact accepted cover stored v extra pat

theorem named_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : View) (extra : List RDF.Triple) (pat : Pattern) (g : Slot) :
    named p tab (issue p v (keys tab pat) (some (key tab g))) ⦃ xs =>
      xs.Perm ((snapshotData input closed v extra).named.filter (acceptsNamed pat g)) ⦄ := by
  have full := named_candidates accepted cover stored v pat g
  have reads : readKeys tab pat = .ok (keys tab pat) := by simp [readKeys, bind_slot, keys]
  simp [runNamed, reads, bind_slot] at full
  by_cases present : ∀ id, key tab g = some (some id) → catalog p v id = true
  · rw [named_call p tab v _ _ present]
    exact full
  push Not at present
  obtain ⟨id, hg, miss⟩ := present
  have nothing : named p tab (issue p v (keys tab pat) (some (key tab g))) = .ok [] := by
    rw [hg]
    generalize keys tab pat = k
    rcases k with ⟨_ | s, _ | pred, _ | o⟩ <;> simp [named, issue, directory, request, miss]
  rw [nothing, Aeneas.Std.WP.spec_ok]
  rw [hg] at full
  have nil : (do let xs ← readNamed p v (keys tab pat) (some (some id))
                 Graph.collect (Delivery.dictionary tab) xs) ⦃ ys => ys = [] ⦄ := by
    apply Aeneas.Std.WP.spec_bind (absent accepted v _ id (graph_id hg) (by simpa using miss))
    rintro _ rfl
    simp [Graph.collect]
  obtain ⟨_,eq,perm⟩ := Aeneas.Std.WP.spec_exists (Aeneas.Std.WP.spec_and nil full)
  rw [← eq]
  exact perm

noncomputable def stepRow (p : PackV4) (tab : Tables) (v : View)
    (extra : List RDF.Triple) (pat : Pattern) (left : RDF.Algebra.Row) : Result Bag := do
  let query := specialize left pat
  let k ← readKeys tab query
  match pat.graph with
  | none =>
    let ts ← plain p tab extra query (issue p v k none)
    .ok (pairs left (ts.filterMap (matchTriple pat [])))
  | some g =>
    let xs ← named p tab (issue p v k (some (Indexed.key tab (resolve left g))))
    .ok (pairs left (xs.filterMap (matchNamed pat g)))

private theorem pairs_perm {xs ys : Bag} (h : xs.Perm ys) (left : RDF.Algebra.Row) :
    (pairs left xs).Perm (pairs left ys) :=
  (h.filter (compatible left)).map (merge left)

theorem step_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : View) (extra : List RDF.Triple) (pat : Pattern) (left : RDF.Algebra.Row) :
    stepRow p tab v extra pat left ⦃ out =>
      out.Perm (pairs left (scan (snapshotData input closed v extra) pat)) ⦄ := by
  rw [← probe_exact]
  let q := specialize left pat
  have reads : readKeys tab q = .ok (keys tab q) := by simp [readKeys, bind_slot, keys]
  unfold stepRow probe
  dsimp only
  rw [reads]
  cases pat.graph with
  | none =>
    simp
    apply Aeneas.Std.WP.spec_bind (plain_exact accepted cover stored v extra q)
    intro ts h
    rw [Aeneas.Std.WP.spec_ok]
    exact pairs_perm (h.filterMap (matchTriple pat [])) left
  | some g =>
    simp
    apply Aeneas.Std.WP.spec_bind (named_exact accepted cover stored v extra q (resolve left g))
    intro xs h
    rw [Aeneas.Std.WP.spec_ok]
    exact pairs_perm (h.filterMap (matchNamed pat g)) left

noncomputable def stepBag (p : PackV4) (tab : Tables) (v : View)
    (extra : List RDF.Triple) (pat : Pattern) : Bag → Result Bag
  | [] => .ok []
  | left :: rest => do
    let here ← stepRow p tab v extra pat left
    let tail ← stepBag p tab v extra pat rest
    .ok (here ++ tail)

theorem join_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : View) (extra : List RDF.Triple) (pat : Pattern) (xs : Bag) :
    stepBag p tab v extra pat xs ⦃ out =>
      out.Perm (join xs (scan (snapshotData input closed v extra) pat)) ⦄ := by
  induction xs with
  | nil => simp [stepBag, join]
  | cons x xs ih =>
    rw [stepBag]
    apply Aeneas.Std.WP.spec_bind (step_exact accepted cover stored v extra pat x)
    intro here h
    apply Aeneas.Std.WP.spec_bind ih
    intro tail k
    rw [Aeneas.Std.WP.spec_ok]
    exact h.append k

noncomputable def run (p : PackV4) (tab : Tables) (v : View) (extra : List RDF.Triple) :
    List Pattern → Bag → Result Bag
  | [], xs => .ok xs
  | pat :: ps, xs => do
    let rows ← stepBag p tab v extra pat xs
    run p tab v extra ps rows

noncomputable def evaluate (p : PackV4) (tab : Tables) (v : View) (extra : List RDF.Triple)
    (ps : List Pattern) (initial : Bag) (cols : List String) (unique : Bool) := do
  let out ← run p tab v extra ps initial
  .ok (select out cols unique)

theorem evaluate_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : View) (extra : List RDF.Triple) (ps : List Pattern) (initial : Bag)
    (cols : List String) (unique : Bool) :
    evaluate p tab v extra ps initial cols unique ⦃ out =>
      out.Perm (select (bgp (snapshotData input closed v extra) ps initial) cols unique) ⦄ := by
  let d := snapshotData input closed v extra
  have fold (xs ys : Bag) (h : xs.Perm ys) :
      run p tab v extra ps xs ⦃ out => out.Perm (bgp d ps ys) ⦄ := by
    induction ps generalizing xs ys with
    | nil => simpa [run, bgp] using h
    | cons pat rest ih =>
      rw [run]
      apply Aeneas.Std.WP.spec_bind (join_exact accepted cover stored v extra pat xs)
      intro rows order
      exact ih _ _ (order.trans (join_perm h (.refl _)))
  unfold evaluate
  apply Aeneas.Std.WP.spec_bind (fold initial initial (.refl _))
  intro rows order
  rw [Aeneas.Std.WP.spec_ok]
  have projected : (project rows cols).Perm (project (bgp d ps initial) cols) := order.map _
  cases unique
  · exact projected
  · exact distinct_perm projected

end DatasetRoute.Dynamic
