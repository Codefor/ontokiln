import crates.reasoner.src.v4.DynamicProof
import crates.reasoner.src.v4.PullProof

/-! Q4. Use the two real Pack initializers and next methods with the
captured Dataset pull loops. HashSet traversal may enumerate the distinct
request triples in any order. Borrowing and cloning preserve encoded values.
The final map into spareval fields is checked separately at the Rust call sites. -/
open Aeneas Aeneas.Std ontokiln_pack.v4 ontokiln_reasoner.v4
open scoped Aeneas
open PackMatching PackMatching.Source RDF.Algebra RDF.Image
namespace DatasetRoute.Cursor
open Pull (Reader Reads)
open DatasetRoute.Dynamic (fromMode issue)
open Indexed (keys visibleRows)
open Extra

variable {S X A : Type} {p : PackV4} {tab : Tables}
  {input : List RDF.Occurrence} {closed : List RDF.Quad}

/-- The final None is separate from a pause. A consumer may stop after
any number of rows and resume from the very state returned by that pull. -/
def Complete (pull : S → Result (Option X × S)) (start : S) (xs : List X) : Prop :=
  Reads pull start xs ∧ ∀ n, ∃ t,
    Iteration.Pause (Pull.step pull) start (xs.take n) t ∧ Reads pull t (xs.drop n)

private theorem complete {pull : S → Result (Option X × S)} {start : S} {xs : List X}
    (h : Reads pull start xs) : Complete pull start xs := ⟨h, Iteration.resume _ h⟩

private theorem unbind {α β : Type} {m : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind m k = .ok y) : ∃ x, m = .ok x ∧ k x = .ok y := by
  cases m <;> simp_all

private theorem result {m : Result X} {P : X → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all

def physical : Reader matching_kernel.Matches Pull.Quad where
  next := PackMatching.Source.next

def erased : Reader matching_kernel.UnionTriples Pull.Physical where
  next := matching_kernel.UnionTriples.Insts.CoreIterTraitsIteratorIteratorArrayU323.next

private theorem match_trace (n : Nat) (m : matching_kernel.Matches)
    (xs : List (Nat × PackMatching.Quad)) (h : drain n m = .ok xs) :
    ∃ items, Reads physical.next m items ∧ items.map decodeItem = xs := by
  induction n generalizing m xs with
  | zero => simp [drain] at h
  | succ n ih =>
    rw [drain] at h
    obtain ⟨⟨out, after⟩, one, rest⟩ := unbind h
    cases out with
    | none => exact ⟨[], ⟨after, one⟩, Result.ok_injective rest⟩
    | some x =>
      obtain ⟨ys, tail, eq⟩ := unbind rest
      obtain ⟨items, emitted, decoded⟩ := ih after ys tail
      refine ⟨x :: items, ⟨after, one, emitted⟩, ?_⟩
      rw [List.map_cons, decoded]
      exact Result.ok_injective eq

def keep (x : Item) : Option (Pull.Named RDF.Term) :=
  let q := (decodeItem x).2
  if q.graph = maxWord then none else
    some (storedTriple ⟨q.subject, q.predicate, q.object⟩, .Stored (unword q.graph))

private theorem projected (x : Item) :
    delivery.project RDF.Term x.2 4294967295#u32 = .ok (keep x) := by
  have sentinel (w : Word) : unword w = 4294967295#u32 ↔ w = maxWord := by
    constructor
    · intro h
      exact Fin.ext ((unword_val w).symm.trans (congrArg UScalar.val h))
    · rintro rfl
      rfl
  conv => lhs; rw [← Graph.repack x.2]
  simp [delivery.project, Graph.arrayOf, Slice.index_usize, lift, keep, decodeItem,
    sentinel, storedTriple]
  split <;> simp_all

def observeNamed (d : RdfRows.Dictionary) (r : Pull.Named RDF.Term) : Option Graph.NamedTriple :=
  match r.1.val, r.2 with
  | [.Stored s,.Stored pred,.Stored o], .Stored g =>
    some (d.resource (word g), RdfRows.decode d ⟨word s,word pred,word o⟩)
  | _, _ => none

private theorem decoded (d : RdfRows.Dictionary) (xs : List Item) :
    (xs.filterMap keep).map (observeNamed d) =
      (((xs.map decodeItem).map (Graph.interpret d)).filterMap Graph.namedPart).map some := by
  have back (w : Word) : word (unword w) = w := Fin.ext (unword_val _)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.map_cons]
    by_cases h : (decodeItem x).2.graph = maxWord <;>
      simp [keep, h, observeNamed, Graph.interpret, Graph.namedPart, RdfRows.quad,
        storedTriple, DatasetUnion.spo, back] at ih ⊢ <;> exact ih

def NamedTrace (p : PackV4) (tab : Tables) (req : Request) (ys : List Graph.NamedTriple) : Prop :=
  match req with
  | .empty => ys = []
  | .named s pred o g v =>
    ∃ m out, matching.PackV4.matching p s pred o g (fromMode v) = .ok m ∧
      Complete (fun i => delivery.next_named RDF.Term physical i 4294967295#u32) m out ∧
      out.map (observeNamed (Delivery.dictionary tab)) = ys.map some
  | _ => False

theorem named_trace (req : Request) (ys : List Graph.NamedTriple)
    (h : Dynamic.named p tab req = .ok ys) : NamedTrace p tab req ys := by
  cases req with
  | empty => simpa [NamedTrace, Dynamic.named, eq_comm] using h
  | added | union => simp [Dynamic.named] at h
  | named s pred o g v =>
    rw [Dynamic.named] at h
    obtain ⟨xs, scan, seen⟩ := unbind h
    unfold runPack at scan
    obtain ⟨m, start, done⟩ := unbind scan
    obtain ⟨items, emits, eq⟩ := match_trace _ _ _ done
    rw [Graph.collected, Result.ok.injEq] at seen
    exact ⟨m, items.filterMap keep, start,
      complete (Pull.named physical _ m items keep emits (fun x _ => projected x)),
      by rw [decoded, eq, seen]⟩

theorem named_rows (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (extra : List RDF.Triple) (pat : Pattern) (g : Slot) :
    ∃ ys, NamedTrace p tab (issue p v (keys tab pat) (some (Indexed.key tab g))) ys ∧
      ys.Perm ((snapshotData input closed v extra).named.filter (acceptsNamed pat g)) := by
  obtain ⟨ys, h, perm⟩ := result (Dynamic.named_exact accepted cover stored v extra pat g)
  exact ⟨ys, named_trace _ _ h, perm⟩

def requestReader : Reader (List CodedRow) CodedRow where
  next xs := .ok (xs.head?, xs.tail)

/-- There is always a reader for a given enumeration, including the empty one. -/
theorem request_trace (xs : List CodedRow) : Reads requestReader.next xs xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih => exact ⟨xs, rfl, ih⟩

def selected (read : Reader A CodedRow) (tab : Tables) (pat : Pattern) : Reader A CodedRow where
  next i := delivery.next_added equal (core.borrow.Borrow.Blanket _) read i (pattern tab pat)

def PlainTrace (p : PackV4) (tab : Tables) (read : Reader A CodedRow) (a : A)
    (extra : List RDF.Triple) (pat : Pattern) (req : Request) (ys : List RDF.Triple) : Prop :=
  match req with
  | .added => Complete (selected read tab pat).next a (ys.map (triple tab))
  | .union s pred o v =>
    ∃ m, PackV4.union_triples p s pred o (fromMode v) = .ok m ∧
      Complete (Pull.unionStep rows erased (selected read tab pat) (extra.map (triple tab)))
        (some m,a) (ys.map (triple tab))
  | _ => False

/-- The set supplying the Pack membership test is the result of the builder.
Its representation need not be a list or have the iterator's order. -/
def BuiltTrace (ops : overlay.Rows S RDF.Term) (bag : S) (p : PackV4) (tab : Tables) (read : Reader A CodedRow) (a : A)
    (pat : Pattern) (req : Request) (ys : List RDF.Triple) : Prop :=
  match req with
  | .added => Complete (selected read tab pat).next a (ys.map (triple tab))
  | .union s pred o v =>
    ∃ m, PackV4.union_triples p s pred o (fromMode v) = .ok m ∧
      Complete (Pull.unionStep ops erased (selected read tab pat) bag)
        (some m,a) (ys.map (triple tab))
  | _ => False

private theorem base_rows (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (extra : List RDF.Triple) (ts : List DatasetUnion.Triple)
    (ops : overlay.Rows S RDF.Term) (bag : S)
    (lookup : ∀ x, ops.contains_row bag x = rows.contains_row (extra.map (triple tab)) x)
    (m : matching_kernel.UnionTriples)
    (source : Reads erased.next m (ts.map packed))
    (mem : ∀ t ∈ ts, t ∈ (visibleRows p v).map DatasetUnion.spo) :
    Reads (fun i => delivery.next_base ops erased i bag) m
      (((ts.map (RdfRows.decode (Delivery.dictionary tab))).filter
        (fun t => decide (t ∉ extra))).map (triple tab)) := by
  let keepRow (t : DatasetUnion.Triple) :=
    if RdfRows.decode (Delivery.dictionary tab) t ∈ extra then none else some (storedTriple t)
  have pulls := Pull.base ops erased bag m ts packed keepRow source (by
    intro x hx
    have h := base_exact cover stored extra (mem x hx)
    unfold overlay.base at h ⊢
    simpa only [lookup] using h)
  have eq : ts.filterMap keepRow =
      (((ts.map (RdfRows.decode (Delivery.dictionary tab))).filter
        (fun t => decide (t ∉ extra))).map (triple tab)) := by
    clear pulls source
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have same := actual_coordinates cover stored (mem t (by simp))
      specialize ih (fun x h => mem x (by simp [h]))
      rw [List.filterMap_cons, ih, List.map_cons, List.filter_cons]
      by_cases h : RdfRows.decode (Delivery.dictionary tab) t ∈ extra <;>
        simp [keepRow, h, same]
  rw [← eq]
  exact pulls

theorem plain_using (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (read : Reader A CodedRow) (a : A) (extra : List RDF.Triple) (pat : Pattern)
    (ops : overlay.Rows S RDF.Term) (bag : S)
    (lookup : ∀ x, ops.contains_row bag x = rows.contains_row (extra.map (triple tab)) x)
    (enum : Reads read.next a ((RDF.distinct extra).map (triple tab)))
    (req : Request) (ys : List RDF.Triple) (h : Dynamic.plain p tab extra pat req = .ok ys) :
    BuiltTrace ops bag p tab read a pat req ys := by
  have right : Reads (selected read tab pat).next a
      (((RDF.distinct extra).filter (acceptsTriple pat)).map (triple tab)) :=
    Pull.added equal read (pattern tab pat) a _ _ _ enum (fun x _ => matches_exact tab pat x)
  cases req with
  | empty | named => simp [Dynamic.plain] at h
  | added =>
    rw [Dynamic.plain, added_exact, Result.ok.injEq] at h
    subst ys
    exact complete right
  | union s pred o v =>
    rw [Dynamic.plain] at h
    obtain ⟨ts, scan, seen⟩ := unbind h
    obtain ⟨m, start, pulls⟩ := union_emits _ _ _ _ _ _ scan
    have ok := Indexed.default_keys accepted (fromMode v) ⟨some s, some pred, some o⟩
    simp only [Indexed.readDefault, scan, Aeneas.Std.WP.spec_ok] at ok
    have mem := fun t ht => ((ok.2 t).mp ht).1
    have left := base_rows cover stored _ extra ts ops bag lookup m pulls mem
    rw [combined, retained cover stored _ _ mem, added_exact] at seen
    simp at seen
    subst ys
    refine ⟨m, start, complete ?_⟩
    rw [List.map_append]
    exact Pull.append ops erased (selected read tab pat) bag m a _ _ left right

theorem plain_trace (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (read : Reader A CodedRow) (a : A) (extra : List RDF.Triple) (pat : Pattern)
    (enum : Reads read.next a ((RDF.distinct extra).map (triple tab)))
    (req : Request) (ys : List RDF.Triple) (h : Dynamic.plain p tab extra pat req = .ok ys) :
    PlainTrace p tab read a extra pat req ys := by
  have result := plain_using accepted cover stored read a extra pat rows
    (extra.map (triple tab)) (fun _ => rfl) enum req ys h
  cases req <;> exact result

/-- A real set iterator may enumerate its members in any order. The
same request is used for membership and enumeration, independently of
the order and multiplicity of the input facts in the reference graph. -/
theorem plain_rows (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (read : Reader A CodedRow) (a : A) (extra order : List RDF.Triple)
    (same : ∀ t, t ∈ order ↔ t ∈ extra)
    (enum : Reads read.next a ((RDF.distinct order).map (triple tab)))
    (v : matching_kernel.View) (pat : Pattern) :
    ∃ ys, PlainTrace p tab read a order pat (issue p v (keys tab pat) none) ys ∧
      ys.Perm ((snapshotData input closed v extra).graph.filter (acceptsTriple pat)) := by
  obtain ⟨ys, h, perm⟩ := result (Dynamic.plain_exact accepted cover stored v order pat)
  refine ⟨ys, plain_trace accepted cover stored read a order pat enum _ _ h, perm.trans ?_⟩
  apply List.Perm.filter
  apply (List.perm_ext_iff_of_nodup (RDF.distinct_nodup _) (RDF.distinct_nodup _)).mpr
  intro t
  simp [same]

/-- The inputs to variable matching are the decoded rows emitted by the
cursor. The bindings are evaluated against the original, unspecialized
pattern, exactly as in Dynamic.stepRow. -/
def StepTrace (p : PackV4) (tab : Tables) (v : matching_kernel.View) (extra : List RDF.Triple)
    (pat : Pattern) (left : RDF.Algebra.Row) (out : Bag) : Prop :=
  let q := specialize left pat
  let k := keys tab q
  match pat.graph with
  | none =>
    ∃ ts, out = pairs left (ts.filterMap (matchTriple pat [])) ∧
      ∀ {B : Type} (read : Reader B CodedRow) (a : B),
        Reads read.next a ((RDF.distinct extra).map (triple tab)) →
        PlainTrace p tab read a extra q (issue p v k none) ts
  | some g =>
    ∃ xs, out = pairs left (xs.filterMap (matchNamed pat g)) ∧
      NamedTrace p tab (issue p v k (some (Indexed.key tab (resolve left g)))) xs

def Traced (p : PackV4) (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad) :=
  ∀ v extra pat left, Dynamic.stepRow p tab v extra pat left ⦃ out =>
    StepTrace p tab v extra pat left out ∧
    out.Perm (pairs left (scan (snapshotData input closed v extra) pat)) ⦄

theorem traced (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical) :
    Traced p tab input closed := by
  intro v extra pat left
  obtain ⟨out, h, perm⟩ := result (Dynamic.step_exact accepted cover stored v extra pat left)
  rw [h, Aeneas.Std.WP.spec_ok]
  refine ⟨?_, perm⟩
  let q := specialize left pat
  have keysEq : Indexed.readKeys tab q = .ok (keys tab q) := by
    simp [Indexed.readKeys, Indexed.bind_slot, keys]
  unfold Dynamic.stepRow at h
  unfold StepTrace
  dsimp only at h ⊢
  rw [keysEq, Aeneas.Std.bind_ok] at h
  cases g : pat.graph <;> rw [g] at h
  · obtain ⟨ts, call, eq⟩ := unbind h
    refine ⟨ts, (Result.ok_injective eq).symm, ?_⟩
    intro B read a enum
    exact plain_trace accepted cover stored read a extra q enum _ ts call
  · obtain ⟨xs, call, eq⟩ := unbind h
    exact ⟨xs, (Result.ok_injective eq).symm, named_trace _ xs call⟩

end DatasetRoute.Cursor
