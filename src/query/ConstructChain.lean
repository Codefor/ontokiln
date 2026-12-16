import src.query.ConstructScope

/-! A history is stored newest first. Its action transports an earlier name
before applying the new scope's permutation. No later invocation can change
the correspondence already chosen for a visible node. -/
namespace RDF.Fresh
open Algebra Derived

structure Move where
  scope : String
  forward : Nat → Nat
  back : Nat → Nat
  left : Function.LeftInverse back forward
  right : Function.LeftInverse forward back

def carry {α : Type} (op : String → (Nat → Nat) → α → α) : List Move → α → α
  | [], x => x
  | m :: ms, x => op m.scope m.forward (carry op ms x)

def Stable (base : Data) (qs : List Plan) (ms : List Move) :=
  ∀ m ∈ ms, cleanData m.scope base ∧ ∀ q ∈ qs, q.scope ≠ m.scope ∧ CleanPlan m.scope q

structure Aligned (base : Data) (qs : List Plan) (ms : List Move)
    (actual prior : List Triple) : Prop where
  stable : Stable base qs ms
  rows : (actual.map (carry triple ms)).Perm prior

variable {q : Plan} {qs : List Plan} {base : Data} {actual prior : List Triple}
  {ms : List Move} {m : Move} {s : String}

theorem injective (ms : List Move) : Function.Injective (carry triple ms) := by
  induction ms with
  | nil => exact fun _ _ h => h
  | cons m ms ih => exact (inverse m.left m.scope).injective.comp ih

private theorem map_cons {α : Type} (op : String → (Nat → Nat) → α → α)
    (m : Move) (ms : List Move) (xs : List α) :
    xs.map (carry op (m :: ms)) = (xs.map (carry op ms)).map (op m.scope m.forward) := by
  rw [List.map_map]
  rfl

theorem counts (h : Aligned base qs ms actual prior) :
    actual.length = prior.length ∧ (distinct actual).length = (distinct prior).length := by
  have a := h.rows.length_eq
  have b := (distinct_perm h.rows).length_eq
  rw [distinct_map (injective ms), List.length_map] at b
  exact ⟨by simpa using a,b⟩

private theorem keep_slot {a : Slot} (ok : cleanSlot s a) (f : Nat → Nat) : slot s f a = a := by
  cases a with
  | var => rfl
  | fixed => exact congrArg Slot.fixed (keep_term ok f)

private theorem same_plan (hq : CleanPlan s q) (f : Nat → Nat) :
    q.patterns.map (pattern s f) = q.patterns ∧ q.initial.map (row s f) = q.initial := by
  constructor
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro p mp
    obtain ⟨g,a,b,c⟩ := hq.patterns p mp
    have graph : p.graph.map (slot s f) = p.graph := by
      cases h : p.graph with
      | none => rfl
      | some k => exact congrArg some (keep_slot (g k h) f)
    simp only [pattern, graph, keep_slot a f, keep_slot b f, keep_slot c f, id_eq]
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro r mr
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro b mb
    exact Prod.ext rfl (keep_term (hq.initial r mr b mb) f)

private theorem filter_eq {α β : Type} {xs : List α} {f g : α → Option β}
    (same : ∀ a ∈ xs, f a = g a) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, same a List.mem_cons_self,
      ih (fun _ h => same _ (List.mem_cons_of_mem _ h))]

private theorem move_construct (hq : CleanPlan m.scope q) (apart : q.scope ≠ m.scope) (xs : Bag) :
    (construct q.scope q.templates xs).map (triple m.scope m.forward) =
      construct q.scope q.templates (xs.map (row m.scope m.forward)) := by
  unfold construct
  rw [List.map_flatMap, List.zipIdx_map, List.flatMap_map]
  congr 1
  funext x
  obtain ⟨r,i⟩ := x
  simp only [Prod.map_apply, id_eq, List.map_filterMap]
  apply filter_eq
  intro t mt
  obtain ⟨a,b,c⟩ := hq.constants t mt
  rw [statement_map, resolve_other apart a, resolve_other apart b, resolve_other apart c]

private theorem transport (stable : Stable base (q :: qs) ms) (xs : Bag) :
    (construct q.scope q.templates xs).map (carry triple ms) =
      construct q.scope q.templates (xs.map (carry row ms)) := by
  induction ms with
  | nil => simp [show carry triple [] = id from rfl, show carry row [] = id from rfl]
  | cons m ms ih =>
    obtain ⟨apart,ok⟩ := (stable m List.mem_cons_self).2 q List.mem_cons_self
    rw [map_cons, map_cons row, ih (fun _ h => stable _ (List.mem_cons_of_mem _ h))]
    exact move_construct ok apart _

/-- The whole history applies to every observation, including constants or
initial bindings that explicitly reference previously constructed nodes. -/
theorem read_aligned (h : Aligned base qs ms actual prior)
    (ps : List Pattern) (xs : Bag) (cols : List String) (unique : Bool) :
    ((select (bgp (overlay base actual) ps xs) cols unique).map (carry row ms)).Perm
      (select (bgp (overlay base prior) (ps.map (carry pattern ms)) (xs.map (carry row ms))) cols unique) := by
  induction ms generalizing prior with
  | nil =>
    have same : actual.Perm prior := by simpa [show carry triple [] = id from rfl] using h.rows
    simp only [show carry pattern [] = id from rfl, show carry row [] = id from rfl, List.map_id]
    exact answers_perm (d := overlay base actual) (e := overlay base prior)
      (distinct_perm (same.append_left base.graph)) (.refl _) _ _ _ _
  | cons m ms ih =>
    obtain ⟨clean,_⟩ := h.stable m List.mem_cons_self
    let mid := actual.map (carry triple ms)
    have past : Aligned base qs ms actual mid :=
      ⟨fun _ mem => h.stable _ (List.mem_cons_of_mem _ mem), .refl _⟩
    have moved : (mid.map (triple m.scope m.forward)).Perm prior := by
      simpa only [mid, map_cons] using h.rows
    have graph : ((overlay base mid).graph.map (triple m.scope m.forward)).Perm
        (overlay base prior).graph := by
      simp only [overlay, ← distinct_map (inverse m.left m.scope).injective,
        List.map_append, keep_prior clean.1]
      exact distinct_perm (moved.append_left _)
    rw [map_cons row, map_cons pattern, map_cons row]
    exact ((ih past).map _).trans (observe m.left m.scope (d := overlay base mid)
      (e := overlay base prior) graph (List.Perm.of_eq (keep_named clean.2 _)) _ _ _ _)

private theorem stays (stable : Stable base (q :: qs) ms) :
    q.patterns.map (carry pattern ms) = q.patterns ∧ q.initial.map (carry row ms) = q.initial := by
  induction ms with
  | nil => simp [show carry pattern [] = id from rfl, show carry row [] = id from rfl]
  | cons m ms ih =>
    have h := ih (fun _ mem => stable _ (List.mem_cons_of_mem _ mem))
    rw [map_cons, map_cons row, h.1, h.2]
    exact same_plan ((stable _ List.mem_cons_self).2 q List.mem_cons_self).2 _

/-- Extend one fixed correspondence, even when the current query returns
duplicate solutions, omits statements, or reads a node from an earlier stage. -/
theorem advance (safe : Scoped base prior (q :: qs)) (h : Aligned base (q :: qs) ms actual prior)
    {xs : Bag} (p : xs.Perm (solutions q (overlay base actual))) :
    ∃ m : Move, m.scope = q.scope ∧
      Aligned base qs (m :: ms) (actual ++ construct q.scope q.templates xs)
        (prior ++ facts q (overlay base prior)) := by
  obtain ⟨clean,free,ok⟩ := current safe
  have refs := read_aligned h q.patterns q.initial q.columns q.unique
  obtain ⟨fixed,start⟩ := stays h.stable
  rw [fixed,start] at refs
  have bags : (xs.map (carry row ms)).Perm (solutions q (overlay base prior)) :=
    (p.map _).trans refs
  have ready : Available q.scope q.templates (xs.map (carry row ms)) :=
    ⟨ok.1,fun r mem => ok.2 r (bags.subset mem)⟩
  obtain ⟨a,b,l,r,rows⟩ := construct_perm ready bags
  let m : Move := ⟨q.scope,a,b,l,r⟩
  refine ⟨m,rfl,?_,?_⟩
  · intro u mem
    rcases List.mem_cons.mp mem with eq | old
    · subst u
      refine ⟨clean,?_⟩
      intro t mt
      have neq : t.scope ≠ q.scope := fun e =>
        (List.nodup_cons.mp safe.1).1 (List.mem_map.mpr ⟨t,mt,e⟩)
      exact ⟨neq,(safe.2 _ List.mem_cons_self).2.2 t (List.mem_cons_of_mem _ mt)⟩
    · exact ⟨(h.stable u old).1,fun t mt => (h.stable u old).2 t (List.mem_cons_of_mem _ mt)⟩
  · have old := h.rows.map (triple q.scope a)
    rw [keep_prior free] at old
    rw [List.map_append,map_cons,map_cons,transport h.stable]
    exact old.append rows

def ordered (base : Data) (choose : Plan → Data → Bag) :
    List Triple → List Plan → List Triple
  | prior, [] => prior
  | prior, q :: qs =>
    ordered base choose (prior ++ construct q.scope q.templates (choose q (overlay base prior))) qs

/-- Arbitrary finite chains. A single history preserves the full multiset of
emissions. The rightmost suffix records all already established identities. -/
theorem chain (safe : Scoped base prior qs) (h : Aligned base qs ms actual prior)
    {choose : Plan → Data → Bag} (orderedBag : ∀ q d, (choose q d).Perm (solutions q d)) :
    ∃ extra : List Move, extra.map Move.scope = (qs.map Plan.scope).reverse ∧
      Aligned base [] (extra ++ ms) (ordered base choose actual qs) (run base prior qs) := by
  induction qs generalizing ms actual prior with
  | nil => exact ⟨[],rfl,h⟩
  | cons q qs ih =>
    obtain ⟨m,eq,next⟩ := advance safe h (orderedBag q _)
    obtain ⟨tail,scopes,done⟩ := ih (later safe) next
    refine ⟨tail ++ [m], by simp [scopes,eq], ?_⟩
    simpa only [List.append_assoc, List.singleton_append, ordered, run] using done

/-- The recursive reference is exactly the existing request interpreter. -/
theorem as_steps (seed closed : List Quad) (v : View) (prior : List Triple) (qs : List Plan) :
    steps seed closed v prior (qs.map stage) =
      some (run ⟨unionGraph seed closed v, (data seed closed v).named⟩ prior qs) := by
  induction qs generalizing prior with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,steps,stage,Option.bind_eq_bind,Option.bind_some,run]
    exact ih _

end RDF.Fresh
