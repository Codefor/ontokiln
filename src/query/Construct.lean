import src.query.Derived

/-! A template label is local to one occurrence of a solution, even if
two solutions have identical bindings. Reordering the bag transports those
occurrences by a bijection. Only labels in the fresh scope can move. -/
namespace RDF.Fresh
open Algebra Derived

def name (i : Nat) (label : String) := i.repr ++ ":" ++ label

def splitName (s : String) : Option (Nat × String) := do
  let digits := s.toList.takeWhile Char.isDigit
  let ':' :: suffix := s.toList.dropWhile Char.isDigit | none
  let i ← (String.ofList digits).toNat?
  return (i, String.ofList suffix)

theorem split_name (i : Nat) (label : String) : splitName (name i label) = some (i,label) := by
  have digits (c : Char) (mem : c ∈ i.repr.toList) : c.isDigit = true := by
    rw [Nat.toList_repr] at mem
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
  have colon : ¬ ':'.isDigit = true := by decide
  unfold splitName name
  simp only [String.toList_append, String.reduceToList, List.append_assoc, List.cons_append,
    List.nil_append, List.takeWhile_append_of_pos digits, List.dropWhile_append_of_pos digits,
    List.takeWhile_cons_of_neg colon, List.dropWhile_cons_of_neg colon, List.append_nil,
    String.ofList_toList, Nat.toNat?_repr]
  rfl

theorem identity (s t : String) (i j : Nat) (a b : String) (x y : Row) :
    Derived.resolve s i x (.fresh a) = Derived.resolve t j y (.fresh b) ↔
      s = t ∧ i = j ∧ a = b := by
  change some (Term.resource (.blank s (name i a))) = some (.resource (.blank t (name j b))) ↔ _
  constructor
  · intro h
    obtain ⟨st, eq⟩ := Resource.blank.inj (Term.resource.inj (Option.some.inj h))
    have same := congrArg splitName eq
    simpa only [split_name, Option.some.injEq, Prod.mk.injEq, st, true_and] using same
  · rintro ⟨rfl,rfl,rfl⟩; rfl

/-- Even a name with a noncanonical numeric prefix stays fixed. -/
def relabel (f : Nat → Nat) (s : String) :=
  match splitName s with
  | some (i,k) => if s = name i k then name (f i) k else s
  | none => s

def resource (scope : String) (f : Nat → Nat) : Resource → Resource
  | .iri v => .iri v
  | .blank doc k => .blank doc (if doc = scope then relabel f k else k)

def term (scope : String) (f : Nat → Nat) : Term → Term
  | .resource x => .resource (resource scope f x)
  | .literal x => .literal x
  | .triple s p o => .triple (resource scope f s) p (term scope f o)

def triple (scope : String) (f : Nat → Nat) (t : Triple) : Triple :=
  ⟨resource scope f t.subject, t.predicate, term scope f t.object⟩

def outside (scope : String) : Resource → Prop
  | .iri _ => True
  | .blank doc _ => doc ≠ scope

def external (scope : String) : Term → Prop
  | .resource x => outside scope x
  | .literal _ => True
  | .triple s _ o => outside scope s ∧ external scope o

def priorFree (scope : String) (prior : List Triple) : Prop :=
  ∀ t ∈ prior, outside scope t.subject ∧ external scope t.object

def independent (scope : String) : Part → Prop
  | .fixed t => external scope t
  | _ => True

def Available (scope : String) (patterns : List Template) (rows : Bag) : Prop :=
  (∀ t ∈ patterns, independent scope t.s ∧ independent scope t.p ∧ independent scope t.o) ∧
  ∀ r ∈ rows, ∀ key t, r.lookup key = some t → external scope t

/-- The subquery supplies the template variables. The caller assigns a
separate scope to each invocation, including repeated query text. -/
structure Plan where
  scope : String
  templates : List Template
  patterns : List Pattern
  initial : Bag
  columns : List String
  unique : Bool

def solutions (q : Plan) (d : Data) :=
  select (bgp d q.patterns q.initial) q.columns q.unique

def facts (q : Plan) (d : Data) := construct q.scope q.templates (solutions q d)

private theorem relabel_back {f g : Nat → Nat} (inv : Function.LeftInverse g f) (s : String) :
    relabel g (relabel f s) = s := by
  cases h : splitName s with
  | none => simp [relabel,h]
  | some p =>
    obtain ⟨i,k⟩ := p
    by_cases exactName : s = name i k
    · subst s
      simp [relabel,split_name,inv i]
    · simp [relabel,h,exactName]

private theorem resource_back {f g : Nat → Nat} (inv : Function.LeftInverse g f)
    (scope : String) (r : Resource) : resource scope g (resource scope f r) = r := by
  cases r with
  | iri => rfl
  | blank d k => by_cases h : d = scope <;> simp [resource,h,relabel_back inv]

private theorem term_back {f g : Nat → Nat} (inv : Function.LeftInverse g f)
    (scope : String) (t : Term) : term scope g (term scope f t) = t := by
  induction t <;> simp_all [term, resource_back inv]

theorem inverse {f g : Nat → Nat} (inv : Function.LeftInverse g f) (scope : String) :
    Function.LeftInverse (triple scope g) (triple scope f) := by
  intro t
  simp [triple, resource_back inv, term_back inv]

private theorem keep_resource {s r} (h : outside s r) (f : Nat → Nat) : resource s f r = r := by
  cases r with
  | iri => rfl
  | blank => simp [outside] at h; simp [resource,h]

private theorem keep_term {s t} (h : external s t) (f : Nat → Nat) : term s f t = t := by
  induction t with
  | literal => rfl
  | resource r => exact congrArg Term.resource (keep_resource h f)
  | triple r p o ih => simp [term,keep_resource h.1 f,ih h.2]

theorem keep_prior {s prior} (h : priorFree s prior) (f : Nat → Nat) :
    prior.map (triple s f) = prior := by
  conv => rhs; rw [← List.map_id prior]
  apply List.map_congr_left
  intro t m
  simp [triple, keep_resource (h t m).1 f, keep_term (h t m).2 f]

private def lift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + 1

private def swap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i + 2 => i + 2

private theorem lift_inverse {f g : Nat → Nat} (inv : Function.LeftInverse g f) :
    Function.LeftInverse (lift g) (lift f) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact congrArg Nat.succ (inv i)

private theorem swap_inverse : Function.LeftInverse swap swap := by
  intro i
  match i with
  | 0 | 1 | _ + 2 => rfl

/-- Rows may repeat. Transport indices by a permutation of all natural
numbers, without looking up a row by value. -/
theorem indices {xs ys : Bag} (p : xs.Perm ys) :
    ∃ f g : Nat → Nat, Function.LeftInverse g f ∧ Function.LeftInverse f g ∧
      (xs.zipIdx.map (Prod.map id f)).Perm ys.zipIdx := by
  induction p with
  | nil => exact ⟨id,id,fun _ => rfl,fun _ => rfl,.nil⟩
  | cons x _ ih =>
    obtain ⟨f,g,l,r,h⟩ := ih
    refine ⟨lift f,lift g,lift_inverse l,lift_inverse r,?_⟩
    rw [List.zipIdx_cons', List.map_cons, List.zipIdx_cons']
    apply List.Perm.cons
    have h' := h.map (Prod.map id (· + 1))
    rw [List.map_map] at h' ⊢
    exact h'
  | swap x y xs =>
    refine ⟨swap,swap,swap_inverse,swap_inverse,?_⟩
    simp only [List.zipIdx_cons', List.map_cons, List.map_map]
    exact List.Perm.swap _ _ _
  | trans _ _ ih jk =>
    obtain ⟨f,g,l,r,h⟩ := ih
    obtain ⟨a,b,u,v,k⟩ := jk
    refine ⟨a ∘ f,g ∘ b,fun i => ?_,fun i => ?_,?_⟩
    · simp [u _,l _]
    · simp [r _,v _]
    · have h' := (h.map (Prod.map id a)).trans k
      rw [List.map_map] at h'
      exact h'

private theorem resolve_map {scope ps xs} (ok : Available scope ps xs) {row}
    (mem : row ∈ xs) {part : Part} (valid : independent scope part) (f : Nat → Nat) (i : Nat) :
    (Derived.resolve scope i row part).map (term scope f) =
      Derived.resolve scope (f i) row part := by
  cases part with
  | fixed t => exact congrArg some (keep_term valid f)
  | var key =>
    simp only [Derived.resolve]
    cases eq : row.lookup key with
    | none => rfl
    | some t => exact congrArg some (keep_term (ok.2 row mem key t eq) f)
  | fresh k =>
    change some (Term.resource (resource scope f (.blank scope (name i k)))) =
      some (.resource (.blank scope (name (f i) k)))
    simp [resource, relabel, split_name]

private theorem statement_map (scope : String) (f : Nat → Nat) (s p o : Option Term) :
    (statement s p o).map (triple scope f) =
      statement (s.map (term scope f)) (p.map (term scope f)) (o.map (term scope f)) := by
  rcases s with _ | ⟨_ | _ | _⟩ <;> rcases p with _ | ⟨(_ | _) | _ | _⟩ <;> cases o <;> rfl

private def instanceRows (scope : String) (ps : List Template) (x : Row × Nat) :=
  let val := Derived.resolve scope x.2 x.1
  ps.filterMap fun t => statement (val t.s) (val t.p) (val t.o)

private theorem one {scope ps xs} (ok : Available scope ps xs) (f : Nat → Nat)
    (row : Row) (i : Nat) (mem : row ∈ xs) :
    (instanceRows scope ps (row,i)).map (triple scope f) = instanceRows scope ps (row,f i) := by
  simp only [instanceRows, List.map_filterMap]
  have aux (ts : List Template) (sub : ts ⊆ ps) :
      (ts.filterMap fun t => (statement (Derived.resolve scope i row t.s)
        (Derived.resolve scope i row t.p) (Derived.resolve scope i row t.o)).map (triple scope f)) =
      instanceRows scope ts (row,f i) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨a,b,c⟩ := ok.1 t (sub List.mem_cons_self)
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [instanceRows] at tail ⊢
      rw [List.filterMap_cons, List.filterMap_cons, statement_map, resolve_map ok mem a,
        resolve_map ok mem b, resolve_map ok mem c, tail]
  exact aux ps (by simp)

theorem construct_perm {scope ps xs ys} (ok : Available scope ps xs) (p : xs.Perm ys) :
    ∃ f g : Nat → Nat, Function.LeftInverse g f ∧ Function.LeftInverse f g ∧
      ((construct scope ps xs).map (triple scope f)).Perm (construct scope ps ys) := by
  obtain ⟨f,g,l,r,h⟩ := indices p
  refine ⟨f,g,l,r,?_⟩
  change ((xs.zipIdx.flatMap (instanceRows scope ps)).map _).Perm
    (ys.zipIdx.flatMap (instanceRows scope ps))
  have act := h.flatMap_right (instanceRows scope ps)
  rw [List.flatMap_map] at act
  rw [List.map_flatMap]
  apply List.Perm.trans _ act
  suffices eq : ∀ zs : List (Row × Nat), zs ⊆ xs.zipIdx →
      (zs.flatMap fun x => (instanceRows scope ps x).map (triple scope f)) =
      zs.flatMap (instanceRows scope ps ∘ Prod.map id f) by
    rw [eq _ (by simp)]
    exact .refl _
  intro zs
  induction zs with
  | nil => intro; rfl
  | cons pair zs ih =>
    intro sub
    obtain ⟨row,i⟩ := pair
    have mem : row ∈ xs := by
      have h := List.mem_map_of_mem (f := Prod.fst) (sub List.mem_cons_self)
      simpa using h
    simp only [List.flatMap_cons, Function.comp_apply, Prod.map_apply, id_eq]
    rw [one ok f row i mem, ih (fun _ m => sub (List.mem_cons_of_mem _ m))]

end RDF.Fresh
