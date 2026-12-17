import crates.compiler.src.v4_materialize.RdfRules

/-! Path denotation as pairs of endpoints. Multiplicity of routes is
irrelevant for SHACL. The node domain includes the focus even when absent. -/
namespace RDF.Paths
open Rules

abbrev Edges := List (Term × Term)

inductive Path where
  | pred (iri : String)
  | inverse (p : Path)
  | seq (p q : Path)
  | alt (p q : Path)
  | optional (p : Path)
  | plus (p : Path)
  | star (p : Path)
  deriving DecidableEq

inductive Reaches (e : Edges) (s : Term) : Term → Prop where
  | self : Reaches e s s
  | step {x y} : Reaches e s x → (x, y) ∈ e → Reaches e s y

/-- A private proposition per vertex. Only its object varies. It lives
in a separate program with no data facts. -/
private def mark (x : Term) : Quad := ⟨none, ⟨.iri "urn:root", "urn:reachable", x⟩⟩
private def rules (e : Edges) : List Clause :=
  e.map fun (a, b) => ⟨[mark a], mark b⟩

def reachable (e : Edges) (s : Term) : List Term :=
  (evaluate [mark s] (rules e)).map (fun q => q.triple.object)

theorem reachable_exact (e : Edges) (s t : Term) :
    t ∈ reachable e s ↔ Reaches e s t := by
  rw [reachable, List.mem_map]
  constructor
  · rintro ⟨q, h, rfl⟩
    apply ((evaluate_exact _ _).2 q).mp h (fun f => Reaches e s f.triple.object)
    constructor
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact .self
    · intro r hr body
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hr
      exact .step (body (mark x) (by simp)) hxy
  · intro h
    refine ⟨mark t, ((evaluate_exact _ _).2 _).mpr ?_, rfl⟩
    intro m hm
    induction h with
    | self => exact hm.1 _ (by simp)
    | @step x y _ edge ih =>
      apply hm.2 ⟨[mark x], mark y⟩ (List.mem_map.mpr ⟨(x, y), edge, rfl⟩)
      simpa using ih

def compose (l r : Edges) : Edges :=
  l.flatMap fun (a, x) => r.filterMap fun (y, b) => if x = y then some (a, b) else none

def identity (vertices : List Term) := vertices.map (fun x => (x, x))

def closure (vertices : List Term) (e : Edges) : Edges :=
  vertices.flatMap fun s => (reachable e s).map (s, ·)

def edges (graph : List Triple) (vertices : List Term) : Path → Edges
  | .pred iri => graph.filterMap fun t =>
    if t.predicate = iri then some (.resource t.subject, t.object) else none
  | .inverse p => (edges graph vertices p).map Prod.swap
  | .seq p q => compose (edges graph vertices p) (edges graph vertices q)
  | .alt p q => edges graph vertices p ++ edges graph vertices q
  | .optional p => identity vertices ++ edges graph vertices p
  | .star p => closure vertices (edges graph vertices p)
  | .plus p =>
    let e := edges graph vertices p
    compose e (closure vertices e)

def nodes (graph : List Triple) : List Term :=
  distinct <| graph.flatMap fun t => [.resource t.subject, t.object]

def values (graph : List Triple) (s : Term) (path : Path) :=
  distinct <| (edges graph (distinct (s :: nodes graph)) path).filterMap fun (a, b) =>
    if a = s then some b else none

/-- Whether the path can consume no graph edges at all. -/
def nullable : Path → Bool
  | .pred _ => false
  | .inverse p | .plus p => nullable p
  | .seq p q => nullable p && nullable q
  | .alt p q => nullable p || nullable q
  | .optional _ | .star _ => true

/-- Relational reading of a path. Reversing a sequence reverses the
order as well as the direction of each step. -/
abbrev Rel := Term → Term → Prop

inductive Walk (r : Rel) : Rel where
  | one {x y} : r x y → Walk r x y
  | append {x y z} : Walk r x y → Walk r y z → Walk r x z

def denotes (v : List Term) (edge : String → Rel) : Path → Rel
  | .pred p => edge p
  | .inverse p => fun x y => denotes v edge p y x
  | .seq p q => fun x y => ∃ z, denotes v edge p x z ∧ denotes v edge q z y
  | .alt p q => fun x y => denotes v edge p x y ∨ denotes v edge q x y
  | .optional p => fun x y => (x = y ∧ x ∈ v) ∨ denotes v edge p x y
  | .plus p => Walk (denotes v edge p)
  | .star p => fun x y => (x = y ∧ x ∈ v) ∨ Walk (denotes v edge p) x y

def orient : Path → Bool → Path
  | .pred p, rev => if rev then .inverse (.pred p) else .pred p
  | .inverse p, rev => orient p (!rev)
  | .seq p q, rev => if rev then .seq (orient q true) (orient p true)
    else .seq (orient p false) (orient q false)
  | .alt p q, rev => .alt (orient p rev) (orient q rev)
  | .optional p, rev => .optional (orient p rev)
  | .plus p, rev => .plus (orient p rev)
  | .star p, rev => .star (orient p rev)

/-- The native backend only handles Inverse applied directly to a predicate.
Endpoint equality alone does not guarantee this syntactic precondition. -/
def nativeReady : Path → Bool
  | .inverse (.pred _) | .pred _ => true
  | .inverse _ => false
  | .seq p q | .alt p q => nativeReady p && nativeReady q
  | .optional p | .plus p | .star p => nativeReady p

/-- A SHACL sequence is stored as a vector, not a binary tree. -/
def nativeSteps (ps : List Path) (rev : Bool) : List Path :=
  let mapped := ps.map (fun p => orient p rev)
  if rev then mapped.reverse else mapped

theorem compose_exact (l r : Edges) (s t : Term) :
    (s, t) ∈ compose l r ↔ ∃ x, (s, x) ∈ l ∧ (x, t) ∈ r := by
  simp [compose, List.mem_flatMap, List.mem_filterMap]
  grind

theorem values_exact (graph : List Triple) (s t : Term) (p : Path) :
    (values graph s p).Nodup ∧ (t ∈ values graph s p ↔
      (s, t) ∈ edges graph (distinct (s :: nodes graph)) p) := by
  refine ⟨distinct_nodup _, ?_⟩
  simp [values, List.mem_filterMap]

theorem star_exact (graph : List Triple) (s t : Term) (p : Path) :
    t ∈ values graph s (.star p) ↔
      Reaches (edges graph (distinct (s :: nodes graph)) p) s t := by
  rw [(values_exact _ _ _ _).2]
  simp [edges, closure, List.mem_flatMap, List.mem_map, reachable_exact]

theorem zero_step (graph : List Triple) (x : Term) (p : Path) (h : nullable p) :
    x ∈ values graph x p := by
  rw [(values_exact _ _ _ _).2]
  let vertices := distinct (x :: nodes graph)
  have hx : x ∈ vertices := by simp [vertices]
  have stay (e : Edges) : (x, x) ∈ closure vertices e :=
    List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨x, (reachable_exact _ _ _).mpr .self, rfl⟩⟩
  induction p with
  | pred => contradiction
  | inverse p ih => exact List.mem_map.mpr ⟨(x, x), ih h, rfl⟩
  | seq p q ih jh =>
    obtain ⟨l, r⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (compose_exact _ _ _ _).mpr ⟨x, ih l, jh r⟩
  | alt p q ih jh =>
    exact List.mem_append.mpr (((Bool.or_eq_true _ _).mp h).imp ih jh)
  | optional => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  | star => exact stay _
  | plus p ih => exact (compose_exact _ _ _ _).mpr ⟨x, ih h, stay _⟩

private theorem flip_walk {r : Rel} {x y : Term} (h : Walk r x y) :
    Walk (fun a b => r b a) y x := by
  induction h with
  | one step => exact .one step
  | append _ _ a b => exact .append b a

private theorem walk_iff {r s : Rel} (h : ∀ x y, r x y ↔ s y x) (x y : Term) :
    Walk r x y ↔ Walk s y x := by
  have eq : r = fun a b => s b a := funext fun a => funext fun b => propext (h a b)
  subst r
  exact ⟨flip_walk, flip_walk⟩

theorem orient_exact (v : List Term) (edge : String → Rel) (p : Path) :
    denotes v edge (orient p false) = denotes v edge p ∧
    ∀ x y, denotes v edge (orient p true) x y ↔ denotes v edge p y x := by
  induction p with
  | pred => exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | inverse p h =>
    refine ⟨funext fun x => funext fun y => propext (h.2 x y), ?_⟩
    simp [denotes, orient, h.1]
  | seq p q a b => simp [orient, denotes, a.1, b.1, a.2, b.2, and_comm]
  | alt p q a b => simp [orient, denotes, a.1, b.1, a.2, b.2]
  | optional p h => simp [orient, denotes, h.1, h.2] <;> grind
  | plus p h => exact ⟨by simp [orient, denotes, h.1], walk_iff h.2⟩
  | star p h => simp [orient, denotes, h.1, walk_iff h.2] <;> grind

def predicate (g : List Triple) (p : String) : Rel := fun x y =>
  ∃ s, x = .resource s ∧ (⟨s,p,y⟩ : Triple) ∈ g

private theorem walk_bounds {r : Rel} {v : List Term} {x y : Term}
    (bound : ∀ a b, r a b → a ∈ v ∧ b ∈ v) (h : Walk r x y) : x ∈ v ∧ y ∈ v := by
  induction h with
  | one h => exact bound _ _ h
  | append _ _ a b => exact ⟨a.1,b.2⟩

private theorem bounded {g : List Triple} {v : List Term} (hv : nodes g ⊆ v) (p : Path) :
    ∀ x y, denotes v (predicate g) p x y → x ∈ v ∧ y ∈ v := by
  induction p with
  | pred p =>
    rintro _ y ⟨s, rfl, h⟩
    constructor <;> apply hv <;> rw [nodes, mem_distinct, List.mem_flatMap] <;>
      exact ⟨_, h, by simp⟩
  | plus _ ih => exact fun _ _ => walk_bounds ih
  | star _ ih =>
    rintro x y (⟨rfl, h⟩ | h)
    · exact ⟨h,h⟩
    · exact walk_bounds ih h
  | inverse _ ih => exact fun x y h => (ih y x h).symm
  | seq _ _ a b =>
    rintro x y ⟨z,h,k⟩
    exact ⟨(a x z h).1,(b z y k).2⟩
  | alt _ _ a b => exact fun x y h => Or.elim h (a x y) (b x y)
  | optional _ ih =>
    rintro x y (⟨rfl,h⟩ | h)
    · exact ⟨h,h⟩
    · exact ih _ _ h

private theorem walk_steps {r : Rel} {e : Edges}
    (edge : ∀ x y, (x,y) ∈ e ↔ r x y) (x y : Term) :
    Walk r x y ↔ ∃ z, r x z ∧ Reaches e z y := by
  constructor
  · intro w
    induction w with
    | one h => exact ⟨_,h,.self⟩
    | append _ later a b =>
      clear later
      obtain ⟨z,h,k⟩ := a
      obtain ⟨t,l,m⟩ := b
      refine ⟨z,h,?_⟩
      induction m with
      | self => exact .step k ((edge _ _).mpr l)
      | step _ f ih => exact .step ih f
  · rintro ⟨z,h,k⟩
    induction k with
    | self => exact .one h
    | step _ f ih => exact .append ih (.one ((edge _ _).mp f))

private theorem closure_iff (v : List Term) (e : Edges) (x y : Term) :
    (x,y) ∈ closure v e ↔ x ∈ v ∧ Reaches e x y := by
  simp [closure, List.mem_flatMap, reachable_exact]

theorem edges_exact (g : List Triple) (v : List Term) (hv : nodes g ⊆ v) (p : Path) :
    ∀ x y, (x,y) ∈ edges g v p ↔ denotes v (predicate g) p x y := by
  induction p with
  | pred p =>
    intros
    simp [edges, denotes, predicate, List.mem_filterMap]
    constructor
    · rintro ⟨⟨s,_,_⟩, h, rfl, rfl, rfl⟩
      exact ⟨s, rfl, h⟩
    · rintro ⟨s, rfl, h⟩
      exact ⟨_, h, rfl, rfl, rfl⟩
  | inverse p ih => simp [edges, denotes, List.mem_map, ih]; grind
  | seq p q a b => simp [edges, denotes, compose_exact, a, b]
  | alt p q a b => simp [edges, denotes, a, b]
  | optional p a =>
    simp [edges, denotes, identity, a]
    grind
  | plus p a =>
    intro x y
    rw [edges, compose_exact, denotes, walk_steps a]
    simp only [closure_iff, a]
    exact exists_congr fun z => and_congr_right fun h => and_iff_right (bounded hv p _ _ h).2
  | star p a =>
    intro x y
    rw [edges, closure_iff, denotes]
    constructor
    · rintro ⟨hx,h⟩
      induction h with
      | self => exact .inl ⟨rfl,hx⟩
      | step _ f ih =>
        have last := Walk.one ((a _ _).mp f)
        rcases ih with ⟨rfl,_⟩ | w
        · exact .inr last
        · exact .inr (.append w last)
    · rintro (⟨rfl,h⟩ | w)
      · exact ⟨h,.self⟩
      · refine ⟨(walk_bounds (bounded hv p) w).1, ?_⟩
        obtain ⟨z,h,k⟩ := (walk_steps a _ _).mp w
        clear w
        induction k with
        | self => exact .step .self ((a _ _).mpr h)
        | step _ f ih => exact .step ih f

theorem orient_values (g : List Triple) (x y : Term) (p : Path) :
    y ∈ values g x (orient p false) ↔ y ∈ values g x p := by
  have hv : nodes g ⊆ distinct (x :: nodes g) := fun t ht => by simp [ht]
  rw [(values_exact _ _ _ _).2, (values_exact _ _ _ _).2, edges_exact _ _ hv,
      edges_exact _ _ hv, (orient_exact _ _ _).1]

/-- The empty suffix is a proof device for the tail of a valid sequence.
This does not admit empty RDF lists as SHACL sequence paths. -/
def follows (v : List Term) (edge : String → Rel) : List Path → Rel
  | [] => fun x y => x = y
  | p :: ps => fun x y => ∃ z, denotes v edge p x z ∧ follows v edge ps z y

private theorem follows_snoc (v : List Term) (edge : String → Rel)
    (ps : List Path) (p : Path) (x y : Term) :
    follows v edge (ps ++ [p]) x y ↔ ∃ z, follows v edge ps x z ∧ denotes v edge p z y := by
  induction ps generalizing x with
  | nil => simp [follows]
  | cons a as ih =>
    simp only [List.cons_append, follows, ih]
    constructor
    · rintro ⟨u,hu,z,hz,endStep⟩
      exact ⟨z,⟨u,hu,hz⟩,endStep⟩
    · rintro ⟨z,⟨u,hu,hz⟩,endStep⟩
      exact ⟨u,hu,z,hz,endStep⟩

theorem orient_ready (p : Path) (rev : Bool) : nativeReady (orient p rev) = true := by
  induction p generalizing rev <;> cases rev <;> simp_all [orient,nativeReady]

/-- Independent of graph size, sequence length and nested path operators.
The two guarantees cover backend admissibility and the order of traversal. -/
theorem nativeSteps_exact (v : List Term) (edge : String → Rel) (ps : List Path)
    (rev : Bool) :
    (∀ p ∈ nativeSteps ps rev, nativeReady p = true) ∧
    ∀ x y, follows v edge (nativeSteps ps rev) x y ↔
      (if rev then follows v edge ps y x else follows v edge ps x y) := by
  constructor
  · intro p hp
    have hm : p ∈ ps.map (fun q => orient q rev) := by
      cases rev <;> simpa only [nativeSteps, Bool.false_eq_true, ↓reduceIte,
        List.mem_reverse] using hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact orient_ready q rev
  · induction ps with
    | nil => intro x y; cases rev <;> simp [nativeSteps,follows,eq_comm]
    | cons p ps ih =>
      intro x y
      cases rev
      · change follows v edge (orient p false :: nativeSteps ps false) x y ↔ _
        simp only [follows,ih,(orient_exact v edge p).1,Bool.false_eq_true,↓reduceIte]
      · rw [show nativeSteps (p :: ps) true = nativeSteps ps true ++ [orient p true] by
              simp [nativeSteps], follows_snoc]
        simp only [follows,ih,(orient_exact v edge p).2,↓reduceIte,and_comm]

end RDF.Paths
