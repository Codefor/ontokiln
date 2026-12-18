import src.shacl.RdfNested

/-! One request, one cache of complete reports. A program gives the
initial rows and the ordered checks after resolving paths and lists.
Property checks forward child rows. The other checks observe conformance
and, on violation, report the parent focus and the current value. -/
namespace RDF.Validation.Composed
open ShaclBudget.Memo Nested

abbrev Rows := List Violation
inductive Action where
  | property (child value : Term)
  | node (negate : Bool) (child value : Term) (base : Violation)
  | group (op : Op) (names : List Term) (value : Term) (base : Violation)

abbrev Program := Key → Option (Rows × List Action)

structure Codec (R : Type) (work : Nat) where
  encode : (rows : Rows) → rows.length ≤ work → R
  read : R → Rows
  roundtrip : ∀ rows h, read (encode rows h) = rows

variable {R : Type} {w : Nat}
abbrev Store (R : Type) := State Key R
abbrev BodyFn (R : Type) := Body Key R Issue
abbrev Outcome (R A : Type) := Except Issue A × Store R

def bind {A B : Type} (p : Outcome R A) (next : A → Store R → Outcome R B) : Outcome R B :=
  match p with
  | (.error e,t) => (.error e,t)
  | (.ok a,t) => next a t

def call (d w : Nat) (body : BodyFn R) : BodyFn R := fun s k =>
  if s.depth ≤ d ∧ s.spent ≤ w then run errors d w body s k
  else (.error .invalidState,s)

def conformsAt (read : R → Rows) (visit : BodyFn R) (v : Term) (s : Store R) (child : Term) :=
  let p := visit s (child,v)
  (p.1.map fun rows => (read rows).isEmpty,p.2)

def row (base : Violation) (focus v : Term) (passed : Bool) : Rows :=
  if passed then [] else [{base with focus, value := some v}]

def one (read : R → Rows) (visit : BodyFn R) (focus : Term) (s : Store R) :
    Action → Outcome R Rows
  | .property child v => bind (visit s (child,v)) fun r t => (.ok (read r),t)
  | .node neg child v base =>
    bind (conformsAt read visit v s child) fun b t => (.ok (row base focus v (b != neg)),t)
  | .group op names v base =>
    bind (combine op (conformsAt read visit v) s names) fun b t => (.ok (row base focus v b),t)

def sequenceRows (read : R → Rows) (visit : BodyFn R) (focus : Term) (s : Store R) :
    List Action → Outcome R Rows
  | [] => (.ok [],s)
  | a :: rest => bind (one read visit focus s a) fun rows t =>
    bind (sequenceRows read visit focus t rest) fun more u => (.ok (rows ++ more),u)

def limit (c : Codec R w) (rows : Rows) : Except Issue R :=
  if h : rows.length ≤ w then .ok (c.encode rows h) else .error .work

def layer (c : Codec R w) (program : Program) (d : Nat) : Nat → BodyFn R
  | 0 => fun s _ => (.error .exhausted,s)
  | n+1 => fun s k =>
    match program k with
    | none => (.error .failed,s)
    | some (initial,actions) =>
      bind (sequenceRows c.read (call d w (layer c program d n)) k.2 s actions)
        fun rows t => (limit c (initial ++ rows),t)

def plain (work : Nat) : Codec Rows work := ⟨fun xs _ => xs,id,fun _ _ => rfl⟩

def validate (program : Program) (depth work : Nat) (key : Key) :=
  run errors depth work (layer (plain work) program depth depth) empty key

/- SHACL §4.7.3. A count violation describes the property shape and focus.
No particular value is the offender. The engine evaluates the ordinary
actions before the ordered blocks, then checks the combined row budget. -/
namespace Qualified

structure Block where
  child : Term
  others : List Term
  values : List Term
  lower : List Nat
  upper : List Nat
  path : Option Paths.Path
  message : String

abbrev Plan := Key → Option (Rows × List Action × List Block)

def bounds (b : Block) := b.lower.map (true, ·) ++ b.upper.map (false, ·)

def boundRows (k : Key) (b : Block) (n : Nat) (limits : List (Bool × Nat)) : Rows :=
  limits.filterMap fun (minimum, threshold) =>
    if (if minimum then n < threshold else threshold < n) then
      let iri := if minimum then "http://www.w3.org/ns/shacl#QualifiedMinCountConstraintComponent"
        else "http://www.w3.org/ns/shacl#QualifiedMaxCountConstraintComponent"
      some ⟨k.1,k.2,.resource (.iri iri),b.path,none,b.message⟩
    else none

def blocks (read : R → Rows) (visit : BodyFn R) (k : Key) (s : Store R) :
    List Block → Outcome R Rows
  | [] => (.ok [],s)
  | b :: bs =>
    bind (qualifiedCount (conformsAt read visit) b.child b.others s b.values) fun n t =>
      bind (blocks read visit k t bs) fun more u =>
        (.ok (boundRows k b n (bounds b) ++ more),u)

def layer (c : Codec R w) (plan : Plan) (d : Nat) : Nat → BodyFn R
  | 0 => fun s _ => (.error .exhausted,s)
  | fuel+1 => fun s k =>
    match plan k with
    | none => (.error .failed,s)
    | some (initial,actions,checks) =>
      let visit := call d w (layer c plan d fuel)
      bind (sequenceRows c.read visit k.2 s actions) fun rows t =>
        bind (blocks c.read visit k t checks) fun extra u =>
          (limit c (initial ++ rows ++ extra),u)

def validate (plan : Plan) (depth work : Nat) (key : Key) :=
  run errors depth work (layer (plain work) plan depth depth) empty key

end Qualified

-- Refinement

variable {A B : Type} {s : Store R} {d fuel : Nat}

private def Good (w : Nat) (P : Nat → Prop) (s : Store R) (p : Outcome R A) :=
  Restored s p.2 w ∧ (P s.depth → Valid p.1)

private theorem liftGood {P : Nat → Prop} {p : Outcome R A} {q : Outcome R B}
    (ok : Good w P s p) (same : q.2 = p.2) (valid : Valid p.1 → Valid q.1) :
    Good w P s q := ⟨same.symm ▸ ok.1,fun h => valid (ok.2 h)⟩

private theorem bindGood {P : Nat → Prop} {p : Outcome R A} {f : A → Store R → Outcome R B}
    (ok : Good w P s p)
    (next : ∀ a t, t.spent ≤ w → Good w P t (f a t)) : Good w P s (bind p f) := by
  obtain ⟨out,t⟩ := p
  cases out with
  | error e => cases e <;> exact ⟨ok.1,ok.2⟩
  | ok a =>
    have h := next a t ok.1.limit
    exact ⟨compose ok.1 h.1,fun level => h.2 (ok.1.level.symm ▸ level)⟩

private theorem mapped {x : Except Issue A} (f : A → B) (ok : Valid x) : Valid (x.map f) := by
  cases x with
  | error e => cases e <;> exact ok
  | ok => trivial

private theorem collectGood {P : Nat → Prop} (f : Store R → Term → Outcome R Bool)
    (step : ∀ t k, t.spent ≤ w → Good w P t (f t k)) (xs : List Term) (fits : s.spent ≤ w) :
    Good w P s (collect f s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨unchanged _ _ fits,fun _ => trivial⟩
  | cons x xs ih =>
    have h := step s x fits
    rw [collect]
    cases e : f s x with
    | mk r t =>
      rw [e] at h
      cases r with
      | error err => cases err <;> exact ⟨h.1,h.2⟩
      | ok b =>
        have a := ih h.1.limit
        refine ⟨compose h.1 a.1,fun level => ?_⟩
        exact mapped (b :: ·) (a.2 (h.1.level.symm ▸ level))

private theorem actionsGood {P : Nat → Prop} (read : R → Rows) (visit : BodyFn R)
    (step : ∀ t k, t.spent ≤ w → Good w P t (visit t k)) (focus : Term)
    (xs : List Action) (fits : s.spent ≤ w) :
    Good w P s (sequenceRows read visit focus s xs) := by
  have child (v t k) (h : t.spent ≤ w) : Good w P t (conformsAt read visit v t k) :=
    liftGood (step t (k,v) h) rfl (mapped _)
  have single (a : Action) (t : Store R) (h : t.spent ≤ w) : Good w P t (one read visit focus t a) := by
    cases a with
    | property n v =>
      exact bindGood (step t (n,v) h) fun _ _ le => ⟨unchanged _ _ le,fun _ => trivial⟩
    | node neg n v base =>
      exact bindGood (child v t n h) fun _ _ le => ⟨unchanged _ _ le,fun _ => trivial⟩
    | group op ns v base =>
      have ok := collectGood (conformsAt read visit v) (child v) ns h
      have all : Good w P t (combine op (conformsAt read visit v) t ns) :=
        liftGood ok rfl (mapped (decideList op))
      exact bindGood all fun _ _ le => ⟨unchanged _ _ le,fun _ => trivial⟩
  induction xs generalizing s with
  | nil => exact ⟨unchanged _ _ fits,fun _ => trivial⟩
  | cons a xs ih =>
    rw [sequenceRows]
    apply bindGood (single a s fits)
    intro _ t h
    exact bindGood (ih h) fun _ _ le => ⟨unchanged _ _ le,fun _ => trivial⟩

private def enough (d n level : Nat) := level ≤ d ∧ d ≤ level + n

private theorem visitGood (body : BodyFn R)
    (inner : ∀ t k, t.spent ≤ w → Good w (fun level => level ≤ d ∧ d < level + fuel) t (body t k))
    (s : Store R) (k : Key) (fits : s.spent ≤ w) :
    Good w (enough d fuel) s (call d w body s k) := by
  unfold call
  split
  next bounds =>
    refine ⟨run_framed errors d w (fun t i h => (inner t i h).1) s k fits,?_⟩
    intro hl
    unfold run
    split
    · trivial
    split
    · trivial
    split
    · trivial
    next room =>
      split
      · trivial
      next budget =>
        let start := { enter s k with spent := s.spent + 1 }
        have a : start.depth ≤ d ∧ d < start.depth + fuel := by
          change s.depth + 1 ≤ d ∧ d < s.depth + 1 + fuel
          unfold enough at hl
          omega
        have good := (inner start k (Nat.le_of_not_gt budget)).2 a
        change Valid (finish k (body start k)).1
        generalize body start k = p at good ⊢
        obtain ⟨r,t⟩ := p
        cases r <;> exact good
  next invalid => exact ⟨unchanged _ _ fits,fun h => (invalid ⟨h.1,fits⟩).elim⟩

private theorem layerGood (c : Codec R w) (prog : Program) (d n : Nat) :
    ∀ t k, t.spent ≤ w → Good w (fun level => level ≤ d ∧ d < level + n) t
      (layer c prog d n t k) := by
  induction n with
  | zero => exact fun t _ fits => ⟨unchanged _ _ fits,fun h => by omega⟩
  | succ n ih =>
    intro t k fits
    rw [layer]
    dsimp only
    cases prog k with
    | none => exact ⟨unchanged _ _ fits,fun _ => trivial⟩
    | some pair =>
      obtain ⟨initial,actions⟩ := pair
      have step := visitGood (d := d) (fuel := n) (w := w) (layer c prog d n) ih
      have ok := actionsGood c.read _ step k.2 actions fits
      apply bindGood (p := sequenceRows c.read (call d w (layer c prog d n)) k.2 t actions)
        ⟨ok.1,fun h => ok.2 (by unfold enough; omega)⟩
      intro rows u h
      refine ⟨unchanged _ _ h,fun _ => ?_⟩
      change Valid (limit c (initial ++ rows))
      unfold limit
      split <;> trivial

theorem framed (c : Codec R w) (prog : Program) (d n : Nat) :
    Framed (layer c prog d n) w := fun t k h => (layerGood c prog d n t k h).1

/-- The executable fuel and state guards cannot reject an admitted
request. This holds even when starting with completed child reports. -/
theorem safe (c : Codec R w) (prog : Program) (d : Nat) (s : Store R) (k : Key)
    (level : s.depth ≤ d) (fits : s.spent ≤ w) :
    Valid (run errors d w (layer c prog d d) s k).1 ∧
    Restored s (run errors d w (layer c prog d d) s k).2 w := by
  have h := visitGood (d := d) (fuel := d) (layer c prog d d)
    (layerGood c prog d d) s k fits
  unfold call at h
  rw [ite_eq_left (And.intro level fits)] at h
  exact ⟨h.2 ⟨level,by omega⟩,h.1⟩

namespace Qualified

private theorem countGood {P : Nat → Prop} (read : R → Rows) (visit : BodyFn R)
    (step : ∀ t k, t.spent ≤ w → Good w P t (visit t k)) (b : Block) (fits : s.spent ≤ w) :
    Good w P s (qualifiedCount (conformsAt read visit) b.child b.others s b.values) := by
  have test (v t k) (h : t.spent ≤ w) : Good w P t (conformsAt read visit v t k) :=
    liftGood (step t (k,v) h) rfl (mapped _)
  have single (t v) (h : t.spent ≤ w) :
      Good w P t (qualifiedValue (conformsAt read visit v) b.child b.others t) := by
    have ok := test v t b.child h
    unfold qualifiedValue
    cases e : conformsAt read visit v t b.child with
    | mk out u =>
      rw [e] at ok
      cases out with
      | error => exact ok
      | ok passed =>
        have scan := collectGood (conformsAt read visit v) (test v) b.others ok.1.limit
        refine ⟨compose ok.1 scan.1,fun level => ?_⟩
        exact mapped (fun bs => passed && !(bs.any id)) (scan.2 (ok.1.level.symm ▸ level))
  exact liftGood (collectGood _ single b.values fits) rfl (mapped (fun bs : List Bool => bs.count true))

private theorem blocksGood {P : Nat → Prop} (read : R → Rows) (visit : BodyFn R)
    (step : ∀ t k, t.spent ≤ w → Good w P t (visit t k)) (k : Key)
    (checks : List Block) (fits : s.spent ≤ w) :
    Good w P s (blocks read visit k s checks) := by
  induction checks generalizing s with
  | nil => exact ⟨unchanged _ _ fits,fun _ => trivial⟩
  | cons b bs ih =>
    rw [blocks]
    apply bindGood (countGood read visit step b fits)
    intro _ t h
    exact bindGood (ih h) fun _ _ le => ⟨unchanged _ _ le,fun _ => trivial⟩

private theorem layerGood (c : Codec R w) (plan : Plan) (d n : Nat) :
    ∀ t k, t.spent ≤ w → Good w (fun level => level ≤ d ∧ d < level + n) t
      (layer c plan d n t k) := by
  induction n with
  | zero => exact fun t _ fits => ⟨unchanged _ _ fits,fun h => by omega⟩
  | succ n ih =>
    intro t k fits
    rw [layer]
    dsimp only
    cases plan k with
    | none => exact ⟨unchanged _ _ fits,fun _ => trivial⟩
    | some p =>
      obtain ⟨initial,actions,checks⟩ := p
      have step := visitGood (d := d) (fuel := n) (w := w) (layer c plan d n) ih
      have a := actionsGood c.read _ step k.2 actions fits
      apply bindGood (p := sequenceRows c.read (call d w (layer c plan d n)) k.2 t actions)
        ⟨a.1,fun h => a.2 (by unfold enough; omega)⟩
      intro rows u h
      have b := blocksGood c.read _ step k checks h
      apply bindGood (p := blocks c.read (call d w (layer c plan d n)) k u checks)
        ⟨b.1,fun level => b.2 (by unfold enough; omega)⟩
      intro extra v hv
      refine ⟨unchanged _ _ hv,fun _ => ?_⟩
      change Valid (limit c (initial ++ rows ++ extra))
      unfold limit
      split <;> trivial

theorem framed (c : Codec R w) (plan : Plan) (d n : Nat) :
    Framed (layer c plan d n) w := fun t k h => (layerGood c plan d n t k h).1

theorem safe (c : Codec R w) (plan : Plan) (d : Nat) (s : Store R) (k : Key)
    (level : s.depth ≤ d) (fits : s.spent ≤ w) :
    Valid (run errors d w (layer c plan d d) s k).1 ∧
    Restored s (run errors d w (layer c plan d d) s k).2 w := by
  have h := visitGood (d := d) (fuel := d) (layer c plan d d)
    (layerGood c plan d d) s k fits
  unfold call at h
  rw [ite_eq_left (And.intro level fits)] at h
  exact ⟨h.2 ⟨level,by omega⟩,h.1⟩

end Qualified

end RDF.Validation.Composed
