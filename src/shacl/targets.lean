import Std

/-! A supplied focus replaces all automatic targets for an available
    shape. Otherwise take their union, with no duplicate node per shape.
    A custom target failure is not an empty set. -/
namespace Targets

abbrev Nodes (T : Type) := T → Prop

def union {T : Type} (a b : Nodes T) : Nodes T := fun x => a x ∨ b x

variable {T E : Type}

def collect (lookup : T → Except E (Nodes T)) (base : Nodes T) :
    List T → Except E (Nodes T)
  | [] => .ok base
  | x :: xs =>
    match lookup x with
    | .error e => .error e
    | .ok more => collect lookup (union base more) xs

theorem member (lookup : T → Except E (Nodes T)) (base : Nodes T) (xs : List T)
    (out : Nodes T) (ok : collect lookup base xs = .ok out) (x : T) :
    out x ↔ base x ∨ ∃ key ∈ xs, ∃ ns, lookup key = .ok ns ∧ ns x := by
  induction xs generalizing base with
  | nil => simp [collect] at ok; simp [ok]
  | cons key xs ih =>
    rw [collect] at ok
    cases h : lookup key with
    | error => simp [h] at ok
    | ok more =>
      rw [h] at ok
      rw [ih _ ok, union, or_assoc]
      simp [h]

structure Graph (T E : Type) where
  nodeShape : T → Bool
  propertyShape : T → Bool
  targeted : T → Bool
  isClass : T → Bool
  nodes : T → Nodes T
  classes : T → List T
  subjectPredicates : T → List T
  objectPredicates : T → List T
  customTargets : T → List T
  instances : T → Except E (Nodes T)
  subjects : T → Except E (Nodes T)
  objects : T → Except E (Nodes T)
  custom : T → Except E (Nodes T)
  missing : E

def includeClass (g : Graph T E) (s : T) (a : Nodes T) : Except E (Nodes T) :=
  if g.isClass s then collect g.instances a [s] else .ok a

def automatic (g : Graph T E) (s : T) : Except E (Nodes T) := do
  let a ← collect g.instances (g.nodes s) (g.classes s)
  let b ← includeClass g s a
  let c ← collect g.subjects b (g.subjectPredicates s)
  let d ← collect g.objects c (g.objectPredicates s)
  collect g.custom d (g.customTargets s)

def expected (g : Graph T E) (s : T) (focus : Option T) : Except E (Nodes T) :=
  if g.nodeShape s || g.propertyShape s || g.targeted s then
    match focus with
    | some n => .ok (fun x => x = n)
    | none => automatic g s
  else .error g.missing

/-- Target predicates identify a shape even without an explicit type.
Include declared types independently so zero-target coverage is retained. -/
def discovered {T : Type} (typed targeted : String → Nodes T) (s : T) : Prop :=
  (∃ t ∈ ["NodeShape", "PropertyShape"], typed t s) ∨
  ∃ p ∈ ["targetClass", "targetNode", "targetSubjectsOf", "targetObjectsOf", "target"], targeted p s

end Targets
