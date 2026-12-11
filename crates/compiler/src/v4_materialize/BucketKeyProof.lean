import RuleRust
import crates.compiler.src.v4_materialize.bucket_key

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize

namespace MaterializationBucket

abbrev Quad := Aeneas.Std.Array U32 4#usize

def field (q : Quad) (i : Nat) : U32 := q.val[i]?.getD 0#u32

/-- The row keys used at insertion agree with RDF's subject, predicate and
object coordinates. Position zero is graph and is never used as a bucket key. -/
def KeysOf (q : Quad) (keys : bucket_key.Keys) : Prop :=
  keys.predicate = field q 2 ∧ keys.subject = field q 1 ∧
  keys.subject_predicate = (field q 1, field q 2) ∧
  keys.predicate_object = (field q 2, field q 3)

def CoveredBy (keys : bucket_key.Keys) : bucket_key.Key → Prop
  | .All => True
  | .Predicate p => keys.predicate = p
  | .Subject s => keys.subject = s
  | .SubjectPredicate s p => keys.subject_predicate = (s, p)
  | .PredicateObject p o => keys.predicate_object = (p, o)

def width : bucket_key.Key → Nat
  | .All => 0
  | .Subject _ | .Predicate _ => 1
  | .SubjectPredicate _ _ | .PredicateObject _ _ => 2

def bestWidth (s p o : Bool) : Nat :=
  max (if s && p || p && o then 2 else 0) (if s || p then 1 else 0)

private theorem read (q : Quad) (i : Usize) (inQuad : i.val < 4) :
    Aeneas.Std.Array.index_usize q i = .ok (field q i.val) := by
  have hi : i.val < q.val.length := by simpa using inQuad
  simp [Aeneas.Std.Array.index_usize, field, List.getElem?_eq_getElem hi]

theorem for_row_correct (quad : Quad) :
    bucket_key.for_row quad ⦃ keys => KeysOf quad keys ⦄ := by
  simp [bucket_key.for_row, KeysOf,
    read _ _ (by decide : (1#usize).val < 4),
    read _ _ (by decide : (2#usize).val < 4),
    read _ _ (by decide : (3#usize).val < 4)]

theorem choose_covers (s p o : Option U32) :
    bucket_key.choose s p o ⦃ chosen =>
      width chosen = bestWidth s.isSome p.isSome o.isSome ∧
      ∀ q keys, KeysOf q keys →
        Allows s (field q 1) → Allows p (field q 2) → Allows o (field q 3) →
        CoveredBy keys chosen ⦄ := by
  cases s <;> cases p <;> cases o <;>
    simp [bucket_key.choose, width, bestWidth, KeysOf, Allows, CoveredBy] <;> grind

/-- Composition of the two production functions. Provided every row assigned
to a key can be read from that hash bucket, selecting an index does not remove
any row admissible under the existing atom bindings. -/
theorem chosen_bucket_covers_row (s p o : Option U32) (q : Quad)
    (hs : Allows s (field q 1)) (hp : Allows p (field q 2)) (ho : Allows o (field q 3)) :
    (do
      let chosen ← bucket_key.choose s p o
      let keys ← bucket_key.for_row q
      Result.ok (chosen, keys)) ⦃ out => CoveredBy out.2 out.1 ⦄ := by
  apply Aeneas.Std.WP.spec_bind (choose_covers s p o)
  intro chosen policy
  apply Aeneas.Std.WP.spec_bind (for_row_correct q)
  intro keys projection
  rw [Aeneas.Std.WP.spec_ok]
  exact policy.2 q keys projection hs hp ho

/-- info: 'MaterializationBucket.chosen_bucket_covers_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chosen_bucket_covers_row
/-- info: 'MaterializationBucket.choose_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choose_covers

end MaterializationBucket
