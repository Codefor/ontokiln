import src.shacl.RdfNested

namespace RDF.NestedCases
open Validation Validation.Nested

private def root := Term.resource (.iri "R")
private def leaf := Term.resource (.iri "L")
private def dead := Term.resource (.iri "F")
private def focus := Term.resource (.iri "x")
private def query (op : Op) (children : List Term) : Term → Clause := fun t =>
  if t = root then .group op children
  else if t = leaf then .leaf (kind .literal)
  else if t = dead then .leaf (fun _ _ => none)
  else .leaf (kind .iri)

theorem named_child :
    (validate [] (query .any [leaf]) 2 2 (root,focus)).1 = .ok false ∧
    (validate [] (query .all [focus,leaf]) 2 3 (root,focus)).1 = .ok false ∧
    (validate [] (query .one [leaf,focus]) 2 3 (root,focus)).1 = .ok true ∧
    (validate [] (query .any [leaf,focus]) 2 3 (root,focus)).1 = .ok true := by
  repeat' apply And.intro
  all_goals rfl

theorem repeated_child :
    let run := validate [] (query .one [focus,focus]) 2 2 (root,focus)
    run.1 = .ok false ∧ run.2.spent = 2 ∧ run.2.cache (focus,focus) = some true ∧
    (validate [] (query .all []) 1 1 (root,focus)).1 = .ok true ∧
    (validate [] (query .any []) 1 1 (root,focus)).1 = .ok false ∧
    (validate [] (query .one []) 1 1 (root,focus)).1 = .ok false := by
  repeat' apply And.intro
  all_goals rfl

theorem later_failure :
    let run := validate [] (query .any [focus,dead]) 2 3 (root,focus)
    run.1 = .error .failed ∧ run.2.cache (root,focus) = none ∧
    run.2.cache (focus,focus) = some true ∧ run.2.depth = 0 ∧
    (validate [] (query .all [leaf,dead]) 2 3 (root,focus)).1 = .error .failed ∧
    (validate [] (query .one [focus,focus,dead]) 2 3 (root,focus)).1 = .error .failed ∧
    (validate [] (query .any [focus,root]) 2 2 (root,focus)).1 = .error .cycle ∧
    (validate [] (query .any [focus,dead]) 2 2 (root,focus)).1 = .error .work ∧
    (validate [] (query .any [focus]) 1 2 (root,focus)).1 = .error .depth := by
  repeat' apply And.intro
  all_goals rfl

private def text := Term.literal (plain "x")
private def french := Term.literal (.language "x" "fr" none)
private def base : Violation := ⟨root,root,leaf,some (.pred "p"),none,"m"⟩
private def test (n : Nat) (v : Term) : Except Issue Bool × Nat :=
  (if v = dead then .error .failed else .ok (v == leaf),n+1)

theorem property_rows :
    valueRows base root test 0 [focus,leaf,text,french] =
      (.ok [{base with value := some focus},{base with value := some text},
        {base with value := some french}],4) ∧
    valueRows base focus test 0 [root] =
      (.ok [{base with focus, value := some root}],1) ∧
    valueRows base root test 0 [leaf] = (.ok [],1) ∧
    valueRows base root test 0 [] = (.ok [],0) := by
  repeat' apply And.intro
  all_goals rfl

theorem property_error :
    valueRows base root test 0 [focus,dead,text] = (.error .failed,2) := by rfl

end RDF.NestedCases
