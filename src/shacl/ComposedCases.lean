import src.shacl.RdfComposed

namespace RDF.ComposedCases
open Validation Validation.Nested Validation.Composed
private def root := Term.resource (.iri "Root")
private def leaf := Term.resource (.iri "Leaf")
private def x := Term.resource (.iri "x")
private def y := Term.resource (.iri "y")
private def base : Violation := ⟨root,x,root,none,none,"parent"⟩
private def child : Violation := ⟨leaf,y,leaf,none,none,"child"⟩
private def parent := {base with value := some y}
private def plan (actions : List Action) : Program := fun k =>
  if k = (root,x) then some ([],actions)
  else if k = (leaf,y) then some ([child],[])
  else if k = (leaf,x) then some ([],[])
  else none

private def repeated := plan [.property leaf y,.node false leaf y base,
  .node true leaf y base,.group .any [leaf,leaf] y base]

theorem mixed :
    let p := validate repeated 2 3 (root,x)
    p.1 = .ok [child,parent,parent] ∧ p.2.spent = 2 ∧ p.2.depth = 0 ∧
    p.2.cache (root,x) = some [child,parent,parent] ∧ p.2.cache (leaf,y) = some [child] ∧
    (validate (plan [.node true leaf x base,.node false leaf y base]) 2 3 (root,x)).1 =
      .ok [{base with value := some x},parent] := by
  repeat' apply And.intro
  all_goals rfl

/-- The first root asks a Boolean question. The next root uses the same
child as a property and must recover its rows at the exact work limit. -/
theorem replay :
    let other := Term.resource (.iri "Other")
    let program : Program := fun k =>
      if k = (other,x) then some ([],[.property leaf y])
      else plan [.group .any [leaf] y base] k
    let p := validate program 2 3 (root,x)
    let q := ShaclBudget.Memo.run errors 2 3
      (Composed.layer (Composed.plain 3) program 2 2) p.2 (other,x)
    p.1 = .ok [parent] ∧ p.2.spent = 2 ∧
    q.1 = .ok [child] ∧ q.2.spent = 3 ∧ q.2.cache (other,x) = some [child] := by
  repeat' apply And.intro
  all_goals rfl

theorem exact_limits :
    let p := validate repeated 2 2 (root,x)
    p.1 = .error .work ∧ p.2.cache (root,x) = none ∧ p.2.cache (leaf,y) = some [child] ∧
    (validate repeated 1 4 (root,x)).1 = .error .depth ∧
    (validate repeated 2 1 (root,x)).1 = .error .work ∧
    (validate (plan [.property leaf y,.property leaf y]) 2 2 (root,x)).1 =
      .ok [child,child] := by
  repeat' apply And.intro
  all_goals rfl

theorem unwind :
    let p := validate (plan [.property leaf y,.node false root x base]) 1 2 (root,x)
    let q := validate (plan [.property leaf y,.group .all [leaf,root] y base]) 2 3 (root,x)
    p.1 = .error .depth ∧
    (validate (plan [.node false root x base]) 1 1 (root,x)).1 = .error .cycle ∧
    q.1 = .error .failed ∧ q.2.cache (root,x) = none ∧ q.2.cache (leaf,y) = some [child] ∧
    q.2.spent = 3 ∧ q.2.active (root,x) = false ∧ q.2.depth = 0 := by
  repeat' apply And.intro
  all_goals rfl

/-- A complete report may be reused exactly at the budget limit.
A later failure invalidates the count even after a successful value. -/
theorem qualified_cache :
    let seen := validate (plan []) 2 1 (leaf,y)
    let check := conformsAt id (call 2 1 (Composed.layer (Composed.plain 1) (plan []) 2 2))
    let hit := qualifiedCount check leaf [] seen.2 [y]
    let fail := qualifiedCount check leaf [] ShaclBudget.Memo.empty [x,y]
    hit.1 = .ok 0 ∧ hit.2.spent = 1 ∧ hit.2.cache (leaf,y) = some [child] ∧
    fail.1 = .error .work ∧ fail.2.spent = 1 ∧ fail.2.depth = 0 ∧
    fail.2.cache (leaf,x) = some [] ∧ fail.2.cache (leaf,y) = none := by
  repeat' apply And.intro
  all_goals rfl

private def quota : Qualified.Block :=
  ⟨leaf,[],[x,y],[1],[1],some (.pred "p"),"count"⟩
private def minimum : Violation :=
  ⟨root,x,.resource (.iri "http://www.w3.org/ns/shacl#QualifiedMinCountConstraintComponent"),
    some (.pred "p"),none,"count"⟩
private def maximum : Violation :=
  ⟨root,x,.resource (.iri "http://www.w3.org/ns/shacl#QualifiedMaxCountConstraintComponent"),
    some (.pred "p"),none,"count"⟩

private def counting (initial : Rows) (actions : List Action) (checks : List Qualified.Block) :
    Qualified.Plan := fun k =>
  if k = (root,x) then some (initial,actions,checks)
  else if k = (leaf,y) then some ([child],[],[])
  else if k = (leaf,x) then some ([],[],[])
  else none

/-- Exactly x qualifies. Both bounds include equality. A count violation
belongs to the property shape and has no offending value, even at zero. -/
theorem qualified_bounds :
    let run := fun b => (Qualified.validate (counting [] [] [b]) 2 3 (root,x)).1
    run quota = .ok [] ∧
    run {quota with values := []} = .ok [minimum] ∧
    run {quota with lower := [2], upper := []} = .ok [minimum] ∧
    run {quota with lower := [], upper := [0]} = .ok [maximum] := by
  repeat' apply And.intro
  all_goals rfl

/-- The ordinary action and both blocks share completed child reports.
All three rows fit exactly. One more initial row invalidates the report. -/
theorem qualified_rows :
    let run := fun initial => Qualified.validate (counting initial [.property leaf y]
      [{quota with lower := [2], upper := []},{quota with lower := [], upper := [0]}]) 2 3 (root,x)
    let p := run []
    let q := run [base]
    p.1 = .ok [child,minimum,maximum] ∧ p.2.spent = 3 ∧
    p.2.cache (root,x) = some [child,minimum,maximum] ∧
    q.1 = .error .work ∧ q.2.cache (root,x) = none ∧ q.2.cache (leaf,y) = some [child] := by
  repeat' apply And.intro
  all_goals rfl

/-- A missing sibling at y fails even though y is already excluded and
the previous block produced a violation. A recursive sibling also fails. -/
theorem qualified_abort :
    let other := Term.resource (.iri "Other")
    let run := fun sibling =>
      let prog : Qualified.Plan := fun k =>
        if k = (other,x) then some ([base],[],[])
        else counting [base] [] [{quota with lower := [2], upper := []},
          {quota with others := [sibling]}] k
      Qualified.validate prog 2 5 (root,x)
    let p := run other
    let q := run root
    p.1 = .error .failed ∧ p.2.spent = 5 ∧ p.2.cache (root,x) = none ∧
    p.2.cache (leaf,y) = some [child] ∧ p.2.cache (other,y) = none ∧
    p.2.depth = 0 ∧ p.2.active (root,x) = false ∧
    q.1 = .error .cycle ∧ q.2.cache (root,x) = none := by
  repeat' apply And.intro
  all_goals rfl

end RDF.ComposedCases
