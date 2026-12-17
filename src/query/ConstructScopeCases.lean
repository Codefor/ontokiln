import src.query.ConstructScope

namespace RDF.ScopeCases
open Algebra Derived Fresh

private def iri (k : String) := Term.resource (.iri k)
private def base : Data := ⟨[⟨.iri "root","seed",iri "red"⟩],[]⟩
private def plan (s prev next : String) (initial : Bag) : Plan :=
  ⟨s,[⟨.var "s",.fixed (iri "hop"),.fresh "k"⟩,
      ⟨.fresh "k",.fixed (iri next),.var "o"⟩,
      ⟨.fresh "k",.fixed (iri next),.var "o"⟩],
     [⟨none,.var "s",.fixed (iri prev),.var "o"⟩],initial,["s","o"],false⟩

private def a := plan "A" "seed" "first" [[],[]]
private def b := plan "B" "first" "second" [[]]
private def link (src dst : Resource) (p : String) : List Triple :=
  [⟨src,"hop",.resource dst⟩,⟨dst,p,iri "red"⟩,⟨dst,p,iri "red"⟩]

theorem two_generations :
    run base [] [a,b] =
      link (.iri "root") (.blank "A" "0:k") "first" ++
      link (.iri "root") (.blank "A" "1:k") "first" ++
      link (.blank "A" "0:k") (.blank "B" "0:k") "second" ++
      link (.blank "A" "1:k") (.blank "B" "1:k") "second" ∧
    (run base [] [a,b]).length = 12 ∧ (distinct (run base [] [a,b])).length = 8 ∧
    run base [] [b,a] = run base [] [a] := by decide

theorem reserves_scopes : Scoped base [] [a,b] := by
  have ca (s : String) : CleanPlan s a := by
    constructor <;> simp [a,plan,cleanRow,cleanPattern,cleanSlot,independent,iri,external,outside]
  have cb (s : String) : CleanPlan s b := by
    constructor <;> simp [b,plan,cleanRow,cleanPattern,cleanSlot,independent,iri,external,outside]
  constructor
  · decide
  · intro s _
    refine ⟨?_, by simp [priorFree], ?_⟩
    · simp [cleanData,base,priorFree,namedFree,iri,external,outside]
    · simp [ca,cb]

theorem no_reuse : ¬ Scoped base [] [a,a] := by
  intro ok
  exact (by decide : ¬ ([a,a].map Plan.scope).Nodup) ok.1

theorem no_named_collision :
    ¬ Scoped ⟨[],[(.blank "A" "graph",⟨.iri "x","p",iri "y"⟩)]⟩ [] [a] := by
  intro ok
  have clash := (ok.2 _ List.mem_cons_self).1.2 _ List.mem_cons_self
  exact clash.1 rfl

theorem no_bound_collision :
    ¬ Scoped base [] [a,{b with initial := [[("x",.resource (.blank "A" "0:k"))]]}] := by
  intro ok
  have clash := (ok.2 _ List.mem_cons_self).2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact clash.initial _ List.mem_cons_self _ List.mem_cons_self rfl

end RDF.ScopeCases
