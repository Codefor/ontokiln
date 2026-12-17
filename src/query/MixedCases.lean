import src.query.Mixed

namespace RDF.MixedCases
open Algebra Derived Fresh Mixed

private def iri (x : String) := Term.resource (.iri x)
private def empty : Data := ⟨[],[]⟩
private def first : Stage := .build ⟨"A",
  [⟨.fixed (iri "root"),.fixed (iri "via"),.fresh "k"⟩,
   ⟨.fresh "k",.fixed (iri "tag"),.fixed (iri "red")⟩],
  [],[[],[]],[],false⟩
private def relay (initial : Bag) : Stage :=
  .project [⟨none,.var "s",.fixed (iri "tag"),.var "o"⟩] initial ["o","s","p"] false
private def copyRow : Row := [("p",iri "copy")]
private def mid := relay [copyRow,copyRow]
private def last : Stage := .build ⟨"B",
  [⟨.var "s",.fixed (iri "next"),.fresh "k"⟩,
   ⟨.fresh "k",.fixed (iri "end"),.var "o"⟩,
   ⟨.var "unbound",.fixed (iri "bad"),.var "o"⟩],
  [⟨none,.var "s",.fixed (iri "copy"),.var "o"⟩],[[]],["s","o"],true⟩
private def a := Resource.blank "A" "0:k"
private def b := Resource.blank "A" "1:k"
private def expected : List Triple := [
  ⟨.iri "root","via",.resource a⟩,⟨a,"tag",iri "red"⟩,
  ⟨.iri "root","via",.resource b⟩,⟨b,"tag",iri "red"⟩,
  ⟨a,"copy",iri "red"⟩,⟨b,"copy",iri "red"⟩,
  ⟨a,"copy",iri "red"⟩,⟨b,"copy",iri "red"⟩,
  ⟨a,"next",.resource (.blank "B" "0:k")⟩,⟨.blank "B" "0:k","end",iri "red"⟩,
  ⟨b,"next",.resource (.blank "B" "1:k")⟩,⟨.blank "B" "1:k","end",iri "red"⟩]
private def stages := [first,mid,last]

theorem linked :
    Mixed.run empty canonical [] stages = some expected ∧
    (plans stages).map Plan.scope = ["A","B"] ∧
    (request [] [] .closure (stages.map reference) ⟨12,10⟩).isSome = true ∧
    (request [] [] .closure (stages.map reference) ⟨11,10⟩).isSome = false ∧
    (request [] [] .closure (stages.map reference) ⟨12,9⟩).isSome = false := by
  decide +kernel

theorem reject_bad_row :
    Mixed.run empty canonical [] [first,relay [copyRow,[]],last] = none ∧
    Mixed.run empty canonical [] [first,relay [[("p",.resource a)]],last] = none ∧
    Mixed.run empty canonical [] [first,.project [] [] ["s","o"] false,last] = none ∧
    Mixed.run empty canonical [] [mid,last] = some [] := by decide

theorem admissible : Safe empty [] stages := by
  have inputs (s : String) : ∀ q ∈ stages, CleanPlan s (reader q) := by
    simp only [stages,List.mem_cons,List.not_mem_nil,or_false]
    rintro q (rfl|rfl|rfl) <;> constructor <;>
      simp [reader,first,mid,last,relay,copyRow,cleanRow,cleanPattern,cleanSlot,independent,iri,external,outside]
  refine ⟨⟨by decide,?_⟩,fun s _ => inputs s⟩
  intro s _
  refine ⟨by simp [empty,cleanData,priorFree,namedFree],by simp [priorFree],?_⟩
  simp only [stages,first,mid,last,relay,plans,List.mem_cons,List.not_mem_nil,or_false]
  rintro q (rfl|rfl)
  · exact inputs s first (by simp [stages])
  · exact inputs s last (by simp [stages])

theorem reject_capture :
    ¬ Safe empty [] [first,relay [[("p",.resource a)]],last] := by
  intro safe
  have bad := safe.2 "A" List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact bad.initial _ List.mem_cons_self _ List.mem_cons_self rfl

end RDF.MixedCases
