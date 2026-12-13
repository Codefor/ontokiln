import src.shacl.report

open ShaclReport

theorem report_counts :
    let report := summarize (fun _ : Nat => "") [⟨1,[7]⟩,⟨2,[7]⟩,⟨3,[]⟩] [1,1]
    report.checked = 3 ∧ report.targets = 2 ∧ report.violations = [1] ∧
    report.count = 1 ∧ report.conforms = false := by
  have sorted : ([1,1] : List Nat).mergeSort (fun _ _ => decide ("" ≤ "")) = [1,1] := by
    apply List.mergeSort_of_pairwise
    simp
  simp only [summarize, sorted]
  decide
