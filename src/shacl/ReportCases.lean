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

theorem report_check_order :
    let summary := summarize (fun _ : Nat => "") [Group.mk 1 [7]] [1]
    let later := fun done : Bool => if done then Except.error "after sort" else .ok true
    reportCheck later false (.ok summary) = .error "after sort" ∧
    reportCheck later true (.ok summary) = .error "after sort" ∧
    reportCheck later false (.error "evaluation" : Except String (Summary Nat Nat)) =
      .error "evaluation" ∧
    reportCheck (fun done : Bool => (Except.ok done : Except String Bool)) false (.ok summary) =
      .ok summary := by
  exact ⟨rfl, rfl, rfl, rfl⟩
