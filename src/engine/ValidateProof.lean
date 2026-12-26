import src.engine.RoutesProof
import src.shacl.TargetsProof
import src.shacl.ReportProof

open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas
open ShaclReport ShaclReport.Source

namespace Api

/-- The adapter enumerates the selected shapes in order, failing before
aggregation on a failed lookup. Every enumerated node list must be a
faithful enumeration of the value returned by Rust's target selector. -/
theorem validate {G T N R C S E : Type} [BEq R] [LawfulBEq R]
    {target : targets.Graph G T N E} {g : G} {spec : Targets.Graph T E}
    {nodes : N → Targets.Nodes T} (reads : Targets.Source.Reads target g spec nodes)
    (selected : List T) (focus : Option T)
    {rows : report.Row R} {ctx : report.Evaluation C T R E} {see : C → S}
    {visit : Visit T S R E} {check : S → Except E Unit} {key : R → _root_.String}
    (visits : Visits ctx see visit check) (vec : Vector rows key)
    (gs : Slice (report.Group T)) (c : C)
    (order : (gs.val.map group).map Group.shape = selected)
    (enumerated : ∀ item ∈ gs.val, ∃ found,
      targets.choose target g item.shape focus = .ok (.Ok found) ∧
      (∀ x, x ∈ item.nodes.val ↔ nodes found x) ∧ item.nodes.val.Nodup)
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : Fits visit (see c) [] (jobs (gs.val.map group))) :
    extracted.validate = true ∧
    (targets.data_view ⦃ v => v = .Closure ⦄) ∧
    report.aggregate rows ctx gs c ⦃ r =>
      view r = expected key visit check (see c) (gs.val.map group) ∧
      ∀ answer, view r = .ok answer →
        answer.coverage.map Group.shape = selected ∧ answer.checked = selected.length ∧
        (∀ item ∈ answer.coverage, item.nodes.Nodup ∧
          ∃ set, Targets.expected spec item.shape focus = .ok set ∧
            ∀ x, x ∈ item.nodes ↔ set x) ∧
        ∃ raw last, evaluate visit (see c) (jobs answer.coverage) = .ok (raw, last) ∧
          check last = .ok () ∧ (answer.conforms = true ↔ raw = []) ⦄ := by
  refine ⟨validation_path, Targets.Source.data_closure,
    Aeneas.Std.WP.spec_mono (aggregate_correct visits vec gs c room cap) ?_⟩
  intro r h
  refine ⟨h, ?_⟩
  intro answer success
  rw [h, expected] at success
  cases run : evaluate visit (see c) (jobs (gs.val.map group)) with
  | error e => simp [run] at success
  | ok pair =>
    rcases pair with ⟨raw,last⟩
    cases done : check last with
    | error e => simp [run, done, Except.map] at success
    | ok u =>
      simp [run, done, Except.map] at success
      subst answer
      refine ⟨order, ?_, ?_, raw, last, run, done, conforms_iff key _ raw⟩
      · rw [← order, List.length_map]
        rfl
      · intro item mem
        change item ∈ gs.val.map group at mem
        obtain ⟨original, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨found, call, exactSet, unique⟩ := enumerated original inside
        have targetOk := Targets.Source.choose_correct reads original.shape focus
        rw [call, Aeneas.Std.WP.spec_ok] at targetOk
        exact ⟨unique, nodes found, targetOk.symm, exactSet⟩

/-- The checked adapter supplies all type edges for the selected value
nodes and one subclass range for each distinct type. The direct path can
add triples, all from the same Pack closure. On these value nodes the
pinned native Class membership test has the same witnesses. -/
theorem class_projection {Node : Type} (values : Node → Prop)
    (types parents pathTypes pathParents : Node → Node → Prop)
    (type_path : ∀ v t, pathTypes v t → types v t)
    (parent_path : ∀ t c, pathParents t c → parents t c)
    (node target : Node) (in_values : values node) :
    extracted.validate = true ∧
    ((∃ t, ((values node ∧ types node t) ∨ pathTypes node t) ∧
      (t = target ∨ (((∃ v, values v ∧ types v t) ∧ parents t target) ∨ pathParents t target))) ↔
      ∃ t, types node t ∧ (t = target ∨ parents t target)) := by
  refine ⟨validation_path, ?_⟩
  constructor
  · rintro ⟨t, hasType, membership⟩
    refine ⟨t, hasType.elim And.right (type_path node t), ?_⟩
    exact membership.elim Or.inl (fun edges => Or.inr (edges.elim And.right (parent_path t target)))
  · rintro ⟨t, hasType, membership⟩
    refine ⟨t, Or.inl ⟨in_values, hasType⟩, ?_⟩
    exact membership.elim Or.inl (fun edge => Or.inr (Or.inl ⟨⟨node, in_values, hasType⟩, edge⟩))

end Api
