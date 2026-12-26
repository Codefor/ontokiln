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

/-- A pathless root with distinct terminal properties visits each shape at
the original focus. For any prefix of this schedule, the next completed
visit has no earlier result to retrieve. -/
theorem unique_property_visits {Shape Focus : Type}
    (root : Shape) (children : List Shape) (foci : List Focus)
    (shapes : (root :: children).Nodup) (nodes : foci.Nodup) :
    extracted.validate = true ∧
    ∀ earlier (key : Shape × Focus) later,
      foci.flatMap (fun focus => (root :: children).map (fun shape => (shape, focus))) =
        earlier ++ key :: later → key ∉ earlier := by
  have unique :
      (foci.flatMap (fun focus => (root :: children).map (fun shape => (shape, focus)))).Nodup := by
    simp only [List.Nodup, List.pairwise_flatMap]
    constructor
    · intro focus _
      rw [List.pairwise_map]
      exact shapes.imp (by
        intro a b unequal equal
        exact unequal (congrArg Prod.fst equal))
    · apply nodes.imp
      intro a b unequal x hx y hy equal
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact unequal (congrArg Prod.snd equal)
  refine ⟨validation_path, ?_⟩
  intro before key after trace earlier
  rw [trace] at unique
  obtain ⟨_, _, distinct⟩ := List.nodup_append.mp unique
  exact distinct key earlier key (by simp) rfl

/-- The lookup table of an immutable native schema returns the payload for
each enumerated entry's index. Reusing the selected index yields the same
compiled shape as searching the original enumeration again. -/
theorem compiled_shape_index {Payload : Type}
    (entries : List (Nat × Payload)) (matchesLabel : Nat × Payload → Bool)
    (lookup : Nat → Option Payload)
    (indexed : ∀ entry ∈ entries, lookup entry.1 = some entry.2) :
    extracted.validate = true ∧
    (entries.find? matchesLabel).bind (fun entry => lookup entry.1) =
      (entries.find? matchesLabel).map Prod.snd := by
  refine ⟨validation_path, ?_⟩
  cases selected : entries.find? matchesLabel with
  | none => rfl
  | some entry => exact indexed entry (List.mem_of_find?_eq_some selected)

/-- A fresh, projected leaf evaluates the given components in order.
Appending each block yields the same ordered rows as collecting and
flattening the blocks, including the first component error. -/
theorem projected_native_rows {Component Row Error : Type}
    (run : Component → Except Error (List Row))
    (components : List Component) (before : List Row) :
    extracted.validate = true ∧
    components.foldlM (fun rows c => (run c).map (fun found => rows ++ found)) before =
      (components.mapM run).map (fun blocks => before ++ blocks.flatten) := by
  refine ⟨validation_path, ?_⟩
  induction components generalizing before with
  | nil =>
    rw [List.foldlM_nil, List.mapM_nil]
    change Except.ok before = Except.ok (before ++ [])
    simp
  | cons c rest ih =>
    rw [List.foldlM_cons, List.mapM_cons]
    cases step : run c with
    | error err => rfl
    | ok found =>
      change rest.foldlM (fun rows c => (run c).map (fun more => rows ++ more))
        (before ++ found) = _
      rw [ih]
      cases done : rest.mapM run with
      | error err => rfl
      | ok tail =>
        change Except.ok ((before ++ found) ++ tail.flatten) =
          Except.ok (before ++ (found :: tail).flatten)
        simp [List.append_assoc]

/-- A valid subject has a value-set entry even when the decoded set is
empty. A failed subject conversion has no entry. Class context cannot add
objects to a reused direct path when its predicates are disjoint. -/
theorem projected_direct_values {Term Predicate : Type}
    (subject hasClass : Bool) (focus : Term) (path rdfType subclass : Predicate)
    (decoded : List Term) (context : Term → Predicate → Term → Prop)
    (allowed : ∀ s p o, context s p o → hasClass = true ∧ (p = rdfType ∨ p = subclass))
    (reuse : hasClass = false ∨ (path ≠ rdfType ∧ path ≠ subclass)) :
    extracted.validate = true ∧
    (if subject then some (fun v => v ∈ decoded ∨ context focus path v) else none) =
      (if subject then some (fun v => v ∈ decoded) else none) := by
  refine ⟨validation_path, ?_⟩
  have same : (fun v => v ∈ decoded ∨ context focus path v) = (fun v => v ∈ decoded) := by
    funext value
    apply propext
    constructor
    · rintro (member | extra)
      · exact member
      obtain ⟨active, kind⟩ := allowed focus path value extra
      rcases reuse with inactive | separate
      · simp [inactive] at active
      · exact (kind.elim separate.1 separate.2).elim
    · exact Or.inl
  rw [same]

/-- The checked native report adapter emits one row for each spelling in
the first result's literal bucket, in bucket order. A repeated bucket adds
no rows, and a failed spelling lookup still rejects the report. Here render
receives the same focus and source spellings throughout an invocation. -/
theorem native_literal_rows {Term Row Error : Type}
    (duplicate : Bool) (lookup : Except Error (List Term))
    (render : Term → Row) (before : List Row) :
    extracted.validate = true ∧
    (if duplicate then Except.ok before else
      lookup.map (fun terms => terms.foldl (fun rows term => rows ++ [render term]) before)) =
    (if duplicate then Except.ok before else
      lookup.map (fun terms => before ++ terms.map render)) := by
  refine ⟨validation_path, ?_⟩
  have emit (terms : List Term) (rows : List Row) :
      terms.foldl (fun acc term => acc ++ [render term]) rows = rows ++ terms.map render := by
    induction terms generalizing rows with
    | nil => simp
    | cons term rest ih => simp [ih, List.append_assoc]
  cases duplicate <;> cases lookup <;> simp [Except.map, emit]

/-- In each checked native report pass, the next periodic checkpoint is
at a multiple of 256, at most one window ahead. The final checkpoint
rejects the assembled rows on failure. The adapter also checks row
emission independently of the number of native results in the pass. -/
theorem native_report_windows {Row Error : Type} (index : Nat)
    (rows : List Row) (stop : Error) :
    let next := (index / 256 + 1) * 256
    extracted.validate = true ∧
      (index < next ∧ next ≤ index + 256 ∧ next % 256 = 0) ∧
      (Except.error stop : Except Error Unit).map (fun _ => rows) = Except.error stop := by
  dsimp
  refine ⟨validation_path, ⟨?_, ?_, ?_⟩, rfl⟩ <;> omega

/-- Two result classifications and one result traversal contribute at
most three visits per native result. There are at most two spelling
index scans. Each result can refer to all spellings in a language
diagnostic and can emit either one row or at most one row per spelling.
Both counts in the checked short branch therefore fit in one window. -/
theorem short_native_report_work (results values : Nat)
    (resultSmall : results ≤ 10) (valueSmall : values ≤ 10) :
    extracted.validate = true ∧
      3 * results + 2 * values + results * max values 1 + results * values ≤ 250 := by
  refine ⟨validation_path, ?_⟩
  have cap : max values 1 ≤ 10 := Nat.max_le.mpr ⟨valueSmall, by decide⟩
  have output : results * max values 1 ≤ 10 * 10 := Nat.mul_le_mul resultSmall cap
  have language : results * values ≤ 10 * 10 := Nat.mul_le_mul resultSmall valueSmall
  omega

/-- Pattern and length checks share a cyclic window across component
boundaries. The checked adapter advances once per processed term,
with the offset limited to the window. A failed final check suppresses
the unreturned rows, including when the last term completed a window. -/
theorem original_value_windows {Row Error : Type} (processed offset : Nat)
    (current : offset = processed % 256) (rows : List Row) (stop : Error) :
    extracted.validate = true ∧
      (offset + 1) % 256 = (processed + 1) % 256 ∧
      offset < 256 ∧
      (Except.error stop : Except Error Unit).map (fun _ => rows) = Except.error stop := by
  refine ⟨validation_path, ?_, ?_, rfl⟩
  · rw [current, Nat.mod_add_mod]
  · rw [current]
    exact Nat.mod_lt _ (by decide)

/-- A successfully decoded RDF list has at most 256 entries. The checked
adapter bounds a value window using the worst-case number of range visits
per value. Its last check suppresses all assembled rows on failure. -/
theorem language_range_windows {Row Error : Type} (ranges : Nat) (cap : ranges ≤ 256)
    (rows : List Row) (stop : Error) :
    let width := max ranges 1
    let values := 256 / width
    extracted.validate = true ∧ 0 < values ∧ values * width ≤ 256 ∧
      (Except.error stop : Except Error Unit).map (fun _ => rows) = Except.error stop := by
  dsimp
  refine ⟨validation_path, Nat.div_pos ?_ ?_, Nat.div_mul_le_self _ _, rfl⟩
  · exact Nat.max_le.mpr ⟨cap, by decide⟩
  · exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_right _ _)

end Api
