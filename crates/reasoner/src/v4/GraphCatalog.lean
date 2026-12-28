import Std

/-! Grouping contiguous runs by graph can replace a scan in index order.
The directory observes existence in the selected view, including a graph
whose asserted and inferred facts interleave. -/
namespace GraphCatalog

def visible (inferred : Bool) (flag : Bool) : Bool := flag != inferred

def register (default graph : Nat) (inferred : Bool) (flags : List Bool) : Bool :=
  graph != default && flags.any (visible inferred)

def facts (runs : List (Nat × List Bool)) : List (Nat × Bool) :=
  runs.flatMap (fun run => run.2.map (fun flag => (run.1, flag)))

def directory (default : Nat) (inferred : Bool) (runs : List (Nat × List Bool)) : List Nat :=
  (runs.filter (fun run => register default run.1 inferred run.2)).map Prod.fst

theorem membership (default wanted : Nat) (inferred : Bool) (runs : List (Nat × List Bool)) :
    wanted ∈ directory default inferred runs ↔
      wanted ≠ default ∧ ∃ flag, (wanted, flag) ∈ facts runs ∧ visible inferred flag = true := by
  simp only [directory, register, facts, List.mem_map, List.mem_filter, List.mem_flatMap,
    Bool.and_eq_true, List.any_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨⟨g, flags⟩, ⟨inRuns, named, flag, inFlags, seen⟩, equal⟩
    change g = wanted at equal
    subst g
    exact ⟨named, flag, ⟨(wanted, flags), inRuns, flag, inFlags, rfl⟩, seen⟩
  · rintro ⟨named, flag, ⟨⟨g, flags⟩, inRuns, f, inFlags, equal⟩, seen⟩
    change (g, f) = (wanted, flag) at equal
    cases equal
    exact ⟨(wanted, flags), ⟨inRuns, named, flag, inFlags, seen⟩, rfl⟩

theorem discard_upper (key pivot : Nat) (left right : List Nat)
    (ordered : ∀ x ∈ right, pivot ≤ x) (small : key < pivot) :
    key ∈ left ++ pivot :: right ↔ key ∈ left := by
  have absent : key ∉ right := fun hr => by have := ordered _ hr; omega
  have different : key ≠ pivot := by omega
  simp [absent, different]

theorem discard_lower (key pivot : Nat) (left right : List Nat)
    (ordered : ∀ x ∈ left, x ≤ pivot) (large : pivot < key) :
    key ∈ left ++ pivot :: right ↔ key ∈ right := by
  have absent : key ∉ left := fun hl => by have := ordered _ hl; omega
  have different : key ≠ pivot := by omega
  simp [absent, different]

end GraphCatalog

namespace GraphCatalog

/-- A physical named graph occupies exactly one run in the ordered
column. Searching its end and scanning its equal prefix choose the same rows. -/
theorem graphRun_exact (graph : Nat) (run rest : List Nat)
    (equal : ∀ id ∈ run, id = graph)
    (after : ∀ id ∈ rest, graph < id) :
    (run ++ rest).takeWhile (· == graph) = run := by
  induction run with
  | nil =>
    cases rest with
    | nil => rfl
    | cons id tail =>
      have lt := after id List.mem_cons_self
      simp [Nat.ne_of_gt lt]
  | cons id tail ih =>
    have same := equal id List.mem_cons_self
    have remaining : ∀ n ∈ tail, n = graph :=
      fun n hn => equal n (List.mem_cons_of_mem id hn)
    simp [same, ih remaining]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- For eight physical assertion flags, a byte has an asserted row iff it
is nonzero and an inferred row iff it is not all ones. -/
theorem byteFlags_exact : ∀ byte : Fin 256,
    ((List.ofFn (fun bit : Fin 8 => byte.val.testBit bit.val)).any id =
      decide (byte.val ≠ 0)) ∧
    ((List.ofFn (fun bit : Fin 8 => byte.val.testBit bit.val)).any (! ·) =
      decide (byte.val ≠ 255)) := by
  decide

end GraphCatalog
