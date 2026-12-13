import crates.pack.src.v4.Rdf

/-! Declarative semantics for finite positive ground instances. The input
is a logical program over physical RDF facts, with variables instantiated.
No assumptions about trigger order, term IDs, buckets, or delta evaluation. -/
namespace RDF.Rules

structure Clause where
  body : List Quad
  head : Quad

def Model (seed : List Quad) (program : List Clause) (m : Relation) : Prop :=
  (∀ q ∈ seed, m q) ∧
  ∀ r ∈ program, (∀ q ∈ r.body, m q) → m r.head

/-- A fact follows precisely when every model of the input includes it. -/
def entails (seed : List Quad) (program : List Clause) (q : Quad) : Prop :=
  ∀ m, Model seed program m → m q

theorem entails_model (seed : List Quad) (program : List Clause) :
    Model seed program (entails seed program) :=
  ⟨fun q h _ m => m.1 q h, fun r h body _ m => m.2 r h (fun q hq => body q hq _ m)⟩

private def enabled (seed : List Quad) (r : Clause) : Bool :=
  r.body.all (fun q => decide (q ∈ seed))

private def waiting (seed : List Quad) (program : List Clause) :=
  program.filter (fun r => !(enabled seed r))

private def expand (seed : List Quad) (program : List Clause) :=
  seed ++ (program.filter (enabled seed)).map Clause.head

/-- Consume *all* enabled ground implications in each round. Even cyclic
rules terminate: every recursive call removes at least one clause. -/
def evaluate (seed : List Quad) (program : List Clause) : List Quad :=
  if (waiting seed program).length < program.length then
    evaluate (expand seed program) (waiting seed program)
  else distinct seed
termination_by program.length

private theorem enabled_iff (seed : List Quad) (r : Clause) :
    enabled seed r ↔ ∀ q ∈ r.body, q ∈ seed := by simp [enabled, List.all_eq_true]

private theorem consume (seed : List Quad) (program : List Clause) (m : Relation) :
    Model (expand seed program) (waiting seed program) m ↔ Model seed program m := by
  constructor
  · rintro ⟨hs, hr⟩
    refine ⟨fun q h => hs q (List.mem_append_left _ h), fun r h body => ?_⟩
    by_cases fired : enabled seed r
    · exact hs _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨h, fired⟩, rfl⟩))
    · exact hr r (by simp [waiting, h, fired]) body
  · rintro ⟨hs, hr⟩
    refine ⟨?_, fun r h => hr r (List.mem_filter.mp h).1⟩
    intro q h
    rcases List.mem_append.mp h with h | h
    · exact hs q h
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp h
      obtain ⟨inside, ready⟩ := List.mem_filter.mp hr'
      exact hr r inside (fun f hf => hs f ((enabled_iff seed r).mp ready f hf))

theorem evaluate_exact (seed : List Quad) (program : List Clause) :
    (evaluate seed program).Nodup ∧
      ∀ q, q ∈ evaluate seed program ↔ entails seed program q := by
  rw [evaluate]
  split
  · have next := evaluate_exact (expand seed program) (waiting seed program)
    simp only [entails, consume] at next
    exact next
  · rename_i stop
    have closed : Model seed program (· ∈ seed) := by
      refine ⟨fun _ h => h, fun r h body => ?_⟩
      have yes := (enabled_iff seed r).mpr body
      exact False.elim (stop (List.length_filter_lt_length_iff_exists.mpr
        ⟨r, h, by simp [yes]⟩))
    refine ⟨distinct_nodup _, fun q => ?_⟩
    rw [mem_distinct]
    exact ⟨fun h _ m => m.1 q h, fun h => h _ closed⟩
termination_by program.length

/-- Input permutation and redundant rules are unobservable whenever the
two programs have the same models. -/
theorem equivalent (xs ys : List Quad) (p q : List Clause)
    (same : ∀ m, Model xs p m ↔ Model ys q m) :
    (evaluate xs p).Perm (evaluate ys q) := by
  apply (List.perm_ext_iff_of_nodup (evaluate_exact xs p).1 (evaluate_exact ys q).1).mpr
  intro f
  simp only [(evaluate_exact _ _).2, entails, same]

end RDF.Rules
