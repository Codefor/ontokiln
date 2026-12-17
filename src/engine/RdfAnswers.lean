import crates.pack.src.v4.Rdf

/-! One shared observable fragment: SELECT ?s WHERE { ?s <p> ?o },
DISTINCT and SHACL minCount on a direct predicate at one focus node.
The input is a graph (duplicate-free list), not a bag of physical rows. -/
namespace RDF.Answers

def project (graph : List Triple) (p : String) : List Resource :=
  (graph.filter (fun t => decide (t.predicate = p))).map Triple.subject

def values (graph : List Triple) (s : Resource) (p : String) : List Term :=
  (graph.filter (fun t => decide (t.predicate = p ∧ t.subject = s))).map Triple.object

def conforms (graph : List Triple) (s : Resource) (p : String) (minimum : Nat) :=
  decide (minimum ≤ (values graph s p).length)

theorem values_exact (graph : List Triple) (s : Resource) (p : String) (unique : graph.Nodup) :
    (values graph s p).Nodup ∧ ∀ o, o ∈ values graph s p ↔ (⟨s, p, o⟩ : Triple) ∈ graph := by
  constructor
  · unfold values
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (unique.filter _)
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ha hb diff eq
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact diff (by simp_all)
  · intro o
    simp [values, and_assoc]
    constructor
    · rintro ⟨⟨a, b, c⟩, h, hp, hs, ho⟩
      simp only at hp hs ho
      exact hs ▸ hp ▸ ho ▸ h
    · exact fun h => ⟨⟨s, p, o⟩, h, rfl, rfl, rfl⟩

theorem projection_count (graph : List Triple) (s : Resource) (p : String) :
    (project graph p).count s = (values graph s p).length := by
  rw [project, values, List.count_eq_length_filter, List.filter_map, List.filter_filter]
  simp only [List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

theorem min_count (graph : List Triple) (s : Resource) (p : String) (minimum : Nat) :
    conforms graph s p minimum = false ↔ (project graph p).count s < minimum := by
  simp [conforms, projection_count]

/-- The semantic condition expected of persistence. A different row order
or repeated input does not change the graph, bag or cardinality decision.
This does not prove any byte codec or assume preservation of query answers. -/
theorem preservation (xs ys us vs : List Quad)
    (seed : ∀ q, q ∈ xs ↔ q ∈ us) (result : ∀ q, q ∈ ys ↔ q ∈ vs)
    (v : View) (s : Resource) (p : String) (minimum : Nat) :
    let g := unionGraph xs ys v
    let h := unionGraph us vs v
    g.Perm h ∧ (project g p).Perm (project h p) ∧
      conforms g s p minimum = conforms h s p minimum := by
  have same : (unionGraph xs ys v).Perm (unionGraph us vs v) := by
    apply (List.perm_ext_iff_of_nodup (union_exact _ _ _).1 (union_exact _ _ _).1).mpr
    intro t
    rw [(union_exact _ _ _).2, (union_exact _ _ _).2]
    cases v <;> simp only [defaultGraph, visible, dataset, seed, result]
  exact ⟨same, (same.filter _).map _, by
    simp only [conforms, values, List.length_map, (same.filter (fun t => decide (t.predicate = p ∧ t.subject = s))).length_eq]⟩

end RDF.Answers
