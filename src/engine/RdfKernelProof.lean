import src.engine.RdfDeliveryProof
import crates.compiler.src.v4.RdfGroupedProof
import crates.compiler.src.v4_materialize.RdfConstantsProof
import crates.pack.src.v4.SortProof

/-! One successful saturation supplies both the least-model and the
provenance proof. The external sort acts on positions, not individual
columns. Neither a particular tie order nor a result snapshot is input. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize ontokiln_pack.v4
open scoped Aeneas
open RdfRefinement RdfRefinement.Plan RuleIR.Source
open CompileRows.Source SourceIds.Source
namespace Lifecycle

def Sources (v : Vocabulary) (docs : List String) (input : List RDF.Occurrence)
    (qs : List RDF.Quad) (es : List Entry) : Prop :=
  (∀ e ∈ input, e.1 ∈ docs) ∧
  ∀ inferred xs, xs.Perm (es ++ inferred.map derived) →
    (xs.map CompileRows.Row.quad).Pairwise leKey →
    Prepared v docs input qs inferred es xs

theorem fresh_sources {v ds qs ids} (ready : ReadyForSort v ds qs ids) :
    Sources v (names ds) (SourceIds.occurrences ds) (seed ds) (explicitEntries qs ids) :=
  ready.2.2

theorem grouped_sources {v docs input groups qs}
    (listed : ∀ e ∈ input, e.1 ∈ docs) (ready : Grouped.Ready v docs input groups qs) :
    Sources v docs input (Grouped.seed groups) (Grouped.attach qs (groups.map Prod.snd)) :=
  ⟨listed, ready.2.2⟩

def records (xs : List Statement) (inferred : List RdfRefinement.Row) :=
  xs ++ inferred.map fun q => Statement.mk q false (alloc.vec.Vec.new U32)

theorem sorted_sources {v docs input qs inferred} {xs ys : List Statement}
    (origin : Sources v docs input qs (xs.map row))
    (moves : RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) ys) :
    Prepared v docs input qs inferred (xs.map row) (ys.map row) := by
  obtain ⟨perm, order⟩ := RowTransfer.Source.whole_records moves
  apply origin.2
  · rw [records, List.map_append, List.map_map] at perm
    exact perm
  · rw [List.pairwise_map] at order ⊢
    exact order

def Finish (v : Vocabulary) (qs : List RDF.Quad) (rs : List RDF.Datalog.Rule)
    (ps : List Program) (inferred : List RdfRefinement.Row) : Prop :=
  ∀ {docs input} (xs : List Statement), Sources v docs input qs (xs.map row) →
  ∀ {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement},
  CompileRows.Source.Operations adapter items →
  ∀ (i : A) (c : compile_rows.Columns),
    RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) (items i) →
    c.quads.val = [] → c.flags.val = [] → c.offsets.val = [] → c.ids.val = [] →
    (items i).length + 1 ≤ Usize.max →
    ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max →
    compile_rows.compact adapter i c ⦃ cols => ∃ facts, RDF.Datalog.build qs rs = some facts ∧
      RDF.Image.Aligned UScalar.val ⟨v.terms, docs⟩ input facts (view cols) ∧
      Ships ps v.tags (qs.map (encode v.code)) ⟨v.terms, docs⟩ input facts cols ⦄

def Kernel (v : Vocabulary) (spell : Spell) (seed : List RDF.Quad)
    (rs : List RDF.Datalog.Rule) : Prop :=
  ∀ {E D : Type} {eq : slot_plan.Equality E String}
    {voc : rule_ir.Vocabulary D String} {dict : String → Option U32}
    {I F S P : Type} {api : frontier.FactSet F I}
    {members : F → Row → Prop} {pending : I → List Row}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {one : S → U32 → List Nat} {two : P → RuleRelation.Pair → List Nat}
    (_facts : RuleFrontier.FactsContract api members pending)
    (_single : RuleRelation.StoreContract m one) (_pair : RuleRelation.StoreContract n two)
    (_same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (terms : D) (_law : DictionaryLaw (vocab := voc) terms dict) (_keys : Keys v spell dict)
    (_filtersFit : ∀ r ∈ rs, r.filters.length ≤ Usize.max)
    (_rulesFit : rs.length ≤ Usize.max) (_inputFit : seed.length ≤ Usize.max)
    (_capacity : (closure seed rs).length ≤ Usize.max),
    let initial := seed.map (RdfRefinement.encode v.code)
    each (compile cp eq voc terms spell) rs ⦃ ps =>
      Compiled v.code rs ps ∧ ∃ (hp : ps.length ≤ Usize.max) (hi : initial.length ≤ Usize.max),
      saturation.checked api m n (Slice.from ps hp) v.tags (Slice.from initial hi) ⦃ r =>
      (match r with
       | none => False
       | some result => Exact seed rs v.code initial result.1.status result.1.inferred.val) ∧
      ∀ result, r = some result → result.1.status = .Done →
      Finish v seed rs ps result.1.inferred.val ⦄ ⦄

theorem kernel {v : Vocabulary} {spell : Spell} {seed : List RDF.Quad}
    {rs : List RDF.Datalog.Rule} (ok : RDF.Datalog.valid rs)
    (cover : ∀ t, some t ∈ RDF.Datalog.domain seed rs → t ∈ v.terms) :
    Kernel v spell seed rs := by
  intro E D eq voc dict I F S P api members pending m n one two
    facts single pair same cp terms law keys filtersFit rulesFit inputFit capacity
  apply Aeneas.Std.WP.spec_mono
    (rdf_build facts single pair same cp terms law keys cover ok filtersFit rulesFit inputFit capacity)
  rintro ps ⟨compiled, hp, hi, checked⟩
  refine ⟨compiled, hp, hi, Aeneas.Std.WP.spec_mono checked ?_⟩
  rintro r ⟨exactRun, next⟩
  refine ⟨exactRun, ?_⟩
  rintro result rfl done docs input xs origin A adapter items ops i c moves q f o ids count space
  have ready := sorted_sources origin moves
  have successful : Exact seed rs v.code (seed.map (encode v.code)) .Done result.1.inferred.val := by
    rw [← done]
    exact exactRun
  have saved := next result rfl done ops i c (prepared_order _ ready) q f o ids count space
  have image := compact_image ops i c successful cover origin.1 ready q f o ids count space
  apply Aeneas.Std.WP.spec_mono (Aeneas.Std.WP.spec_and saved image)
  rintro cols ⟨save, closed, built, aligned⟩
  exact ⟨closed, built, aligned, ship cols aligned save⟩


open RuleConstants.Source

/-- With no new spellings Rust keeps all IDs. Otherwise run the actual
merge and remap, preserving the witness needed for both source adapters.
Only the individual iterator, comparison and parse operations are inputs. -/
def Start (old : Vocabulary) (spell : Spell) (parse : String → RDF.Term)
    (seed : List RDF.Quad) (rs : List RDF.Datalog.Rule) (extra : List String) : Prop :=
  if extra = [] then Kernel old spell seed rs
  else ∀ {I C E : Type} {a : Words I String} {b : Words C String} {sp : Spelling String E}
    {left : I → List String} {right : C → List String},
    Expansion.Source.Stream a left → Expansion.Source.Stream b right →
    (∀ x y, sp.before x y = .ok (decide (x < y))) →
    ∀ (i : I) (c : C) (init : Expanded String),
    left i = old.terms.map spell → right c = extra →
    (∀ s ∈ extra, sp.parse_kind s = .ok (.Ok (Vocabulary.tag (parse s)))) →
    init.mapping.val.length = old.terms.length →
    init.words.val = [] → init.kinds.val = [] →
    old.terms.length + extra.length < RDF.Image.defaultId →
    expand_terms sp a b i old.tags c init ⦃ result => ∃ (out : Expanded String) (dst : Vocabulary), result = .Ok out ∧
      dst.terms.Nodup ∧ dst.terms.map spell = out.words.val ∧ dst.tags.val = out.kinds.val ∧
      Remap.Corresponds old dst out.mapping.slice ∧
      Remap.rows out.mapping.slice (seed.map (encode old.code)) ⦃ qs =>
        qs = seed.map (encode dst.code) ∧ Kernel dst spell seed rs ⦄ ⦄

/-- End-to-end kernel contract, from normalized tokens to published
and reloaded physical rows, including the invalid-head rejection branch. -/
theorem pipeline {I D : Type} {stream : constants.Rows I String}
    {dict : constants.Dictionary D String} {rows : I → List RuleConstants.Source.Atom}
    {extra : D → List String} {old : Vocabulary} {spell : Spell} {parse : String → RDF.Term}
    {rs : List RDF.Datalog.Rule} {seed : List RDF.Quad}
    (base : Seeded old seed) (back : Canonical old spell parse rs)
    (ordered : (old.terms.map spell).Pairwise (· < ·)) (ok : RDF.Datalog.valid rs)
    (cp : core.marker.Copy String) (ops : RuleConstants.Source.Operations dict (old.terms.map spell) extra)
    (iter : RuleConstants.Source.Stream stream rows) (i : I) (d : D) (empty : extra d = [])
    (input : rows i = atoms spell rs) :
    constants.collect cp stream dict i d ⦃ out =>
      Missing old spell rs (extra out) ∧ Start old spell parse seed rs (extra out) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (missing_exact old spell rs cp ops iter i d empty input)
  intro out missing
  refine ⟨missing, ?_⟩
  unfold Start
  split
  · rename_i none
    rw [none] at missing
    exact kernel ok (unchanged missing base back)
  intro X C E a b sp left right read more compare cursor c init org added classify slots noWords noTags fits
  have marks : old.tags.val = (left cursor).map (Vocabulary.tag ∘ parse) := by
    rw [org, Vocabulary.tags, Slice.from_val, List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply, back t (.inl ht)]
  have bound : old.terms.length + (extra out).length < 4294967295 := fits
  have expansion := Expansion.Source.expand_exact (tag := Vocabulary.tag ∘ parse)
    read more compare cursor old.tags c init
    (by rw [added]; exact classify) (by rw [org]; exact ordered) (by rw [added]; exact missing.1)
    (by rw [org, added]; exact fun s hs mem => ((missing.2 s).mp mem).1 hs)
    marks (by rw [org, List.length_map]; exact slots) noWords noTags
    (by rw [org, added, List.length_map]; scalar_tac)
    (by rw [org, added, List.length_map]; exact bound)
  apply Aeneas.Std.WP.spec_mono expansion
  rintro r ⟨built, result, done⟩
  rw [org, added] at done
  obtain ⟨dst, unique, words, tags, cover, map, remap⟩ := expanded missing base back fits done
  refine ⟨built, dst, result, unique, words, tags, map, Aeneas.Std.WP.spec_mono remap ?_⟩
  exact fun _ eq => ⟨eq, kernel ok cover⟩


/-- The collector contracts have a simultaneous implementation for every
dictionary and every normalized batch. The witness is only used here. -/
theorem collector_witness (old : List String) :
    ∃ (stream : constants.Rows (List RuleConstants.Source.Atom) String)
      (dict : constants.Dictionary (List String) String) (extra : List String → List String),
      RuleConstants.Source.Stream stream id ∧
      RuleConstants.Source.Operations dict old extra ∧ extra [] = [] := by
  let cmp := fun a b : String => decide (a ≤ b)
  let extra := fun xs : List String => (RDF.distinct xs).mergeSort cmp
  refine ⟨⟨fun xs => .ok (xs.head?, xs.tail)⟩,
    ⟨fun _ s => .ok (decide (s ∈ old)), fun xs s => .ok (s :: xs)⟩, extra, ?_, ⟨?_,?_,?_⟩, by simp [extra, RDF.distinct]⟩
  · intro xs
    cases xs <;> simp
  · intro d s
    simp
  · intro d s
    simp [extra]
  · intro d
    have le : (extra d).Pairwise (fun a b => cmp a b = true) :=
      List.pairwise_mergeSort
        (by intro a b c; simp only [cmp, decide_eq_true_iff]; exact _root_.Std.le_trans)
        (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_iff]; exact _root_.Std.le_total) _
    have nd : (extra d).Nodup := List.nodup_mergeSort.mpr (RDF.distinct_nodup d)
    exact (le.and nd).imp fun h => _root_.Std.lt_of_le_of_ne (of_decide_eq_true h.1) h.2

/-- Both source adapters can be instantiated with concrete statements.
Any permissible sort of those records suffices for Finish. -/
theorem records_witness (qs : List Raw) (ids : List (List U32))
    (fits : ∀ ds ∈ ids, ds.length ≤ Usize.max) (inferred : List Raw) :
    ∃ xs ys : List Statement, xs.map row = Grouped.attach qs ids ∧
      RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) ys := by
  have wrap (ds : List (List U32)) (cap : ∀ d ∈ ds, d.length ≤ Usize.max) :
      ∃ vs : List (alloc.vec.Vec U32), vs.map alloc.vec.Vec.val = ds := by
    induction ds with
    | nil => exact ⟨[], rfl⟩
    | cons d ds ih =>
      obtain ⟨vs,eq⟩ := ih (fun x hx => cap x (by simp [hx]))
      exact ⟨alloc.vec.Vec.from d (cap d List.mem_cons_self) :: vs, by simp [eq]⟩
  obtain ⟨vs,eq⟩ := wrap ids fits
  let xs := (qs.zip vs).map fun x => Statement.mk x.1 true x.2
  let key := fun s : Statement => s.quad.val.map UScalar.val
  obtain ⟨ys, moves⟩ := RowTransfer.Source.possible key (records xs inferred)
  refine ⟨xs, ys, ?_, key, ?_, moves⟩
  · rw [Grouped.attach, ← eq, List.zip_map_right, List.map_map]
    simp only [List.map_map]
    rfl
  · intro s
    simp [compile_rows.statement_key, key]

end Lifecycle
