import crates.reasoner.src.v4.RoutedProof
import src.engine.GraphDeliveryProof
import crates.reasoner.src.v4.CursorProof

/-! E1 / Q4. The original artifact preserves index acceptance. Use this
fact to compare two executions against one independently computed closure.
No query equivalence or acceptance of the reader's indexes is assumed. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open RDF.Image RDF.Identity PackMatching PackMatching.Source PackBody.Source
open RDF.Algebra DatasetRoute.Indexed
namespace Lifecycle

def PairAnswers (parse : String → RDF.Term) (input : List RDF.Occurrence)
    (closed : List RDF.Quad) (original loaded : PackV4) : Prop :=
  matching.PackV4.index_integrity original = .ok .Valid →
  matching.PackV4.index_integrity loaded = .ok .Valid ∧
  ∀ v ps initial cols unique,
    (do let first ← answers original v (tables parse original) ps initial cols unique
        let second ← answers loaded v (tables parse loaded) ps initial cols unique
        .ok (first,second)) ⦃ result =>
        let expected := select (bgp (reference input closed v) ps initial) cols unique
        result.1.Perm expected ∧ result.2.Perm expected ∧ result.1.Perm result.2 ⦄

theorem paired_answers {parse tab input closed original loaded}
    (cover : Covers tab (snapshot input closed))
    (before : GraphObserved parse tab input closed original)
    (after : GraphObserved parse tab input closed loaded)
    (copy : loaded = original) :
    PairAnswers parse input closed original loaded := by
  intro accepted
  have valid : matching.PackV4.index_integrity loaded = .ok .Valid := copy ▸ accepted
  refine ⟨valid, ?_⟩
  intro v ps initial cols unique
  have left : Covers (tables parse original) (snapshot input closed) := by
    rw [(agrees_iff _ _).mp before.1.1]
    exact cover
  have right : Covers (tables parse loaded) (snapshot input closed) := by
    rw [(agrees_iff _ _).mp after.1.1]
    exact cover
  apply Aeneas.Std.WP.spec_bind (answers_exact accepted left before.2.1.1.1 v ps initial cols unique)
  intro first x
  apply Aeneas.Std.WP.spec_bind (answers_exact valid right after.2.1.1.1 v ps initial cols unique)
  intro second y
  rw [Aeneas.Std.WP.spec_ok]
  exact ⟨x,y,x.trans y.symm⟩

/-- A query may receive the same request facts in a different order or
with a different number of copies. Solution multiplicities are still compared. -/
def DynamicAnswers (parse : String → RDF.Term) (input : List RDF.Occurrence)
    (closed : List RDF.Quad) (original loaded : PackV4) : Prop :=
  matching.PackV4.index_integrity original = .ok .Valid →
  matching.PackV4.index_integrity loaded = .ok .Valid ∧
  ∀ v (xs ys : List RDF.Triple), (∀ t, t ∈ xs ↔ t ∈ ys) →
    ∀ ps initial cols unique,
      (do let first ← DatasetRoute.Dynamic.evaluate original (tables parse original) v xs ps initial cols unique
          let second ← DatasetRoute.Dynamic.evaluate loaded (tables parse loaded) v ys ps initial cols unique
          .ok (first,second)) ⦃ result =>
          let d := DatasetRoute.Extra.snapshotData input closed v xs
          let expected := select (bgp d ps initial) cols unique
          result.1.Perm expected ∧ result.2.Perm expected ∧ result.1.Perm result.2 ⦄

theorem dynamic_answers {parse tab input closed original loaded}
    (cover : Covers tab (snapshot input closed))
    (before : GraphObserved parse tab input closed original)
    (after : GraphObserved parse tab input closed loaded)
    (copy : loaded = original) :
    DynamicAnswers parse input closed original loaded := by
  subst loaded
  intro accepted
  refine ⟨accepted, ?_⟩
  intro v xs ys same ps initial cols unique
  have fits : Covers (tables parse original) (snapshot input closed) := by
    rw [(agrees_iff _ _).mp before.1.1]
    exact cover
  have both : (DatasetRoute.Extra.snapshotData input closed v ys).graph.Perm
      (DatasetRoute.Extra.snapshotData input closed v xs).graph := by
    apply (List.perm_ext_iff_of_nodup (RDF.distinct_nodup _) (RDF.distinct_nodup _)).mpr
    intro t
    simp [same]
  apply Aeneas.Std.WP.spec_bind
    (DatasetRoute.Dynamic.evaluate_exact accepted fits before.2.1.1.1 v xs ps initial cols unique)
  intro first a
  apply Aeneas.Std.WP.spec_bind
    (DatasetRoute.Dynamic.evaluate_exact accepted fits after.2.1.1.1 v ys ps initial cols unique)
  intro second b
  rw [Aeneas.Std.WP.spec_ok]
  have b' := b.trans (answers_perm both (.refl _) ps initial cols unique)
  exact ⟨a,b',a.trans b'.symm⟩

abbrev Observation :=
  (String → RDF.Term) → List RDF.Occurrence → List RDF.Quad → PackV4 → PackV4 → Prop

/-- Share the complete publication and readback obligation between the
constant-only and dynamically bound executions. -/
def QueryShipment (observe : Observation) (ps : List ontokiln_compiler.v4_materialize.Program)
    (tags : Slice U8) (seed : List PackBody.Source.Quad) (tab : Tables)
    (input : List RDF.Occurrence) (facts : List RDF.Quad) (cols : compile_rows.Columns) : Prop :=
  ∀ (spell : RDF.Term → String) (parse : String → RDF.Term)
    (_back : ∀ t ∈ tab.terms, parse (spell t) = t)
    (terms : Vec String) (metadata : Metadata)
    (_words : terms.val = tab.terms.map spell)
    (_docs : metadata.documents.val.map Document.document_id = tab.documents)
    (fits : TextFits terms.val) (json : List U8 → Option Metadata)
    (data : Slice U8) (_metaBack : json data.val = some metadata),
    bitmap.build cols.flags.slice ⦃ bytes => ∀ s pos o,
      PackV4.assemble terms ⟨cols.quads, bytes, cols.offsets, cols.ids⟩ s pos o metadata ⦃ pack =>
        GraphObserved parse tab input facts pack ∧
        PackV4.fact_columns pack ⦃ b =>
          let f := sections pack b (termOffsets terms.val fits) (termBytes terms.val fits) data
          Handoff ps tags seed f pack fun loaded =>
            GraphObserved parse tab input facts loaded ∧
            observe parse input facts pack loaded ∧
            ∀ d, decoded d = fields f → readPack json d = some (.ok loaded) ⦄ ⦄ ⦄

private theorem with_queries (observe : Observation)
    (derive : ∀ {parse tab input facts original loaded},
      Covers tab (snapshot input facts) → GraphObserved parse tab input facts original →
      GraphObserved parse tab input facts loaded → loaded = original →
      observe parse input facts original loaded)
    {v qs rs ps inferred} (finish : Finish v qs rs ps inferred)
    {docs input} (xs : List Statement)
    (origin : Sources v docs input qs (xs.map CompileRows.Source.row))
    {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    (ops : CompileRows.Source.Operations adapter items)
    (i : A) (c : compile_rows.Columns)
    (moves : RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) (items i))
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (ids : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    compile_rows.compact adapter i c ⦃ cols => ∃ facts, RDF.Datalog.build qs rs = some facts ∧
      QueryShipment observe ps v.tags (qs.map (RdfRefinement.encode v.code))
        ⟨v.terms, docs⟩ input facts cols ⦄ := by
  apply Aeneas.Std.WP.spec_mono (Aeneas.Std.WP.spec_and
    (finish xs origin ops i c moves q f o ids count space)
    (graph_delivery finish xs origin ops i c moves q f o ids count space))
  rintro cols ⟨⟨facts,built,aligned,_⟩,other,same,shipment⟩
  have identity := Option.some.inj (same.symm.trans built)
  subst other
  refine ⟨facts,built,?_⟩
  intro spell parse back terms metadata words docsOk fits json data metaBack
  apply Aeneas.Std.WP.spec_mono
    (shipment spell parse back terms metadata words docsOk fits json data metaBack)
  intro bytes assemble s pos o
  apply Aeneas.Std.WP.spec_mono (assemble s pos o)
  rintro p ⟨before, save⟩
  refine ⟨before, Aeneas.Std.WP.spec_mono save ?_⟩
  intro b hand
  refine @handoff_map_eq ps v.tags _ _ p _ _ (@hand) ?_
  rintro loaded copy ⟨after, read⟩
  exact ⟨after, derive aligned.1 before after copy, read⟩
/-- Take the actual result of compaction. The saved field image, loaded
Pack, and both query tables belong to that one execution. -/
theorem indexed_delivery {v qs rs ps inferred} (finish : Finish v qs rs ps inferred)
    {docs input} (xs : List Statement)
    (origin : Sources v docs input qs (xs.map CompileRows.Source.row))
    {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    (ops : CompileRows.Source.Operations adapter items)
    (i : A) (c : compile_rows.Columns)
    (moves : RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) (items i))
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (ids : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    compile_rows.compact adapter i c ⦃ cols => ∃ facts, RDF.Datalog.build qs rs = some facts ∧
      let tab : Tables := ⟨v.terms,docs⟩
      ∀ (spell : RDF.Term → String) (parse : String → RDF.Term)
        (_back : ∀ t ∈ tab.terms, parse (spell t) = t)
        (terms : Vec String) (metadata : Metadata)
        (_words : terms.val = tab.terms.map spell)
        (_docs : metadata.documents.val.map Document.document_id = tab.documents)
        (fits : TextFits terms.val) (json : List U8 → Option Metadata)
        (data : Slice U8) (_metaBack : json data.val = some metadata),
        bitmap.build cols.flags.slice ⦃ bytes => ∀ s pos o,
          PackV4.assemble terms ⟨cols.quads, bytes, cols.offsets, cols.ids⟩ s pos o metadata ⦃ pack =>
            GraphObserved parse tab input facts pack ∧
            PackV4.fact_columns pack ⦃ b =>
              let f := sections pack b (termOffsets terms.val fits) (termBytes terms.val fits) data
              Handoff ps v.tags (qs.map (RdfRefinement.encode v.code)) f pack fun loaded =>
                GraphObserved parse tab input facts loaded ∧
                PairAnswers parse input facts pack loaded ∧
                ∀ d, decoded d = fields f → readPack json d = some (.ok loaded) ⦄ ⦄ ⦄ ⦄ := by
  exact with_queries PairAnswers paired_answers finish xs origin ops i c moves q f o ids count space

theorem dynamic_delivery {v qs rs ps inferred} (finish : Finish v qs rs ps inferred)
    {docs input} (xs : List Statement)
    (origin : Sources v docs input qs (xs.map CompileRows.Source.row))
    {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    (ops : CompileRows.Source.Operations adapter items)
    (i : A) (c : compile_rows.Columns)
    (moves : RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) (items i))
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (ids : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    compile_rows.compact adapter i c ⦃ cols => ∃ facts, RDF.Datalog.build qs rs = some facts ∧
      QueryShipment DynamicAnswers ps v.tags (qs.map (RdfRefinement.encode v.code))
        ⟨v.terms, docs⟩ input facts cols ⦄ := by
  exact with_queries DynamicAnswers dynamic_answers finish xs origin ops i c moves q f o ids count space

/-- For both query tables, require a trace of the actual Dataset pulls
for every row used by the dynamic execution, as well as its final answers.
Only the original index check is a premise. -/
def CursorAnswers : Observation := fun parse input facts original loaded =>
  DynamicAnswers parse input facts original loaded ∧
  (matching.PackV4.index_integrity original = .ok .Valid →
    DatasetRoute.Cursor.Traced original (tables parse original) input facts ∧
    DatasetRoute.Cursor.Traced loaded (tables parse loaded) input facts)

theorem cursor_answers {parse tab input closed original loaded}
    (cover : Covers tab (snapshot input closed))
    (before : GraphObserved parse tab input closed original)
    (after : GraphObserved parse tab input closed loaded)
    (copy : loaded = original) :
    CursorAnswers parse input closed original loaded := by
  have answers := dynamic_answers cover before after copy
  refine ⟨answers, fun accepted => ?_⟩
  have left : Covers (tables parse original) (snapshot input closed) := by
    rw [(agrees_iff _ _).mp before.1.1]
    exact cover
  have right : Covers (tables parse loaded) (snapshot input closed) := by
    rw [(agrees_iff _ _).mp after.1.1]
    exact cover
  exact ⟨DatasetRoute.Cursor.traced accepted left before.2.1.1.1,
    DatasetRoute.Cursor.traced (answers accepted).1 right after.2.1.1.1⟩

theorem cursor_delivery {v qs rs ps inferred} (finish : Finish v qs rs ps inferred)
    {docs input} (xs : List Statement)
    (origin : Sources v docs input qs (xs.map CompileRows.Source.row))
    {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    (ops : CompileRows.Source.Operations adapter items)
    (i : A) (c : compile_rows.Columns)
    (moves : RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) (items i))
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (ids : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    compile_rows.compact adapter i c ⦃ cols => ∃ facts, RDF.Datalog.build qs rs = some facts ∧
      QueryShipment CursorAnswers ps v.tags (qs.map (RdfRefinement.encode v.code))
        ⟨v.terms, docs⟩ input facts cols ⦄ := by
  exact with_queries CursorAnswers cursor_answers finish xs origin ops i c moves q f o ids count space

/-- Start with the supplied RDF terms on both sides of the same shipment.
The two set iterators can enumerate the request in different orders. -/
def RoutedAnswers : Observation := fun parse input facts original loaded =>
  CursorAnswers parse input facts original loaded ∧
  (matching.PackV4.index_integrity original = .ok .Valid →
    DatasetRoute.Routed.Connected original (tables parse original) input facts ∧
    DatasetRoute.Routed.Connected loaded (tables parse loaded) input facts)

theorem routed_answers {parse tab input closed original loaded}
    (cover : Covers tab (snapshot input closed))
    (before : GraphObserved parse tab input closed original)
    (after : GraphObserved parse tab input closed loaded)
    (copy : loaded = original) :
    RoutedAnswers parse input closed original loaded := by
  have answers := cursor_answers cover before after copy
  refine ⟨answers, fun accepted => ?_⟩
  have left : Covers (tables parse original) (snapshot input closed) := by
    rw [(agrees_iff _ _).mp before.1.1]
    exact cover
  have right : Covers (tables parse loaded) (snapshot input closed) := by
    rw [(agrees_iff _ _).mp after.1.1]
    exact cover
  exact ⟨DatasetRoute.Routed.connected accepted left before.2.1.1.1,
    DatasetRoute.Routed.connected (answers.1 accepted).1 right after.2.1.1.1⟩

theorem routed_delivery {v qs rs ps inferred} (finish : Finish v qs rs ps inferred)
    {docs input} (xs : List Statement)
    (origin : Sources v docs input qs (xs.map CompileRows.Source.row))
    {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    (ops : CompileRows.Source.Operations adapter items)
    (i : A) (c : compile_rows.Columns)
    (moves : RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) (items i))
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (ids : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    compile_rows.compact adapter i c ⦃ cols => ∃ facts, RDF.Datalog.build qs rs = some facts ∧
      QueryShipment RoutedAnswers ps v.tags (qs.map (RdfRefinement.encode v.code))
        ⟨v.terms, docs⟩ input facts cols ⦄ := by
  exact with_queries RoutedAnswers routed_answers finish xs origin ops i c moves q f o ids count space

end Lifecycle
