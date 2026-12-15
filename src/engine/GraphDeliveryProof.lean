import src.engine.RdfIdentityProof
import crates.reasoner.src.v4.GraphProof

/-! E1 / Q4. The same materialization and the same decoded dictionary
supply default and named scans on either side of the original wire image.
Acceptance of the indexes is required at use. The algebra observes whole
streams, without a claim about an external SPARQL execution plan. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open RDF.Image RDF.Identity PackMatching PackMatching.Source PackBody.Source
open DatasetRoute.Graph
namespace Lifecycle

def GraphObserved (parse : String → RDF.Term) (tab : Tables) (input : List RDF.Occurrence)
    (closed : List RDF.Quad) (pack : PackV4) : Prop :=
  Named parse tab input closed pack ∧ Observed (tables parse pack) input closed pack ∧
  ∀ v, matching.PackV4.index_integrity pack = .ok .Valid →
    scanData pack v (tables parse pack) ⦃ seen =>
      Equivalent seen (RDF.Algebra.data (input.map Prod.snd) closed (RdfRows.view (decodeView v))) ⦄

theorem graph_queries {parse tab input closed pack}
    (cover : Covers tab (snapshot input closed))
    (named : Named parse tab input closed pack)
    (obs : Observed (tables parse pack) input closed pack) :
    GraphObserved parse tab input closed pack := by
  refine ⟨named, obs, fun v accepted => mixed_after_acceptance pack v _ _ _ accepted ?_ obs.1.1⟩
  rw [(agrees_iff _ _).mp named.1]
  exact cover

/-- Preserve the actual reader result and publication witness while
deriving a further observation for that result. -/
theorem handoff_map_eq {ps k seed f pack} {obs more : PackV4 → Prop}
    (orig : Handoff ps k seed f pack obs) (imply : ∀ p, p = pack → obs p → more p) :
    Handoff ps k seed f pack more := by
  intro W R E P O S writer out reader rest gate marked init err
    restore observe stats w adapter view flag empty valid fits write read checked
  apply Aeneas.Std.WP.spec_mono
    (orig restore observe stats w adapter view flag empty valid fits write read checked)
  rintro b ⟨engine, builtOk, fieldsOk, encoded⟩
  refine ⟨engine, builtOk, fieldsOk, Aeneas.Std.WP.spec_mono encoded ?_⟩
  intro z next input same
  apply Aeneas.Std.WP.spec_mono (next input same)
  rintro d ⟨v, success, exhausted, eq, reopened⟩
  refine ⟨v, success, exhausted, eq, Aeneas.Std.WP.spec_mono reopened ?_⟩
  rintro p ⟨copy, seen, pub⟩
  exact ⟨copy, imply p copy seen, pub⟩

theorem handoff_map {ps k seed f pack} {obs more : PackV4 → Prop}
    (orig : Handoff ps k seed f pack obs) (imply : ∀ p, obs p → more p) :
    Handoff ps k seed f pack more := by
  exact @handoff_map_eq ps k seed f pack obs more (@orig) (fun p _ => imply p)

def GraphShipment (ps : List ontokiln_compiler.v4_materialize.Program) (k : Slice U8)
    (seed : List PackBody.Source.Quad) (tab : Tables) (input : List RDF.Occurrence)
    (closed : List RDF.Quad) (c : compile_rows.Columns) : Prop :=
  ∀ (spell : RDF.Term → String) (parse : String → RDF.Term)
    (_back : ∀ t ∈ tab.terms, parse (spell t) = t)
    (terms : Vec String) (metadata : Metadata)
    (_words : terms.val = tab.terms.map spell)
    (_docs : metadata.documents.val.map Document.document_id = tab.documents)
    (fits : TextFits terms.val) (json : List U8 → Option Metadata)
    (data : Slice U8) (_metaBack : json data.val = some metadata),
    bitmap.build c.flags.slice ⦃ bytes => ∀ s pos o,
      PackV4.assemble terms ⟨c.quads, bytes, c.offsets, c.ids⟩ s pos o metadata ⦃ pack =>
        GraphObserved parse tab input closed pack ∧
        PackV4.fact_columns pack ⦃ b =>
          let f := sections pack b (termOffsets terms.val fits) (termBytes terms.val fits) data
          Handoff ps k seed f pack fun loaded =>
            GraphObserved parse tab input closed loaded ∧
            ∀ d, decoded d = fields f → readPack json d = some (.ok loaded) ⦄ ⦄ ⦄

theorem graph_delivery {v qs rs ps inferred} (finish : Finish v qs rs ps inferred)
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
      GraphShipment ps v.tags (qs.map (RdfRefinement.encode v.code)) ⟨v.terms, docs⟩ input facts cols ⦄ := by
  apply Aeneas.Std.WP.spec_mono (finish xs origin ops i c moves q f o ids count space)
  rintro cols ⟨facts, built, aligned, shipped⟩
  refine ⟨facts, built, ?_⟩
  intro spell parse back terms metadata words docsOk fits json data metaBack
  apply Aeneas.Std.WP.spec_mono
    (ship_named cols aligned shipped spell parse back terms metadata words docsOk fits json data metaBack)
  intro bytes assemble s pos o
  apply Aeneas.Std.WP.spec_mono (assemble s pos o)
  rintro p ⟨named, obs, save⟩
  refine ⟨graph_queries aligned.1 named obs, Aeneas.Std.WP.spec_mono save ?_⟩
  intro b hand
  refine @handoff_map ps v.tags _ _ p _ _ (@hand) ?_
  rintro loaded ⟨n, seen, read⟩
  exact ⟨graph_queries aligned.1 n seen, read⟩

end Lifecycle
