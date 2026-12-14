import crates.compiler.src.v4_materialize.RdfCodecProof
import crates.compiler.src.v4_materialize.RdfSaturationProof
import src.engine.RoutesProof
import src.engine.LifecycleProof
import crates.pack.src.v4.RdfCompactProof
import src.engine.IsolationProof
import crates.pack.src.v4.FrameProof
import src.query.RequestProof
import src.shacl.report

/-! Composition at the Engine boundary. Rust entry syntax and the Aeneas
postconditions are separate conjuncts. The evaluator, I/O callbacks and
unextracted adapters remain explicit parameters. -/
open Aeneas Aeneas.Std ontokiln.engine ontokiln.query ontokiln_pack.v4
open scoped Aeneas

namespace Api

variable {P O E S F B C D T A Q : Type}

open Publication.Source in
theorem build {gate : publication.Reader O P E} {mark : P → Bool} {init : P → O} {err : E}
    (law : Adapter gate mark init err) (input : core.result.Result (P × S) E) :
    (extracted.prepare = true ∧ extracted.materialize = true) ∧
    publication.built gate input ⦃ out => ∀ o stats, out = .Ok (o, stats) ↔
      ∃ pack, input = .Ok (pack, stats) ∧ mark pack = true ∧ init pack = o ⦄ := by
  refine ⟨build_path, Aeneas.Std.WP.spec_mono (built_correct law input) ?_⟩
  intro out h o stats
  cases input with
  | Err e => cases out <;> simp [result] at h ⊢
  | Ok pair =>
    rcases pair with ⟨p,s⟩
    cases hp : mark p <;> cases out <;>
      simp [result, Publication.expected, hp, Except.map] at h ⊢
    subst_vars
    simp [eq_comm, and_comm]

/- The frame contains exactly the output bytes of the body writer.
The sink may fail even after installation on a directory sync error. -/
open PackBody PackBody.Source in
theorem save_pack {W : Type} {writer : body.Writer W} {bytes : W → List U8}
    {sink : frame.Sink F E} {see : F → S} {action : PackFrame.Action U8 S E}
    (law : PackFrame.Source.SinkLaw sink see action) (temp : F)
    (f : body.Fields) (w : W) (empty : bytes w = []) (nonempty : 0 < f.offsets.val.length)
    (write : Writes writer v4Format bytes (encode v4Format (fields f))) :
    extracted.save = true ∧ body.encode writer w f ⦃ out =>
      ∀ payload : Slice U8, payload.val = bytes out →
        frame.publish sink temp payload ⦃ result =>
          (PackFrame.Source.result result.1, see result.2) =
            PackFrame.execute action (see temp)
              (PackFrame.protocol (encode v4Format (fields f))) ⦄ ⦄ := by
  refine ⟨save_path, ?_⟩
  apply Aeneas.Std.WP.spec_mono (encode_correct f w empty nonempty write)
  intro out encoded payload same
  rw [← encoded, ← same]
  exact PackFrame.Source.publish_correct law temp payload

/- If verification succeeds the only admissible body is the checked
payload. Publication additionally requires a successful decode and marker. -/
open Publication.Source in
theorem load_pack {codec : frame.Codec C} {spec : PackFrame.Codec U8}
    {gate : publication.Reader O P E} {mark : P → Bool} {init : P → O} {err : E}
    (law : PackFrame.Source.CodecLaw codec spec) (adapter : Adapter gate mark init err)
    (decode : List U8 → core.result.Result P E) (bytes : Slice U8) :
    extracted.load = true ∧ frame.verify codec bytes ⦃ checked =>
      PackFrame.Source.outcome checked = PackFrame.read spec bytes.val ∧
      ∀ body, PackFrame.Source.outcome checked = .body body →
        publication.publish gate (decode body) ⦃ out => ∀ o, result out = .ok o ↔
          ∃ p, result (decode body) = .ok p ∧ mark p = true ∧ init p = o ⦄ ⦄ := by
  refine ⟨load_path, Aeneas.Std.WP.spec_mono (PackFrame.Source.verify_correct law bytes) ?_⟩
  intro checked h
  refine ⟨h, ?_⟩
  intro body _
  apply Aeneas.Std.WP.spec_mono (publish_correct adapter (decode body))
  intro out eq o
  rw [eq, Publication.publishes_iff]

/-- Local token checking and parsing precede the kind/dataset gate. The
callback stands for the external SELECT/ASK evaluator for the supplied view. -/
theorem query {V : Type} (kind : request.Kind) (dataset : Bool) (view : V)
    (evaluate : V → Except E D) (invalid : E) :
    (extracted.query = true ∧ extracted.dataset = true) ∧
    request.accepted .Public kind dataset ⦃ allowed =>
      ∀ answer, (if allowed then evaluate view else .error invalid) = .ok answer ↔
        dataset = false ∧ (kind = .Select ∨ kind = .Ask) ∧ evaluate view = .ok answer ⦄ := by
  refine ⟨query_path, ?_⟩
  cases kind <;> cases dataset <;> simp [request.accepted]

/-- The bound request retains the selected view and starts without an overlay.
The syntax checks cover the wrapper, request construction and dispatch. The
adapter law relates this particular request to its independent plan. -/
theorem query_bound {V K : Type} (view : V) (execute : request.Execution A Q K C D E)
    (bound : V → List F → A) (plan : V → List F → Request.Plan Q K C D E)
    (ops : Request.Source.Operations execute (bound view []) (plan view [])) :
    (extracted.query = true ∧ extracted.derived = true ∧ extracted.dataset = true) ∧
    request.run execute (bound view []) = .ok (Request.Source.embed (Request.run (plan view []))) :=
  ⟨⟨query_path.1, derived_path⟩, Request.Source.run_correct ops⟩

/-- Every family of plans admits a concrete adapter satisfying the law above,
including failures. This witnesses consistency, not the external evaluator. -/
theorem bound_operations_witness {V K : Type} (plan : V → List F → Request.Plan Q K C D E)
    (view : V) :
    ∃ execute : request.Execution Unit Q K C D E,
      Request.Source.Operations execute () (plan view []) := by
  let p := plan view []
  let execute : request.Execution Unit Q K C D E := {
    prepare := fun _ => .ok (Request.Source.embed p.prepare)
    has_bindings := fun _ => .ok p.hasBindings
    select := fun q => .ok (p.select q)
    expose := fun _ q => .ok (Request.Source.embed (p.expose q))
    terms := fun _ => .ok (Request.Source.embed p.terms)
    execute := fun _ q b => .ok (Request.Source.embed (p.execute q b))
    restrict := fun d c => .ok (Request.Source.embed (p.restrict d c)) }
  exact ⟨execute, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Exactly one request-local chain, starting with no overlay. Failed
chains propagate their error. Only a successful chain reaches the final plan. -/
theorem query_with_derived {K : Type} {pass : isolation.Pass B T F E}
    {state : B → S} {step : Isolation.Action T F S E}
    (law : Isolation.Source.PassLaw pass state step) (queries : Slice T) (b : B)
    (fits : Isolation.Source.Fits step (state b) [] queries.val)
    (execute : request.Execution A Q K C D E) (bound : List F → A)
    (plan : List F → Request.Plan Q K C D E)
    (ops : ∀ overlay, Request.Source.Operations execute (bound overlay) (plan overlay)) :
    (extracted.derived = true ∧ extracted.dataset = true) ∧
    isolation.derive pass queries b ⦃ r =>
      (match Isolation.Source.contents r with
       | .error e => Aeneas.Std.Result.ok (core.result.Result.Err e)
       | .ok overlay => request.run execute (bound overlay)) =
        .ok (Request.Source.embed ((Isolation.chain step (state b) [] queries.val).bind
          (fun overlay => Request.run (plan overlay)))) ⦄ := by
  refine ⟨derived_path, Aeneas.Std.WP.spec_mono
    (Isolation.Source.derive_correct law queries b fits) ?_⟩
  intro r h
  rw [h]
  cases Isolation.chain step (state b) [] queries.val with
  | error e => rfl
  | ok overlay => exact Request.Source.run_correct (ops overlay)


open PackBody PackBody.Source ontokiln.engine.publication ontokiln_compiler.v4_materialize

/-- A fixed request, including its view, all callback decisions, and
initial per-request state. The evaluator need only be extensional on the
logical snapshot for this comparison. Random choices must be coupled.
The result includes errors, not just successful rows. -/
structure ReadPlan (T F S Q B C D R E : Type) [BEq R] where
  localQuery : Logical → Except E D
  initial : Logical → S
  step : Logical → Isolation.Action T F S E
  assets : List T
  finalQuery : Logical → List F → Request.Plan Q B C D E
  groups : Logical → Except E (List (ShaclReport.Group T))
  visit : Logical → ShaclReport.Visit T S R E
  check : Logical → S → Except E Unit
  key : R → _root_.String

def answers {R : Type} [BEq R] (plan : ReadPlan T F S Q B C D R E) (l : Logical) :=
  (plan.localQuery l,
   (Isolation.chain (plan.step l) (plan.initial l) [] plan.assets).bind
     (fun overlay => Request.run (plan.finalQuery l overlay)),
   (plan.groups l).bind
     (ShaclReport.expected plan.key (plan.visit l) (plan.check l) (plan.initial l)))

/-- Apply to the Saved postcondition returned by Lifecycle.trusted_build.
The SCM assumption relates bytes only. No second saturation or assumption
of closure on the consumer side. The two Engines may have different caches. -/
theorem save_load_answers {p k seed f} (saved : Lifecycle.Saved p k seed f)
    {X : Type} [BEq X] (plan : ReadPlan T F S Q B C D X E) :
  ∀ {W R E P O S : Type} {writer : body.Writer W} {out : W → List U8}
    {reader : body.Reader R E} {rest : R → List U8}
    {gate : Reader O P E} {marked : P → Bool} {init : P → O} {err : E}
    (restore : Logical → P) (observe : O → Logical) (stats : S) (w : W),
    Publication.Source.Adapter gate marked init err →
    (∀ x, observe (init (restore x)) = x) →
    marked (restore (fields f)) = true →
    out w = [] → valid (fields f) → fits (fields f) →
    Writes writer v4Format out (encode v4Format (fields f)) → Reads reader v4Format rest →
    (∀ (r : R) (t q s l m : Usize), rest r = dataBytes v4Format (fields f) →
      t.val = f.offsets.val.length - 1 → q.val = f.quads.val.length →
      s.val = f.source_ids.val.length → l.val = f.strings.val.length →
      m.val = f.metadata.val.length → reader.check r t q s l m ⦃ u => u = .Ok () ⦄) →
    built gate (.Ok (restore (fields f), stats)) ⦃ b =>
      ∃ original, b = .Ok (original, stats) ∧ observe original = fields f ∧
      body.encode writer w f ⦃ z => ∀ input, rest input = out z →
        body.decode reader input ⦃ d => ∃ v, d.1 = .Ok v ∧ rest d.2 = [] ∧
          publish gate (.Ok (restore (decoded v))) ⦃ a =>
            ∃ loaded, a = .Ok loaded ∧ observe loaded = observe original ∧
              RuleSaturation.Least p k seed (observe loaded).quads ∧
              answers plan (observe loaded) = answers plan (observe original) ⦄ ⦄ ⦄ ⦄ := by
  intro W R E' P O S' writer out reader rest gate marked init err
    restore observe stats w adapter view flag empty valid fits write read checked
  apply Aeneas.Std.WP.spec_mono
    (saved restore observe stats w adapter view flag empty valid fits write read checked)
  rintro b ⟨original, builtOk, originalFields, encoded⟩
  refine ⟨original, builtOk, originalFields, Aeneas.Std.WP.spec_mono encoded ?_⟩
  intro z next input identical
  apply Aeneas.Std.WP.spec_mono (next input identical)
  rintro d ⟨v, decodedOk, exhausted, published⟩
  refine ⟨v, decodedOk, exhausted, Aeneas.Std.WP.spec_mono published ?_⟩
  rintro a ⟨loaded, loadedOk, same, least⟩
  exact ⟨loaded, loadedOk, same, least, congrArg (answers plan) same⟩

/-- Interpret the delivered rows against RDF consequence, using the
program correspondence returned by the lowering proof. Only the answer
stability part is parametric in the read plan. -/
theorem rdf_save_load {p f} (v : RdfRefinement.Vocabulary)
    (qs : List RDF.Quad) (rs : List RDF.Datalog.Rule)
    (ok : RDF.Datalog.valid rs)
    (cover : ∀ t, some t ∈ RDF.Datalog.domain qs rs → t ∈ v.terms)
    (hc : RdfRefinement.Compiled v.code rs p)
    (saved : Lifecycle.Saved p v.tags (qs.map (RdfRefinement.encode v.code)) f)
    {X : Type} [BEq X] (plan : ReadPlan T F S Q B C D X E) :
  ∀ {W R E P O S : Type} {writer : body.Writer W} {out : W → List U8}
    {reader : body.Reader R E} {rest : R → List U8}
    {gate : Reader O P E} {marked : P → Bool} {init : P → O} {err : E}
    (restore : Logical → P) (observe : O → Logical) (stats : S) (w : W),
    Publication.Source.Adapter gate marked init err →
    (∀ x, observe (init (restore x)) = x) →
    marked (restore (fields f)) = true →
    out w = [] → valid (fields f) → fits (fields f) →
    Writes writer v4Format out (encode v4Format (fields f)) → Reads reader v4Format rest →
    (∀ (r : R) (t q s l m : Usize), rest r = dataBytes v4Format (fields f) →
      t.val = f.offsets.val.length - 1 → q.val = f.quads.val.length →
      s.val = f.source_ids.val.length → l.val = f.strings.val.length →
      m.val = f.metadata.val.length → reader.check r t q s l m ⦃ u => u = .Ok () ⦄) →
    built gate (.Ok (restore (fields f), stats)) ⦃ b =>
      ∃ original, b = .Ok (original, stats) ∧ observe original = fields f ∧
      body.encode writer w f ⦃ z => ∀ input, rest input = out z →
        body.decode reader input ⦃ d => ∃ value, d.1 = .Ok value ∧ rest d.2 = [] ∧
          publish gate (.Ok (restore (decoded value))) ⦃ a =>
            ∃ loaded, a = .Ok loaded ∧ observe loaded = observe original ∧
              (∀ row, row ∈ (observe loaded).quads ↔ ∃ q,
                RDF.Datalog.consequence qs rs q ∧ RdfRefinement.encode v.code q = row) ∧
              answers plan (observe loaded) = answers plan (observe original) ⦄ ⦄ ⦄ ⦄ := by
  intro W R E' P O S' writer out reader rest gate marked init err
    restore observe stats w adapter view flag empty valid fits write read checked
  apply Aeneas.Std.WP.spec_mono
    (save_load_answers saved plan restore observe stats w adapter view flag empty valid fits write read checked)
  rintro b ⟨original, builtOk, originalFields, encoded⟩
  refine ⟨original, builtOk, originalFields, Aeneas.Std.WP.spec_mono encoded ?_⟩
  intro z next input identical
  apply Aeneas.Std.WP.spec_mono (next input identical)
  rintro d ⟨value, decodedOk, exhausted, published⟩
  refine ⟨value, decodedOk, exhausted, Aeneas.Std.WP.spec_mono published ?_⟩
  rintro a ⟨loaded, loadedOk, same, least, answersEq⟩
  exact ⟨loaded, loadedOk, same,
    RdfRefinement.least_exact (v.codec _ cover) ok hc (fun _ => Iff.rfl) least, answersEq⟩

/-- The four adapter copies needed by bitmap_delivery, expressed on
the actual logical fields carried through Engine publication. -/
def attached (c : CompileRows.Source.Output) (bytes : List U8) (f : Logical) : Prop :=
  RDF.Image.Attached c bytes (f.quads.map (·.val)) f.bitmap
    (f.sourceOffsets.map UScalar.val) f.sourceIds

/-- Apply with the columns from compact_image and bytes from bitmap.build.
Both Engines can use the same bitmap_delivery continuation. No ordering
or provenance premise is needed on the loaded Engine. -/
theorem saved_columns {p k seed f} (saved : Lifecycle.Saved p k seed f)
    {c : CompileRows.Source.Output} {bytes : List U8}
    (copy : attached c bytes (fields f)) :
  ∀ {W R E P O S : Type} {writer : body.Writer W} {out : W → List U8}
    {reader : body.Reader R E} {rest : R → List U8}
    {gate : Reader O P E} {marked : P → Bool} {init : P → O} {err : E}
    (restore : Logical → P) (observe : O → Logical) (stats : S) (w : W),
    Publication.Source.Adapter gate marked init err →
    (∀ x, observe (init (restore x)) = x) →
    marked (restore (fields f)) = true →
    out w = [] → valid (fields f) → fits (fields f) →
    Writes writer v4Format out (encode v4Format (fields f)) → Reads reader v4Format rest →
    (∀ (r : R) (t q s l m : Usize), rest r = dataBytes v4Format (fields f) →
      t.val = f.offsets.val.length - 1 → q.val = f.quads.val.length →
      s.val = f.source_ids.val.length → l.val = f.strings.val.length →
      m.val = f.metadata.val.length → reader.check r t q s l m ⦃ u => u = .Ok () ⦄) →
    built gate (.Ok (restore (fields f), stats)) ⦃ b =>
      ∃ original, b = .Ok (original, stats) ∧ attached c bytes (observe original) ∧
      body.encode writer w f ⦃ z => ∀ input, rest input = out z →
        body.decode reader input ⦃ d => ∃ v, d.1 = .Ok v ∧ rest d.2 = [] ∧
          publish gate (.Ok (restore (decoded v))) ⦃ a =>
            ∃ loaded, a = .Ok loaded ∧ observe loaded = observe original ∧
              attached c bytes (observe loaded) ∧
              RuleSaturation.Least p k seed (observe loaded).quads ⦄ ⦄ ⦄ ⦄ := by
  intro W R E' P O S' writer out reader rest gate marked init err
    restore observe stats w adapter view flag empty valid fits write read checked
  apply Aeneas.Std.WP.spec_mono
    (saved restore observe stats w adapter view flag empty valid fits write read checked)
  rintro b ⟨original, builtOk, originalFields, encoded⟩
  have orig : attached c bytes (observe original) := originalFields.symm ▸ copy
  refine ⟨original, builtOk, orig, Aeneas.Std.WP.spec_mono encoded ?_⟩
  intro z next input identical
  apply Aeneas.Std.WP.spec_mono (next input identical)
  rintro d ⟨v, decodedOk, exhausted, published⟩
  refine ⟨v, decodedOk, exhausted, Aeneas.Std.WP.spec_mono published ?_⟩
  rintro a ⟨loaded, loadedOk, same, least⟩
  exact ⟨loaded, loadedOk, same, same.symm ▸ orig, least⟩

end Api
