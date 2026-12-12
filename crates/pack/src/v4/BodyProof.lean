import Lean.Util.CollectAxioms
import Lean.Elab.Command
import PackWireRust
import crates.pack.src.v4.body

open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas

namespace PackBody.Source

abbrev Quad := Aeneas.Std.Array U32 4#usize
abbrev Logical := Fields U8 U32 U64 Quad
abbrev Encoding := PackBody.Format U8 U32 U64 Quad

def fields (f : body.Fields) : Logical :=
  ⟨f.offsets.val, f.strings.val, f.quads.val, f.bitmap.val, f.spo.val, f.pos.val,
   f.osp.val, f.source_offsets.val, f.source_ids.val, f.metadata.val⟩

def decoded (f : body.Decoded) : Logical :=
  ⟨f.offsets.val, f.strings.val, f.quads.val, f.bitmap.val, f.spo.val, f.pos.val,
   f.osp.val, f.source_offsets.val, f.source_ids.val, f.metadata.val⟩

variable {W R E : Type} {fmt : Encoding}

/-- The destination can hold this packet. Only writes that fit the planned
    buffer need to succeed. 'out' observes already written bytes. -/
structure Writes (api : body.Writer W) (fmt : Encoding) (out : W → List U8)
    (packet : List U8) : Prop where
  number : ∀ w (x : Usize) tail, out w ++ (fmt.count x.val ++ tail) = packet →
    api.number w x ⦃ z => out z ++ tail = packet ⦄
  offsets : ∀ w (x : Slice U64) tail, out w ++ (fmt.offsets x.val ++ tail) = packet →
    api.offsets w x ⦃ z => out z ++ tail = packet ⦄
  bytes : ∀ w (x : Slice U8) tail, out w ++ (x.val ++ tail) = packet →
    api.bytes w x ⦃ z => out z ++ tail = packet ⦄
  ids : ∀ w (x : Slice U32) tail, out w ++ (fmt.ids x.val ++ tail) = packet →
    api.ids w x ⦃ z => out z ++ tail = packet ⦄
  quads : ∀ w (x : Slice Quad) tail, out w ++ (fmt.quads x.val ++ tail) = packet →
    api.quads w x ⦃ z => out z ++ tail = packet ⦄

set_option maxHeartbeats 1000000 in
theorem encode_correct {api : body.Writer W} {out : W → List U8}
    (f : body.Fields) (w : W) (empty : out w = []) (nonempty : 0 < f.offsets.val.length)
    (law : Writes api fmt out (encode fmt (fields f))) :
    body.encode api w f ⦃ z => out z = encode fmt (fields f) ⦄ := by
  have start : out w ++ encode fmt (fields f) = encode fmt (fields f) := by rw [empty, List.nil_append]
  conv_lhs at start => simp only [encode, prefixBytes, counts, dataBytes, fields, List.append_assoc]
  unfold body.encode
  step as ⟨n, size⟩
  have len : f.offsets.val.length - 1 = n.val := by scalar_tac
  rw [len] at start
  apply Aeneas.Std.WP.spec_bind (law.number w n _ start)
  intro w1 h1
  apply Aeneas.Std.WP.spec_bind (law.number w1 (Slice.len f.quads) _ h1)
  intro w2 h2
  apply Aeneas.Std.WP.spec_bind (law.number w2 (Slice.len f.source_ids) _ h2)
  intro w3 h3
  apply Aeneas.Std.WP.spec_bind (law.number w3 (Slice.len f.strings) _ h3)
  intro w4 h4
  apply Aeneas.Std.WP.spec_bind (law.number w4 (Slice.len f.metadata) _ h4)
  intro w5 h5
  apply Aeneas.Std.WP.spec_bind (law.offsets w5 f.offsets _ h5)
  intro w6 h6
  apply Aeneas.Std.WP.spec_bind (law.bytes w6 f.strings _ h6)
  intro w7 h7
  apply Aeneas.Std.WP.spec_bind (law.quads w7 f.quads _ h7)
  intro w8 h8
  apply Aeneas.Std.WP.spec_bind (law.bytes w8 f.bitmap _ h8)
  intro w9 h9
  apply Aeneas.Std.WP.spec_bind (law.ids w9 f.spo _ h9)
  intro w10 h10
  apply Aeneas.Std.WP.spec_bind (law.ids w10 f.pos _ h10)
  intro w11 h11
  apply Aeneas.Std.WP.spec_bind (law.ids w11 f.osp _ h11)
  intro w12 h12
  apply Aeneas.Std.WP.spec_bind (law.offsets w12 f.source_offsets _ h12)
  intro w13 h13
  apply Aeneas.Std.WP.spec_bind (law.ids w13 f.source_ids _ h13)
  intro w14 h14
  simpa only [List.append_nil] using
    (law.bytes w14 f.metadata [] (by simpa only [List.append_nil] using h14))

/-- One primitive consumes exactly the requested little-endian block.
    The gate is specified separately, before any payload allocation. -/
structure Reads (api : body.Reader R E) (fmt : Encoding) (rest : R → List U8) : Prop where
  number : ∀ r n tail, n ≤ Usize.max → rest r = fmt.count n ++ tail →
    api.number r ⦃ p => ∃ v, p.1 = .Ok v ∧ v.val = n ∧ rest p.2 = tail ⦄
  offsets : ∀ r (n : Usize) (xs : List U64) tail,
    n.val = xs.length → rest r = fmt.offsets xs ++ tail →
    api.offsets r n ⦃ p => ∃ v, p.1 = .Ok v ∧ v.val = xs ∧ rest p.2 = tail ⦄
  bytes : ∀ r (n : Usize) (xs : List U8) tail,
    n.val = xs.length → rest r = xs ++ tail →
    api.bytes r n ⦃ p => ∃ v, p.1 = .Ok v ∧ v.val = xs ∧ rest p.2 = tail ⦄
  ids : ∀ r (n : Usize) (xs : List U32) tail,
    n.val = xs.length → rest r = fmt.ids xs ++ tail →
    api.ids r n ⦃ p => ∃ v, p.1 = .Ok v ∧ v.val = xs ∧ rest p.2 = tail ⦄
  quads : ∀ r (n : Usize) (xs : List Quad) tail,
    n.val = xs.length → rest r = fmt.quads xs ++ tail →
    api.quads r n ⦃ p => ∃ v, p.1 = .Ok v ∧ v.val = xs ∧ rest p.2 = tail ⦄

def fits (f : Logical) : Prop :=
  f.offsets.length ≤ Usize.max ∧ f.quads.length + 1 ≤ Usize.max ∧
  f.sourceIds.length ≤ Usize.max ∧ f.strings.length ≤ Usize.max ∧ f.metadata.length ≤ Usize.max

local macro "consume" spec:term:max r:ident v:ident eq:ident tail:ident : tactic => `(tactic|
  (apply Aeneas.Std.WP.spec_bind $spec
   rintro ⟨ans, $r⟩ ⟨$v, same, $eq, $tail⟩
   change ans = .Ok $v at same
   subst ans
   simp [core.result.Result.Insts.CoreOpsTry.branch] at $tail ⊢))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem decode_correct {api : body.Reader R E} {rest : R → List U8}
    (law : Reads api fmt rest) (f : Logical) (input : R) (gate : core.result.Result Unit E)
    (checked : ∀ (r : R) (t q s l m : Usize), rest r = dataBytes fmt f →
      t.val = f.offsets.length - 1 → q.val = f.quads.length → s.val = f.sourceIds.length →
      l.val = f.strings.length → m.val = f.metadata.length → api.check r t q s l m ⦃ u => u = gate ⦄)
    (shape : valid f) (capacity : fits f) (start : rest input = encode fmt f) :
    body.decode api input ⦃ p => match gate with
      | .Ok _ => ∃ v, p.1 = .Ok v ∧ decoded v = f ∧ rest p.2 = []
      | .Err e => p.1 = .Err e ∧ rest p.2 = dataBytes fmt f ⦄ := by
  rcases capacity with ⟨toff, quads, sources, strings, metaLen⟩
  rcases shape with ⟨positive, bitmap, spo, pos, osp, sourceOffsets⟩
  simp only [encode, prefixBytes, counts, List.append_assoc] at start
  unfold body.decode
  consume (law.number input (f.offsets.length - 1) _ (by omega) start) r1 t ht h1
  consume (law.number r1 f.quads.length _ (by omega) h1) r2 q hq h2
  consume (law.number r2 f.sourceIds.length _ sources h2) r3 s hs h3
  consume (law.number r3 f.strings.length _ strings h3) r4 l hl h4
  consume (law.number r4 f.metadata.length _ metaLen h4) r5 m hm h5
  apply Aeneas.Std.WP.spec_bind (checked r5 t q s l m h5 ht hq hs hl hm)
  intro checkResult eq
  subst checkResult
  cases gate
  case Err e =>
    simp [h5,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp
  simp only [dataBytes, List.append_assoc] at h5
  step as ⟨nt, ntEq⟩
  consume (law.offsets r5 nt f.offsets _ (by scalar_tac) h5) r6 v6 e6 h6
  consume (law.bytes r6 l f.strings _ (by scalar_tac) h6) r7 v7 e7 h7
  consume (law.quads r7 q f.quads _ (by scalar_tac) h7) r8 v8 e8 h8
  step as ⟨nb, nbEq⟩
  simp only [Nat.ceilDiv_eq_add_pred_div] at nbEq
  consume (law.bytes r8 nb f.bitmap _ (by scalar_tac) h8) r9 v9 e9 h9
  consume (law.ids r9 q f.spo _ (by scalar_tac) h9) r10 v10 e10 h10
  consume (law.ids r10 q f.pos _ (by scalar_tac) h10) r11 v11 e11 h11
  consume (law.ids r11 q f.osp _ (by scalar_tac) h11) r12 v12 e12 h12
  step as ⟨nq, nqEq⟩
  consume (law.offsets r12 nq f.sourceOffsets _ (by scalar_tac) h12) r13 v13 e13 h13
  consume (law.ids r13 s f.sourceIds _ (by scalar_tac) h13) r14 v14 e14 h14
  have last : rest r14 = f.metadata ++ [] := by simpa using h14
  consume (law.bytes r14 m f.metadata _ (by scalar_tac) last) r15 v15 e15 h15

  simp [decoded, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, h15]

def little (width n : Nat) : List U8 :=
  (List.range width).map (fun i => ⟨BitVec.ofNat 8 (n / 256 ^ i)⟩)

def v4Format : Encoding where
  count := little 8
  ids := List.flatMap (fun x => little 4 x.val)
  offsets := List.flatMap (fun x => little 8 x.val)
  quads := List.flatMap (fun row => row.val.flatMap (fun x => little 4 x.val))

/-- Feeding the actual writer's bytes into the actual reader recovers all
    fields and exhausts the body, given storage capacity and the P4 gate. -/
theorem roundtrip {writer : body.Writer W} {out : W → List U8}
    {reader : body.Reader R E} {rest : R → List U8}
    (f : body.Fields) (w : W) (empty : out w = [])
    (shape : valid (fields f)) (capacity : fits (fields f))
    (writeLaw : Writes writer v4Format out (encode v4Format (fields f)))
    (readLaw : Reads reader v4Format rest)
    (checked : ∀ (r : R) (t q s l m : Usize), rest r = dataBytes v4Format (fields f) →
      t.val = f.offsets.val.length - 1 → q.val = f.quads.val.length →
      s.val = f.source_ids.val.length → l.val = f.strings.val.length →
      m.val = f.metadata.val.length → reader.check r t q s l m ⦃ u => u = .Ok () ⦄) :
    body.encode writer w f ⦃ z => ∀ input, rest input = out z →
      body.decode reader input ⦃ p => ∃ v, p.1 = .Ok v ∧ decoded v = fields f ∧ rest p.2 = [] ⦄ ⦄ := by
  apply Aeneas.Std.WP.spec_mono (encode_correct f w empty shape.1 writeLaw)
  intro z written input supplied
  exact decode_correct readLaw (fields f) input (.Ok ()) checked shape capacity (supplied.trans written)

open Lean in
run_cmd do
  for n in [``encode_correct, ``decode_correct, ``roundtrip] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end PackBody.Source
