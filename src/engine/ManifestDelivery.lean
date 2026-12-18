import src.engine.Reference
import src.engine.publication
import src.artifact.binding
import crates.pack.src.v4.RdfIdentity
import crates.pack.src.v4.body
import crates.pack.src.v4.wire_layout.Spec

/-!
An independent model of one trusted-producer handoff. Start at parsed RDF.
The body layout is related to the shared PackBody contract before considering
a particular rule or query. This is not a proof of the Rust adapters.
-/
namespace RDF.Delivery
open Image Wire

abbrev Fields := PackBody.Fields UInt8 Nat Nat (List Nat)

def format : PackBody.Format UInt8 Nat Nat (List Nat) where
  count := le 8
  ids := List.flatMap (le 4)
  offsets := List.flatMap (le 8)
  quads := List.flatMap (List.flatMap (le 4))

private def positions {α : Type} (chunks : List (List α)) :=
  (List.range (chunks.length + 1)).map fun i => (chunks.take i).flatten.length

private def order (rows : List Encoded) (key : Encoded → List Nat) :=
  (rows.zipIdx.mergeSort fun a b => decide (key a.1 ≤ key b.1)).map Prod.snd

def layout (spell : Term → String) (tab : Tables) (rows : List Fact) (metadata : Bytes) : Fields :=
  let words := tab.terms.map (Identity.utf8 ∘ spell)
  let sorted := (rows.map (store tab)).mergeSort fun a b => decide (columns a ≤ columns b)
  let docs := sorted.map fun r => r.sources.mergeSort
  ⟨positions words, words.flatten, sorted.map columns, bitmap (sorted.map Encoded.asserted),
   order sorted (fun r => [r.s, r.p, r.o, r.graph]),
   order sorted (fun r => [r.p, r.o, r.s, r.graph]),
   order sorted (fun r => [r.o, r.s, r.p, r.graph]),
   positions docs, docs.flatten, metadata⟩

/-- The constructor supplies the section lengths required by the body roundtrip.
ID bounds and index contents are separate from this shape condition. -/
theorem layout_valid (spell tab rows metadata) : PackBody.valid (layout spell tab rows metadata) := by
  simp [PackBody.valid, layout, positions, order, bitmap]

theorem layout_bytes (spell tab rows metadata) :
    PackBody.encode format (layout spell tab rows metadata) = body spell tab rows metadata := by
  simp [PackBody.encode, PackBody.prefixBytes, PackBody.dataBytes, PackBody.counts,
    format, layout, positions, order, body, offsets, index, Identity.utf8, List.flatMap_map,
    Function.comp_def, List.append_assoc]

private theorem bytes_length (width : Nat) (xs : List Nat) :
    (xs.flatMap (le width)).length = xs.length * width := by
  induction xs <;> simp_all [le_length, Nat.succ_mul, Nat.add_comm]

private theorem quads_length (rows : List Encoded) :
    ((rows.map columns).flatMap (List.flatMap (le 4))).length = rows.length * 16 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.flatMap_cons, List.length_append, ih, bytes_length]
    simp [columns, Nat.succ_mul, Nat.add_comm]

/-- The size checked before allocating columns agrees with the emitted body. -/
theorem layout_size (spell tab rows metadata) :
    let c := PackBody.counts (layout spell tab rows metadata)
    (body spell tab rows metadata).length =
      PackWire.bodyBytes c.terms c.quads c.sources c.strings c.metadata := by
  rw [← layout_bytes]
  simp only [PackBody.encode, PackBody.prefixBytes, PackBody.dataBytes, PackBody.counts,
    PackWire.bodyBytes, PackWire.bitmap_bytes_eq, format, layout, List.length_append,
    le_length, bytes_length, quads_length]
  simp [positions, bitmap, order]
  omega

/-- Read just the GSPO, assertion and provenance columns needed for a scan.
The trusted vocabulary is checked against the written offsets and spellings.
Index sections are skipped, not validated here. The caller interprets the
metadata, including the document catalog used by Image.read. -/
def scanBody (spell : Term → String) (tab : Tables) (b : Bytes) :
    Option (Reference.Engine × Bytes) := do
  let readAt := fun offset width => number ((b.drop offset).take width)
  let terms := readAt 0 8
  let count := readAt 8 8
  let sources := readAt 16 8
  let strings := readAt 24 8
  let size := readAt 32 8
  guard (b.length = PackWire.bodyBytes terms count sources strings size)
  let words := tab.terms.map (Identity.utf8 ∘ spell)
  guard (terms = words.length)
  let text := 40 + 8 * (terms + 1)
  guard ((b.drop 40).take (8 * (terms + 1)) = offsets words)
  guard ((b.drop text).take strings = words.flatten)
  let quads := text + strings
  let bits := quads + 16 * count
  let ranges := bits + (count + 7) / 8 + 12 * count
  let ids := ranges + 8 * (count + 1)
  let rows ← (List.range count).mapM fun i => do
    let row := quads + 16 * i
    let asserted := (readAt (bits + i / 8) 1 / 2 ^ (i % 8)) % 2 == 1
    let start := readAt (ranges + 8 * i) 8
    let stop := readAt (ranges + 8 * (i + 1)) 8
    guard (start ≤ stop && stop ≤ sources)
    let docs := (List.range (stop - start)).map fun j => readAt (ids + 4 * (start + j)) 4
    Image.read tab ⟨readAt row 4, readAt (row + 4) 4, readAt (row + 8) 4,
                    readAt (row + 12) 4, asserted, docs⟩
  return (rows, b.drop (ids + 4 * sources))

abbrev Manifest := ManifestBinding.Descriptor Bytes Bytes

def load (hash : Bytes → Bytes) (parse : Bytes → Option (Reference.Engine × Bytes))
    (marked : Bytes → Bool) (file : Bytes) (d : Manifest) : Option Reference.Engine := do
  guard (d.byteCount = file.length && d.digest == hash file)
  let (result, metadata) ← parse file
  guard (d.metadata = metadata)
  (Publication.expected (fun p => marked p.2) Prod.fst () (.ok (result, metadata))).toOption

/-- Acceptance checks the very bytes that supplied the rows. Both binding
and the publication gate are necessary, neither asserts logical closure. -/
theorem load_iff (hash parse marked file d out) :
    load hash parse marked file d = some out ↔
      ManifestBinding.Binds hash parse file d out ∧ marked d.metadata = true := by
  cases h : parse file with
  | none => simp [load, h, ManifestBinding.Binds, guard]
  | some pair =>
    obtain ⟨rows, metadata⟩ := pair
    by_cases len : d.byteCount = file.length
    · by_cases sha : d.digest = hash file
      · by_cases md : d.metadata = metadata
        · cases flag : marked metadata <;>
            simp [load, h, ManifestBinding.Binds, len, sha, md, guard, Publication.expected, flag, Except.toOption]
        · simp [load, h, ManifestBinding.Binds, len, sha, md, Ne.symm md, guard] <;> exact nofun
      · simp [load, h, ManifestBinding.Binds, len, sha, guard] <;> exact nofun
    · simp [load, h, ManifestBinding.Binds, len, guard] <;> exact nofun

namespace IntegerCase
open Algebra

def datatype := "http://www.w3.org/2001/XMLSchema#integer"
def iri (name : String) := Term.resource (.iri ("urn:" ++ name))
def integer (lexical : String) := Term.literal (.typed lexical datatype)

def fact (s p : String) (g : Option Resource := none) : Quad :=
  ⟨g, ⟨.iri ("urn:" ++ s), "urn:" ++ p, integer "9223372036854775808"⟩⟩

def input : List Occurrence :=
  [("input", fact "a" "input"), ("input", fact "b" "input"),
   ("decoy", fact "c" "input" (some (.iri "urn:g")))]

def atom (p : String) : Datalog.Atom :=
  ⟨.fixed none, .var "s", .fixed (some (iri p)), .var "o"⟩

def program : List Datalog.Rule := [⟨"derived", atom "derived", [atom "input"], []⟩]

def closed := input.map Prod.snd ++ [fact "a" "derived", fact "b" "derived"]

set_option maxHeartbeats 2000000 in
theorem materialized : Datalog.build (input.map Prod.snd) program = some closed := by
  decide +kernel

def rows := snapshot input closed

theorem built : Reference.build input program = some rows := by
  rw [Reference.build, materialized]
  rfl

def tab : Tables :=
  ⟨[integer "9223372036854775808", iri "a", iri "b", iri "c", iri "derived", iri "g", iri "input"],
   ["input", "decoy"]⟩

/-- Only nonnegative decimal xsd:integer is needed for this query. -/
def successor (r : Row) : Option Term := do
  let some (.literal (.typed lexical dt)) := r.lookup "n" | none
  guard (dt = datatype)
  guard (!lexical.isEmpty && lexical.toList.all Char.isDigit)
  let n := lexical.toList.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  return integer (toString (n + 1))

def plan (enabled : Bool) (d : Data) : Bag :=
  let initial : Row := if enabled then [("enabled", iri "on")] else []
  let pat : Pattern := ⟨none, .var "s", .fixed (iri "derived"), .var "n"⟩
  let matches' := bgp d [pat] [initial]
  let kept := restrict matches' fun r => some (r.lookup "enabled").isSome
  select (extend kept "next" successor) ["next"]

def expected (v : View) (enabled : Bool) : Bag :=
  let row := [("next", integer "9223372036854775809")]
  if enabled && v != .asserted then [row, row] else []

theorem answers (v : View) (enabled : Bool) :
    Reference.query rows v (plan enabled) = expected v enabled := by
  cases v <;> cases enabled <;> decide +kernel

def spell : Term → String
  | .resource (.iri name) => "<" ++ name ++ ">"
  | .literal (.typed lex dt) => "\"" ++ lex ++ "\"^^<" ++ dt ++ ">"
  | _ => ""

-- A projection of metadata. The JSON codec and document hashes are external.
def complete := Identity.utf8 "{\"fixpoint_reached\":true,\"documents\":[\"input\",\"decoy\"]}"

def physical := snapshot input [
  fact "c" "input" (some (.iri "urn:g")), fact "a" "derived", fact "a" "input",
  fact "b" "derived", fact "b" "input"]

private theorem stored : rows.map (store tab) =
    [⟨defaultId,1,6,0,true,[0]⟩, ⟨defaultId,2,6,0,true,[0]⟩, ⟨5,3,6,0,true,[1]⟩,
     ⟨defaultId,1,4,0,false,[]⟩, ⟨defaultId,2,4,0,false,[]⟩] := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem decoded : scanBody spell tab (body spell tab rows complete) = some (physical, complete) := by
  unfold body
  rw [stored]
  simp +decide [List.mergeSort, List.MergeSort.Internal.splitInTwo_fst,
    List.MergeSort.Internal.splitInTwo_snd, index, List.zipIdx]

def validate (engine : Reference.Engine) (focus : Option Term) : Option Bool :=
  Reference.validate engine [.subjects "urn:input"] focus
    (Validation.shape (some (.pred "urn:derived"))
      [Validation.hasValue (integer "9223372036854775808")])

def observations (engine : Reference.Engine) (missing : String) : Prop :=
  (∀ v enabled, Reference.query engine v (plan enabled) = expected v enabled) ∧
  validate engine none = some false ∧ validate engine (some (iri "a")) = some true ∧
  validate engine (some (iri "b")) = some (missing != "b") ∧
  validate engine (some (iri "c")) = some (missing != "c")

def save (hash : Bytes → Bytes) (engine : Reference.Engine) :=
  frame hash (PackBody.encode format (layout spell tab engine complete))

def parse (hash : Bytes → Bytes) (file : Bytes) :=
  (unframe hash file).bind (scanBody spell tab)

def manifest (hash : Bytes → Bytes) (file : Bytes) : Manifest :=
  ⟨file.length, hash file, complete⟩

def restore (hash : Bytes → Bytes) :=
  load hash (parse hash) (· == complete)

variable (hash : Bytes → Bytes) (width : ∀ b, (hash b).length = 32)
include width

private theorem saved {before after : Reference.Engine}
    (roundtrip : scanBody spell tab (body spell tab before complete) = some (after, complete)) :
    let file := save hash before
    ManifestBinding.Describes hash (parse hash) file (manifest hash file) ∧
    ∀ d out, restore hash file d = some out ↔ d = manifest hash file ∧ out = after := by
  have read : parse hash (save hash before) = some (after, complete) := by
    have framed (b : Bytes) : unframe hash (frame hash b) = some b :=
      (unframe_exact hash width (frame hash b) b).mpr rfl
    simp only [parse, save, layout_bytes, framed, Option.bind_some, roundtrip]
  refine ⟨⟨rfl, rfl, after, read⟩, ?_⟩
  rintro ⟨len, digest, metadata⟩ out
  simp [restore, load_iff, ManifestBinding.Binds, read, manifest, and_assoc, and_comm, and_left_comm]
  rintro rfl
  simp [eq_comm]

/-- The original bytes of this successful build are the handoff. No
per-input assumption about decoding, marker recovery or answers. -/
theorem delivery :
    let file := save hash rows
    Reference.build input program = some rows ∧
    PackBody.valid (layout spell tab rows complete) ∧
    ManifestBinding.Describes hash (parse hash) file (manifest hash file) ∧
    restore hash file (manifest hash file) = some physical ∧
    (∀ d out, restore hash file d = some out ↔ d = manifest hash file ∧ out = physical) ∧
    physical.Perm rows ∧
    (∀ q, q ∈ Reference.allFacts physical ↔ Datalog.consequence (input.map Prod.snd) program q) ∧
    observations rows "c" ∧ observations physical "c" := by
  obtain ⟨described, bound⟩ := saved hash width decoded
  have same : physical.Perm rows := by decide +kernel
  refine ⟨built, layout_valid .., described, (bound _ _).mpr ⟨rfl, rfl⟩, bound, same, ?_,
    ⟨answers, by decide +kernel⟩, ⟨?_, by decide +kernel⟩⟩
  · intro q
    have closure : Reference.allFacts rows = closed := by decide +kernel
    rw [show q ∈ Reference.allFacts physical ↔ q ∈ Reference.allFacts rows from
      (same.map Fact.quad).mem_iff, closure]
    exact (Datalog.build_exact _ _ _ materialized).2 q
  · intro v enabled
    cases v <;> cases enabled <;> decide +kernel

-- A replacement inferred row c in place of b, in physical GSPO order.
-- It can be encoded without the trusted producer having run the rule.
def substitute := snapshot input [
  fact "c" "input" (some (.iri "urn:g")), fact "a" "derived", fact "a" "input",
  fact "b" "input", fact "c" "derived"]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
omit width in
private theorem substitute_decoded :
    scanBody spell tab (body spell tab substitute complete) = some (substitute, complete) := by
  have codes : substitute.map (store tab) =
      [⟨5,3,6,0,true,[1]⟩, ⟨defaultId,1,4,0,false,[]⟩, ⟨defaultId,1,6,0,true,[0]⟩,
       ⟨defaultId,2,6,0,true,[0]⟩, ⟨defaultId,3,4,0,false,[]⟩] := by decide +kernel
  unfold body
  rw [codes]
  simp +decide [List.mergeSort, List.MergeSort.Internal.splitInTwo_fst,
    List.MergeSort.Internal.splitInTwo_snd, index, List.zipIdx]

private theorem same_length :
    (save hash rows).length = (save hash substitute).length := by
  simp only [save, layout_bytes, frame, List.length_append, width, le_length, layout_size]
  simp [PackBody.counts, layout, Function.comp_def]
  congr 1
  have total (rs : List Encoded) le :
      ((rs.mergeSort le).map (fun x => x.sources.length)).sum =
        (rs.map (fun x => x.sources.length)).sum :=
    ((List.mergeSort_perm _ _).map _).sum_nat
  rw [total, total]
  decide +kernel

/-- E1 counterexample. A replacement and its own descriptor agree, even
though the required b is missing and the projected bag is unchanged.
Rejection under the original descriptor needs distinct file digests. -/
theorem replacement :
    let original := save hash rows
    let other := save hash substitute
    original.length = other.length ∧
    restore hash other (manifest hash other) = some substitute ∧
    Datalog.consequence (input.map Prod.snd) program (fact "b" "derived") ∧
    fact "b" "derived" ∉ Reference.allFacts substitute ∧
    observations substitute "b" ∧
    (hash original ≠ hash other → restore hash other (manifest hash original) = none) := by
  obtain ⟨_, bound⟩ := saved hash width substitute_decoded
  refine ⟨same_length hash width, (bound _ _).mpr ⟨rfl, rfl⟩,
    ((Datalog.build_exact _ _ _ materialized).2 _).mp (by decide +kernel),
    by decide +kernel, ⟨?_, by decide +kernel⟩, ?_⟩
  · intro v enabled
    cases v <;> cases enabled <;> decide +kernel
  · intro different
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro out loaded
    exact different (congrArg ManifestBinding.Descriptor.digest ((bound _ out).mp loaded).1)

end IntegerCase
end RDF.Delivery
