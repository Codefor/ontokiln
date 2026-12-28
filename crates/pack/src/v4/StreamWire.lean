import crates.pack.src.v4.body

/-! Pack v4's stream consumes the same fifteen consecutive wire fields as
the slice codec. A field may span any number of I/O windows. -/
namespace StreamWire

inductive Field where
  | terms | facts | sources | dictionaryBytes | metadataBytes
  | termOffsets | dictionary | quads | bitmap | spo | pos | osp
  | sourceOffsets | sourceIds | metadata
  deriving DecidableEq

def layout : List Field :=
  [.terms, .facts, .sources, .dictionaryBytes, .metadataBytes,
   .termOffsets, .dictionary, .quads, .bitmap, .spo, .pos, .osp,
   .sourceOffsets, .sourceIds, .metadata]

def width (c : PackBody.Counts) : Field → Nat
  | .terms | .facts | .sources | .dictionaryBytes | .metadataBytes => 8
  | .termOffsets => 8 * (c.terms + 1)
  | .dictionary => c.strings
  | .quads => 16 * c.quads
  | .bitmap => (c.quads + 7) / 8
  | .spo | .pos | .osp => 4 * c.quads
  | .sourceOffsets => 8 * (c.quads + 1)
  | .sourceIds => 4 * c.sources
  | .metadata => c.metadata

def payload {B I L Q : Type} (fmt : PackBody.Format B I L Q)
    (f : PackBody.Fields B I L Q) : Field → List B
  | .terms => fmt.count (PackBody.counts f).terms
  | .facts => fmt.count (PackBody.counts f).quads
  | .sources => fmt.count (PackBody.counts f).sources
  | .dictionaryBytes => fmt.count (PackBody.counts f).strings
  | .metadataBytes => fmt.count (PackBody.counts f).metadata
  | .termOffsets => fmt.offsets f.offsets
  | .dictionary => f.strings
  | .quads => fmt.quads f.quads
  | .bitmap => f.bitmap
  | .spo => fmt.ids f.spo
  | .pos => fmt.ids f.pos
  | .osp => fmt.ids f.osp
  | .sourceOffsets => fmt.offsets f.sourceOffsets
  | .sourceIds => fmt.ids f.sourceIds
  | .metadata => f.metadata

def read {B : Type} : List Nat → List B → Option (List (List B))
  | [], bytes => if bytes.isEmpty then some [] else none
  | bytes :: remaining, input => do
    if input.length < bytes then none
    else
      let fields ← read remaining (input.drop bytes)
      return input.take bytes :: fields

theorem read_fields {B : Type} (sections : List (List B)) :
    read (sections.map List.length) sections.flatten = some sections := by
  induction sections with
  | nil => rfl
  | cons field rest ih => simp [read, List.flatten_cons, ih]

end StreamWire

namespace StreamWire

/-- Reading all fixed-width words in one window preserves the exact
partition, value order and decoder input of byte-at-a-time delivery. -/
theorem decodeWindow_exact {B W : Type} (decode : List B → W) (words : List (List B)) :
    (read (words.map List.length) words.flatten).map (List.map decode) =
      some (words.map decode) := by
  rw [read_fields]
  rfl

/-- The read-ahead buffer and the column batch are live at the same time. -/
def readWindows (window batch : Nat) : Nat × Nat :=
  (window - batch, batch)

theorem readWindows_exact (window batch : Nat) (fits : batch ≤ window) :
    (readWindows window batch).1 + (readWindows window batch).2 = window :=
  Nat.sub_add_cancel fits

end StreamWire

namespace StreamWire

/-- Pulling that many complete words fills only the current I/O window.
The following whole word would cross it, so the existing append and
failure boundary must run before pulling further words. -/
theorem writeRoom_exact (window used width : Nat) (fit : used ≤ window) (positive : 0 < width) :
    used + ((window - used) / width) * width ≤ window ∧
    window < used + (((window - used) / width) + 1) * width := by
  have split := Nat.mod_add_div (window - used) width
  have rem := Nat.mod_lt (window - used) positive
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((window - used) / width) width]
  omega

end StreamWire
