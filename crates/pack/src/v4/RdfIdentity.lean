import crates.pack.src.v4.RdfWire

/-! Pack v4 convention, independent of the Rust reader. IDs denote positions
in two ordered tables. Compare the complete tables for the original artifact,
including unused terms and empty documents. This is a verification relation,
not an additional input to the public loader or a test of authenticity. -/
namespace RDF.Identity
open Image Wire

def agrees (expected actual : Tables) : Bool :=
  expected.terms == actual.terms && expected.documents == actual.documents

def replay (writer reader : Tables) (rows : List Fact) :=
  (rows.map (store writer)).mapM (Image.read reader)

def utf8 (s : String) : Bytes := s.toUTF8.data.toList

def ends (base : Nat) : List Bytes → List Nat
  | [] => []
  | w :: ws => let next := base + w.length; next :: ends next ws

def boundaries (words : List String) := 0 :: ends 0 (words.map utf8)

def remaining (base : Nat) (bytes : Bytes) : List Nat → Option (List String)
  | [] => if bytes.isEmpty then some [] else none
  | next :: rest => do
    guard (base < next && next - base ≤ bytes.length)
    let width := next - base
    let word ← String.fromUTF8? ⟨(bytes.take width).toArray⟩
    return word :: (← remaining next (bytes.drop width) rest)

def unpack (positions : List Nat) (bytes : Bytes) : Option (List String) :=
  match positions with
  | 0 :: rest => remaining 0 bytes rest
  | _ => none

theorem agrees_iff (writer reader : Tables) :
    agrees writer reader = true ↔ reader = writer := by
  cases writer
  cases reader
  simp [agrees]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem replay_exact (writer reader : Tables) (rows : List Fact)
    (covered : Covers writer rows) (same : agrees writer reader = true) :
    replay writer reader rows = some rows := by
  rw [(agrees_iff _ _).mp same]
  exact roundtrip writer rows covered

private theorem prefix_ends (ws : List Bytes) (base : Nat) :
    ends base ws = (List.range ws.length).map fun n => base + (ws.take (n+1)).flatten.length := by
  induction ws generalizing base with
  | nil => simp [ends]
  | cons w ws ih =>
    rw [List.length_cons, List.range_succ_eq_map, ends, ih]
    simp [List.map_map, Function.comp_def, Nat.add_assoc]

theorem wire_offsets (words : List String) :
    (boundaries words).flatMap (le 8) = offsets (words.map utf8) := by
  unfold offsets boundaries
  rw [prefix_ends, List.range_succ_eq_map]
  simp [List.flatMap_map, Function.comp_def]

private theorem utf8_back (s : String) :
    String.fromUTF8? ⟨(utf8 s).toArray⟩ = some s := by
  simp [utf8, String.toUTF8, String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

private theorem suffix (words : List String) (base : Nat)
    (nonempty : ∀ w ∈ words, 0 < (utf8 w).length) :
    remaining base (words.map utf8).flatten (ends base (words.map utf8)) = some words := by
  induction words generalizing base with
  | nil => rfl
  | cons w ws ih =>
    have pos := nonempty w List.mem_cons_self
    have tail := ih (base + (utf8 w).length) (fun x h => nonempty x (by simp [h]))
    simp [ends, remaining, pos, guard, utf8_back, tail]

theorem unpack_exact (words : List String) (nonempty : ∀ w ∈ words, 0 < (utf8 w).length) :
    unpack (boundaries words) (words.map utf8).flatten = some words :=
  suffix words 0 nonempty

end RDF.Identity
