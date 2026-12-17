import crates.pack.src.v4.RdfImage

/-! Independent canonical v4 body writer. The RDF spelling, metadata
JSON and SHA-256 functions are boundary inputs. Widths are in bytes. -/
namespace RDF.Wire
open Image

abbrev Bytes := List UInt8

def le : Nat → Nat → Bytes
  | 0, _ => []
  | k+1, x => UInt8.ofNat x :: le k (x / 256)

def number : Bytes → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * number rest

theorem number_le (width n : Nat) (fits : n < 256 ^ width) :
    number (le width n) = n := by
  induction width generalizing n with
  | zero => simp at fits; simp [fits, le, number]
  | succ w ih =>
    have small : n / 256 < 256 ^ w := by
      rw [Nat.pow_succ] at fits
      omega
    simp [le, number, ih (n / 256) small]
    omega

def bitmap (flags : List Bool) : Bytes :=
  (List.range ((flags.length + 7) / 8)).map fun byte =>
    UInt8.ofNat <| ((List.range 8).map fun i =>
      if flags[8 * byte + i]? = some true then 2 ^ i else 0).sum

def offsets {α : Type} (chunks : List (List α)) : Bytes :=
  (List.range (chunks.length + 1)).flatMap fun n => le 8 (chunks.take n).flatten.length

def index (rows : List Encoded) (key : Encoded → List Nat) : Bytes :=
  let ordered := rows.zipIdx.mergeSort fun a b => decide (key a.1 ≤ key b.1)
  ordered.flatMap fun (_, i) => le 4 i

def columns (r : Encoded) := [r.graph, r.s, r.p, r.o]

def body (spell : Term → String) (tables : Tables) (facts : List Fact)
    (metadata : Bytes) : Bytes :=
  let words := tables.terms.map fun t => (spell t).toUTF8.data.toList
  let rows := (facts.map (store tables)).mergeSort fun a b => decide (columns a ≤ columns b)
  let docs := rows.map fun r => r.sources.mergeSort
  [words.length, rows.length, docs.flatten.length, words.flatten.length, metadata.length].flatMap (le 8) ++
    offsets words ++ words.flatten ++ rows.flatMap (fun r => (columns r).flatMap (le 4)) ++
    bitmap (rows.map Encoded.asserted) ++
    index rows (fun r => [r.s, r.p, r.o, r.graph]) ++
    index rows (fun r => [r.p, r.o, r.s, r.graph]) ++
    index rows (fun r => [r.o, r.s, r.p, r.graph]) ++
    offsets docs ++ docs.flatten.flatMap (le 4) ++ metadata

def frame (digest : Bytes → Bytes) (b : Bytes) : Bytes :=
  "ONTOKILN".toUTF8.data.toList ++ le 4 4 ++ le 8 b.length ++ digest b ++ b

def unframe (digest : Bytes → Bytes) (bytes : Bytes) : Option Bytes :=
  let b := bytes.drop 52
  if bytes = frame digest b then some b else none

theorem le_length (width n : Nat) : (le width n).length = width := by
  induction width generalizing n <;> simp_all [le]

theorem unframe_exact (digest : Bytes → Bytes) (size : ∀ b, (digest b).length = 32)
    (file b : Bytes) : unframe digest file = some b ↔ file = frame digest b := by
  constructor
  · simp only [unframe]
    split
    · intro eq
      rw [← Option.some.inj eq]
      assumption
    · simp
  · rintro rfl
    have h : (frame digest b).drop 52 = b := by
      let header := "ONTOKILN".toUTF8.data.toList ++ le 4 4 ++ le 8 b.length ++ digest b
      have len : header.length = 52 := by
        simp only [header, List.length_append, le_length, size]
        decide
      change (header ++ b).drop 52 = b
      rw [← len, List.drop_left]
    simp [unframe, h]

end RDF.Wire
