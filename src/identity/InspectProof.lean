import DecisionRust
import crates.pack.src.v4.RdfWire
import src.engine.ContractDecisions

namespace CoreV4.AP04

/-- Neither metadata nor the digest depends on a subsequent path lookup. -/
theorem same_image {P H : Type} (decode : List UInt8 → Option P)
    (digest : List UInt8 → H) (bytes : List UInt8) :
    Captured.inspect decode digest bytes = ContractDecisions.inspect decode digest bytes := by
  unfold Captured.inspect ContractDecisions.inspect
  cases decode bytes <;> rfl

theorem bounds (a b size offset body : Nat) :
    (Captured.termRange a b size && Captured.endOfPack offset body) = true ↔
      a < b ∧ b ≤ size ∧ offset = body := by
  simp [Captured.termRange, Captured.endOfPack, and_assoc]

theorem counter04 : Captured.inspect (fun bs => some bs.length) List.length [42] = some (1,1) := by decide

open RDF.Wire

theorem identifiers (id : Nat) (fits : id < 2^32) (suffix : Bytes) :
    number (((le 4 id) ++ suffix).take Captured.u32Width) = id ∧
    ((le 4 id) ++ suffix).drop Captured.u32Width = suffix := by
  rw [show Captured.u32Width = (le 4 id).length by rw [le_length]; rfl,
    List.take_left, List.drop_left]
  exact ⟨number_le _ _ fits, rfl⟩

theorem lengths (n : Nat) (fits : n < 2^64) (suffix : Bytes) :
    number (((le 8 n) ++ suffix).take Captured.u64Width) = n ∧
    ((le 8 n) ++ suffix).drop Captured.u64Width = suffix := by
  rw [show Captured.u64Width = (le 8 n).length by rw [le_length]; rfl,
    List.take_left, List.drop_left]
  exact ⟨number_le _ _ fits, rfl⟩

def ends (i : Nat) : List Bytes → List Nat
  | [] => []
  | word::words => (i + word.length) :: ends (i + word.length) words

def windows (data : Bytes) (i : Nat) : List Nat → Option (List Bytes)
  | [] => if Captured.endOfPack i data.length then some [] else none
  | j::js => if Captured.termRange i j data.length then
      (windows data j js).map ((data.drop i |>.take (j-i)) :: ·)
    else none

theorem dictionary (words : List Bytes) (valid : ∀ x ∈ words, x ≠ []) (pre : Bytes) :
    windows (pre ++ words.flatten) pre.length (ends pre.length words) = some words := by
  induction words generalizing pre with
  | nil => simp [windows, ends, Captured.endOfPack]
  | cons w ws ih =>
    have pos : 0 < w.length := List.length_pos_iff.mpr (valid w (by simp))
    have ok : Captured.termRange pre.length (pre.length + w.length)
        (pre ++ (w::ws).flatten).length = true := by
      simp [Captured.termRange, pos]
    rw [ends, windows, ite_eq_left ok, List.flatten_cons, List.drop_left,
      Nat.add_sub_cancel_left, List.take_left, ← List.append_assoc, ← List.length_append,
      ih (fun x hx => valid x (by simp [hx]))]
    rfl

theorem span (first last size : Nat) :
    Captured.offsets first last size = true ↔ first = 0 ∧ last = size := by
  simp [Captured.offsets]

theorem immutable {α : Type} (old fresh : α) (written atomic synced : Bool) :
    Captured.install (some old) fresh written atomic synced = (some old,false) := by
  simp [Captured.install]

theorem publication {α : Type} (fresh : α) (written atomic synced : Bool) :
    let out := Captured.install none fresh written atomic synced
    (out.1 = some fresh ↔ written ∧ atomic) ∧
    (out.2 = true ↔ written ∧ atomic ∧ synced) := by
  cases written <;> cases atomic <;> cases synced <;> simp [Captured.install]

end CoreV4.AP04
