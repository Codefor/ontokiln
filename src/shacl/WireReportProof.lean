import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.ShaclWire

theorem counter09list : Captured.shaclListRoom 255 = true ∧
    Captured.shaclListRoom 256 = false := by decide

/-- An accepted list step can append one member within the list budget. -/
theorem list_room (items : Nat) :
    Captured.shaclListRoom items = true ↔ items + 1 ≤ 256 := by
  simp [Captured.shaclListRoom]
  omega

/-- Both row representations use the same compact serializer. Tree/Tree
uses the already proved focused comparator. -/
theorem wire_order (compactA compactB : Bool) (rawA treeA rawB treeB : List UInt8)
    (sameA : rawA = treeA) (sameB : rawB = treeB) :
    Captured.shaclWireOrder compactA compactB rawA treeA rawB treeB =
      ContractDecisions.violationOrder treeA treeB := by
  subst rawA
  subst rawB
  cases compactA <;> cases compactB <;>
    simp [Captured.shaclWireOrder, ContractDecisions.violationOrder]
  exact (Std.OrientedCmp.eq_swap (cmp := compare) (a := treeA) (b := treeB)).symm

private theorem compare_rhs_append (a b tail : List UInt8)
    (aNotPrefix : ¬ a <+: b) (bNotPrefix : ¬ b <+: a) :
    compare a (b ++ tail) = compare a b := by
  induction a generalizing b with
  | nil => exact False.elim (aNotPrefix List.nil_prefix)
  | cons x a ih =>
    cases b with
    | nil => exact False.elim (bNotPrefix List.nil_prefix)
    | cons y b =>
      simp only [List.cons_append, List.compare_eq_compareLex, List.compareLex_cons_cons]
      cases eq : compare x y with
      | lt => rfl
      | gt => rfl
      | eq =>
        have same : x = y := by simpa using eq
        subst y
        exact congrArg (Ordering.eq.then) (ih b
          (fun h => aNotPrefix (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h => bNotPrefix (List.cons_prefix_cons.mpr ⟨rfl, h⟩)))

/-- Comparing a compact row with a leading field avoids serializing the
remaining fields only when a differing byte decides the full comparison. -/
theorem mixed_focus_order (encoded preview tail : List UInt8) :
    Captured.shaclWireMixedOrder encoded preview (preview ++ tail) =
      compare encoded (preview ++ tail) := by
  simp only [Captured.shaclWireMixedOrder, Captured.shaclWireUsePreview]
  by_cases first : preview.isPrefixOf encoded = true
  · simp [first]
  by_cases second : encoded.isPrefixOf preview = true
  · simp [second]
  have a : preview.isPrefixOf encoded = false := by cases h : preview.isPrefixOf encoded <;> simp_all
  have b : encoded.isPrefixOf preview = false := by cases h : encoded.isPrefixOf preview <;> simp_all
  simp [a, b]
  exact (compare_rhs_append encoded preview tail
    (fun h => second (List.isPrefixOf_iff_prefix.mpr h))
    (fun h => first (List.isPrefixOf_iff_prefix.mpr h))).symm

theorem counter09wire_focus :
    Captured.shaclWireMixedOrder [1, 5] [1] [1, 6] = .lt := by decide

/-- For compact rows the serializer round-trips the admitted JSON subset.
Mixed comparisons decode only the bounded side. -/
theorem wire_dedup {R : Type} [DecidableEq R] (encode : R → List UInt8)
    (decode : List UInt8 → R) (a b : R) (compactA compactB : Bool)
    (roundA : compactA = true → decode (encode a) = a)
    (roundB : compactB = true → decode (encode b) = b) :
    Captured.shaclWireSame compactA compactB (encode a) (encode b)
      a b (decode (encode a)) (decode (encode b)) = decide (a = b) := by
  cases compactA <;> cases compactB
  · rfl
  · simp [Captured.shaclWireSame, roundB rfl, eq_comm]
  · simp [Captured.shaclWireSame, roundA rfl]
  · have eq : encode a = encode b ↔ a = b :=
      ⟨fun same => by simpa [roundA rfl, roundB rfl] using congrArg decode same, congrArg encode⟩
    simp [Captured.shaclWireSame, eq]

/-- Escaping can expand each input byte at most sixfold. Saturation at the
machine bound cannot accept an oversized fragment at a smaller limit. -/
theorem compact_string_budget (length bytes remaining wordMax : Nat)
    (escapes : bytes ≤ length * 6) (inWord : remaining < wordMax)
    (charged : Captured.shaclWireStringBytes length wordMax ≤ remaining) :
    bytes + 2 ≤ remaining := by
  simp only [Captured.shaclWireStringBytes] at charged
  omega

/-- The conservative size measure charges each sibling against the same
remaining allowance. Every accepted prefix accounts for all its bytes. -/
theorem compact_budget (charges : List Nat) (remaining left : Nat)
    (fit : (charges.foldlM Captured.shaclWireCharge remaining : Option Nat) = some left) :
    charges.sum + left = remaining := by
  induction charges generalizing remaining with
  | nil => simpa using fit.symm
  | cons first rest ih =>
    simp only [List.foldlM_cons, Captured.shaclWireCharge] at fit
    split at fit
    · have restFit := ih _ fit
      simp only [List.sum_cons]
      omega
    · cases fit

theorem counter09wire :
    Captured.shaclWireStringBytes 683 65535 = 4100 ∧
    Captured.shaclWireStringBytes 682 65535 = 4094 := by decide

end CoreV4.ShaclWire
