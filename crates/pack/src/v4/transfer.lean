import Std

/-! Order is on the key, transport is on entire records. Equal keys may
swap, but associating a different source or flag with a key is observable. -/
namespace RowTransfer

def ordered {A K : Type} [LE K] (key : A → K) (before after : List A) : Prop :=
  after.Perm before ∧ (after.map key).Pairwise (· ≤ ·)

def payload {Q B D : Type} (quads : List Q) (bits : List B) (offsets : List Nat) (ids : List D) :=
  (quads, bits, offsets, ids)

end RowTransfer
