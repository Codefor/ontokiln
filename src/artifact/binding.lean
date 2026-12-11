import Std

/-! A descriptor records observations of a single immutable byte sequence.
Its claimed compiler is supplied separately and is not authenticated here.
Digest equality is not assumed to imply uniqueness of the byte sequence. -/
namespace ManifestBinding

structure Descriptor (Hash Meta : Type) where
  byteCount : Nat
  digest : Hash
  metadata : Meta

def Describes {Byte Hash Meta Pack : Type}
    (digest : List Byte → Hash) (decode : List Byte → Option (Pack × Meta))
    (snapshot : List Byte) (descriptor : Descriptor Hash Meta) : Prop :=
  descriptor.byteCount = snapshot.length ∧
  descriptor.digest = digest snapshot ∧
  ∃ pack, decode snapshot = some (pack, descriptor.metadata)

def Binds {Byte Hash Meta Pack : Type}
    (digest : List Byte → Hash) (decode : List Byte → Option (Pack × Meta))
    (snapshot : List Byte) (descriptor : Descriptor Hash Meta) (pack : Pack) : Prop :=
  descriptor.byteCount = snapshot.length ∧
  descriptor.digest = digest snapshot ∧
  decode snapshot = some (pack, descriptor.metadata)

theorem describes_iff_exists_binding {Byte Hash Meta Pack : Type}
    (digest : List Byte → Hash) (decode : List Byte → Option (Pack × Meta))
    (snapshot : List Byte) (descriptor : Descriptor Hash Meta) :
    Describes digest decode snapshot descriptor ↔
      ∃ pack, Binds digest decode snapshot descriptor pack := by
  constructor
  · rintro ⟨len, hash, pack, parsed⟩
    exact ⟨pack, len, hash, parsed⟩
  · rintro ⟨pack, len, hash, parsed⟩
    exact ⟨len, hash, pack, parsed⟩

end ManifestBinding
