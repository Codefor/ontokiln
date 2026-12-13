import Std

/-! Logical layout of the checksummed v4 body. Array lengths are element
    counts. The textual dictionary contains one more offset than terms. -/
namespace PackBody

structure Counts where
  terms : Nat
  quads : Nat
  sources : Nat
  strings : Nat
  metadata : Nat

structure Fields (B I L Q : Type) where
  offsets : List L
  strings : List B
  quads : List Q
  bitmap : List B
  spo : List I
  pos : List I
  osp : List I
  sourceOffsets : List L
  sourceIds : List I
  metadata : List B

structure Format (B I L Q : Type) where
  count : Nat → List B
  ids : List I → List B
  offsets : List L → List B
  quads : List Q → List B

variable {B I L Q : Type}

def counts (f : Fields B I L Q) : Counts :=
  ⟨f.offsets.length - 1, f.quads.length, f.sourceIds.length, f.strings.length, f.metadata.length⟩

def valid (f : Fields B I L Q) : Prop :=
  0 < f.offsets.length ∧ f.bitmap.length = (f.quads.length + 7) / 8 ∧
  f.spo.length = f.quads.length ∧ f.pos.length = f.quads.length ∧
  f.osp.length = f.quads.length ∧ f.sourceOffsets.length = f.quads.length + 1

def prefixBytes (fmt : Format B I L Q) (c : Counts) :=
  fmt.count c.terms ++ fmt.count c.quads ++ fmt.count c.sources ++ fmt.count c.strings ++
    fmt.count c.metadata

def dataBytes (fmt : Format B I L Q) (f : Fields B I L Q) :=
  fmt.offsets f.offsets ++ f.strings ++ fmt.quads f.quads ++ f.bitmap ++
    fmt.ids f.spo ++ fmt.ids f.pos ++ fmt.ids f.osp ++ fmt.offsets f.sourceOffsets ++
    fmt.ids f.sourceIds ++ f.metadata

def encode (fmt : Format B I L Q) (f : Fields B I L Q) :=
  prefixBytes fmt (counts f) ++ dataBytes fmt f

end PackBody
