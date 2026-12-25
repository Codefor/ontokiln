import Std

/-! An RDF document's format, digest and effective base refer to a single
snapshot. Only a missing base and a syntax failure in Turtle/TriG license
a retry with the file base. Read and parser internals are dependency boundaries. -/
namespace FrozenInput

inductive Syntax where
  | turtle | trig | ntriples | nquads
  deriving DecidableEq, Repr

inductive Attempt (P E : Type) where
  | accepted (value : P)
  | syntaxError (error : E)
  | otherError (error : E)

def externalBase (s : Syntax) : Prop := s = .turtle ∨ s = .trig

def close {P E : Type} (attempt : Attempt P E) : Except E P :=
  match attempt with
  | .accepted p => .ok p
  | .syntaxError e | .otherError e => .error e

open Classical in
noncomputable def decode {B P E : Type} (grammar : Syntax) (requested : Option B)
    (run : Option B → Attempt P E) (fileBase : Except E B) : Except E P :=
  if requested.isNone ∧ externalBase grammar then
    match run none with
    | .syntaxError _ => fileBase.bind (fun base => close (run (some base)))
    | result => close result
  else close (run requested)

theorem explicit_base {B P E : Type} (grammar : Syntax) (base : B)
    (run : Option B → Attempt P E) (fileBase : Except E B) :
    decode grammar (some base) run fileBase = close (run (some base)) := by
  simp [decode]

theorem quads_do_not_retry {B P E : Type} (run : Option B → Attempt P E) (fileBase : Except E B) :
    decode .nquads none run fileBase = close (run none) := by
  simp [decode, externalBase]

namespace Preparation

/- Each observed snapshot byte is read and hashed before either decoder runs.
A preparation may only return all documents after its last stop check succeeds.
Input checks precede the first read and parser pull as well as later windows. -/
def readBytes : Nat := 65536

def pullDue (accepted : Nat) : Bool := decide (accepted % 256 = 0)

def publish (ready running : Bool) : Bool := ready && running

end Preparation

end FrozenInput
