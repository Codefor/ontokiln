import Std

namespace SourceSpelling

/-- A canonical named-node spelling preserves the IRI between brackets. -/
def iriSpelling (iri : String) : String := "<" ++ iri ++ ">"

/-- Printable ASCII bytes that OxRDF emits literally inside an xsd:string. -/
def literalAscii (byte : Nat) : Bool :=
  decide (32 ≤ byte ∧ byte ≤ 126 ∧ byte ≠ 34 ∧ byte ≠ 92)

def literalReusable (stringType : Bool) (bytes : List Nat) : Bool :=
  stringType && decide (bytes.length ≤ 128) && bytes.all literalAscii

def literalSpelling (value : String) : String := "\"" ++ value ++ "\""

/-- The original typed term keys, with their parse-local IDs. -/
def localRows (named : List (α × Nat)) (other : List (β × Nat)) : List (Sum α β × Nat) :=
  named.map (fun (key, id) => (Sum.inl key, id)) ++ other.map (fun (key, id) => (Sum.inr key, id))

def localLookup [DecidableEq α] (key : α) : List (α × Nat) → Option Nat
  | [] => none
  | (present, id) :: rest => if present = key then some id else localLookup key rest

end SourceSpelling
