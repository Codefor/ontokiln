/-! A Pack key must be exactly the canonical spelling emitted by the RDF term
codec. This is a byte-level requirement, not a requirement to normalize typed
literal values or merge distinct RDF lexical forms. -/
namespace PackDictionary

def Canonical {Byte : Type} (stored emitted : List Byte) : Prop := stored = emitted

/-- If an admitted spelling decodes to the queried term, it is exactly the
lookup key for that term. No normalization of the RDF value is involved. -/
theorem key_for_equal_term {Term Byte : Type} (emit : Term → List Byte)
    (parsed queried : Term) (stored : List Byte)
    (admitted : Canonical stored (emit parsed)) (sameTerm : parsed = queried) :
    stored = emit queried := admitted.trans (congrArg emit sameTerm)

end PackDictionary
