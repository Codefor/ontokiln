import Std

namespace SourceSpelling

/-- A canonical named-node spelling preserves the IRI between brackets. -/
def iriSpelling (iri : String) : String := "<" ++ iri ++ ">"

end SourceSpelling
