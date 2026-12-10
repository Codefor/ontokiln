/-! Scope policy for the Dataset adapter. The overlay is request-local and can
participate only in the default graph. Base Pack rows cannot contain a bound term
absent from the Pack dictionary. -/
namespace DatasetRoute

inductive Scope where
  | defaultGraph
  | allNamed
  | named (listed : Bool)
  | absentNamed

inductive Source where
  | baseDefault
  | baseAllNamed
  | baseOneNamed
  | overlay
  deriving DecidableEq

def Allowed (scope : Scope) (packTerms : Bool) (source : Source) : Prop :=
  match source, scope with
  | .overlay, .defaultGraph => True
  | .baseDefault, .defaultGraph | .baseAllNamed, .allNamed => packTerms = true
  | .baseOneNamed, .named listed => packTerms = true ∧ listed = true
  | _, _ => False

end DatasetRoute
