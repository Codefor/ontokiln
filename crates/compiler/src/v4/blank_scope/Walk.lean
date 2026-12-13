import Std

/-! The input is one parsed RDF object. A nested triple has a named or
blank subject, a predicate and one object. A single document supplies a
consistent renaming function. Parsing, map allocation and interning are
external to this traversal. -/
namespace BlankWalk

inductive Subject where
  | named (iri : String)
  | blank (label : String)

inductive Object where
  | atom (value : String)
  | blank (label : String)
  | triple (subject : Subject) (predicate : String) (child : Object)

inductive Entry where
  | compiler | shapes

structure Plan where
  compileCall : Bool
  shapesCall : Bool
  visitSubject : Bool
  visitLeaf : Bool

def walk (plan : Plan) (rename : String → String) : Object → Object
  | .atom t => .atom t
  | .blank b => .blank (if plan.visitLeaf then rename b else b)
  | .triple s p o =>
    let subject := match s with
      | .named iri => Subject.named iri
      | .blank b => .blank (if plan.visitSubject then rename b else b)
    .triple subject p (walk plan rename o)

def run (plan : Plan) (entry : Entry) (rename : String → String) (o : Object) : Object :=
  let enabled := match entry with
    | .compiler => plan.compileCall
    | .shapes => plan.shapesCall
  if enabled then walk plan rename o else o

/-- The output has exactly the same nonblank parts, structure and positions.
All blank labels, including repeated occurrences, use the document's mapping. -/
inductive Scoped (f : String → String) : Object → Object → Prop where
  | atom (v) : Scoped f (.atom v) (.atom v)
  | blank (b) : Scoped f (.blank b) (.blank (f b))
  | named (n p) {x y} : Scoped f x y →
      Scoped f (.triple (.named n) p x) (.triple (.named n) p y)
  | nested (b p) {x y} : Scoped f x y →
      Scoped f (.triple (.blank b) p x) (.triple (.blank (f b)) p y)

end BlankWalk
