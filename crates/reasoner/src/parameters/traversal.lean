import Std

/-! Each edge names a child field and the operation on it. A [] suffix
expands every element in order, a ? suffix selects a constructor. Other
fields are not parameter slots. Width and term validation live in policy. -/
namespace ParameterWalk

abbrev Edge := String × String
abbrev Layout := List (String × List Edge)

private def group (names : List String) (edges : List Edge) : Layout :=
  names.map (·, edges)

def required : Layout :=
  group ["bind_tables"] [("query","walk")] ++
  group ["template"] [("slot","cells")] ++
  group ["Root"] [("dataset?Some.0.default[]","iri"), ("dataset?Some.0.named?Some.0[]","iri"),
    ("self","query")] ++
  group ["Cells"] [("self[][]?Some.0","cell")] ++
  group ["Query.Construct"] [("template[]","triple"), ("pattern","pattern")] ++
  group ["Query.Ask","Query.Select","Query.Describe"] [("pattern","pattern")] ++
  group ["Triple"] [("subject","subject"), ("predicate?NamedNode.0","iri"), ("object","term")] ++
  group ["P.NamedNode"] [("0","iri")] ++
  group ["P.Reverse","P.ZeroOrMore","P.OneOrMore","P.ZeroOrOne"] [("0","path")] ++
  group ["P.Sequence","P.Alternative"] [("0","path"), ("1","path")] ++
  group ["P.NegatedPropertySet"] [("0[]","iri")] ++
  group ["E.NamedNode"] [("self","substitute")] ++
  group ["E.Exists"] [("0","pattern")] ++
  group ["E.Or","E.And","E.Equal","E.SameTerm","E.Greater","E.GreaterOrEqual",
    "E.Less","E.LessOrEqual","E.Add","E.Subtract","E.Multiply","E.Divide"]
    [("0","expr"), ("1","expr")] ++
  group ["E.In"] [("0","expr"), ("1[]","expr")] ++
  group ["E.UnaryPlus","E.UnaryMinus","E.Not"] [("0","expr")] ++
  group ["E.If"] [("0","expr"), ("1","expr"), ("2","expr")] ++
  group ["E.Coalesce"] [("0[]","expr")] ++ group ["E.FunctionCall"] [("1[]","expr")] ++
  group ["E.Variable","E.Literal","E.Bound"] [] ++
  group ["G.Bgp"] [("patterns[]","triple")] ++
  group ["G.Path"] [("subject","subject"), ("path","path"), ("object","term")] ++
  group ["G.Join","G.Union","G.Minus"] [("left","pattern"), ("right","pattern")] ++
  group ["G.LeftJoin"] [("left","pattern"), ("right","pattern"), ("expression?Some.0","expr")] ++
  group ["G.Filter"] [("expr","expr"), ("inner","pattern")] ++
  group ["G.Extend"] [("expression","expr"), ("inner","pattern")] ++
  group ["G.Project","G.Distinct","G.Reduced","G.Slice"] [("inner","pattern")] ++
  group ["G.OrderBy"] [("expression[].0","expr"), ("inner","pattern")] ++
  group ["G.Group"] [("aggregates[].1?FunctionCall.expr","expr"), ("inner","pattern")] ++
  group ["G.Graph","G.Service"] [("name?NamedNode.0","iri"), ("inner","pattern")] ++
  group ["G.Values"] [("variables,bindings","rows")] ++
  group ["G.Lateral"] [("left","pattern"), ("right","pattern")]

/-- Instantiating a field with a forest models a single child, an absent
optional child or all list elements. A leaf carries its typed slot. -/
inductive Forest (T : Type) where
  | empty
  | slot (t : T)
  | seq (l r : Forest T)
  | node (tag : String) (field : Edge → Forest T)

variable {T S E : Type}

def slots : Forest T → List T
  | .empty => []
  | .slot t => [t]
  | .seq l r => slots l ++ slots r
  | .node tag field => ((required.lookup tag).getD []).flatMap (fun k => slots (field k))

def visit (layout : Layout) (act : S → T → Except E S) : Forest T → S → Except E S
  | .empty, s => .ok s
  | .slot t, s => act s t
  | .seq l r, s => (visit layout act l s).bind (visit layout act r)
  | .node tag field, s => ((layout.lookup tag).getD []).foldlM
      (fun state k => visit layout act (field k) state) s

/-- Even if an individual action mutates the used-name set or fails, the
outcome is the left-to-right fold over the expected typed slots. -/
theorem traversal (act : S → T → Except E S) (tree : Forest T) (s : S) :
    visit required act tree s = (slots tree).foldlM act s := by
  induction tree generalizing s with
  | empty => rfl
  | slot t => simp [visit, slots]
  | seq l r ih ij => simp [visit, slots, List.foldlM_append, ih, funext ij, Bind.bind]
  | node tag f ih =>
    rw [visit, slots]
    generalize (required.lookup tag).getD [] = keys
    induction keys generalizing s with
    | nil => rfl
    | cons k ks step =>
      simp only [List.foldlM_cons, List.flatMap_cons, List.foldlM_append, ih]
      simp only [ih] at step
      simp only [step]

end ParameterWalk
