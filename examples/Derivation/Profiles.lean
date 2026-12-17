import crates.compiler.src.v4_materialize.Profiles

/-! Wire conventions for the six supported RDFS rules. The meanings, graph
positions and guards come from the independent RDF specification. -/
namespace RDF.Replay
open Datalog

def vocabulary : List String :=
  [Profiles.rdf ++ "type"] ++
    ["subClassOf", "subPropertyOf", "domain", "range"].map (Profiles.rdfs ++ ·)

-- The reference uses x/y/z for its templates. Witnesses carry the names
-- of the variables in the production rule, without the leading question mark.
private def wireName (id name : String) : String :=
  match id, name with
  | "rdfs-v1:type", "y" => "a"
  | "rdfs-v1:type", "z" => "b"
  | "rdfs-v1:subclass-transitive", "x" | "rdfs-v1:subproperty-transitive", "x" => "a"
  | "rdfs-v1:subclass-transitive", "y" | "rdfs-v1:subproperty-transitive", "y" => "b"
  | "rdfs-v1:subclass-transitive", "z" | "rdfs-v1:subproperty-transitive", "z"
  | "rdfs-v1:domain", "z" | "rdfs-v1:range", "z" => "c"
  | _, _ => name

private def wireRule (r : Rule) : Rule :=
  let cell : Cell → Cell
    | .var n => .var (wireName r.id n)
    | .fixed v => .fixed v
  let atom (a : Atom) : Atom := ⟨cell a.graph, cell a.s, cell a.p, cell a.o⟩
  -- These rules cite the schema fact before the data edge.
  let body := if ["rdfs-v1:property", "rdfs-v1:domain", "rdfs-v1:range"].contains r.id
    then r.body.reverse else r.body
  ⟨r.id, atom r.head, body.map atom, r.filters.map fun (n,k) => (wireName r.id n,k)⟩

def rdfsRules : List Rule := Profiles.schema.map wireRule

end RDF.Replay
