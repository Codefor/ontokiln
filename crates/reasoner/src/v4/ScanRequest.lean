import Aeneas
import crates.reasoner.src.v4.dataset_route

/-! A stream call with all its positional arguments. The Dataset and Pack
captures have separate View types. Encode their three views by assertion
status (some true, some false, none) to share the very same request type. -/
namespace DatasetRoute
open Aeneas.Std

inductive Request where
  | empty
  | added
  | union (s p o : Option U32) (view : Option Bool)
  | named (s p o graph : Option U32) (view : Option Bool)

/-- For every slot, none means foreign and some none means unbound.
The outer graph option distinguishes the default graph from GRAPH. -/
def request (listed : U32 → Bool) (v : Option Bool)
    (s p o : Option (Option U32)) (graph : Option (Option (Option U32))) : Request :=
  match s, p, o with
  | some a, some b, some c =>
    match graph with
    | none => .union a b c v
    | some (some none) => .named a b c none v
    | some (some (some id)) => if listed id then .named a b c (some id) v else .empty
    | some none => .empty
  | _, _, _ => if graph.isNone then .added else .empty

def admitted (xs : List (U32 × Bool)) (d : U32) (which : Option Bool) (g : U32) :=
  g != d && xs.any fun r => r.1 == g && (which.isNone || which == some r.2)

theorem admitted_iff (xs : List (U32 × Bool)) (d : U32) (which : Option Bool) (g : U32) :
    admitted xs d which g ↔ Listed xs d g which := by
  cases which <;> simp [admitted, Listed]

end DatasetRoute
