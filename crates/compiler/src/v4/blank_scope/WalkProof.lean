import crates.compiler.src.v4.blank_scope.Walk
import BlankWalkRust

namespace BlankWalk

theorem scoped_at_both_entries (entry : Entry) (f : String → String) (o : Object) :
    Scoped f o (run extracted entry f o) := by
  have all : Scoped f o (walk extracted f o) := by
    induction o with
    | atom v => exact .atom v
    | blank b => exact .blank b
    | triple s p child ih =>
      cases s with
      | named n => exact .named n p ih
      | blank b => exact .nested b p ih
  cases entry <;> exact all

end BlankWalk
