/-! Each field records a syntactic obligation from the Rust adapter. These
checks say nothing about the internals of the called libraries. -/
namespace Api

structure Routes where
  prepare : Bool
  materialize : Bool
  save : Bool
  load : Bool
  query : Bool
  dataset : Bool
  derived : Bool
  validate : Bool

end Api
