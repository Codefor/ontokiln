/-! Dictionary ID transport for one encoded quad. The default-graph sentinel
is not an entry in either term dictionary. -/
namespace TermRemap

def defaultGraph : Nat := 4294967295

def At (sentinel : Nat) (mapping : List Nat) (source destination : Nat) : Prop :=
  if source = sentinel then destination = sentinel
  else mapping[source]? = some destination

end TermRemap
