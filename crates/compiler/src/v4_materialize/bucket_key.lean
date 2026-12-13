/-! A candidate plan may discard rows only by coordinates already bound in the
incoming atom environment. Graph and unindexed coordinate checks stay in the
atom matcher. -/
namespace MaterializationBucket

def Allows {Term : Type} (expected : Option Term) (actual : Term) : Prop :=
  ∀ bound, expected = some bound → actual = bound

end MaterializationBucket
