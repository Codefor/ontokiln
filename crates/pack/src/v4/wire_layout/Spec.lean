/-! Size of the Pack v4 checksummed body, in bytes. Counts come from the
header independently of the observed body length. -/
namespace PackWire

def assertionBytes (quadCount : Nat) : Nat :=
  quadCount / 8 + (if quadCount % 8 = 0 then 0 else 1)

def bodyBytes (terms quads sources strings metadata : Nat) : Nat :=
  40 + (terms + 1) * 8 + strings + quads * 16 + assertionBytes quads +
  quads * 4 + quads * 4 + quads * 4 + (quads + 1) * 8 + sources * 4 + metadata

theorem bitmap_bytes_eq (n : Nat) : assertionBytes n = (n + 7) / 8 := by
  unfold assertionBytes
  split <;> omega

#guard bodyBytes 0 0 0 0 0 = 56
#guard bodyBytes 1 9 3 7 11 = 420

/-- A section occupies [start, start + width) within the observed body. -/
def SectionEnd (start width body : Nat) (result : Option Nat) : Prop :=
  result = if start + width ≤ body then some (start + width) else none

end PackWire
