module

public import C16a.DataCover

/-!
# Solution

Proves the 50-decimal-digit two-sided Brezis–Gallouët–Wainger constant theorem
`BrezisGallouetC16a.c16a_bgw_two_sided_bound` matching `Challenge.lean`.
-/

@[expose] public section

namespace BrezisGallouetC16a

/-- Main theorem matching `Challenge.lean`:
    `c16aUB` is a valid Brezis–Gallouet–Wainger constant on `𝕋²` and every valid constant
    satisfies `c16aLB ≤ L`, determining `C_{16a}` unconditionally to 50 decimal digits. -/
theorem c16a_bgw_two_sided_bound : TargetStatement :=
  ⟨c16a_upper_bound, c16a_lower_bound⟩

end BrezisGallouetC16a
