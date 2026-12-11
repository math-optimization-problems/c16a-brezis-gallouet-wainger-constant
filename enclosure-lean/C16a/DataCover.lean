module

public import C16a.DataCoverL1
public import C16a.DataCoverL2
public import C16a.DataCoverR1
public import C16a.DataCoverR2
public import C16a.DataCoverR3
public import C16a.DataPeak
public import C16a.TailBound

/-! # C16a.DataCover
Assembles the complete upper bound `IsValidBGWConstant c16aUB` across `[1, ∞)`
from the 5 certified cover shards, the 50-digit concave peak region, and the analytic tail.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Set

theorem c16a_upper_bound : IsValidBGWConstant c16aUB := by
  refine isValidBGWConstant_of_forall_delta fun δ hδ => ?_
  by_cases h1 : δ ≤ (38533 : ℝ) / (10000 : ℝ)
  · exact bgwPhi_coverL1 δ ⟨by norm_num; linarith, h1⟩
  · by_cases h2 : δ ≤ (4909 : ℝ) / (1250 : ℝ)
    · exact bgwPhi_coverL2 δ ⟨le_of_not_ge h1, h2⟩
    · by_cases h3 : δ ≤ (9827 : ℝ) / (2500 : ℝ)
      · exact bgwPhi_peak_region δ ⟨by linarith, by linarith⟩
      · by_cases h4 : δ ≤ (8169 : ℝ) / (2000 : ℝ)
        · exact bgwPhi_coverR1 δ ⟨le_of_not_ge h3, h4⟩
        · by_cases h5 : δ ≤ (82839 : ℝ) / (1250 : ℝ)
          · exact bgwPhi_coverR2 δ ⟨le_of_not_ge h4, h5⟩
          · by_cases h6 : δ ≤ (4194304 : ℝ)
            · exact bgwPhi_coverR3 δ ⟨le_of_not_ge h5, by norm_num; linarith⟩
            · exact bgwPhi_tail_ge_2pow22 (le_of_not_ge h6)

end BrezisGallouetC16a
