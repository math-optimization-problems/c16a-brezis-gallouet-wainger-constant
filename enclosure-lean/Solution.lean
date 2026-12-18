module

public import C16a.DataCover


@[expose] public section

namespace BrezisGallouetC16a

theorem c16a_bgw_two_sided_bound : TargetStatement :=
  ⟨c16a_upper_bound, c16a_lower_bound⟩

end BrezisGallouetC16a
