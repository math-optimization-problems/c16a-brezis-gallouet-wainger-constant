module

public import C16a.RowSumIdent

/-!
# C16a.RowSumDeriv

Proves the exact 1D row-sum identity `bgwGDeriv μ = bgwGDerivRowSum (1 / Real.sqrt μ)`
for `μ > 0` by differentiating `bgwG_eq_rowSum` term-by-term via `hasDerivAt_tsum_of_isPreconnected`.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set Filter Topology

private lemma hasDerivAt_inv_sqrt_clean {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun z : ℝ => 1 / Real.sqrt z) (-(1 / Real.sqrt μ) ^ 3 / 2) μ := by
  have hpow : HasDerivAt (fun z : ℝ => z ^ (-((1 : ℝ) / 2)))
      (-((1 : ℝ) / 2) * μ ^ (-((1 : ℝ) / 2) - 1)) μ := by
    simpa using (hasDerivAt_id μ).rpow_const (p := -((1 : ℝ) / 2)) (Or.inl hμ.ne')
  have heq : (fun z : ℝ => 1 / Real.sqrt z) =ᶠ[nhds μ] fun z : ℝ => z ^ (-((1 : ℝ) / 2)) := by
    filter_upwards [Ioi_mem_nhds hμ] with z hz
    rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow, one_div]
  have h1 := hpow.congr_of_eventuallyEq heq
  refine h1.congr_deriv ?_
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hexp : -((1 : ℝ) / 2) - 1 = -((3 : ℝ) / 2) := by norm_num
  rw [hexp, Real.rpow_neg hμ.le]
  have h32 : μ ^ ((3 : ℝ) / 2) = Real.sqrt μ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; norm_num
  rw [h32]
  field_simp [hs.ne']

private lemma hasDerivAt_sTerm (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun z : ℝ => Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹))
      (-(1 / (2 * μ ^ 2 * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + μ⁻¹)))) μ := by
  have hinner : HasDerivAt (fun z : ℝ => ((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹) (-(μ ^ 2)⁻¹) μ := by
    simpa using (hasDerivAt_inv hμ.ne').const_add (((n + 1 : ℕ) : ℝ) ^ 2)
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 + μ⁻¹ := by positivity
  have hsr_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + μ⁻¹) := Real.sqrt_pos.mpr hpos
  have hfn : (fun z : ℝ => Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) =
      fun z : ℝ => (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹) ^ ((1 : ℝ) / 2) := by
    funext z; exact Real.sqrt_eq_rpow _
  rw [hfn]
  have hd := hinner.rpow_const (p := (1 : ℝ) / 2) (Or.inl hpos.ne')
  refine hd.congr_deriv ?_
  have hhalf : ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) := by norm_num
  rw [hhalf, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  field_simp [hμ.ne', hsr_pos.ne']

/-- Exact derivative of `bgwG` expressed as a 1D row sum (`μ > 0`). -/
theorem bgwGDeriv_eq_rowSum {μ : ℝ} (hμ : 0 < μ) :
    bgwGDeriv μ = bgwGDerivRowSum (1 / Real.sqrt μ) := by
  set μ₀ := μ / 2
  have hμ₀ : 0 < μ₀ := by positivity
  -- Term 1: x = 0 contribution `t0(z) = π²/3 + z - (π / a(z)) * (1 + 2 / (e^{2π a(z)} - 1))`
  let t0 : ℝ → ℝ := fun z =>
    Real.pi ^ 2 / 3 + z - (Real.pi / (1 / Real.sqrt z)) * (1 + 2 / (Real.exp (2 * Real.pi * (1 / Real.sqrt z)) - 1))
  have ht0_deriv : HasDerivAt t0
      (1 - (Real.pi * (1 / Real.sqrt μ) / 2) * (1 + 2 / (Real.exp (2 * Real.pi * (1 / Real.sqrt μ)) - 1)) -
        2 * Real.pi ^ 2 * (1 / Real.sqrt μ) ^ 2 * Real.exp (2 * Real.pi * (1 / Real.sqrt μ)) /
          (Real.exp (2 * Real.pi * (1 / Real.sqrt μ)) - 1) ^ 2) μ := by
    set a := 1 / Real.sqrt μ
    have ha : 0 < a := by positivity
    have hda : HasDerivAt (fun z : ℝ => 1 / Real.sqrt z) (-a ^ 3 / 2) μ := hasDerivAt_inv_sqrt_clean hμ
    have hpi_a : HasDerivAt (fun z : ℝ => Real.pi / (1 / Real.sqrt z))
        (-(Real.pi * (-a ^ 3 / 2)) / a ^ 2) μ := by
      have h1 := (hda.inv ha.ne').const_mul Real.pi
      have hfn : (fun z : ℝ => Real.pi / (1 / Real.sqrt z)) = fun z => Real.pi * (1 / Real.sqrt z)⁻¹ := by
        funext z; rw [div_eq_mul_inv]
      rw [hfn]
      refine h1.congr_deriv ?_; ring
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (2 * Real.pi * (1 / Real.sqrt z)) - 1)
        (Real.exp (2 * Real.pi * a) * (2 * Real.pi * (-a ^ 3 / 2))) μ := by
      have h1 := (hda.const_mul (2 * Real.pi)).exp.sub_const 1
      refine h1.congr_deriv ?_; ring
    have hene : Real.exp (2 * Real.pi * a) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * Real.pi * a) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hcoth : HasDerivAt (fun z : ℝ => 1 + 2 / (Real.exp (2 * Real.pi * (1 / Real.sqrt z)) - 1))
        (-(2 * (Real.exp (2 * Real.pi * a) * (2 * Real.pi * (-a ^ 3 / 2)))) /
          (Real.exp (2 * Real.pi * a) - 1) ^ 2) μ := by
      have h1 := ((hexp.inv hene).const_mul 2).const_add 1
      have hfn : (fun z : ℝ => 1 + 2 / (Real.exp (2 * Real.pi * (1 / Real.sqrt z)) - 1)) =
          fun z => 1 + 2 * (Real.exp (2 * Real.pi * (1 / Real.sqrt z)) - 1)⁻¹ := by
        funext z; rw [div_eq_mul_inv]
      rw [hfn]
      refine h1.congr_deriv ?_; ring
    have hlin : HasDerivAt (fun z : ℝ => Real.pi ^ 2 / 3 + z) 1 μ := by
      simpa using (hasDerivAt_id μ).const_add (Real.pi ^ 2 / 3)
    have htot := hlin.sub (hpi_a.mul hcoth)
    refine htot.congr_deriv ?_
    have ha_eq : 1 / Real.sqrt μ = a := rfl
    simp only [ha_eq]
    have ha' : a ≠ 0 := ha.ne'
    field_simp [ha', hene]
    ring
  -- Term 2: `algSum(z) = ∑' n, (1/(n+1) - 1/√((n+1)² + z⁻¹))`
  let algTerm : ℕ → ℝ → ℝ := fun n z =>
    1 / ((n + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)
  let algTerm' : ℕ → ℝ → ℝ := fun n z =>
    -(1 / (2 * z ^ 2 * (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) ^ 3))
  have halg_deriv : HasDerivAt (fun z : ℝ => ∑' n : ℕ, algTerm n z) (∑' n : ℕ, algTerm' n μ) μ := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioi μ₀)
      (u := fun n : ℕ => (1 / (2 * μ₀ ^ 2)) * (((1 + n : ℕ) : ℝ)⁻¹ ^ 3))
      ((summable_hurwitzTail (p := 3) (by omega) 1).mul_left (1 / (2 * μ₀ ^ 2)))
      isOpen_Ioi (convex_Ioi μ₀).isPreconnected ?_ ?_ (y₀ := μ) (by simp [μ₀]; linarith) ?_ (by simp [μ₀]; linarith)
    · intro n y hy
      have hy0 : 0 < y := lt_trans hμ₀ hy
      have hs := hasDerivAt_sTerm n hy0
      have hsr_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹) := Real.sqrt_pos.mpr (by positivity)
      have hinv := (hs.inv hsr_pos.ne').const_sub (1 / ((n + 1 : ℕ) : ℝ))
      have hfn : algTerm n = fun z => 1 / ((n + 1 : ℕ) : ℝ) - (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹))⁻¹ := by
        funext z; simp [algTerm, one_div]
      rw [hfn]
      refine hinv.congr_deriv ?_
      dsimp only [algTerm']
      field_simp [hy0.ne', hsr_pos.ne']
    · intro n y hy
      have hy0 : 0 < y := lt_trans hμ₀ hy
      have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsr_ge : ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹) := by
        rw [Real.le_sqrt hx.le (by positivity)]; nlinarith [inv_pos.mpr hy0]
      have hsr_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹) := lt_of_lt_of_le hx hsr_ge
      dsimp only [algTerm']
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have hidx : ((1 + n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hidx, inv_pow, ← one_div (((n + 1 : ℕ) : ℝ) ^ 3), one_div_mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : μ₀ ^ 2 ≤ y ^ 2 := by nlinarith [show μ₀ < y from hy]
      have h2 : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹)) ^ 3 :=
        pow_le_pow_left₀ hx.le hsr_ge 3
      have h3 : (2 * μ₀ ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * y ^ 2) * (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹)) ^ 3 :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      linarith
    · have ha2 : (1 / Real.sqrt μ) ^ 2 = μ⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hμ.le, one_div]
      have heq : (fun n : ℕ => algTerm n μ) = algRowTerm (1 / Real.sqrt μ) := by
        funext n; unfold algTerm algRowTerm; rw [ha2]
      rw [heq]; exact summable_algRowTerm _
  -- Term 3: `expSum(z) = ∑' n, (c_n - 1 / (s_n(z) * (e^{2π s_n(z)} - 1)))`
  let expTerm : ℕ → ℝ → ℝ := fun n z =>
    1 / (((n + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1)) -
    1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹) *
      (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) - 1))
  let expTerm' : ℕ → ℝ → ℝ := fun n z =>
    -(1 / (2 * z ^ 2)) *
      (1 / ((Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) ^ 3 *
          (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) - 1)) +
       2 * Real.pi * Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) /
          ((((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹) *
            (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) - 1) ^ 2))
  have hexp_deriv : HasDerivAt (fun z : ℝ => ∑' n : ℕ, expTerm n z) (∑' n : ℕ, expTerm' n μ) μ := by
    have hgeom : Summable (fun n : ℕ => ((1 + 4 * Real.pi) / μ₀ ^ 2) * (Real.exp (-(2 * Real.pi))) ^ (n + 1)) := by
      have hr : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
      exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le hr)).mul_left _
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioi μ₀) hgeom
      isOpen_Ioi (convex_Ioi μ₀).isPreconnected ?_ ?_ (y₀ := μ) (by simp [μ₀]; linarith) ?_ (by simp [μ₀]; linarith)
    · intro n y hy
      have hy0 : 0 < y := lt_trans hμ₀ hy
      have hs := hasDerivAt_sTerm n hy0
      set sn := Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹)
      have hsn_pos : 0 < sn := Real.sqrt_pos.mpr (by positivity)
      have hsn_sq : sn ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹ := Real.sq_sqrt (by positivity)
      have hE : 1 < Real.exp (2 * Real.pi * sn) := Real.one_lt_exp_iff.mpr (by positivity)
      have hE_ne : Real.exp (2 * Real.pi * sn) - 1 ≠ 0 := by linarith
      have hd_e : HasDerivAt (fun z : ℝ => Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) - 1)
          (Real.exp (2 * Real.pi * sn) * (2 * Real.pi * -(1 / (2 * y ^ 2 * sn)))) y := by
        have h1 := (hs.const_mul (2 * Real.pi)).exp.sub_const 1
        refine h1.congr_deriv ?_; ring
      have hd_prod := hs.mul hd_e
      have hden_ne : sn * (Real.exp (2 * Real.pi * sn) - 1) ≠ 0 := mul_ne_zero hsn_pos.ne' hE_ne
      have hinv := (hd_prod.inv hden_ne).const_sub
        (1 / (((n + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1)))
      have hfn : expTerm n = fun z =>
          1 / (((n + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1)) -
          (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹) *
            (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + z⁻¹)) - 1))⁻¹ := by
        funext z; unfold expTerm; rw [one_div (Real.sqrt _ * _)]
      rw [hfn]
      refine hinv.congr_deriv ?_
      dsimp only [Pi.mul_apply, expTerm']
      have hsn_eq : Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹) = sn := rfl
      simp only [hsn_eq]
      rw [← hsn_sq]
      field_simp [hy0.ne', hsn_pos.ne', hE_ne]
      ring
    · intro n y hy
      have hy0 : 0 < y := lt_trans hμ₀ hy
      have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
      set sn := Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹)
      have hsn_ge_x : ((n + 1 : ℕ) : ℝ) ≤ sn := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [inv_pos.mpr hy0]
      have hsn1 : 1 ≤ sn := le_trans hx1 hsn_ge_x
      have hsub := exp_two_pi_sub_one_ge sn hsn1
      have hE_pos : 0 < Real.exp (2 * Real.pi * sn) := Real.exp_pos _
      have hE_m1_pos : 0 < Real.exp (2 * Real.pi * sn) - 1 := by linarith
      have hsn_sq : sn ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹ := Real.sq_sqrt (by positivity)
      have hpow : (Real.exp (-(2 * Real.pi))) ^ (n + 1) = (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have hexp_mono : Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (2 * Real.pi * sn) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsn_ge_x (by positivity))
      have hE_inv : (Real.exp (2 * Real.pi * sn))⁻¹ ≤ (Real.exp (-(2 * Real.pi))) ^ (n + 1) := by
        rw [hpow]; exact inv_anti₀ (Real.exp_pos _) hexp_mono
      -- Bound both terms cleanly by `2 / E` and `8π / E`!
      have ht1 : 1 / (sn ^ 3 * (Real.exp (2 * Real.pi * sn) - 1)) ≤ 2 * (Real.exp (2 * Real.pi * sn))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
        have hsn3 : 1 ≤ sn ^ 3 := one_le_pow₀ hsn1
        nlinarith
      have ht2 : 2 * Real.pi * Real.exp (2 * Real.pi * sn) /
          ((((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹) * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) ≤
          8 * Real.pi * (Real.exp (2 * Real.pi * sn))⁻¹ := by
        rw [← hsn_sq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
        have hsn2 : 1 ≤ sn ^ 2 := one_le_pow₀ hsn1
        have hsq_e : Real.exp (2 * Real.pi * sn) ^ 2 / 4 ≤ (Real.exp (2 * Real.pi * sn) - 1) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hsub 2
          linarith [show (Real.exp (2 * Real.pi * sn) / 2) ^ 2 = Real.exp (2 * Real.pi * sn) ^ 2 / 4 by ring]
        have h1 : Real.exp (2 * Real.pi * sn) ^ 2 ≤ 4 * (sn ^ 2 * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) := by
          have : (Real.exp (2 * Real.pi * sn) - 1) ^ 2 ≤ sn ^ 2 * (Real.exp (2 * Real.pi * sn) - 1) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hsn2
          linarith
        have hpi0 : 0 < Real.pi := Real.pi_pos
        nlinarith
      dsimp only [expTerm']
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hy_inv : 1 / (2 * y ^ 2) ≤ 1 / (2 * μ₀ ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [show μ₀ < y from hy])
      have hsum_le : 1 / (sn ^ 3 * (Real.exp (2 * Real.pi * sn) - 1)) +
          2 * Real.pi * Real.exp (2 * Real.pi * sn) /
            ((((n + 1 : ℕ) : ℝ) ^ 2 + y⁻¹) * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) ≤
          (2 + 8 * Real.pi) * (Real.exp (-(2 * Real.pi))) ^ (n + 1) := by
        calc _ ≤ 2 * (Real.exp (2 * Real.pi * sn))⁻¹ + 8 * Real.pi * (Real.exp (2 * Real.pi * sn))⁻¹ := add_le_add ht1 ht2
          _ = (2 + 8 * Real.pi) * (Real.exp (2 * Real.pi * sn))⁻¹ := by ring
          _ ≤ (2 + 8 * Real.pi) * (Real.exp (-(2 * Real.pi))) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hE_inv (by positivity)
      calc (1 / (2 * y ^ 2)) * _ ≤ (1 / (2 * μ₀ ^ 2)) * ((2 + 8 * Real.pi) * (Real.exp (-(2 * Real.pi))) ^ (n + 1)) :=
            mul_le_mul hy_inv hsum_le (by positivity) (by positivity)
        _ = ((1 + 4 * Real.pi) / μ₀ ^ 2) * (Real.exp (-(2 * Real.pi))) ^ (n + 1) := by ring
    · have ha2 : (1 / Real.sqrt μ) ^ 2 = μ⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hμ.le, one_div]
      have heq : (fun n : ℕ => expTerm n μ) = expRowTerm (1 / Real.sqrt μ) := by
        funext n; unfold expTerm expRowTerm; simp only [ha2]
      rw [heq]; exact summable_expRowTerm _
  -- Combine all three derivatives and equate with `hasDerivAt_bgwG hμ`!
  have hrow_deriv := (ht0_deriv.add (halg_deriv.const_mul (2 * Real.pi))).add (hexp_deriv.const_mul (4 * Real.pi))
  have hbgw_eq : bgwG =ᶠ[nhds μ] fun z =>
      t0 z + 2 * Real.pi * ∑' n : ℕ, algTerm n z + 4 * Real.pi * ∑' n : ℕ, expTerm n z := by
    filter_upwards [Ioi_mem_nhds hμ] with z hz
    rw [bgwG_eq_rowSum hz]
    unfold bgwGRowSum t0 algTerm expTerm algRowTerm expRowTerm
    have ha2 : (1 / Real.sqrt z) ^ 2 = z⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hz.le, one_div]
    have h1z : 1 / z⁻¹ = z := by rw [one_div, inv_inv]
    simp only [ha2, h1z]
  have hG_deriv2 := hrow_deriv.congr_of_eventuallyEq hbgw_eq
  have heq_d := (hasDerivAt_bgwG hμ).unique hG_deriv2
  rw [heq_d]
  unfold bgwGDerivRowSum
  have ha2 : (1 / Real.sqrt μ) ^ 2 = μ⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hμ.le, one_div]
  have ha4 : (1 / Real.sqrt μ) ^ 4 = (μ ^ 2)⁻¹ := by
    have : (1 / Real.sqrt μ) ^ 4 = ((1 / Real.sqrt μ) ^ 2) ^ 2 := by ring
    rw [this, ha2, inv_pow]
  have h1 : 2 * Real.pi * ∑' n : ℕ, algTerm' n μ =
      -(Real.pi * (1 / Real.sqrt μ) ^ 4 * ∑' n : ℕ, 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) ^ 3) := by
    have hrew : (fun n : ℕ => algTerm' n μ) = fun n =>
        (-(1 / (2 * μ ^ 2))) * (1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) ^ 3) := by
      funext n; dsimp only [algTerm']; rw [ha2]; ring
    rw [hrew, tsum_mul_left, ha4]
    have hc : 2 * Real.pi * -(1 / (2 * μ ^ 2)) = -(Real.pi * (μ ^ 2)⁻¹) := by
      field_simp [hμ.ne']
    set S := ∑' n : ℕ, 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) ^ 3
    calc 2 * Real.pi * (-(1 / (2 * μ ^ 2)) * S) = (2 * Real.pi * -(1 / (2 * μ ^ 2))) * S := by ring
      _ = -(Real.pi * (μ ^ 2)⁻¹) * S := by rw [hc]
      _ = -(Real.pi * (μ ^ 2)⁻¹ * S) := by ring
  have h2 : 4 * Real.pi * ∑' n : ℕ, expTerm' n μ =
      -(2 * Real.pi * (1 / Real.sqrt μ) ^ 4 * ∑' n : ℕ,
        (1 / ((Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) ^ 3 *
            (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) - 1)) +
         2 * Real.pi * Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) /
            ((((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2) *
              (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) - 1) ^ 2))) := by
    have hrew : (fun n : ℕ => expTerm' n μ) = fun n =>
        (-(1 / (2 * μ ^ 2))) *
          (1 / ((Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) ^ 3 *
              (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) - 1)) +
           2 * Real.pi * Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) /
              ((((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2) *
                (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) - 1) ^ 2)) := by
      funext n; dsimp only [expTerm']; simp only [ha2]
    rw [hrew, tsum_mul_left, ha4]
    have hc : 4 * Real.pi * -(1 / (2 * μ ^ 2)) = -(2 * Real.pi * (μ ^ 2)⁻¹) := by
      field_simp [hμ.ne']; ring
    set S := ∑' n : ℕ,
        (1 / ((Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) ^ 3 *
            (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) - 1)) +
         2 * Real.pi * Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) /
            ((((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2) *
              (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + (1 / Real.sqrt μ) ^ 2)) - 1) ^ 2))
    calc 4 * Real.pi * (-(1 / (2 * μ ^ 2)) * S) = (4 * Real.pi * -(1 / (2 * μ ^ 2))) * S := by ring
      _ = -(2 * Real.pi * (μ ^ 2)⁻¹) * S := by rw [hc]
      _ = -(2 * Real.pi * (μ ^ 2)⁻¹ * S) := by ring
  rw [h1, h2]
  ring

end BrezisGallouetC16a
