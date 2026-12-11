module

public import C16a.AnalyticCore
public import C16a.TransIv

/-!
# C16a.CertEvalBase

Foundational certificate-evaluation lemmas bridging `ScaledIv` arithmetic to:
1. Scaled Hurwitz zeta tails `N^{p-1} * hurwitzTail p N` via `checkHurwitzUpper`/`checkHurwitzLower`.
2. Alternating Hurwitz tail brackets for `∑' n, algRowTerm a (n + (N - 1))` and
   `∑' n, 1 / (√((N + n)² + a²))^3` from `binomHalf_alt_envelope`.
3. Closed-form exponential tail bounds for both `bgwG` and `bgwGDeriv` using `535 < exp(2π)`.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set Filter Topology

-- ==========================================================================
-- 1. Tight Lower Bound `535 < exp(2π)` & Exponential Tail Enclosures
-- ==========================================================================

theorem exp_two_pi_gt_535 : (535 : ℝ) < Real.exp (2 * Real.pi) := by
  have hb : (0 : Nat) < 10000000 := by omega
  have hpi_chk : checkPiHalfIv 10000000 12 15707900 15708020 = true := by decide
  have hpi := checkPiHalfIv_sound (k := 12) hb hpi_chk
  have h2pi_lo : (62831600 / 10000000 : ℝ) ≤ 2 * Real.pi := by
    have h1 := hpi.1; unfold scaledVal at h1; norm_num at h1 ⊢; linarith
  have hexp_chk : (5350000000 : Int) < (expPointIv 10000000 8 3 24 62831600).lo := by decide
  have hexp := expPointIv_sound (base := 10000000) (pow2m := 8) (m := 3) (K := 24)
    hb (by omega) rfl (n := 62831600) (by decide)
  have hlo : (535 : ℝ) < Real.exp (scaledVal 10000000 62831600) := by
    have h1 := hexp.1
    unfold scaledVal at h1 ⊢
    have h2 : (5350000000 : ℝ) < ((expPointIv 10000000 8 3 24 62831600).lo : ℝ) := by exact_mod_cast hexp_chk
    norm_num at h1 ⊢
    linarith
  have hsc : scaledVal 10000000 62831600 ≤ 2 * Real.pi := by unfold scaledVal; norm_num; linarith
  exact lt_of_lt_of_le hlo (Real.exp_le_exp.mpr hsc)

theorem expRowTerm_nonneg {a : ℝ} (n : ℕ) : 0 ≤ expRowTerm a n := by
  unfold expRowTerm
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsr : ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
    rw [Real.le_sqrt hx.le (by positivity)]; nlinarith [sq_nonneg a]
  have he1 : 0 < Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1 := by
    have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ)); linarith
  have he_le : Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1 ≤
      Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1 := by
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsr (by positivity : 0 ≤ 2 * Real.pi))]
  have hprod : ((n + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1) ≤
      Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) *
        (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1) :=
    mul_le_mul hsr he_le he1.le (le_trans hx.le hsr)
  linarith [one_div_le_one_div_of_le (by positivity) hprod]

private lemma tsum_geom_exp_tail (K : ℕ) :
    ∑' n : ℕ, (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) ≤ 1 / ((534 : ℝ) * (535 : ℝ) ^ K) := by
  have hr_pos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
  have hr_lt1 : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hrew : (fun n : ℕ => (Real.exp (-(2 * Real.pi))) ^ (n + K + 1)) =
      fun n => (Real.exp (-(2 * Real.pi))) ^ (K + 1) * (Real.exp (-(2 * Real.pi))) ^ n := by
    funext n; rw [← pow_add]; congr 1; omega
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  have he := exp_two_pi_gt_535
  have he_pos : 0 < Real.exp (2 * Real.pi) := Real.exp_pos _
  have hpow : (Real.exp (-(2 * Real.pi))) ^ (K + 1) = (Real.exp (2 * Real.pi))⁻¹ * ((Real.exp (2 * Real.pi)) ^ K)⁻¹ := by
    rw [Real.exp_neg, inv_pow, pow_succ, mul_inv, mul_comm]
  rw [hpow, Real.exp_neg]
  have hsimp : (Real.exp (2 * Real.pi))⁻¹ * ((Real.exp (2 * Real.pi)) ^ K)⁻¹ * (1 - (Real.exp (2 * Real.pi))⁻¹)⁻¹ =
      1 / ((Real.exp (2 * Real.pi) - 1) * (Real.exp (2 * Real.pi)) ^ K) := by
    have hne1 : Real.exp (2 * Real.pi) - 1 ≠ 0 := by linarith
    have hne2 : 1 - (Real.exp (2 * Real.pi))⁻¹ ≠ 0 := by
      have : (Real.exp (2 * Real.pi))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    field_simp [he_pos.ne', hne1, hne2]
  rw [hsimp]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hp : (535 : ℝ) ^ K ≤ (Real.exp (2 * Real.pi)) ^ K := pow_le_pow_left₀ (by norm_num) he.le K
  exact mul_le_mul (by linarith) hp (by positivity) (by linarith)

theorem expRowTerm_tail_bounds (a : ℝ) (K : ℕ) :
    0 ≤ ∑' n : ℕ, expRowTerm a (n + K) ∧
    ∑' n : ℕ, expRowTerm a (n + K) ≤ 2 / ((534 : ℝ) * (535 : ℝ) ^ K) := by
  constructor
  · exact tsum_nonneg fun n => expRowTerm_nonneg (n + K)
  · have hr_pos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
    have hr_lt1 : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hgeom : Summable (fun n : ℕ => (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1)) := by
      have h0 := (summable_nat_add_iff (K + 1)).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)
      refine (h0.mul_left 2).congr fun n => ?_
      have heq : n + (K + 1) = n + K + 1 := by omega
      rw [heq]
    have hsumm : Summable (fun n : ℕ => expRowTerm a (n + K)) :=
      (summable_nat_add_iff K).mpr (summable_expRowTerm a)
    have hle : ∑' n : ℕ, expRowTerm a (n + K) ≤ ∑' n : ℕ, (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) := by
      refine hsumm.tsum_le_tsum (fun n => ?_) hgeom
      unfold expRowTerm
      have hneg : 0 ≤ 1 / (Real.sqrt (((n + K + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) *
          (Real.exp (2 * Real.pi * Real.sqrt (((n + K + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1)) := by
        have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * Real.sqrt (((n + K + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))
        positivity
      have hx1 : (1 : ℝ) ≤ ((n + K + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (n + K))
      have hsub := exp_two_pi_sub_one_ge ((n + K + 1 : ℕ) : ℝ) hx1
      have hE_pos : 0 < Real.exp (2 * Real.pi * ((n + K + 1 : ℕ) : ℝ)) := Real.exp_pos _
      have hE_m1 : 0 < Real.exp (2 * Real.pi * ((n + K + 1 : ℕ) : ℝ)) - 1 := by linarith
      have hpow : (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) = (Real.exp (2 * Real.pi * ((n + K + 1 : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have h1 : 1 / (((n + K + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((n + K + 1 : ℕ) : ℝ)) - 1)) ≤
          2 * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) := by
        rw [hpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
        nlinarith
      linarith
    have hmul : ∑' n : ℕ, (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) =
        2 * ∑' n : ℕ, (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) := tsum_mul_left
    have hgt := tsum_geom_exp_tail K
    have h2 : 2 * (1 / ((534 : ℝ) * (535 : ℝ) ^ K)) = 2 / ((534 : ℝ) * (535 : ℝ) ^ K) := by ring
    linarith

/-- Exponential derivative summand in `bgwGDerivRowSum`. -/
noncomputable def expDerivTerm (a : ℝ) (n : ℕ) : ℝ :=
  let s := Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)
  1 / (s ^ 3 * (Real.exp (2 * Real.pi * s) - 1)) +
  2 * Real.pi * Real.exp (2 * Real.pi * s) / ((((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) * (Real.exp (2 * Real.pi * s) - 1) ^ 2)

theorem summable_expDerivTerm (a : ℝ) : Summable (expDerivTerm a) := by
  have hr_pos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
  have hr_lt1 : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hgeom : Summable (fun n : ℕ => (34 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)).mul_left 34
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
  · unfold expDerivTerm
    have h1 : 1 < Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    positivity
  · unfold expDerivTerm
    set sn := Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)
    have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    have hsn_ge : ((n + 1 : ℕ) : ℝ) ≤ sn := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [sq_nonneg a]
    have hsn1 : 1 ≤ sn := le_trans hx1 hsn_ge
    have hsn_sq : sn ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
    have hsub := exp_two_pi_sub_one_ge sn hsn1
    have hE_pos : 0 < Real.exp (2 * Real.pi * sn) := Real.exp_pos _
    have hE_m1 : 0 < Real.exp (2 * Real.pi * sn) - 1 := by linarith
    have hpow : (Real.exp (-(2 * Real.pi))) ^ (n + 1) = (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    have hE_inv : (Real.exp (2 * Real.pi * sn))⁻¹ ≤ (Real.exp (-(2 * Real.pi))) ^ (n + 1) := by
      rw [hpow]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsn_ge (by positivity)))
    have ht1 : 1 / (sn ^ 3 * (Real.exp (2 * Real.pi * sn) - 1)) ≤ 2 * (Real.exp (2 * Real.pi * sn))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
      have : 1 ≤ sn ^ 3 := one_le_pow₀ hsn1
      nlinarith
    have ht2 : 2 * Real.pi * Real.exp (2 * Real.pi * sn) /
        ((((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) ≤
        8 * Real.pi * (Real.exp (2 * Real.pi * sn))⁻¹ := by
      rw [← hsn_sq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
      have hsn2 : 1 ≤ sn ^ 2 := one_le_pow₀ hsn1
      have hsq_e : Real.exp (2 * Real.pi * sn) ^ 2 / 4 ≤ (Real.exp (2 * Real.pi * sn) - 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hsub 2
        linarith [show (Real.exp (2 * Real.pi * sn) / 2) ^ 2 = Real.exp (2 * Real.pi * sn) ^ 2 / 4 by ring]
      have h1 : Real.exp (2 * Real.pi * sn) ^ 2 ≤ 4 * (sn ^ 2 * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) := by
        have := le_mul_of_one_le_left (sq_nonneg (Real.exp (2 * Real.pi * sn) - 1)) hsn2
        linarith
      nlinarith [Real.pi_pos]
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    calc _ ≤ (2 + 8 * Real.pi) * (Real.exp (2 * Real.pi * sn))⁻¹ := by linarith
      _ ≤ 34 * (Real.exp (2 * Real.pi * sn))⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 34 * (Real.exp (-(2 * Real.pi))) ^ (n + 1) := mul_le_mul_of_nonneg_left hE_inv (by norm_num)

theorem expDerivTerm_tail_bounds (a : ℝ) (K : ℕ) :
    0 ≤ ∑' n : ℕ, expDerivTerm a (n + K) ∧
    ∑' n : ℕ, expDerivTerm a (n + K) ≤ 34 / ((534 : ℝ) * (535 : ℝ) ^ K) := by
  constructor
  · refine tsum_nonneg fun n => ?_
    unfold expDerivTerm
    have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * Real.sqrt (((n + K + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))
    positivity
  · have hr_pos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
    have hr_lt1 : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hgeom : Summable (fun n : ℕ => (34 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1)) := by
      have h0 := (summable_nat_add_iff (K + 1)).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)
      refine (h0.mul_left 34).congr fun n => ?_
      have heq : n + (K + 1) = n + K + 1 := by omega
      rw [heq]
    have hsumm : Summable (fun n : ℕ => expDerivTerm a (n + K)) :=
      (summable_nat_add_iff K).mpr (summable_expDerivTerm a)
    have hle : ∑' n : ℕ, expDerivTerm a (n + K) ≤ ∑' n : ℕ, (34 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) := by
      refine hsumm.tsum_le_tsum (fun n => ?_) hgeom
      unfold expDerivTerm
      set sn := Real.sqrt (((n + K + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)
      have hx1 : (1 : ℝ) ≤ ((n + K + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (n + K))
      have hsn_ge : ((n + K + 1 : ℕ) : ℝ) ≤ sn := by
        rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [sq_nonneg a]
      have hsn1 : 1 ≤ sn := le_trans hx1 hsn_ge
      have hsn_sq : sn ^ 2 = ((n + K + 1 : ℕ) : ℝ) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      have hsub := exp_two_pi_sub_one_ge sn hsn1
      have hE_pos : 0 < Real.exp (2 * Real.pi * sn) := Real.exp_pos _
      have hE_m1 : 0 < Real.exp (2 * Real.pi * sn) - 1 := by linarith
      have hpow : (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) = (Real.exp (2 * Real.pi * ((n + K + 1 : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have hE_inv : (Real.exp (2 * Real.pi * sn))⁻¹ ≤ (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) := by
        rw [hpow]
        exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsn_ge (by positivity)))
      have ht1 : 1 / (sn ^ 3 * (Real.exp (2 * Real.pi * sn) - 1)) ≤ 2 * (Real.exp (2 * Real.pi * sn))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
        have : 1 ≤ sn ^ 3 := one_le_pow₀ hsn1
        nlinarith
      have ht2 : 2 * Real.pi * Real.exp (2 * Real.pi * sn) /
          ((((n + K + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) ≤
          8 * Real.pi * (Real.exp (2 * Real.pi * sn))⁻¹ := by
        rw [← hsn_sq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
        have hsn2 : 1 ≤ sn ^ 2 := one_le_pow₀ hsn1
        have hsq_e : Real.exp (2 * Real.pi * sn) ^ 2 / 4 ≤ (Real.exp (2 * Real.pi * sn) - 1) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hsub 2
          linarith [show (Real.exp (2 * Real.pi * sn) / 2) ^ 2 = Real.exp (2 * Real.pi * sn) ^ 2 / 4 by ring]
        have h1 : Real.exp (2 * Real.pi * sn) ^ 2 ≤ 4 * (sn ^ 2 * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) := by
          have := le_mul_of_one_le_left (sq_nonneg (Real.exp (2 * Real.pi * sn) - 1)) hsn2
          linarith
        nlinarith [Real.pi_pos]
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      calc _ ≤ (2 + 8 * Real.pi) * (Real.exp (2 * Real.pi * sn))⁻¹ := by linarith
        _ ≤ 34 * (Real.exp (2 * Real.pi * sn))⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 34 * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) := mul_le_mul_of_nonneg_left hE_inv (by norm_num)
    have hmul : ∑' n : ℕ, (34 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) =
        34 * ∑' n : ℕ, (Real.exp (-(2 * Real.pi))) ^ (n + K + 1) := tsum_mul_left
    have hgt := tsum_geom_exp_tail K
    have h34 : 34 * (1 / ((534 : ℝ) * (535 : ℝ) ^ K)) = 34 / ((534 : ℝ) * (535 : ℝ) ^ K) := by ring
    linarith

-- ==========================================================================
-- 2. Scaled Hurwitz Zeta Enclosure Checker `N^{p-1} * hurwitzTail p N`
-- ==========================================================================

/-- Evaluate `∑_{k} cs[k] / (D * N^k)` as a `ScaledIv` by exact rational accumulation. -/
def evalScaledTailRatIv (base N D : Nat) (cs : List Int) : ScaledIv :=
  let rec loop : Nat → List Int → ScaledIv → ScaledIv
    | _, [], acc => acc
    | powN, c :: rest, acc =>
      loop (powN * N) rest (acc.add (ScaledIv.ofRat base c (D * powN)))
  loop 1 cs (ScaledIv.ofInt base 0)

private lemma evalScaledTailRatIv_loop_sound {base N D : Nat} (hb : 0 < base) (hN : 0 < N) (hD : 0 < D) :
    ∀ (k : Nat) (cs : List Int) (acc : ScaledIv) (v : ℝ),
      acc.contains base v →
      (evalScaledTailRatIv.loop base N D (N ^ k) cs acc).contains base
        (v + (∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) / ((N : ℝ) ^ (k + j))) / (D : ℝ))
  | _, [], acc, v, hv => by simpa [evalScaledTailRatIv.loop] using hv
  | k, c :: rest, acc, v, hv => by
    have hpow_pos : 0 < N ^ k := Nat.pow_pos hN
    have ht := ScaledIv.ofRat_sound hb c (Nat.mul_pos hD hpow_pos)
    have hadd := ScaledIv.add_sound hv ht
    have hnext : N ^ k * N = N ^ (k + 1) := by rw [pow_succ]
    simp only [evalScaledTailRatIv.loop, hnext]
    have hrec := evalScaledTailRatIv_loop_sound hb hN hD (k + 1) rest
      (acc.add (ScaledIv.ofRat base c (D * N ^ k))) (v + (c : ℝ) / ((D * N ^ k : Nat) : ℝ)) hadd
    have heq : v + (c : ℝ) / ((D * N ^ k : Nat) : ℝ) +
        (∑ j ∈ range rest.length, (rest.getD j 0 : ℝ) / (N : ℝ) ^ (k + 1 + j)) / (D : ℝ) =
        v + (∑ j ∈ range (c :: rest).length, ((c :: rest).getD j 0 : ℝ) / (N : ℝ) ^ (k + j)) / (D : ℝ) := by
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
        Nat.add_zero, Nat.cast_mul, Nat.cast_pow]
      have hcongr : (∑ j ∈ range rest.length, (rest.getD j 0 : ℝ) / (N : ℝ) ^ (k + (j + 1))) =
          ∑ j ∈ range rest.length, (rest.getD j 0 : ℝ) / (N : ℝ) ^ (k + 1 + j) := by
        refine Finset.sum_congr rfl fun j _ => by congr 2; omega
      rw [hcongr]
      have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have hNr : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne')
      field_simp [hDr, hNr]
      ring
    rwa [heq] at hrec

theorem evalScaledTailRatIv_sound {base N D : Nat} (hb : 0 < base) (hN : 0 < N) (hD : 0 < D)
    (p : Nat) (cs : List Int) :
    (evalScaledTailRatIv base N D cs).contains base ((N : ℝ) ^ (p - 1) * evalTailRat p D cs (N : ℝ)) := by
  have h0 := evalScaledTailRatIv_loop_sound (base := base) (N := N) (D := D) hb hN hD 0 cs
    (ScaledIv.ofInt base 0) 0 (by simpa using ScaledIv.ofInt_sound hb 0)
  have heq : (0 : ℝ) + (∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) / (N : ℝ) ^ (0 + j)) / (D : ℝ) =
      (N : ℝ) ^ (p - 1) * evalTailRat p D cs (N : ℝ) := by
    unfold evalTailRat
    rw [zero_add, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add, pow_add]
    have hNr : (N : ℝ) ^ (p - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
    have hNj : (N : ℝ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
    field_simp [hNr, hNj]
  rw [heq] at h0
  simpa [evalScaledTailRatIv] using h0

def checkHurwitzScaledIv (base p N Du Dl : Nat) (csu csl : List Int) (iv : ScaledIv) : Bool :=
  checkHurwitzUpper p N Du csu &&
  checkHurwitzLower p N Dl csl &&
  decide (0 < N ∧ 0 < Du ∧ 0 < Dl ∧
    iv.lo ≤ (evalScaledTailRatIv base N Dl csl).lo ∧
    (evalScaledTailRatIv base N Du csu).hi ≤ iv.hi)

theorem checkHurwitzScaledIv_sound {base p N Du Dl : Nat} (hb : 0 < base)
    {csu csl : List Int} {iv : ScaledIv}
    (hchk : checkHurwitzScaledIv base p N Du Dl csu csl iv = true) :
    iv.contains base ((N : ℝ) ^ (p - 1) * hurwitzTail p N) := by
  unfold checkHurwitzScaledIv at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hu, hl⟩, hN, hDu, hDl, hlo, hhi⟩
  have hup := checkHurwitzUpper_sound hu
  have hdn := checkHurwitzLower_sound hl
  have hivu := evalScaledTailRatIv_sound hb hN hDu p csu
  have hivl := evalScaledTailRatIv_sound hb hN hDl p csl
  have hNp : (0 : ℝ) ≤ (N : ℝ) ^ (p - 1) := by positivity
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · have h1 : scaledVal base iv.lo ≤ scaledVal base (evalScaledTailRatIv base N Dl csl).lo :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) hbr.le
    exact le_trans (le_trans h1 hivl.1) (mul_le_mul_of_nonneg_left hdn hNp)
  · have h2 : scaledVal base (evalScaledTailRatIv base N Du csu).hi ≤ scaledVal base iv.hi :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) hbr.le
    exact le_trans (mul_le_mul_of_nonneg_left hup hNp) (le_trans hivu.2 h2)

-- ==========================================================================
-- 3. Alternating Hurwitz Tail Brackets for `algRowTerm` & `1 / s^3`
-- ==========================================================================

/-- Exact rational numerator & denominator of `binomHalf 0 m = (2m-1)!! / (2m)!!`. -/
def binom0Pair : ℕ → Nat × Nat
  | 0 => (1, 1)
  | m + 1 =>
    let (p, q) := binom0Pair m
    let num := p * (2 * m + 1)
    let den := q * (2 * (m + 1))
    let g := Nat.gcd num den
    (num / g, den / g)

lemma binom0Pair_sound (m : ℕ) :
    let (p, q) := binom0Pair m
    0 < q ∧ ((p : ℝ) / (q : ℝ)) = binomHalf 0 m := by
  induction m with
  | zero => simp [binom0Pair, binomHalf]
  | succ m ih =>
    rcases hpq : binom0Pair m with ⟨p, q⟩
    rw [hpq] at ih
    rcases ih with ⟨hq, hval⟩
    simp only [binom0Pair, hpq, binomHalf, Nat.zero_add]
    set num := p * (2 * m + 1)
    set den := q * (2 * (m + 1))
    set g := Nat.gcd num den
    have hden_pos : 0 < den := Nat.mul_pos hq (by omega)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num hden_pos
    have hg_dvd_n : g ∣ num := Nat.gcd_dvd_left num den
    have hg_dvd_d : g ∣ den := Nat.gcd_dvd_right num den
    have hq'_pos : 0 < den / g := Nat.div_pos (Nat.le_of_dvd hden_pos hg_dvd_d) hg_pos
    refine ⟨hq'_pos, ?_⟩
    have hn_eq : ((num / g : Nat) : ℝ) * (g : ℝ) = (num : ℝ) := by exact_mod_cast Nat.div_mul_cancel hg_dvd_n
    have hd_eq : ((den / g : Nat) : ℝ) * (g : ℝ) = (den : ℝ) := by exact_mod_cast Nat.div_mul_cancel hg_dvd_d
    have hgr : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h2m : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← hval]
    have hdiv_g : ((num / g : Nat) : ℝ) / ((den / g : Nat) : ℝ) = (num : ℝ) / (den : ℝ) := by
      rw [← hn_eq, ← hd_eq, mul_div_mul_right _ _ hgr]
    rw [hdiv_g]
    dsimp only [num, den]
    push_cast; field_simp [hqr, h2m]

lemma binomHalf_one_eq (m : ℕ) : binomHalf 1 m = ((2 * m + 1 : ℕ) : ℝ) * binomHalf 0 m := by
  induction m with
  | zero => simp [binomHalf]
  | succ m ih =>
    unfold binomHalf
    rw [ih]
    have h1 : 2 * (1 + m) + 1 = 2 * (m + 1) + 1 := by omega
    have h2 : 2 * (0 + m) + 1 = 2 * m + 1 := by omega
    rw [h1, h2]
    ring

/-- Alternating Hurwitz tail bracket for `∑' n, algRowTerm a (n + (N - 1))` (`N ≥ 1`, `M_even = 2q`). -/
theorem algRow_tail_alt_bounds {a : ℝ} {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    let u := a ^ 2 / (N : ℝ) ^ 2
    (∑ m ∈ range (2 * q), (-1 : ℝ) ^ m * binomHalf 0 (m + 1) * u ^ (m + 1) *
        ((N : ℝ) ^ (2 * (m + 1)) * hurwitzTail (2 * (m + 1) + 1) N)) ≤
      ∑' n : ℕ, algRowTerm a (n + (N - 1)) ∧
    ∑' n : ℕ, algRowTerm a (n + (N - 1)) ≤
      ∑ m ∈ range (2 * q + 1), (-1 : ℝ) ^ m * binomHalf 0 (m + 1) * u ^ (m + 1) *
        ((N : ℝ) ^ (2 * (m + 1)) * hurwitzTail (2 * (m + 1) + 1) N) := by
  intro u
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm_id : ∀ (M : ℕ) (n : ℕ),
      let x := ((N + n : ℕ) : ℝ)
      (1 / x) * (1 - binomAltSum 0 (M + 1) (a ^ 2 / x ^ 2)) =
        ∑ m ∈ range M, (-1 : ℝ) ^ m * binomHalf 0 (m + 1) * a ^ (2 * (m + 1)) * (x⁻¹ ^ (2 * (m + 1) + 1)) := by
    intro M n x
    have hx : 0 < x := by dsimp only [x]; exact_mod_cast (by omega : 0 < N + n)
    unfold binomAltSum
    rw [Finset.sum_range_succ']
    have hb0 : binomHalf 0 0 = 1 := rfl
    simp only [pow_zero, one_mul, hb0]
    have hsub1 : (1 : ℝ) - (∑ m ∈ range M, (-1 : ℝ) ^ (m + 1) * binomHalf 0 (m + 1) * (a ^ 2 / x ^ 2) ^ (m + 1) + 1) =
        -(∑ m ∈ range M, (-1 : ℝ) ^ (m + 1) * binomHalf 0 (m + 1) * (a ^ 2 / x ^ 2) ^ (m + 1)) := by ring
    rw [hsub1, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ (-1 : ℝ) m, div_pow, ← pow_mul]
    have hpowx : x⁻¹ ^ (2 * (m + 1) + 1) = (1 / x) * (1 / (x ^ 2) ^ (m + 1)) := by
      rw [← pow_mul, pow_succ', inv_pow, one_div, one_div, mul_comm (x⁻¹)]
    rw [hpowx]
    ring
  have htsum_fin : ∀ M : ℕ,
      (∑' n : ℕ, ∑ m ∈ range M, (-1 : ℝ) ^ m * binomHalf 0 (m + 1) * a ^ (2 * (m + 1)) *
          (((N + n : ℕ) : ℝ)⁻¹ ^ (2 * (m + 1) + 1))) =
      ∑ m ∈ range M, (-1 : ℝ) ^ m * binomHalf 0 (m + 1) * u ^ (m + 1) *
          ((N : ℝ) ^ (2 * (m + 1)) * hurwitzTail (2 * (m + 1) + 1) N) := by
    intro M
    rw [Summable.tsum_finsetSum (fun m _ => (summable_hurwitzTail (p := 2 * (m + 1) + 1) (by omega) N).mul_left _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [tsum_mul_left]
    unfold hurwitzTail u
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hN2 : (N : ℝ) ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ hNpos.ne'
    field_simp [hN2]
  have halg_rew : ∀ n : ℕ,
      algRowTerm a (n + (N - 1)) =
        (1 / ((N + n : ℕ) : ℝ)) * (1 - (1 + a ^ 2 / ((N + n : ℕ) : ℝ) ^ 2) ^ (-((1 : ℝ) / 2))) := by
    intro n
    unfold algRowTerm
    have hidx : n + (N - 1) + 1 = N + n := by omega
    rw [hidx]
    set x := ((N + n : ℕ) : ℝ)
    have hx : 0 < x := by dsimp only [x]; exact_mod_cast (by omega : 0 < N + n)
    have harg : 0 < 1 + a ^ 2 / x ^ 2 := by positivity
    have hsr : Real.sqrt (x ^ 2 + a ^ 2) = x * Real.sqrt (1 + a ^ 2 / x ^ 2) := by
      have hm : x ^ 2 + a ^ 2 = x ^ 2 * (1 + a ^ 2 / x ^ 2) := by field_simp [hx.ne']
      rw [hm, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    rw [hsr, Real.rpow_neg harg.le, ← Real.sqrt_eq_rpow]
    have hsr_pos : 0 < Real.sqrt (1 + a ^ 2 / x ^ 2) := Real.sqrt_pos.mpr harg
    field_simp [hx.ne', hsr_pos.ne']
  have hsumm_alg : Summable (fun n : ℕ => algRowTerm a (n + (N - 1))) :=
    (summable_nat_add_iff (N - 1)).mpr (summable_algRowTerm a)
  constructor
  · rw [← htsum_fin (2 * q)]
    refine (summable_sum fun m _ => (summable_hurwitzTail (p := 2 * (m + 1) + 1) (by omega) N).mul_left _).tsum_le_tsum (fun n => ?_) hsumm_alg
    rw [halg_rew n, ← hterm_id (2 * q) n]
    have hx : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
    have hbound := binomHalf_alt_envelope (2 * q + 1) 0 (u := a ^ 2 / ((N + n : ℕ) : ℝ) ^ 2) (by positivity)
    have hsign : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hsign] at hbound
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one] at hbound
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [← htsum_fin (2 * q + 1)]
    refine hsumm_alg.tsum_le_tsum (fun n => ?_)
      (summable_sum fun m _ => (summable_hurwitzTail (p := 2 * (m + 1) + 1) (by omega) N).mul_left _)
    rw [halg_rew n, ← hterm_id (2 * q + 1) n]
    have hx : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
    have hbound := binomHalf_alt_envelope (2 * q + 2) 0 (u := a ^ 2 / ((N + n : ℕ) : ℝ) ^ 2) (by positivity)
    have hsign : (-1 : ℝ) ^ (2 * q + 2) = 1 := by
      have : 2 * q + 2 = 2 * (q + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [hsign] at hbound
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one] at hbound
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem summable_algDerivTerm (a : ℝ) :
    Summable (fun n : ℕ => 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_hurwitzTail (p := 3) (by omega) 1)
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsr : ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
    rw [Real.le_sqrt hx.le (by positivity)]; nlinarith [sq_nonneg a]
  have hidx : ((1 + n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hidx, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le hsr 3)

/-- Alternating Hurwitz tail bracket for `∑' n, 1 / (√((N + n)² + a²))^3` (`N ≥ 1`, `M_even = 2q`). -/
theorem algDeriv_tail_alt_bounds {a : ℝ} {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    let u := a ^ 2 / (N : ℝ) ^ 2
    (∑ m ∈ range (2 * q), (-1 : ℝ) ^ m * binomHalf 1 m * u ^ m *
        ((N : ℝ) ^ (2 * m + 2) * hurwitzTail (2 * m + 3) N) / ((N * N : ℕ) : ℝ)) ≤
      ∑' n : ℕ, 1 / (Real.sqrt (((n + (N - 1) + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3 ∧
    ∑' n : ℕ, 1 / (Real.sqrt (((n + (N - 1) + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3 ≤
      ∑ m ∈ range (2 * q + 1), (-1 : ℝ) ^ m * binomHalf 1 m * u ^ m *
        ((N : ℝ) ^ (2 * m + 2) * hurwitzTail (2 * m + 3) N) / ((N * N : ℕ) : ℝ) := by
  intro u
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm_id : ∀ (M : ℕ) (n : ℕ),
      let x := ((N + n : ℕ) : ℝ)
      (1 / x ^ 3) * binomAltSum 1 M (a ^ 2 / x ^ 2) =
        ∑ m ∈ range M, (-1 : ℝ) ^ m * binomHalf 1 m * a ^ (2 * m) * (x⁻¹ ^ (2 * m + 3)) := by
    intro M n x
    have hx : 0 < x := by dsimp only [x]; exact_mod_cast (by omega : 0 < N + n)
    unfold binomAltSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [div_pow, ← pow_mul]
    have hpowx : x⁻¹ ^ (2 * m + 3) = (1 / x ^ 3) * (1 / (x ^ 2) ^ m) := by
      rw [← pow_mul, pow_add, inv_pow, inv_pow, one_div, one_div, mul_comm (x ^ 3)⁻¹]
    rw [hpowx]; ring
  have htsum_fin : ∀ M : ℕ,
      (∑' n : ℕ, ∑ m ∈ range M, (-1 : ℝ) ^ m * binomHalf 1 m * a ^ (2 * m) *
          (((N + n : ℕ) : ℝ)⁻¹ ^ (2 * m + 3))) =
      ∑ m ∈ range M, (-1 : ℝ) ^ m * binomHalf 1 m * u ^ m *
          ((N : ℝ) ^ (2 * m + 2) * hurwitzTail (2 * m + 3) N) / ((N * N : ℕ) : ℝ) := by
    intro M
    rw [Summable.tsum_finsetSum (fun m _ => (summable_hurwitzTail (p := 2 * m + 3) (by omega) N).mul_left _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [tsum_mul_left]
    unfold hurwitzTail u
    rw [div_pow, ← pow_mul, ← pow_mul, pow_add (N : ℝ) (2 * m) 2]
    have hN2 : (N : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hNpos.ne'
    have hN1 : (N : ℝ) ≠ 0 := hNpos.ne'
    push_cast; field_simp [hN2, hN1]
  have hd_rew : ∀ n : ℕ,
      1 / (Real.sqrt (((n + (N - 1) + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3 =
        (1 / ((N + n : ℕ) : ℝ) ^ 3) * (1 + a ^ 2 / ((N + n : ℕ) : ℝ) ^ 2) ^ (-((3 : ℝ) / 2)) := by
    intro n
    have hidx : n + (N - 1) + 1 = N + n := by omega
    rw [hidx]
    set x := ((N + n : ℕ) : ℝ)
    have hx : 0 < x := by dsimp only [x]; exact_mod_cast (by omega : 0 < N + n)
    have harg : 0 < 1 + a ^ 2 / x ^ 2 := by positivity
    have hsr : Real.sqrt (x ^ 2 + a ^ 2) = x * Real.sqrt (1 + a ^ 2 / x ^ 2) := by
      have hm : x ^ 2 + a ^ 2 = x ^ 2 * (1 + a ^ 2 / x ^ 2) := by field_simp [hx.ne']
      rw [hm, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    rw [hsr, mul_pow, Real.rpow_neg harg.le]
    have h32 : (1 + a ^ 2 / x ^ 2) ^ ((3 : ℝ) / 2) = (Real.sqrt (1 + a ^ 2 / x ^ 2)) ^ 3 := by
      rw [show ((3 : ℝ) / 2) = ((1 : ℝ) / 2) * (3 : ℕ) by norm_num, Real.rpow_mul harg.le,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [h32]
    have hsr_pos : 0 < Real.sqrt (1 + a ^ 2 / x ^ 2) := Real.sqrt_pos.mpr harg
    field_simp [hx.ne', hsr_pos.ne']
  have hsumm_d : Summable (fun n : ℕ => 1 / (Real.sqrt (((n + (N - 1) + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3) :=
    (summable_nat_add_iff (N - 1)).mpr (summable_algDerivTerm a)
  constructor
  · rw [← htsum_fin (2 * q)]
    refine (summable_sum fun m _ => (summable_hurwitzTail (p := 2 * m + 3) (by omega) N).mul_left _).tsum_le_tsum (fun n => ?_) hsumm_d
    rw [hd_rew n, ← hterm_id (2 * q) n]
    have hx : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
    have hbound := binomHalf_alt_envelope (2 * q) 1 (u := a ^ 2 / ((N + n : ℕ) : ℝ) ^ 2) (by positivity)
    have hsign : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
    rw [hsign] at hbound
    have h3 : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hbound
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [← htsum_fin (2 * q + 1)]
    refine hsumm_d.tsum_le_tsum (fun n => ?_)
      (summable_sum fun m _ => (summable_hurwitzTail (p := 2 * m + 3) (by omega) N).mul_left _)
    rw [hd_rew n, ← hterm_id (2 * q + 1) n]
    have hx : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
    have hbound := binomHalf_alt_envelope (2 * q + 1) 1 (u := a ^ 2 / ((N + n : ℕ) : ℝ) ^ 2) (by positivity)
    have hsign : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hsign] at hbound
    have h3 : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hbound
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end BrezisGallouetC16a
