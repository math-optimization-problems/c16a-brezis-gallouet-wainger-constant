module

public import C16a.AnalyticCore
public import C16a.TransIv

/-!
# C16a.TailBound

Analytic upper bound `∀ δ ≥ 2^{22}, ∃ μ > 0, bgwPhi μ δ ≤ c16aUB` proved directly
from `bgwG_eq_rowSum` and `row_alg_tail_integral_le` at `N = 16`, with `μ = 1 / (δ * log δ)`.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set

private lemma log_two_gt : (6931 / 10000 : ℝ) < Real.log 2 := by
  have hb : (0 : Nat) < 1000000 := by omega
  have hK : (0 : Nat) < 20 := by omega
  have hpow : (2 : Nat) = 2 ^ 1 := rfl
  have hchk : checkLogIv 1000000 2 1 20 (ScaledIv.ofInt 1000000 2) ⟨693110, 693200⟩ = true := by decide
  have hlog := checkLogIv_sound hb hK hpow (ScaledIv.ofInt_sound hb 2) hchk
  have hlo : scaledVal 1000000 693110 ≤ Real.log 2 := hlog.1
  unfold scaledVal at hlo
  norm_num at hlo ⊢
  linarith

private lemma log_fifteen_lt : Real.log 15 < (271 / 100 : ℝ) := by
  have hb : (0 : Nat) < 1000000 := by omega
  have hK : (0 : Nat) < 20 := by omega
  have hpow : (4 : Nat) = 2 ^ 2 := rfl
  have hchk : checkLogIv 1000000 4 2 20 (ScaledIv.ofInt 1000000 15) ⟨2707500, 2708500⟩ = true := by decide
  have hlog := checkLogIv_sound hb hK hpow (ScaledIv.ofInt_sound hb 15) hchk
  have hhi : Real.log 15 ≤ scaledVal 1000000 2708500 := hlog.2
  unfold scaledVal at hhi
  norm_num at hhi ⊢
  linarith

private lemma pi_bounds_coarse : (3 : ℝ) < Real.pi ∧ Real.pi < (31418 / 10000 : ℝ) := by
  have hb : (0 : Nat) < 1000000 := by omega
  have hchk : checkPiHalfIv 1000000 10 1570700 1570850 = true := by decide
  have hpi := checkPiHalfIv_sound (k := 10) hb hchk
  have hlo : scaledVal 1000000 (2 * 1570700) ≤ Real.pi := hpi.1
  have hhi : Real.pi ≤ scaledVal 1000000 (2 * 1570850) := hpi.2
  unfold scaledVal at hlo hhi
  norm_num at hlo hhi ⊢
  exact ⟨by linarith, by linarith⟩

private lemma exp_two_pi_gt_400 : (400 : ℝ) < Real.exp (2 * Real.pi) := by
  have hpi : (3 : ℝ) < Real.pi := pi_bounds_coarse.1
  have h6 : (6 : ℝ) < 2 * Real.pi := by linarith
  have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h5
  norm_num at h5
  have hpow2 : ((2716 / 1000 : ℝ)) ^ 6 ≤ (Real.exp 1) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have he6 : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he6] at hpow2
  have h400 : (400 : ℝ) < (2716 / 1000 : ℝ) ^ 6 := by norm_num
  exact lt_trans (lt_of_lt_of_le h400 hpow2) (Real.exp_lt_exp.mpr h6)

private lemma harmonic16_val :
    (∑ k ∈ range 15, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) + 1 / (16 : ℝ) = 2436559 / 720720 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Analytic bound `(1/π) bgwG μ ≤ log(1/μ) + 91/100` for all `0 < μ ≤ 1 / 7000²`. -/
theorem bgwG_div_pi_tail_le {μ : ℝ} (hμ : 0 < μ) (hμ_small : μ ≤ 1 / (7000 : ℝ) ^ 2) :
    (1 / Real.pi) * bgwG μ ≤ Real.log (1 / μ) + 91 / 100 := by
  set a := 1 / Real.sqrt μ
  have ha_ge : (7000 : ℝ) ≤ a := by
    have hsr : Real.sqrt μ ≤ 1 / 7000 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hsr_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    dsimp only [a]
    rw [le_div_iff₀ hsr_pos]
    linarith
  have ha : 0 < a := by linarith
  have ha2 : a ^ 2 = 1 / μ := by dsimp only [a]; rw [div_pow, one_pow, Real.sq_sqrt hμ.le]
  rw [bgwG_eq_rowSum hμ]
  unfold bgwGRowSum
  -- 1) x = 0 term ≤ π² / 3
  have ht0 : Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) ≤
      Real.pi ^ 2 / 3 := by
    have hpi := pi_bounds_coarse.1
    have he : 1 < Real.exp (2 * Real.pi * a) := Real.one_lt_exp_iff.mpr (by positivity)
    have hcoth : (1 : ℝ) ≤ 1 + 2 / (Real.exp (2 * Real.pi * a) - 1) := by
      have : 0 ≤ 2 / (Real.exp (2 * Real.pi * a) - 1) := by positivity
      linarith
    have h1 : 1 / a ^ 2 ≤ Real.pi / a := by
      rw [div_le_div_iff₀ (by positivity) ha]; nlinarith
    have h2 : Real.pi / a ≤ (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) :=
      le_mul_of_one_le_right (by positivity) hcoth
    linarith
  -- 2) Algebraic sum split at N = 16: `≤ H_16 - 5 log 2 + log a + 32 / a`
  have halg : ∑' n : ℕ, algRowTerm a n ≤
      (2436559 / 720720 : ℝ) - 5 * Real.log 2 + Real.log a + 32 / a := by
    have hsplit := ((summable_algRowTerm a).hasSum).tsum_eq
    have hpart := (summable_algRowTerm a).sum_add_tsum_nat_add 15
    rw [← hpart]
    have hfin : ∑ n ∈ range 15, algRowTerm a n ≤ ∑ n ∈ range 15, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun n _ => ?_
      unfold algRowTerm
      have : 0 ≤ 1 / Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by positivity
      linarith
    have htail_eq : (∑' n : ℕ, algRowTerm a (n + 15)) =
        ∑' n : ℕ, (1 / ((16 + n : ℕ) : ℝ) - 1 / Real.sqrt (((16 + n : ℕ) : ℝ) ^ 2 + a ^ 2)) := by
      congr 1; funext n; unfold algRowTerm
      have hidx : (n + 15 + 1 : ℕ) = 16 + n := by omega
      rw [hidx]
    rw [htail_eq]
    have hint := row_alg_tail_integral_le (N := 16) ha (by omega)
    have hsr_le : Real.sqrt ((16 : ℝ) ^ 2 + a ^ 2) ≤ a + 16 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hlog_le : Real.log (((16 : ℝ) + Real.sqrt ((16 : ℝ) ^ 2 + a ^ 2)) / (2 * (16 : ℝ))) ≤
        Real.log a - 5 * Real.log 2 + 32 / a := by
      have harg_le : ((16 : ℝ) + Real.sqrt ((16 : ℝ) ^ 2 + a ^ 2)) / (2 * (16 : ℝ)) ≤
          (a / 32) * (1 + 32 / a) := by
        have h1 : (16 : ℝ) + Real.sqrt ((16 : ℝ) ^ 2 + a ^ 2) ≤ a + 32 := by linarith
        have h2 : (a / 32) * (1 + 32 / a) = (a + 32) / 32 := by field_simp [ha.ne']
        have h3 : (2 : ℝ) * 16 = 32 := by norm_num
        rw [h2, h3]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      have harg_pos : 0 < ((16 : ℝ) + Real.sqrt ((16 : ℝ) ^ 2 + a ^ 2)) / (2 * (16 : ℝ)) := by positivity
      have hl1 := Real.log_le_log harg_pos harg_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_div ha.ne' (by norm_num)] at hl1
      have h32 : Real.log 32 = 5 * Real.log 2 := by
        have : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        rw [this, Real.log_pow]; norm_num
      have hl2 : Real.log (1 + 32 / a) ≤ 32 / a := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 32 / a)
        linarith
      linarith
    have h16_pos : 0 ≤ 1 / Real.sqrt ((16 : ℝ) ^ 2 + a ^ 2) := by positivity
    have hh16 := harmonic16_val
    linarith
  -- 3) Exponential sum ≤ 2 / (e^{2π} - 1) ≤ 2 / 399
  have hexp : ∑' n : ℕ, expRowTerm a n ≤ 2 / 399 := by
    have hr_pos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
    have hr_lt1 : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hgeom : Summable (fun n : ℕ => (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + 1)) :=
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)).mul_left 2
    have hle : ∑' n : ℕ, expRowTerm a n ≤ ∑' n : ℕ, (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + 1) := by
      refine (summable_expRowTerm a).tsum_le_tsum (fun n => ?_) hgeom
      unfold expRowTerm
      have hneg : 0 ≤ 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) *
          (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1)) := by
        have h1 : 1 < Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) :=
          Real.one_lt_exp_iff.mpr (by positivity)
        positivity
      have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
      have hsub := exp_two_pi_sub_one_ge ((n + 1 : ℕ) : ℝ) hx1
      have hE_pos : 0 < Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) := Real.exp_pos _
      have hE_m1 : 0 < Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1 := by linarith
      have hpow : (Real.exp (-(2 * Real.pi))) ^ (n + 1) = (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have h1 : 1 / (((n + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1)) ≤
          2 * (Real.exp (-(2 * Real.pi))) ^ (n + 1) := by
        rw [hpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hE_pos]
        nlinarith
      linarith
    have hsum_geom : ∑' n : ℕ, (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + 1) =
        2 / (Real.exp (2 * Real.pi) - 1) := by
      have hrew : (fun n : ℕ => (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + 1)) =
          fun n => (2 * Real.exp (-(2 * Real.pi))) * (Real.exp (-(2 * Real.pi))) ^ n := by
        funext n; rw [pow_succ]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
      have he_gt := exp_two_pi_gt_400
      have hne1 : 1 - Real.exp (-(2 * Real.pi)) ≠ 0 := by linarith
      have hne2 : Real.exp (2 * Real.pi) - 1 ≠ 0 := by linarith
      rw [Real.exp_neg] at hne1 ⊢
      have he_pos : (Real.exp (2 * Real.pi)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne1, hne2, he_pos]
    have h399 : 2 / (Real.exp (2 * Real.pi) - 1) ≤ 2 / 399 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [exp_two_pi_gt_400])
    linarith
  -- Combine all three bounds and divide by `π`!
  have hpi := Real.pi_pos
  have hlog_a : 2 * Real.log a = Real.log (1 / μ) := by
    rw [← ha2, Real.log_pow]; norm_num
  have hdiv_eq : (1 / Real.pi) * (Real.pi ^ 2 / 3 + 2 * Real.pi * (∑' n, algRowTerm a n) +
      4 * Real.pi * (∑' n, expRowTerm a n)) =
      Real.pi / 3 + 2 * (∑' n, algRowTerm a n) + 4 * (∑' n, expRowTerm a n) := by
    field_simp [hpi.ne']
  have hstep1 : (1 / Real.pi) * ((Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1))) +
      2 * Real.pi * (∑' n, algRowTerm a n) + 4 * Real.pi * (∑' n, expRowTerm a n)) ≤
      Real.pi / 3 + 2 * (∑' n, algRowTerm a n) + 4 * (∑' n, expRowTerm a n) := by
    rw [← hdiv_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h32a : 32 / a ≤ 32 / 7000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha_ge
  have hpi_ub := pi_bounds_coarse.2
  have hl2 := log_two_gt
  have hnum : (31418 / 10000 : ℝ) / 3 + 2 * ((2436559 / 720720 : ℝ) - 5 * (6931 / 10000 : ℝ) + 32 / 7000) +
      4 * (2 / 399 : ℝ) ≤ 91 / 100 := by norm_num
  have ha_eq : 1 / Real.sqrt μ = a := rfl
  simp only [ha_eq]
  linarith

/-- Large-`δ` analytic tail: for ALL `δ ≥ 2^{22}`, there exists `μ > 0` with `bgwPhi μ δ ≤ c16aUB`. -/
theorem bgwPhi_tail_ge_2pow22 {δ : ℝ} (hδ : (4194304 : ℝ) ≤ δ) :
    ∃ μ : ℝ, 0 < μ ∧ bgwPhi μ δ ≤ c16aUB := by
  have hδ_pos : 0 < δ := by linarith
  have hlog2 := log_two_gt
  have hlog_ge : (1524 / 100 : ℝ) < Real.log δ := by
    have hpow : (2 : ℝ) ^ 22 = 4194304 := by norm_num
    have h1 : Real.log ((2 : ℝ) ^ 22) ≤ Real.log δ := Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlog_pos : 0 < Real.log δ := by linarith
  set μ := 1 / (δ * Real.log δ)
  have hμ : 0 < μ := by positivity
  refine ⟨μ, hμ, ?_⟩
  have hμ_small : μ ≤ 1 / (7000 : ℝ) ^ 2 := by
    dsimp only [μ]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have hG := bgwG_div_pi_tail_le hμ hμ_small
  have hinv_mu : 1 / μ = δ * Real.log δ := by dsimp only [μ]; rw [one_div_one_div]
  rw [hinv_mu, Real.log_mul hδ_pos.ne' hlog_pos.ne'] at hG
  have hmud : μ * δ = 1 / Real.log δ := by dsimp only [μ]; field_simp [hδ_pos.ne', hlog_pos.ne']
  unfold bgwPhi
  rw [hmud]
  have hlog1_ge : Real.log (Real.log δ) ≤ Real.log (1 + Real.log δ) :=
    Real.log_le_log hlog_pos (by linarith)
  have hlog_log_ub : Real.log (Real.log δ) ≤ (271 / 100 : ℝ) + Real.log δ / 15 - 1 := by
    have hdiv : Real.log δ = 15 * (Real.log δ / 15) := by ring
    rw [hdiv, Real.log_mul (by norm_num) (by positivity)]
    have h1 := log_fifteen_lt
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log δ / 15)
    linarith
  have hprod_le : (1 / Real.pi) * bgwG μ * (1 + 1 / Real.log δ) ≤
      (Real.log δ + Real.log (Real.log δ) + 91 / 100) * (1 + 1 / Real.log δ) :=
    mul_le_mul_of_nonneg_right hG (by positivity)
  have hexpand : (Real.log δ + Real.log (Real.log δ) + 91 / 100) * (1 + 1 / Real.log δ) -
      Real.log δ - Real.log (Real.log δ) =
      191 / 100 + (Real.log (Real.log δ) + 91 / 100) / Real.log δ := by
    field_simp [hlog_pos.ne']; ring
  have hfrac_le : (Real.log (Real.log δ) + 91 / 100) / Real.log δ ≤
      (262 / 100 : ℝ) / (1524 / 100 : ℝ) + 1 / 15 := by
    have hnum : Real.log (Real.log δ) + 91 / 100 ≤ 262 / 100 + Real.log δ / 15 := by linarith
    have h1 : (Real.log (Real.log δ) + 91 / 100) / Real.log δ ≤ (262 / 100 + Real.log δ / 15) / Real.log δ :=
      div_le_div_of_nonneg_right hnum hlog_pos.le
    have h2 : (262 / 100 + Real.log δ / 15) / Real.log δ = (262 / 100) / Real.log δ + 1 / 15 := by
      field_simp [hlog_pos.ne']
    have h3 : (262 / 100 : ℝ) / Real.log δ ≤ (262 / 100 : ℝ) / (1524 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_ge.le
    linarith
  have hc16 : (215 / 100 : ℝ) ≤ c16aUB := by unfold c16aUB; norm_num
  have hnum_final : (191 / 100 : ℝ) + ((262 / 100 : ℝ) / (1524 / 100 : ℝ) + 1 / 15) ≤ 215 / 100 := by
    norm_num
  linarith

end BrezisGallouetC16a
