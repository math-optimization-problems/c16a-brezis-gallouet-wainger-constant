module

public import C16a.Spec
public import C16a.RowSumDeriv

/-!
# C16a.AnalyticCore

Core analytic theorems for `C_{16a}`:
1. `evalTorus_sq_le_bgwG`: 2D Cauchy–Schwarz dual bound for every `u : ZeroMeanH2` and `μ > 0`.
2. `bgwPhi_le_of_endpoints`: Endpoint-maximum theorem on `[δL, δR] ⊆ [1, ∞)` via monotonicity of `bgwPhi'`.
3. `bgwPeak_le_of_concave`: Completing-the-square quadratic concavity bound on the peak interval `[δL, δR]`
   with linear multiplier `μ(δ) = μ₀ + c₁ * (δ - δ₀)`.
4. `lb_of_witness_mu`: Unconditional lower bound from the untruncated conditional extremal `u_μ ∈ ZeroMeanH2`.
5. `bgwPhi_tail_le_of_ge`: Analytic large-`δ` tail bound for `δ ≥ 2^{20}` directly from `bgwG_eq_rowSum`
   and `row_alg_tail_integral_le` (zero 2D lattice-point counting needed).
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set Filter Topology

/-- Dual upper-bound objective `Φ_μ(δ) = (1/π) G(μ)(1 + μ δ) - log δ - log(1 + log δ)`. -/
noncomputable def bgwPhi (μ δ : ℝ) : ℝ :=
  (1 / Real.pi) * bgwG μ * (1 + μ * δ) - Real.log δ - Real.log (1 + Real.log δ)

-- ==========================================================================
-- 1. Summability, Positivity & Cauchy–Schwarz Dual Bound
-- ==========================================================================

theorem grad_summable (u : ZeroMeanH2) :
    Summable (fun k : ℤ × ℤ => kNormSq k * ‖u.coeff k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => by unfold kNormSq; positivity) (fun k => ?_) u.h2_summable
  by_cases hk : k = (0, 0)
  · subst hk; simp [u.mean_zero]
  · have hge := kNormSq_ge_one hk
    have hsq : kNormSq k ≤ (kNormSq k) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

theorem coeff_norm_summable (u : ZeroMeanH2) : Summable (fun k : ℤ × ℤ => ‖u.coeff k‖) := by
  have hdom : Summable (fun k : ℤ × ℤ =>
      (if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k) ^ 2) + ((kNormSq k) ^ 2 * ‖u.coeff k‖ ^ 2)) :=
    summable_inv_kNormSq_sq.add u.h2_summable
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hdom
  by_cases hk : k = (0, 0)
  · subst hk; simp [u.mean_zero]
  · simp only [hk, ↓reduceIte]
    have hge := kNormSq_ge_one hk
    have hkn : 0 < kNormSq k := by linarith
    have ham : 0 ≤ (1 / kNormSq k - kNormSq k * ‖u.coeff k‖) ^ 2 := sq_nonneg _
    have hmul : (1 / kNormSq k) * (kNormSq k * ‖u.coeff k‖) = ‖u.coeff k‖ := by
      field_simp [hkn.ne']
    have hsq1 : (1 / kNormSq k) ^ 2 = 1 / (kNormSq k) ^ 2 := by rw [div_pow, one_pow]
    nlinarith [sq_nonneg (kNormSq k * ‖u.coeff k‖)]

theorem gradL2Sq_pos (u : ZeroMeanH2) : 0 < gradL2Sq u := by
  unfold gradL2Sq
  obtain ⟨k₀, hk₀⟩ := u.nonzero
  have hk₀_ne : k₀ ≠ (0, 0) := fun h => hk₀ (h ▸ u.mean_zero)
  have hge := kNormSq_ge_one hk₀_ne
  have hterm_pos : 0 < kNormSq k₀ * ‖u.coeff k₀‖ ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
  have htsum_pos : 0 < ∑' k : ℤ × ℤ, kNormSq k * ‖u.coeff k‖ ^ 2 := by
    have hle := (grad_summable u).le_tsum k₀ (fun k _ => by unfold kNormSq; positivity)
    exact lt_of_lt_of_le hterm_pos hle
  have hpi := Real.pi_pos
  have heq : (∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖u.coeff k‖ ^ 2) =
      ∑' k : ℤ × ℤ, kNormSq k * ‖u.coeff k‖ ^ 2 := rfl
  rw [heq]
  positivity

theorem one_le_freqRatio (u : ZeroMeanH2) : 1 ≤ freqRatio u := by
  unfold freqRatio
  have hpos := gradL2Sq_pos u
  rw [one_le_div hpos]
  unfold gradL2Sq lapL2Sq
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (grad_summable u).tsum_le_tsum (fun k => ?_) u.h2_summable
  by_cases hk : k = (0, 0)
  · subst hk; simp [u.mean_zero]
  · have hge := kNormSq_ge_one hk
    unfold kNormSq at hge
    have hsq : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

theorem bgwG_pos {μ : ℝ} (hμ : 0 < μ) : 0 < bgwG μ := by
  unfold bgwG
  have hle := (summable_bgwG hμ).le_tsum (1, 0) (fun k _ => by
    by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [hk, ↓reduceIte]; have := kNormSq_ge_one hk; positivity)
  have h10 : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) := by decide
  simp only [h10, ↓reduceIte, kNormSq, Int.cast_one, Int.cast_zero] at hle
  have hpos : (0 : ℝ) < 1 / ((1 ^ 2 + 0 ^ 2) * (1 + μ * (1 ^ 2 + 0 ^ 2))) := by positivity
  exact lt_of_lt_of_le hpos hle

/-- Core Cauchy–Schwarz dual bound for every `u : ZeroMeanH2`, `x : ℝ × ℝ`, and `μ > 0`. -/
theorem evalTorus_sq_le_bgwG (u : ZeroMeanH2) (x : ℝ × ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ‖evalTorus u x‖ ^ 2 ≤
      (1 / (4 * Real.pi)) * gradL2Sq u * ((1 / Real.pi) * bgwG μ * (1 + μ * freqRatio u)) := by
  -- Step 1: `‖evalTorus u x‖ ≤ ∑' k, ‖u.coeff k‖`
  have hnorm_le : ‖evalTorus u x‖ ≤ ∑' k : ℤ × ℤ, ‖u.coeff k‖ := by
    unfold evalTorus
    have hterm_norm : ∀ k : ℤ × ℤ,
        ‖u.coeff k * Complex.exp (Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))‖ = ‖u.coeff k‖ := by
      intro k
      rw [norm_mul]
      have hexp : ‖Complex.exp (Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))‖ = 1 := by
        have harg : Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) =
            (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
    have hsumm_n : Summable (fun k : ℤ × ℤ =>
        ‖u.coeff k * Complex.exp (Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))‖) := by
      simpa only [hterm_norm] using coeff_norm_summable u
    calc ‖∑' k : ℤ × ℤ, u.coeff k * Complex.exp (Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))‖
        ≤ ∑' k : ℤ × ℤ, ‖u.coeff k * Complex.exp (Complex.I * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))‖ :=
          norm_tsum_le_tsum_norm hsumm_n
      _ = ∑' k : ℤ × ℤ, ‖u.coeff k‖ := by simp only [hterm_norm]
  -- Step 2: AM-GM Cauchy–Schwarz: `(∑' k, ‖c_k‖)² ≤ bgwG μ * (S₁ + μ S₂)`
  set S1 := ∑' k : ℤ × ℤ, kNormSq k * ‖u.coeff k‖ ^ 2
  set S2 := ∑' k : ℤ × ℤ, (kNormSq k) ^ 2 * ‖u.coeff k‖ ^ 2
  have hS1_pos : 0 < S1 := by
    have hgp := gradL2Sq_pos u
    unfold gradL2Sq at hgp
    have hpi := Real.pi_pos
    have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_left h4pi).mp hgp
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun k => by unfold kNormSq; positivity
  have hG_pos : 0 < bgwG μ := bgwG_pos hμ
  have hW_pos : 0 < S1 + μ * S2 := by positivity
  set t := Real.sqrt ((S1 + μ * S2) / bgwG μ)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have h2s : Summable (fun k : ℤ × ℤ => (kNormSq k) ^ 2 * ‖u.coeff k‖ ^ 2) := u.h2_summable
  have hcs_lin : ∑' k : ℤ × ℤ, ‖u.coeff k‖ ≤ (t / 2) * bgwG μ + (1 / (2 * t)) * (S1 + μ * S2) := by
    have hdom_summ : Summable (fun k : ℤ × ℤ =>
        (t / 2) * (if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k * (1 + μ * kNormSq k))) +
        (1 / (2 * t)) * (kNormSq k * ‖u.coeff k‖ ^ 2 + μ * ((kNormSq k) ^ 2 * ‖u.coeff k‖ ^ 2))) :=
      ((summable_bgwG hμ).mul_left (t / 2)).add
        (((grad_summable u).add (h2s.mul_left μ)).mul_left (1 / (2 * t)))
    have hle_sum : ∑' k : ℤ × ℤ, ‖u.coeff k‖ ≤
        ∑' k : ℤ × ℤ, ((t / 2) * (if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k * (1 + μ * kNormSq k))) +
          (1 / (2 * t)) * (kNormSq k * ‖u.coeff k‖ ^ 2 + μ * ((kNormSq k) ^ 2 * ‖u.coeff k‖ ^ 2))) := by
      refine (coeff_norm_summable u).tsum_le_tsum (fun k => ?_) hdom_summ
      by_cases hk : k = (0, 0)
      · subst hk; simp [u.mean_zero]
      · simp only [hk, ↓reduceIte]
        have hge := kNormSq_ge_one hk
        set wk := kNormSq k * (1 + μ * kNormSq k)
        have hwk : 0 < wk := by positivity
        have hwk_eq : kNormSq k * ‖u.coeff k‖ ^ 2 + μ * ((kNormSq k) ^ 2 * ‖u.coeff k‖ ^ 2) =
            wk * ‖u.coeff k‖ ^ 2 := by dsimp only [wk]; ring
        rw [hwk_eq]
        have hsq_nn : 0 ≤ (t / Real.sqrt wk - Real.sqrt wk * ‖u.coeff k‖) ^ 2 := sq_nonneg _
        have hsr : 0 < Real.sqrt wk := Real.sqrt_pos.mpr hwk
        have hsr2 : Real.sqrt wk ^ 2 = wk := Real.sq_sqrt hwk.le
        have hcross : (t / Real.sqrt wk) * (Real.sqrt wk * ‖u.coeff k‖) = t * ‖u.coeff k‖ := by
          field_simp [hsr.ne']
        have hsq1 : (t / Real.sqrt wk) ^ 2 = t ^ 2 / wk := by rw [div_pow, hsr2]
        have hsq2 : (Real.sqrt wk * ‖u.coeff k‖) ^ 2 = wk * ‖u.coeff k‖ ^ 2 := by rw [mul_pow, hsr2]
        have h2am : 2 * (t * ‖u.coeff k‖) ≤ t ^ 2 / wk + wk * ‖u.coeff k‖ ^ 2 := by nlinarith
        have hdiv2t := div_le_div_of_nonneg_right h2am (by positivity : (0 : ℝ) ≤ 2 * t)
        have hlhs : 2 * (t * ‖u.coeff k‖) / (2 * t) = ‖u.coeff k‖ := by field_simp [ht_pos.ne']
        have hrhs : (t ^ 2 / wk + wk * ‖u.coeff k‖ ^ 2) / (2 * t) =
            (t / 2) * (1 / wk) + (1 / (2 * t)) * (wk * ‖u.coeff k‖ ^ 2) := by field_simp [ht_pos.ne', hwk.ne']
        linarith
    have hsplit : (∑' k : ℤ × ℤ, ((t / 2) * (if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k * (1 + μ * kNormSq k))) +
          (1 / (2 * t)) * (kNormSq k * ‖u.coeff k‖ ^ 2 + μ * ((kNormSq k) ^ 2 * ‖u.coeff k‖ ^ 2)))) =
        (t / 2) * bgwG μ + (1 / (2 * t)) * (S1 + μ * S2) := by
      rw [Summable.tsum_add ((summable_bgwG hμ).mul_left _) (((grad_summable u).add (h2s.mul_left μ)).mul_left _)]
      rw [tsum_mul_left, tsum_mul_left, Summable.tsum_add (grad_summable u) (h2s.mul_left μ), tsum_mul_left]
      rfl
    linarith
  have ht_eval : (t / 2) * bgwG μ + (1 / (2 * t)) * (S1 + μ * S2) = Real.sqrt (bgwG μ * (S1 + μ * S2)) := by
    have ht2 : t ^ 2 = (S1 + μ * S2) / bgwG μ := Real.sq_sqrt (by positivity)
    have hsr_mul : Real.sqrt (bgwG μ * (S1 + μ * S2)) = t * bgwG μ := by
      have hmul : bgwG μ * (S1 + μ * S2) = ((S1 + μ * S2) / bgwG μ) * (bgwG μ) ^ 2 := by
        field_simp [hG_pos.ne']
      rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq hG_pos.le]
    rw [hsr_mul]
    have hsum_eq : S1 + μ * S2 = t ^ 2 * bgwG μ := by
      rw [ht2]; field_simp [hG_pos.ne']
    rw [hsum_eq]
    field_simp [ht_pos.ne']
    ring
  have hsq_bound : ‖evalTorus u x‖ ^ 2 ≤ bgwG μ * (S1 + μ * S2) := by
    have h1 : ‖evalTorus u x‖ ≤ Real.sqrt (bgwG μ * (S1 + μ * S2)) := by linarith
    calc ‖evalTorus u x‖ ^ 2 ≤ (Real.sqrt (bgwG μ * (S1 + μ * S2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = bgwG μ * (S1 + μ * S2) := Real.sq_sqrt (by positivity)
  have hpi := Real.pi_pos
  have hfreq_eq : freqRatio u = S2 / S1 := by
    unfold freqRatio lapL2Sq gradL2Sq
    have h4pi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    exact mul_div_mul_left _ _ h4pi
  have hgrad_eq : gradL2Sq u = 4 * Real.pi ^ 2 * S1 := rfl
  have hfinal_eq : (1 / (4 * Real.pi)) * gradL2Sq u * ((1 / Real.pi) * bgwG μ * (1 + μ * freqRatio u)) =
      bgwG μ * (S1 + μ * S2) := by
    rw [hgrad_eq, hfreq_eq]
    field_simp [hpi.ne', hS1_pos.ne']
  linarith

/-- Reduction of `IsValidBGWConstant L` to pointwise `bgwPhi` upper bounds on `δ ≥ 1`. -/
theorem isValidBGWConstant_of_forall_delta {L : ℝ}
    (h : ∀ δ : ℝ, 1 ≤ δ → ∃ μ : ℝ, 0 < μ ∧ bgwPhi μ δ ≤ L) :
    IsValidBGWConstant L := by
  intro u x
  obtain ⟨μ, hμ, hphi⟩ := h (freqRatio u) (one_le_freqRatio u)
  have hcs := evalTorus_sq_le_bgwG u x hμ
  have hgpos := gradL2Sq_pos u
  have hpi := Real.pi_pos
  unfold bgwPhi at hphi
  have hle : (1 / Real.pi) * bgwG μ * (1 + μ * freqRatio u) ≤
      Real.log (freqRatio u) + Real.log (1 + Real.log (freqRatio u)) + L := by linarith
  have hfac : 0 ≤ (1 / (4 * Real.pi)) * gradL2Sq u := by positivity
  exact le_trans hcs (mul_le_mul_of_nonneg_left hle hfac)

-- ==========================================================================
-- 2. Convexity of `bgwPhi μ` on `[δL, δR] ⊆ [1, ∞)`
-- ==========================================================================

private lemma hasDerivAt_bgwPhi (μ : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    HasDerivAt (bgwPhi μ)
      ((1 / Real.pi) * bgwG μ * μ - 1 / δ - 1 / (δ * (1 + Real.log δ))) δ := by
  have hδ0 : 0 < δ := by linarith
  have hlog_nn : 0 ≤ Real.log δ := Real.log_nonneg hδ
  have h1log : 0 < 1 + Real.log δ := by linarith
  have hlin : HasDerivAt (fun d : ℝ => (1 / Real.pi) * bgwG μ * (1 + μ * d))
      ((1 / Real.pi) * bgwG μ * μ) δ := by
    have h1 := ((hasDerivAt_id δ).const_mul μ).const_add 1
    simpa [mul_comm, mul_left_comm] using h1.const_mul ((1 / Real.pi) * bgwG μ)
  have hd_log : HasDerivAt Real.log (δ⁻¹) δ := Real.hasDerivAt_log hδ0.ne'
  have hd_log2 : HasDerivAt (fun d : ℝ => Real.log (1 + Real.log d))
      (δ⁻¹ / (1 + Real.log δ)) δ := (hd_log.const_add 1).log h1log.ne'
  have htot := (hlin.sub hd_log).sub hd_log2
  refine htot.congr_deriv ?_
  field_simp [hδ0.ne', h1log.ne']

/-- Convexity endpoint principle: for `1 ≤ δL ≤ δ ≤ δR`, `bgwPhi μ δ ≤ max (bgwPhi μ δL) (bgwPhi μ δR)`. -/
theorem bgwPhi_le_of_endpoints {μ δL δR L : ℝ} (h1 : 1 ≤ δL)
    (hL : bgwPhi μ δL ≤ L) (hR : bgwPhi μ δR ≤ L) :
    ∀ δ ∈ Icc δL δR, bgwPhi μ δ ≤ L := by
  intro δ hδ
  let Φ' : ℝ → ℝ := fun d => (1 / Real.pi) * bgwG μ * μ - 1 / d - 1 / (d * (1 + Real.log d))
  have hmono' : ∀ a b : ℝ, 1 ≤ a → a ≤ b → Φ' a ≤ Φ' b := by
    intro a b ha hab
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have hla : 0 ≤ Real.log a := Real.log_nonneg ha
    have hlb : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
    have h1a : 0 < 1 + Real.log a := by linarith
    have h1b : 0 < 1 + Real.log b := by linarith
    have hinv1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha0 hab
    have hprod : a * (1 + Real.log a) ≤ b * (1 + Real.log b) :=
      mul_le_mul hab (by linarith) h1a.le hb0.le
    have hinv2 : 1 / (b * (1 + Real.log b)) ≤ 1 / (a * (1 + Real.log a)) :=
      one_div_le_one_div_of_le (by positivity) hprod
    dsimp only [Φ']; linarith
  by_cases hsign : Φ' δ ≤ 0
  · have hanti : AntitoneOn (bgwPhi μ) (Icc δL δ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc δL δ)
        (fun t ht => (hasDerivAt_bgwPhi μ (le_trans h1 ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_bgwPhi μ (le_trans h1 (interior_subset ht).1)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' := interior_subset ht
      rw [(hasDerivAt_bgwPhi μ (le_trans h1 ht'.1)).deriv]
      exact le_trans (hmono' t δ (le_trans h1 ht'.1) ht'.2) hsign
    exact le_trans (hanti ⟨le_refl δL, hδ.1⟩ ⟨hδ.1, le_refl δ⟩ hδ.1) hL
  · have hge0 : 0 ≤ Φ' δ := le_of_not_ge hsign
    have hmono : MonotoneOn (bgwPhi μ) (Icc δ δR) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc δ δR)
        (fun t ht => (hasDerivAt_bgwPhi μ (le_trans h1 (le_trans hδ.1 ht.1))).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_bgwPhi μ (le_trans h1 (le_trans hδ.1 (interior_subset ht).1))).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' := interior_subset ht
      rw [(hasDerivAt_bgwPhi μ (le_trans h1 (le_trans hδ.1 ht'.1))).deriv]
      exact le_trans hge0 (hmono' δ t (le_trans h1 hδ.1) ht'.1)
    exact le_trans (hmono ⟨le_refl δ, hδ.2⟩ ⟨hδ.2, le_refl δR⟩ hδ.2) hR

-- ==========================================================================
-- 3. Linear-Multiplier Peak Concavity (Completing the Square!)
-- ==========================================================================

/-- Peak slice `H(δ) = Φ_{μ₀ + c₁ (δ - δ₀)}(δ)`. -/
noncomputable def bgwPeak (μ₀ δ₀ c₁ δ : ℝ) : ℝ :=
  bgwPhi (μ₀ + c₁ * (δ - δ₀)) δ

/-- Exact first derivative `H'(δ)` of the linear-multiplier peak slice. -/
noncomputable def bgwPeakDeriv (μ₀ δ₀ c₁ δ : ℝ) : ℝ :=
  let μ := μ₀ + c₁ * (δ - δ₀)
  (1 / Real.pi) * (c₁ * bgwGDeriv μ * (1 + μ * δ) + bgwG μ * (c₁ * δ + μ)) -
    1 / δ - 1 / (δ * (1 + Real.log δ))

/-- Exact second derivative `H''(δ)` of the linear-multiplier peak slice. -/
noncomputable def bgwPeakDeriv2 (μ₀ δ₀ c₁ δ : ℝ) : ℝ :=
  let μ := μ₀ + c₁ * (δ - δ₀)
  (1 / Real.pi) * (c₁ ^ 2 * bgwGDeriv2 μ * (1 + μ * δ) +
      2 * c₁ * bgwGDeriv μ * (c₁ * δ + μ) + 2 * c₁ * bgwG μ) +
    1 / δ ^ 2 + (2 + Real.log δ) / (δ ^ 2 * (1 + Real.log δ) ^ 2)

private lemma hasDerivAt_bgwPeak {μ₀ δ₀ c₁ δ : ℝ} (hδ : 1 ≤ δ)
    (hμ : 0 < μ₀ + c₁ * (δ - δ₀)) :
    HasDerivAt (bgwPeak μ₀ δ₀ c₁) (bgwPeakDeriv μ₀ δ₀ c₁ δ) δ := by
  have hδ0 : 0 < δ := by linarith
  have h1log : 0 < 1 + Real.log δ := by linarith [Real.log_nonneg hδ]
  have hd_mu : HasDerivAt (fun d : ℝ => μ₀ + c₁ * (d - δ₀)) c₁ δ := by
    simpa using (((hasDerivAt_id δ).sub_const δ₀).const_mul c₁).const_add μ₀
  have hd_G : HasDerivAt (fun d : ℝ => bgwG (μ₀ + c₁ * (d - δ₀)))
      (bgwGDeriv (μ₀ + c₁ * (δ - δ₀)) * c₁) δ := by
    simpa [Function.comp_def] using (hasDerivAt_bgwG hμ).comp δ hd_mu
  have hd_u : HasDerivAt (fun d : ℝ => 1 + (μ₀ + c₁ * (d - δ₀)) * d)
      (c₁ * δ + (μ₀ + c₁ * (δ - δ₀))) δ := by
    have h1 := (hd_mu.fun_mul (hasDerivAt_id δ)).const_add 1
    refine h1.congr_deriv ?_; simp
  have hd_prod := ((hd_G.fun_mul hd_u).const_mul (1 / Real.pi))
  have hd_log : HasDerivAt Real.log (δ⁻¹) δ := Real.hasDerivAt_log hδ0.ne'
  have hd_log2 : HasDerivAt (fun d : ℝ => Real.log (1 + Real.log d))
      (δ⁻¹ / (1 + Real.log δ)) δ := (hd_log.const_add 1).log h1log.ne'
  have htot := (hd_prod.fun_sub hd_log).fun_sub hd_log2
  have hfn : bgwPeak μ₀ δ₀ c₁ = fun d : ℝ =>
      (1 / Real.pi) * (bgwG (μ₀ + c₁ * (d - δ₀)) * (1 + (μ₀ + c₁ * (d - δ₀)) * d)) -
        Real.log d - Real.log (1 + Real.log d) := by
    funext d; unfold bgwPeak bgwPhi; ring
  rw [hfn]
  refine htot.congr_deriv ?_
  unfold bgwPeakDeriv
  field_simp [hδ0.ne', h1log.ne']

private lemma hasDerivAt_bgwPeakDeriv {μ₀ δ₀ c₁ δ : ℝ} (hδ : 1 ≤ δ)
    (hμ : 0 < μ₀ + c₁ * (δ - δ₀)) :
    HasDerivAt (bgwPeakDeriv μ₀ δ₀ c₁) (bgwPeakDeriv2 μ₀ δ₀ c₁ δ) δ := by
  have hδ0 : 0 < δ := by linarith
  have h1log : 0 < 1 + Real.log δ := by linarith [Real.log_nonneg hδ]
  have hd_mu : HasDerivAt (fun d : ℝ => μ₀ + c₁ * (d - δ₀)) c₁ δ := by
    simpa using (((hasDerivAt_id δ).sub_const δ₀).const_mul c₁).const_add μ₀
  have hd_G : HasDerivAt (fun d : ℝ => bgwG (μ₀ + c₁ * (d - δ₀)))
      (bgwGDeriv (μ₀ + c₁ * (δ - δ₀)) * c₁) δ := by
    simpa [Function.comp_def] using (hasDerivAt_bgwG hμ).comp δ hd_mu
  have hd_G' : HasDerivAt (fun d : ℝ => bgwGDeriv (μ₀ + c₁ * (d - δ₀)))
      (bgwGDeriv2 (μ₀ + c₁ * (δ - δ₀)) * c₁) δ := by
    simpa [Function.comp_def] using (hasDerivAt_bgwGDeriv hμ).comp δ hd_mu
  have hd_u : HasDerivAt (fun d : ℝ => 1 + (μ₀ + c₁ * (d - δ₀)) * d)
      (c₁ * δ + (μ₀ + c₁ * (δ - δ₀))) δ := by
    have h1 := (hd_mu.fun_mul (hasDerivAt_id δ)).const_add 1
    refine h1.congr_deriv ?_; simp
  have hd_u' : HasDerivAt (fun d : ℝ => c₁ * d + (μ₀ + c₁ * (d - δ₀))) (2 * c₁) δ := by
    have h1 := ((hasDerivAt_id δ).const_mul c₁).fun_add hd_mu
    refine h1.congr_deriv ?_; ring
  have hd_t1 := ((hd_G'.const_mul c₁).fun_mul hd_u).fun_add (hd_G.fun_mul hd_u')
  have hd_p1 := hd_t1.const_mul (1 / Real.pi)
  have hd_inv1 : HasDerivAt (fun d : ℝ => 1 / d) (-(δ ^ 2)⁻¹) δ := by
    have hfn : (fun d : ℝ => 1 / d) = fun d => d⁻¹ := by funext d; rw [one_div]
    rw [hfn]; exact hasDerivAt_inv hδ0.ne'
  have hd_den2 : HasDerivAt (fun d : ℝ => d * (1 + Real.log d))
      (1 * (1 + Real.log δ) + δ * δ⁻¹) δ :=
    (hasDerivAt_id δ).fun_mul ((Real.hasDerivAt_log hδ0.ne').const_add 1)
  have hd_inv2 : HasDerivAt (fun d : ℝ => 1 / (d * (1 + Real.log d)))
      (-(1 * (1 + Real.log δ) + δ * δ⁻¹) / (δ * (1 + Real.log δ)) ^ 2) δ := by
    have hfn : (fun d : ℝ => 1 / (d * (1 + Real.log d))) = fun d => (d * (1 + Real.log d))⁻¹ := by
      funext d; rw [one_div]
    rw [hfn]; exact hd_den2.inv (by positivity)
  have htot := (hd_p1.fun_sub hd_inv1).fun_sub hd_inv2
  refine htot.congr_deriv ?_
  unfold bgwPeakDeriv2
  field_simp [hδ0.ne', h1log.ne', Real.pi_pos.ne']
  ring

/-- Completing-the-square global peak bound: if `H''(δ) ≤ -m < 0` on `[δL, δR]` with `δ₀ ∈ [δL, δR]`,
    then `∀ δ ∈ [δL, δR], H(δ) ≤ H(δ₀) + (H'(δ₀))² / (2 m)`! -/
theorem bgwPeak_le_of_concave {μ₀ δ₀ c₁ δL δR m : ℝ} (hm : 0 < m)
    (h1 : 1 ≤ δL) (hδ₀ : δ₀ ∈ Icc δL δR)
    (hμ_pos : ∀ δ ∈ Icc δL δR, 0 < μ₀ + c₁ * (δ - δ₀))
    (hconc : ∀ δ ∈ Icc δL δR, bgwPeakDeriv2 μ₀ δ₀ c₁ δ ≤ -m) :
    ∀ δ ∈ Icc δL δR,
      bgwPeak μ₀ δ₀ c₁ δ ≤ bgwPeak μ₀ δ₀ c₁ δ₀ + (bgwPeakDeriv μ₀ δ₀ c₁ δ₀) ^ 2 / (2 * m) := by
  let q : ℝ → ℝ := fun δ =>
    bgwPeak μ₀ δ₀ c₁ δ₀ + bgwPeakDeriv μ₀ δ₀ c₁ δ₀ * (δ - δ₀) - (m / 2) * (δ - δ₀) ^ 2 - bgwPeak μ₀ δ₀ c₁ δ
  let q' : ℝ → ℝ := fun δ =>
    bgwPeakDeriv μ₀ δ₀ c₁ δ₀ - m * (δ - δ₀) - bgwPeakDeriv μ₀ δ₀ c₁ δ
  have hq0 : q δ₀ = 0 := by simp [q]
  have hq'0 : q' δ₀ = 0 := by simp [q']
  have hdq : ∀ δ ∈ Icc δL δR, HasDerivAt q (q' δ) δ := by
    intro δ hδ
    have hlin : HasDerivAt (fun d : ℝ => bgwPeak μ₀ δ₀ c₁ δ₀ + bgwPeakDeriv μ₀ δ₀ c₁ δ₀ * (d - δ₀))
        (bgwPeakDeriv μ₀ δ₀ c₁ δ₀) δ := by
      simpa using (((hasDerivAt_id δ).sub_const δ₀).const_mul (bgwPeakDeriv μ₀ δ₀ c₁ δ₀)).const_add
        (bgwPeak μ₀ δ₀ c₁ δ₀)
    have hsq : HasDerivAt (fun d : ℝ => (m / 2) * (d - δ₀) ^ 2) (m * (δ - δ₀)) δ := by
      have h1 := (((hasDerivAt_id δ).sub_const δ₀).fun_pow 2).const_mul (m / 2)
      refine h1.congr_deriv ?_; simp; ring
    exact (hlin.sub hsq).sub (hasDerivAt_bgwPeak (le_trans h1 hδ.1) (hμ_pos δ hδ))
  have hdq' : ∀ δ ∈ Icc δL δR, HasDerivAt q' (-m - bgwPeakDeriv2 μ₀ δ₀ c₁ δ) δ := by
    intro δ hδ
    have hlin : HasDerivAt (fun d : ℝ => bgwPeakDeriv μ₀ δ₀ c₁ δ₀ - m * (d - δ₀)) (-m) δ := by
      have h1 := (((hasDerivAt_id δ).sub_const δ₀).const_mul m).const_sub (bgwPeakDeriv μ₀ δ₀ c₁ δ₀)
      refine h1.congr_deriv ?_; simp
    exact hlin.sub (hasDerivAt_bgwPeakDeriv (le_trans h1 hδ.1) (hμ_pos δ hδ))
  have hq'_mono : MonotoneOn q' (Icc δL δR) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc δL δR)
      (fun t ht => (hdq' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdq' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hdq' t ht').deriv]
    linarith [hconc t ht']
  intro δ hδ
  have hq_nn : 0 ≤ q δ := by
    rcases le_total δ₀ δ with hle | hle
    · have hmono : MonotoneOn q (Icc δ₀ δ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc δ₀ δ)
          (fun t ht => (hdq t ⟨le_trans hδ₀.1 ht.1, le_trans ht.2 hδ.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hdq t ⟨le_trans hδ₀.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hδ.2⟩).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have ht' := interior_subset ht
        rw [(hdq t ⟨le_trans hδ₀.1 ht'.1, le_trans ht'.2 hδ.2⟩).deriv]
        have := hq'_mono hδ₀ ⟨le_trans hδ₀.1 ht'.1, le_trans ht'.2 hδ.2⟩ ht'.1
        linarith
      have := hmono ⟨le_refl δ₀, hle⟩ ⟨hle, le_refl δ⟩ hle
      linarith
    · have hanti : AntitoneOn q (Icc δ δ₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc δ δ₀)
          (fun t ht => (hdq t ⟨le_trans hδ.1 ht.1, le_trans ht.2 hδ₀.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hdq t ⟨le_trans hδ.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hδ₀.2⟩).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have ht' := interior_subset ht
        rw [(hdq t ⟨le_trans hδ.1 ht'.1, le_trans ht'.2 hδ₀.2⟩).deriv]
        have := hq'_mono ⟨le_trans hδ.1 ht'.1, le_trans ht'.2 hδ₀.2⟩ hδ₀ ht'.2
        linarith
      have := hanti ⟨le_refl δ, hle⟩ ⟨hle, le_refl δ₀⟩ hle
      linarith
  -- Completing the square: `a * x - (m/2) * x^2 ≤ a^2 / (2 m)`!
  have hsq : 0 ≤ (m * (δ - δ₀) - bgwPeakDeriv μ₀ δ₀ c₁ δ₀) ^ 2 / (2 * m) := by positivity
  dsimp only [q] at hq_nn
  have halg : bgwPeakDeriv μ₀ δ₀ c₁ δ₀ * (δ - δ₀) - (m / 2) * (δ - δ₀) ^ 2 =
      (bgwPeakDeriv μ₀ δ₀ c₁ δ₀) ^ 2 / (2 * m) - (m * (δ - δ₀) - bgwPeakDeriv μ₀ δ₀ c₁ δ₀) ^ 2 / (2 * m) := by
    field_simp [hm.ne']; ring
  linarith

-- ==========================================================================
-- 4. Unconditional Lower Bound via the Untruncated Conditional Extremal `u_μ`
-- ==========================================================================

/-- Untruncated conditional extremal `c_k = 1 / (|k|² (1 + μ |k|²))` in `ZeroMeanH2`. -/
noncomputable def extremalH2 {μ : ℝ} (hμ : 0 < μ) : ZeroMeanH2 where
  coeff := fun k => if k = (0, 0) then 0 else ((1 / (kNormSq k * (1 + μ * kNormSq k)) : ℝ) : ℂ)
  mean_zero := by simp
  h2_summable := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_inv_kNormSq_sq.mul_left (1 / μ ^ 2))
    by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [hk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      have hge := kNormSq_ge_one hk
      have hpos : 0 < 1 / (kNormSq k * (1 + μ * kNormSq k)) := by positivity
      rw [abs_of_pos hpos, div_pow, one_pow, mul_pow]
      have hkn : ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = kNormSq k := rfl
      rw [hkn, one_div_mul_one_div]
      have hsimp : (kNormSq k) ^ 2 * (1 / ((kNormSq k) ^ 2 * (1 + μ * kNormSq k) ^ 2)) =
          1 / (1 + μ * kNormSq k) ^ 2 := by
        field_simp [show kNormSq k ≠ 0 by linarith, show (1 + μ * kNormSq k) ≠ 0 by positivity]
      rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : μ * kNormSq k ≤ 1 + μ * kNormSq k := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [mul_pow μ (kNormSq k) 2]
  nonzero := by
    refine ⟨(1, 0), ?_⟩
    have hne : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) := by decide
    simp only [hne, ↓reduceIte, Complex.ofReal_ne_zero]
    have hge := kNormSq_ge_one hne
    positivity

theorem lb_of_witness_mu {μ L : ℝ} (hμ : 0 < μ) (hL : IsValidBGWConstant L) :
    let S0 := bgwG μ
    let S1 := bgwG μ + μ * bgwGDeriv μ
    let S2 := -bgwGDeriv μ
    let δ := S2 / S1
    S0 ^ 2 / (Real.pi * S1) - Real.log δ - Real.log (1 + Real.log δ) ≤ L := by
  intro S0 S1 S2 δ
  let u := extremalH2 hμ
  have heval : evalTorus u (0, 0) = (S0 : ℂ) := by
    unfold evalTorus u extremalH2 S0 bgwG
    simp only [mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have hcoe : (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℂ) else
        ((1 / (kNormSq k * (1 + μ * kNormSq k)) : ℝ) : ℂ)) =
        fun k => ((if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k * (1 + μ * kNormSq k)) : ℝ) : ℂ) := by
      funext k; split_ifs <;> simp
    rw [hcoe, Complex.ofReal_tsum]
  have hgrad : gradL2Sq u = 4 * Real.pi ^ 2 * S1 := by
    unfold gradL2Sq u extremalH2 S1 bgwG bgwGDeriv
    congr 1
    have hsplit : (fun k : ℤ × ℤ => ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) *
          ‖if k = (0, 0) then (0 : ℂ) else ((1 / (kNormSq k * (1 + μ * kNormSq k)) : ℝ) : ℂ)‖ ^ 2) =
        fun k => (if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k * (1 + μ * kNormSq k))) +
          μ * (if k = (0, 0) then (0 : ℝ) else -1 / (1 + μ * kNormSq k) ^ 2) := by
      funext k
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [hk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        have hge := kNormSq_ge_one hk
        have hpos : 0 < 1 / (kNormSq k * (1 + μ * kNormSq k)) := by positivity
        rw [abs_of_pos hpos]
        have hkn : ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = kNormSq k := rfl
        rw [hkn]
        field_simp [show kNormSq k ≠ 0 by linarith, show (1 + μ * kNormSq k) ≠ 0 by positivity]
        ring
    rw [hsplit, Summable.tsum_add (summable_bgwG hμ) ((summable_bgwGDeriv hμ).mul_left μ), tsum_mul_left]
  have hlap : lapL2Sq u = 4 * Real.pi ^ 2 * S2 := by
    unfold lapL2Sq u extremalH2 S2 bgwGDeriv
    congr 1
    have hrew : (fun k : ℤ × ℤ => (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) *
          ‖if k = (0, 0) then (0 : ℂ) else ((1 / (kNormSq k * (1 + μ * kNormSq k)) : ℝ) : ℂ)‖ ^ 2) =
        fun k => -(if k = (0, 0) then (0 : ℝ) else -1 / (1 + μ * kNormSq k) ^ 2) := by
      funext k
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [hk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
        have hge := kNormSq_ge_one hk
        have hpos : 0 < 1 / (kNormSq k * (1 + μ * kNormSq k)) := by positivity
        rw [abs_of_pos hpos]
        have hkn : ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = kNormSq k := rfl
        rw [hkn]
        field_simp [show kNormSq k ≠ 0 by linarith, show (1 + μ * kNormSq k) ≠ 0 by positivity]
    rw [hrew, tsum_neg]
  have hS1_pos : 0 < S1 := by
    have hgp := gradL2Sq_pos u
    rw [hgrad] at hgp
    have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_left h4pi).mp hgp
  have hfreq : freqRatio u = δ := by
    unfold freqRatio
    rw [hlap, hgrad]
    have h4pi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    exact mul_div_mul_left _ _ h4pi
  have hineq := hL u (0, 0)
  rw [heval, hgrad, hfreq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hineq
  have hpi := Real.pi_pos
  have hfac : (1 / (4 * Real.pi)) * (4 * Real.pi ^ 2 * S1) = Real.pi * S1 := by
    field_simp [hpi.ne']
  rw [hfac] at hineq
  have hdiv := (div_le_iff₀ (mul_pos hpi hS1_pos)).mpr (by linarith : S0 ^ 2 ≤ (Real.log δ + Real.log (1 + Real.log δ) + L) * (Real.pi * S1))
  linarith

end BrezisGallouetC16a
