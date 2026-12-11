module

public import C16a.HurwitzCore
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# C16a.RowSum

Exact 1D Fourier row-sum identity
  `∑'_{n : ℤ} 1 / (n² + s²) = (π / s) * (1 + 2 / (exp(2π s) - 1))`
for `s > 0`, and exact row-sum decomposition of the 2D lattice sum
  `bgwG μ = ∑'_{k ∈ ℤ² \ {0}} 1 / (|k|² (1 + μ |k|²))`
together with termwise derivatives `bgwGDeriv`, `bgwGDeriv2` and strict monotonicity.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set Filter Topology

-- ==========================================================================
-- 1. Exact 1D Row Sum `∑_{n : ℤ} 1 / (n² + s²) = (π/s) coth(π s)`
-- ==========================================================================

private lemma summable_int_inv_sq_add {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℤ => 1 / ((n : ℝ) ^ 2 + s ^ 2)) := by
  have hnat : Summable (fun k : ℕ => 1 / ((k : ℝ) ^ 2 + s ^ 2)) := by
    have h2 : Summable (fun k : ℕ => 1 / ((k : ℝ) ^ 2)) := by
      simp [one_div]
    have hadd : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h2
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hadd
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

/-- Exact 1D row sum via Fourier series of `x ↦ cosh(s(x - π))` on `AddCircle (2π)`. -/
theorem hasSum_inv_sq_add {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℤ => 1 / ((n : ℝ) ^ 2 + s ^ 2))
      ((Real.pi / s) * (1 + 2 / (Real.exp (2 * Real.pi * s) - 1))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hTpos : 0 < 2 * Real.pi := by positivity
  have hT : Fact (0 < 2 * Real.pi) := ⟨hTpos⟩
  let g : ℝ → ℂ := fun x => (Real.cosh (s * (x - Real.pi)) : ℂ)
  have hg_cont : Continuous g := by fun_prop
  have hg_eq : g 0 = g (2 * Real.pi) := by
    dsimp only [g]
    have h1 : s * (0 - Real.pi) = -(s * (2 * Real.pi - Real.pi)) := by ring
    rw [h1, Real.cosh_neg]
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) 0 g, AddCircle.liftIco_zero_continuous hg_eq hg_cont.continuousOn⟩
  -- Compute `fourierCoeff f n = (s * sinh(π s) / π) / (n² + s²)` by exact FTC!
  have hcoeff : ∀ n : ℤ,
      fourierCoeff (⇑f) n = (((s * Real.sinh (Real.pi * s) / Real.pi) / ((n : ℝ) ^ 2 + s ^ 2) : ℝ) : ℂ) := by
    intro n
    change fourierCoeff (AddCircle.liftIco (2 * Real.pi) 0 g) n = _
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    have hcongr_int : (∫ x in (0 : ℝ)..(2 * Real.pi),
        fourier (-n) (x : AddCircle (2 * Real.pi)) • AddCircle.liftIco (2 * Real.pi) 0 g x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), fourier (-n) (x : AddCircle (2 * Real.pi)) • g x := by
      refine intervalIntegral.integral_congr_Ioo_of_le hTpos.le fun x hx => ?_
      rw [AddCircle.liftIco_coe_apply (by simpa [zero_add] using Ioo_subset_Ico_self hx)]
    rw [hcongr_int]
    let e : ℝ → ℂ := fun x => Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))
    have hfourier_eq : ∀ x : ℝ,
        fourier (-n) (x : AddCircle (2 * Real.pi)) • g x = e x * g x := by
      intro x
      rw [smul_eq_mul, fourier_coe_apply]
      congr 1
      dsimp only [e]
      congr 1
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
      push_cast; field_simp [hpiC]
    simp_rw [hfourier_eq]
    -- Antiderivative `H(x) = ((s * sinh(s(x-π)) + I*n*cosh(s(x-π))) * e(x)) / (s² + n²)`
    let H : ℝ → ℂ := fun x =>
      ((s * Real.sinh (s * (x - Real.pi)) : ℂ) + Complex.I * (n : ℂ) * (Real.cosh (s * (x - Real.pi)) : ℂ)) *
        e x / (((n : ℝ) ^ 2 + s ^ 2 : ℝ) : ℂ)
    have hden_ne : (((n : ℝ) ^ 2 + s ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hH_deriv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt H (e x * g x) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => s * (t - Real.pi)) s x := by
        simpa using ((hasDerivAt_id x).sub_const Real.pi).const_mul s
      have hsh : HasDerivAt (fun t : ℝ => (Real.sinh (s * (t - Real.pi)) : ℂ))
          ((Real.cosh (s * (x - Real.pi)) * s : ℝ) : ℂ) x :=
        ((Real.hasDerivAt_sinh _).comp x hlin).ofReal_comp
      have hch : HasDerivAt (fun t : ℝ => (Real.cosh (s * (t - Real.pi)) : ℂ))
          ((Real.sinh (s * (x - Real.pi)) * s : ℝ) : ℂ) x :=
        ((Real.hasDerivAt_cosh _).comp x hlin).ofReal_comp
      have he : HasDerivAt e (-(Complex.I * (n : ℂ)) * e x) x := by
        have h1 : HasDerivAt (fun t : ℝ => -(Complex.I * (n : ℂ)) * (t : ℂ)) (-(Complex.I * (n : ℂ))) x := by
          have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
          simpa using hc.const_mul (-(Complex.I * (n : ℂ)))
        have hfn : e = fun t : ℝ => Complex.exp (-(Complex.I * (n : ℂ)) * (t : ℂ)) := by
          funext t; dsimp only [e]; congr 1; ring
        rw [hfn]
        simpa [mul_comm] using h1.cexp
      have hA : HasDerivAt (fun t : ℝ => (s : ℂ) * (Real.sinh (s * (t - Real.pi)) : ℂ) +
            Complex.I * (n : ℂ) * (Real.cosh (s * (t - Real.pi)) : ℂ))
          ((s : ℂ) * ((Real.cosh (s * (x - Real.pi)) * s : ℝ) : ℂ) +
            Complex.I * (n : ℂ) * ((Real.sinh (s * (x - Real.pi)) * s : ℝ) : ℂ)) x :=
        (hsh.const_mul (s : ℂ)).add (hch.const_mul (Complex.I * (n : ℂ)))
      have hprod := (hA.mul he).div_const (((n : ℝ) ^ 2 + s ^ 2 : ℝ) : ℂ)
      refine hprod.congr_deriv ?_
      dsimp only [g]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [div_eq_iff hden_ne]
      push_cast
      linear_combination -(Complex.cosh ((s : ℂ) * ((x : ℂ) - (Real.pi : ℂ))) * e x * (n : ℂ) ^ 2 * hI2)
    have hint : IntervalIntegrable (fun x => e x * g x) MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun x => e x * g x).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint]
    have he2pi : e (2 * Real.pi) = 1 := by
      dsimp only [e]
      have harg : -(Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have he0 : e 0 = 1 := by simp [e]
    dsimp only [H]
    rw [he2pi, he0, mul_one, mul_one]
    have harg1 : s * (2 * Real.pi - Real.pi) = Real.pi * s := by ring
    have harg2 : s * (0 - Real.pi) = -(Real.pi * s) := by ring
    rw [harg1, harg2, Real.sinh_neg, Real.cosh_neg]
    rw [Complex.real_smul]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    push_cast
    field_simp [hpiC, hden_ne]
    ring
  have hsumm_c : Summable (fourierCoeff (⇑f)) := by
    have hfn : fourierCoeff (⇑f) = fun n : ℤ =>
        (((s * Real.sinh (Real.pi * s) / Real.pi) / ((n : ℝ) ^ 2 + s ^ 2) : ℝ) : ℂ) :=
      funext hcoeff
    rw [hfn]
    have hreal : Summable (fun n : ℤ => (s * Real.sinh (Real.pi * s) / Real.pi) / ((n : ℝ) ^ 2 + s ^ 2)) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
        (summable_int_inv_sq_add hs).mul_left (s * Real.sinh (Real.pi * s) / Real.pi)
    exact Complex.summable_ofReal.mpr hreal
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm_c (0 : AddCircle (2 * Real.pi))
  have hf0 : f (0 : AddCircle (2 * Real.pi)) = (Real.cosh (Real.pi * s) : ℂ) := by
    change AddCircle.liftIco (2 * Real.pi) 0 g ((0 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.liftIco_coe_apply (by simp [hTpos])]
    dsimp only [g]
    have harg : s * (0 - Real.pi) = -(Real.pi * s) := by ring
    rw [harg, Real.cosh_neg]
  rw [hf0] at hpt
  have hpt_re : HasSum (fun n : ℤ => (s * Real.sinh (Real.pi * s) / Real.pi) * (1 / ((n : ℝ) ^ 2 + s ^ 2)))
      (Real.cosh (Real.pi * s)) := by
    have hre := Complex.hasSum_re hpt
    refine hre.congr_fun fun n => ?_
    rw [hcoeff n, smul_eq_mul, fourier_eval_zero, mul_one, Complex.ofReal_re]
    ring
  have hsh_pos : 0 < Real.sinh (Real.pi * s) := Real.sinh_pos_iff.mpr (by positivity)
  have hc_pos : 0 < s * Real.sinh (Real.pi * s) / Real.pi := by positivity
  have hdiv := hpt_re.mul_left (s * Real.sinh (Real.pi * s) / Real.pi)⁻¹
  have hfn_eq : (fun n : ℤ => (s * Real.sinh (Real.pi * s) / Real.pi)⁻¹ *
      ((s * Real.sinh (Real.pi * s) / Real.pi) * (1 / ((n : ℝ) ^ 2 + s ^ 2)))) =
      fun n : ℤ => 1 / ((n : ℝ) ^ 2 + s ^ 2) := by
    funext n; field_simp [hc_pos.ne']
  rw [hfn_eq] at hdiv
  have hrhs : (s * Real.sinh (Real.pi * s) / Real.pi)⁻¹ * Real.cosh (Real.pi * s) =
      (Real.pi / s) * (1 + 2 / (Real.exp (2 * Real.pi * s) - 1)) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have hexp_pos : 0 < Real.exp (Real.pi * s) := Real.exp_pos _
    have hexp_gt1 : 1 < Real.exp (2 * Real.pi * s) := Real.one_lt_exp_iff.mpr (by positivity)
    have h2e : Real.exp (2 * Real.pi * s) = Real.exp (Real.pi * s) * Real.exp (Real.pi * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne1 : Real.exp (Real.pi * s) - (Real.exp (Real.pi * s))⁻¹ ≠ 0 := by
      have hgt : 1 < Real.exp (Real.pi * s) := Real.one_lt_exp_iff.mpr (by positivity)
      have hlt : (Real.exp (Real.pi * s))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      linarith
    have hne2 : Real.exp (Real.pi * s) * Real.exp (Real.pi * s) - 1 ≠ 0 := by
      rw [← h2e]; linarith
    rw [Real.exp_neg, h2e]
    set E := Real.exp (Real.pi * s)
    have hE : E ≠ 0 := hexp_pos.ne'
    have hnum_ne : E - E⁻¹ ≠ 0 := hne1
    have hden_ne2 : E * E - 1 ≠ 0 := hne2
    have hratio : (E + E⁻¹) / (E - E⁻¹) = 1 + 2 / (E * E - 1) := by
      have h1 : 1 + 2 / (E * E - 1) = (E * E + 1) / (E * E - 1) := by
        rw [one_add_div hden_ne2]; ring
      rw [h1, div_eq_div_iff hnum_ne hden_ne2]
      field_simp [hE]
    have hstep : (s * ((E - E⁻¹) / 2) / Real.pi)⁻¹ * ((E + E⁻¹) / 2) =
        (Real.pi / s) * ((E + E⁻¹) / (E - E⁻¹)) := by
      have hs1 : s * ((E - E⁻¹) / 2) / Real.pi ≠ 0 := by
        exact div_ne_zero (mul_ne_zero hs.ne' (div_ne_zero hnum_ne two_ne_zero)) hpi.ne'
      field_simp [hs.ne', hpi.ne', hnum_ne, hs1]
    rw [hstep, hratio]
  rwa [hrhs] at hdiv

/-- Helper: combine `HasSum` on `ℕ` (nonnegative) and `ℕ` (negative `-(k+1)`) into `HasSum` on `ℤ`. -/
theorem hasSum_int_of_nat_negSucc {f : ℤ → ℝ} {a b : ℝ}
    (hpos : HasSum (fun n : ℕ => f (n : ℤ)) a)
    (hneg : HasSum (fun n : ℕ => f (Int.negSucc n)) b) :
    HasSum f (a + b) := by
  let g1 : ℕ ⊕ ℕ → ℝ := fun s => match s with | Sum.inl n => f (n : ℤ) | Sum.inr _ => 0
  let g2 : ℕ ⊕ ℕ → ℝ := fun s => match s with | Sum.inl _ => 0 | Sum.inr n => f (Int.negSucc n)
  have h1 : HasSum g1 a :=
    (Function.Injective.hasSum_iff (f := g1) Sum.inl_injective (fun s hs => by
      cases s with
      | inl n => exact absurd ⟨n, rfl⟩ hs
      | inr _ => rfl)).mp hpos
  have h2 : HasSum g2 b :=
    (Function.Injective.hasSum_iff (f := g2) Sum.inr_injective (fun s hs => by
      cases s with
      | inl _ => rfl
      | inr n => exact absurd ⟨n, rfl⟩ hs)).mp hneg
  have h12 : HasSum (fun s : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm s)) (a + b) := by
    refine (h1.add h2).congr_fun fun s => ?_
    cases s <;> simp [g1, g2, Equiv.intEquivNatSumNat]
  exact (Equiv.hasSum_iff Equiv.intEquivNatSumNat.symm).mp h12

/-- Exact Basel sum over nonzero integers: `∑'_{n ≠ 0} 1 / n² = π² / 3`. -/
theorem hasSum_inv_sq_ne_zero :
    HasSum (fun n : ℤ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  let g : ℤ → ℝ := fun n => if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2
  have hz : HasSum (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr h0
    rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega), div_zero, sub_zero] at h1
    exact h1
  have hpos : HasSum (fun k : ℕ => g (k : ℤ)) (Real.pi ^ 2 / 6) := by
    have hshift : HasSum (fun k : ℕ => g ((k + 1 : ℕ) : ℤ)) (Real.pi ^ 2 / 6) := by
      refine hz.congr_fun fun k => ?_
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [g, hne, ↓reduceIte, Int.cast_natCast]
    have h0val : (∑ i ∈ range 1, g (i : ℤ)) = 0 := by
      rw [Finset.sum_range_one]; simp [g]
    exact (hasSum_nat_add_iff' (f := fun k : ℕ => g (k : ℤ)) 1).mp (by rw [h0val, sub_zero]; exact hshift)
  have hneg : HasSum (fun k : ℕ => g (Int.negSucc k)) (Real.pi ^ 2 / 6) := by
    refine hz.congr_fun fun k => ?_
    have hne : Int.negSucc k ≠ 0 := by omega
    simp only [g, hne, ↓reduceIte, Int.cast_negSucc]
    rw [neg_sq]
  have htot : HasSum g (Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6) :=
    hasSum_int_of_nat_negSucc (f := g) hpos hneg
  have hrhs : Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 = Real.pi ^ 2 / 3 := by ring
  rw [hrhs] at htot
  exact htot

-- ==========================================================================
-- 2. 2D Lattice Sum `bgwG μ` and Derivatives `bgwGDeriv`, `bgwGDeriv2`
-- ==========================================================================

/-- Squared Euclidean norm `|k|² = k₁² + k₂²` on `ℤ × ℤ`. -/
def kNormSq (k : ℤ × ℤ) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

lemma kNormSq_ge_one {k : ℤ × ℤ} (hk : k ≠ (0, 0)) : 1 ≤ kNormSq k := by
  unfold kNormSq
  have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
  rcases hne with h1 | h2
  · have ha : 1 ≤ |k.1| := Int.one_le_abs h1
    have hsq : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast ha
      nlinarith [sq_abs (k.1 : ℝ)]
    nlinarith [sq_nonneg (k.2 : ℝ)]
  · have ha : 1 ≤ |k.2| := Int.one_le_abs h2
    have hsq : (1 : ℝ) ≤ (k.2 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(k.2 : ℝ)| := by exact_mod_cast ha
      nlinarith [sq_abs (k.2 : ℝ)]
    nlinarith [sq_nonneg (k.1 : ℝ)]

/-- Summability of `1 / |k|⁴` over `ℤ² \ {0}`. -/
theorem summable_inv_kNormSq_sq :
    Summable (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k) ^ 2) := by
  have h1d : Summable (fun n : ℤ => 1 / ((n : ℝ) ^ 2 + 1)) := by
    simpa using summable_int_inv_sq_add (s := 1) zero_lt_one
  have h2d : Summable (fun k : ℤ × ℤ => (1 / ((k.1 : ℝ) ^ 2 + 1)) * (1 / ((k.2 : ℝ) ^ 2 + 1))) :=
    h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) (h2d.mul_left 4)
  split_ifs with hk
  · positivity
  · have hge := kNormSq_ge_one hk
    unfold kNormSq at hge ⊢
    have hprod : ((k.1 : ℝ) ^ 2 + 1) * ((k.2 : ℝ) ^ 2 + 1) ≤ 4 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((k.1 : ℝ) ^ 2 - (k.2 : ℝ) ^ 2)]
    calc 1 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2
        ≤ 4 / (((k.1 : ℝ) ^ 2 + 1) * ((k.2 : ℝ) ^ 2 + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ = 4 * (1 / ((k.1 : ℝ) ^ 2 + 1) * (1 / ((k.2 : ℝ) ^ 2 + 1))) := by
          field_simp [show ((k.1 : ℝ) ^ 2 + 1) ≠ 0 by positivity, show ((k.2 : ℝ) ^ 2 + 1) ≠ 0 by positivity]

noncomputable def bgwG (μ : ℝ) : ℝ :=
  ∑' k : ℤ × ℤ, if k = (0, 0) then 0 else 1 / (kNormSq k * (1 + μ * kNormSq k))

noncomputable def bgwGDeriv (μ : ℝ) : ℝ :=
  ∑' k : ℤ × ℤ, if k = (0, 0) then 0 else -1 / (1 + μ * kNormSq k) ^ 2

noncomputable def bgwGDeriv2 (μ : ℝ) : ℝ :=
  ∑' k : ℤ × ℤ, if k = (0, 0) then 0 else 2 * kNormSq k / (1 + μ * kNormSq k) ^ 3

theorem summable_bgwG {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k * (1 + μ * kNormSq k))) := by
  refine Summable.of_nonneg_of_le (fun k => by
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [hk, ↓reduceIte]; have := kNormSq_ge_one hk; positivity)
    (fun k => ?_) (summable_inv_kNormSq_sq.mul_left (1 / μ))
  by_cases hk : k = (0, 0)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hge := kNormSq_ge_one hk
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem summable_bgwGDeriv {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℝ) else -1 / (1 + μ * kNormSq k) ^ 2) := by
  refine Summable.of_norm_bounded (summable_inv_kNormSq_sq.mul_left (1 / μ ^ 2)) fun k => ?_
  by_cases hk : k = (0, 0)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hge := kNormSq_ge_one hk
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : μ * kNormSq k ≤ 1 + μ * kNormSq k := by linarith
    have h2 : (μ * kNormSq k) ^ 2 ≤ (1 + μ * kNormSq k) ^ 2 := by nlinarith
    linarith [mul_pow μ (kNormSq k) 2]

theorem summable_bgwGDeriv2 {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℝ) else 2 * kNormSq k / (1 + μ * kNormSq k) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun k => by
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [hk, ↓reduceIte]; have := kNormSq_ge_one hk; positivity)
    (fun k => ?_) (summable_inv_kNormSq_sq.mul_left (2 / μ ^ 3))
  by_cases hk : k = (0, 0)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hge := kNormSq_ge_one hk
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcub : μ ^ 3 * (kNormSq k) ^ 3 ≤ (1 + μ * kNormSq k) ^ 3 := by
      have h1 : μ * kNormSq k ≤ 1 + μ * kNormSq k := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      linarith [mul_pow μ (kNormSq k) 3]
    have hmul : 2 * kNormSq k * (μ ^ 3 * (kNormSq k) ^ 2) = 2 * (μ ^ 3 * (kNormSq k) ^ 3) := by ring
    linarith

theorem hasDerivAt_bgwG {μ : ℝ} (hμ : 0 < μ) : HasDerivAt bgwG (bgwGDeriv μ) μ := by
  set μ₀ := μ / 2
  have hμ₀ : 0 < μ₀ := by positivity
  unfold bgwG bgwGDeriv
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k z => if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k * (1 + z * kNormSq k)))
    (g' := fun k z => if k = (0, 0) then (0 : ℝ) else -1 / (1 + z * kNormSq k) ^ 2)
    (t := Ioi μ₀)
    (u := fun k => (1 / μ₀ ^ 2) * (if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k) ^ 2))
    (summable_inv_kNormSq_sq.mul_left (1 / μ₀ ^ 2)) isOpen_Ioi (convex_Ioi μ₀).isPreconnected
    ?_ ?_ (y₀ := μ) (by simp [μ₀]; linarith) (summable_bgwG hμ) (by simp [μ₀]; linarith)
  · intro k y hy
    have hy0 : 0 < y := lt_trans hμ₀ hy
    by_cases hk : k = (0, 0)
    · simp only [hk, ↓reduceIte]; exact hasDerivAt_const y (0 : ℝ)
    · simp only [hk, ↓reduceIte]
      have hge := kNormSq_ge_one hk
      have hlin : HasDerivAt (fun z : ℝ => kNormSq k * (1 + z * kNormSq k)) ((kNormSq k) ^ 2) y := by
        have h1 := ((hasDerivAt_id y).mul_const (kNormSq k)).const_add 1
        simpa [sq, mul_comm, mul_left_comm] using h1.const_mul (kNormSq k)
      have hinv := hlin.inv (by positivity : kNormSq k * (1 + y * kNormSq k) ≠ 0)
      have hfn : (fun z : ℝ => 1 / (kNormSq k * (1 + z * kNormSq k))) =
          fun z => (kNormSq k * (1 + z * kNormSq k))⁻¹ := by funext z; rw [one_div]
      rw [hfn]
      refine hinv.congr_deriv ?_
      field_simp [show kNormSq k ≠ 0 by linarith, show (1 + y * kNormSq k) ≠ 0 by positivity]
  · intro k y hy
    have hyle : μ₀ < y := hy
    by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hge := kNormSq_ge_one hk
      have hy0 : 0 < y := lt_trans hμ₀ hyle
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : μ₀ * kNormSq k ≤ 1 + y * kNormSq k := by nlinarith
      have h2 : (μ₀ * kNormSq k) ^ 2 ≤ (1 + y * kNormSq k) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [mul_pow μ₀ (kNormSq k) 2]

theorem hasDerivAt_bgwGDeriv {μ : ℝ} (hμ : 0 < μ) : HasDerivAt bgwGDeriv (bgwGDeriv2 μ) μ := by
  set μ₀ := μ / 2
  have hμ₀ : 0 < μ₀ := by positivity
  unfold bgwGDeriv bgwGDeriv2
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k z => if k = (0, 0) then (0 : ℝ) else -1 / (1 + z * kNormSq k) ^ 2)
    (g' := fun k z => if k = (0, 0) then (0 : ℝ) else 2 * kNormSq k / (1 + z * kNormSq k) ^ 3)
    (t := Ioi μ₀)
    (u := fun k => (2 / μ₀ ^ 3) * (if k = (0, 0) then (0 : ℝ) else 1 / (kNormSq k) ^ 2))
    (summable_inv_kNormSq_sq.mul_left (2 / μ₀ ^ 3)) isOpen_Ioi (convex_Ioi μ₀).isPreconnected
    ?_ ?_ (y₀ := μ) (by simp [μ₀]; linarith) (summable_bgwGDeriv hμ) (by simp [μ₀]; linarith)
  · intro k y hy
    have hy0 : 0 < y := lt_trans hμ₀ hy
    by_cases hk : k = (0, 0)
    · simp only [hk, ↓reduceIte]; exact hasDerivAt_const y (0 : ℝ)
    · simp only [hk, ↓reduceIte]
      have hge := kNormSq_ge_one hk
      have hlin : HasDerivAt (fun z : ℝ => (1 + z * kNormSq k) ^ 2)
          (2 * (1 + y * kNormSq k) * kNormSq k) y := by
        have h1 := ((hasDerivAt_id y).mul_const (kNormSq k)).const_add 1
        simpa [mul_comm, mul_left_comm] using h1.fun_pow 2
      have hinv := (hlin.inv (by positivity : (1 + y * kNormSq k) ^ 2 ≠ 0)).neg
      have hfn : (fun z : ℝ => -1 / (1 + z * kNormSq k) ^ 2) =
          fun z => -((1 + z * kNormSq k) ^ 2)⁻¹ := by funext z; rw [neg_div, one_div]
      rw [hfn]
      refine hinv.congr_deriv ?_
      field_simp [show (1 + y * kNormSq k) ≠ 0 by positivity]
  · intro k y hy
    have hyle : μ₀ < y := hy
    by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hge := kNormSq_ge_one hk
      have hy0 : 0 < y := lt_trans hμ₀ hyle
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : μ₀ * kNormSq k ≤ 1 + y * kNormSq k := by nlinarith
      have hcub : μ₀ ^ 3 * (kNormSq k) ^ 3 ≤ (1 + y * kNormSq k) ^ 3 := by
        have h2 := pow_le_pow_left₀ (by positivity) h1 3
        linarith [mul_pow μ₀ (kNormSq k) 3]
      have hmul : 2 * kNormSq k * (μ₀ ^ 3 * (kNormSq k) ^ 2) = 2 * (μ₀ ^ 3 * (kNormSq k) ^ 3) := by ring
      linarith

theorem bgwG_antitone {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) : bgwG μ₂ ≤ bgwG μ₁ := by
  have h₂ : 0 < μ₂ := lt_of_lt_of_le h₁ hle
  refine (summable_bgwG h₂).tsum_le_tsum (fun k => ?_) (summable_bgwG h₁)
  by_cases hk : k = (0, 0)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hge := kNormSq_ge_one hk
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : μ₁ * kNormSq k ≤ μ₂ * kNormSq k := mul_le_mul_of_nonneg_right hle (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem bgwGDeriv_monotone {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) : bgwGDeriv μ₁ ≤ bgwGDeriv μ₂ := by
  have h₂ : 0 < μ₂ := lt_of_lt_of_le h₁ hle
  refine (summable_bgwGDeriv h₁).tsum_le_tsum (fun k => ?_) (summable_bgwGDeriv h₂)
  by_cases hk : k = (0, 0)
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hge := kNormSq_ge_one hk
    have h1 : 1 + μ₁ * kNormSq k ≤ 1 + μ₂ * kNormSq k := by
      linarith [mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ kNormSq k)]
    have hpos : 1 / (1 + μ₂ * kNormSq k) ^ 2 ≤ 1 / (1 + μ₁ * kNormSq k) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)
    simp only [neg_div]; linarith

theorem bgwGDeriv2_antitone {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) : bgwGDeriv2 μ₂ ≤ bgwGDeriv2 μ₁ := by
  have h₂ : 0 < μ₂ := lt_of_lt_of_le h₁ hle
  refine (summable_bgwGDeriv2 h₂).tsum_le_tsum (fun k => ?_) (summable_bgwGDeriv2 h₁)
  split_ifs with hk
  · exact le_refl 0
  · have hge := kNormSq_ge_one hk
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3

/-- MVT upper bound on `G''(μ₂)` from `G'(μ₁)` and `G'(μ₂)` for `0 < μ₁ < μ₂`! -/
theorem bgwGDeriv2_le_slope {μ₁ μ₂ : ℝ} (h₁ : 0 < μ₁) (hlt : μ₁ < μ₂) :
    bgwGDeriv2 μ₂ ≤ (bgwGDeriv μ₂ - bgwGDeriv μ₁) / (μ₂ - μ₁) := by
  have hcont : ContinuousOn bgwGDeriv (Icc μ₁ μ₂) :=
    fun z hz => (hasDerivAt_bgwGDeriv (lt_of_lt_of_le h₁ hz.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ bgwGDeriv (Ioo μ₁ μ₂) :=
    fun z hz => (hasDerivAt_bgwGDeriv (lt_trans h₁ hz.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope bgwGDeriv hlt hcont hdiff
  rw [(hasDerivAt_bgwGDeriv (lt_trans h₁ hc.1)).deriv] at hmv
  rw [← hmv]
  exact bgwGDeriv2_antitone (lt_trans h₁ hc.1) hc.2.le

end BrezisGallouetC16a
