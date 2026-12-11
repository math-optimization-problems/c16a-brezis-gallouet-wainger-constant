module

public import C16a.ScaledIv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# C16a.TransIv

Arbitrary-precision enclosures for `Real.exp`, witness-checked `Real.log`, and `Real.pi`
via alternating cosine Taylor brackets, using `ScaledIv`.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set

-- ==========================================================================
-- 1. Exponential `Real.exp` and witness-checked `Real.log`
-- ==========================================================================

def expSeriesLoop (base : Nat) (u : ScaledIv) : Nat → Nat → ScaledIv → ScaledIv → ScaledIv × ScaledIv
  | 0, _, term, acc => (term, acc)
  | rem + 1, j, term, acc =>
      let acc' := acc.add term
      let term' := (term.mul base u).divNat (j + 1)
      expSeriesLoop base u rem (j + 1) term' acc'

def expSmallIv (base K : Nat) (u : ScaledIv) : ScaledIv :=
  let res := expSeriesLoop base u K 0 (ScaledIv.ofInt base 1) (ScaledIv.ofInt base 0)
  let rem := (res.1.mul base (ScaledIv.ofInt base (K + 1 : Int))).divNat K
  ⟨res.2.lo, (res.2.add rem).hi⟩

def expNonnegIv (base pow2m m K : Nat) (x : ScaledIv) : ScaledIv :=
  let r := (expSmallIv base K (x.divNat pow2m)).pow2m base m
  ⟨max (base : Int) r.lo, r.hi⟩

def expPointIv (base pow2m m K : Nat) (n : Int) : ScaledIv :=
  if 0 ≤ n then expNonnegIv base pow2m m K (ScaledIv.point n)
  else (expNonnegIv base pow2m m K (ScaledIv.point (-n))).invPos base

def expIv (base pow2m m K : Nat) (x : ScaledIv) : ScaledIv :=
  ⟨(expPointIv base pow2m m K x.lo).lo, (expPointIv base pow2m m K x.hi).hi⟩

private theorem expSeriesLoop_sound {base : Nat} (hb : 0 < base) {u : ScaledIv} {x : ℝ}
    (hu : u.contains base x) :
    ∀ (steps j : Nat) (term acc : ScaledIv),
      term.contains base (x ^ j / (j.factorial : ℝ)) →
      acc.contains base (∑ i ∈ range j, x ^ i / (i.factorial : ℝ)) →
      let r := expSeriesLoop base u steps j term acc
      r.1.contains base (x ^ (j + steps) / ((j + steps).factorial : ℝ)) ∧
      r.2.contains base (∑ i ∈ range (j + steps), x ^ i / (i.factorial : ℝ))
  | 0, j, term, acc, ht, ha => by simpa [expSeriesLoop] using ⟨ht, ha⟩
  | steps + 1, j, term, acc, ht, ha => by
      have ha' : (acc.add term).contains base (∑ i ∈ range (j + 1), x ^ i / (i.factorial : ℝ)) := by
        rw [Finset.sum_range_succ]; exact ScaledIv.add_sound ha ht
      have ht' : ((term.mul base u).divNat (j + 1)).contains base (x ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        have hmul := ScaledIv.mul_sound hb ht hu
        have hdiv := ScaledIv.divNat_sound hb (Nat.succ_pos j) hmul
        have heq : x ^ j / (j.factorial : ℝ) * x / ((j + 1 : Nat) : ℝ) =
            x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          have hf1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hf2 : ((j + 1 : Nat) : ℝ) ≠ 0 := by positivity
          rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp
        rw [heq] at hdiv; exact hdiv
      have hrec := expSeriesLoop_sound hb hu steps (j + 1)
        ((term.mul base u).divNat (j + 1)) (acc.add term) ht' ha'
      have hj : j + 1 + steps = j + (steps + 1) := by omega
      simpa [expSeriesLoop, hj] using hrec

theorem expSmallIv_sound {base K : Nat} (hb : 0 < base) (hK : 0 < K) {u : ScaledIv} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu : u.contains base x) :
    (expSmallIv base K u).contains base (Real.exp x) := by
  have ht0 : (ScaledIv.ofInt base 1).contains base (x ^ 0 / ((0 : Nat).factorial : ℝ)) := by
    simpa using ScaledIv.ofInt_sound hb 1
  have ha0 : (ScaledIv.ofInt base 0).contains base (∑ i ∈ range 0, x ^ i / (i.factorial : ℝ)) := by
    simpa using ScaledIv.ofInt_sound hb 0
  have hloop := expSeriesLoop_sound hb hu K 0 (ScaledIv.ofInt base 1) (ScaledIv.ofInt base 0) ht0 ha0
  simp only [Nat.zero_add] at hloop
  have hrem_mul := ScaledIv.mul_sound hb hloop.1 (ScaledIv.ofInt_sound hb (K + 1 : Int))
  have hrem := ScaledIv.divNat_sound hb hK hrem_mul
  have hsum_rem := ScaledIv.add_sound hloop.2 hrem
  have hre_eq : x ^ K / (K.factorial : ℝ) * ((K + 1 : Int) : ℝ) / (K : ℝ) =
      x ^ K * ((K : ℝ) + 1) / ((K.factorial : ℝ) * (K : ℝ)) := by
    have hf1 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    have hf2 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    push_cast; field_simp
  rw [hre_eq] at hsum_rem
  constructor
  · exact le_trans hloop.2.1 (Real.sum_le_exp_of_nonneg hx0 K)
  · exact le_trans (Real.exp_bound' hx0 hx1 hK) hsum_rem.2

theorem expNonnegIv_sound {base pow2m m K : Nat} (hb : 0 < base) (hK : 0 < K)
    (hpow : pow2m = 2 ^ m) {u : ScaledIv} {x : ℝ}
    (hx0 : 0 ≤ x) (hxm : x ≤ (pow2m : ℝ)) (hu : u.contains base x) :
    (expNonnegIv base pow2m m K u).contains base (Real.exp x) := by
  have hp_pos : 0 < pow2m := by rw [hpow]; exact Nat.two_pow_pos m
  have hp_r : (0 : ℝ) < (pow2m : ℝ) := Nat.cast_pos.mpr hp_pos
  have hdiv := ScaledIv.divNat_sound hb hp_pos hu
  have hsmall := expSmallIv_sound hb hK (div_nonneg hx0 hp_r.le) ((div_le_one hp_r).mpr hxm) hdiv
  have hpow2 := ScaledIv.pow2m_sound hb m hsmall
  have heq : (Real.exp (x / (pow2m : ℝ))) ^ (2 ^ m) = Real.exp x := by
    rw [← Real.exp_nat_mul, ← hpow]; congr 1; field_simp
  rw [heq] at hpow2
  unfold expNonnegIv ScaledIv.contains scaledVal at *
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    dsimp only
    rw [div_le_iff₀ hbr, Int.cast_max]
    apply max_le
    · simp only [Int.cast_natCast]; nlinarith
    · exact (div_le_iff₀ hbr).mp hpow2.1
  · exact hpow2.2

theorem expPointIv_sound {base pow2m m K : Nat} (hb : 0 < base) (hK : 0 < K)
    (hpow : pow2m = 2 ^ m) {n : Int} (hbd : |n| ≤ (pow2m : Int) * (base : Int)) :
    (expPointIv base pow2m m K n).contains base (Real.exp (scaledVal base n)) := by
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  unfold expPointIv
  split_ifs with hn
  · have hxn : 0 ≤ scaledVal base n := div_nonneg (by exact_mod_cast hn) hbr.le
    have hxm : scaledVal base n ≤ (pow2m : ℝ) := by
      unfold scaledVal; rw [div_le_iff₀ hbr]
      exact_mod_cast (le_trans (le_abs_self n) hbd)
    exact expNonnegIv_sound hb hK hpow hxn hxm (ScaledIv.point_sound base n)
  · have hn_neg : 0 ≤ -n := by omega
    have hxn : 0 ≤ scaledVal base (-n) := div_nonneg (by exact_mod_cast hn_neg) hbr.le
    have hxm : scaledVal base (-n) ≤ (pow2m : ℝ) := by
      unfold scaledVal; rw [div_le_iff₀ hbr]
      exact_mod_cast (le_trans (neg_le_abs n) hbd)
    have hpos_iv := expNonnegIv_sound hb hK hpow hxn hxm (ScaledIv.point_sound base (-n))
    have hlo_pos : 0 < (expNonnegIv base pow2m m K (ScaledIv.point (-n))).lo := by
      unfold expNonnegIv
      exact lt_of_lt_of_le (by exact_mod_cast hb) (le_max_left _ _)
    have hinv := ScaledIv.invPos_sound hb hlo_pos hpos_iv
    have heq : (Real.exp (scaledVal base (-n)))⁻¹ = Real.exp (scaledVal base n) := by
      rw [← Real.exp_neg]; congr 1; unfold scaledVal; push_cast; ring
    simpa [heq] using hinv

theorem expIv_sound {base pow2m m K : Nat} (hb : 0 < base) (hK : 0 < K)
    (hpow : pow2m = 2 ^ m) {u : ScaledIv} {x : ℝ}
    (hlo_bd : |u.lo| ≤ (pow2m : Int) * (base : Int))
    (hhi_bd : |u.hi| ≤ (pow2m : Int) * (base : Int))
    (hu : u.contains base x) :
    (expIv base pow2m m K u).contains base (Real.exp x) := by
  have h1 := expPointIv_sound hb hK hpow hlo_bd
  have h2 := expPointIv_sound hb hK hpow hhi_bd
  exact ⟨le_trans h1.1 (Real.exp_le_exp.mpr hu.1), le_trans (Real.exp_le_exp.mpr hu.2) h2.2⟩

def checkLogIv (base pow2m m K : Nat) (x y : ScaledIv) : Bool :=
  let eLo := expPointIv base pow2m m K y.lo
  let eHi := expPointIv base pow2m m K y.hi
  decide (0 < x.lo ∧ |y.lo| ≤ (pow2m : Int) * (base : Int) ∧
    |y.hi| ≤ (pow2m : Int) * (base : Int) ∧ eLo.hi ≤ x.lo ∧ x.hi ≤ eHi.lo)

theorem checkLogIv_sound {base pow2m m K : Nat} (hb : 0 < base) (hK : 0 < K)
    (hpow : pow2m = 2 ^ m) {x y : ScaledIv} {r : ℝ}
    (hx : x.contains base r) (hchk : checkLogIv base pow2m m K x y = true) :
    y.contains base (Real.log r) := by
  unfold checkLogIv at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hxpos, hy_lo, hy_hi, hle1, hle2⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hrpos : 0 < r := lt_of_lt_of_le (div_pos (by exact_mod_cast hxpos) hbr) hx.1
  have heLo := expPointIv_sound hb hK hpow hy_lo
  have heHi := expPointIv_sound hb hK hpow hy_hi
  have h1 : Real.exp (scaledVal base y.lo) ≤ r :=
    le_trans heLo.2 (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle1) hbr.le) hx.1)
  have h2 : r ≤ Real.exp (scaledVal base y.hi) :=
    le_trans hx.2 (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle2) hbr.le) heHi.1)
  exact ⟨(Real.le_log_iff_exp_le hrpos).mpr h1, (Real.log_le_iff_le_exp hrpos).mpr h2⟩

-- ==========================================================================
-- 2. Alternating Cosine Series & Arbitrary-Precision `Real.pi` Bracket
-- ==========================================================================

noncomputable def cosPoly (n : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

noncomputable def sinPoly (n : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private lemma hasDerivAt_sinPoly : ∀ (n : Nat) (x : ℝ), HasDerivAt (sinPoly n) (cosPoly n x) x
  | 0, x => by
      have hf : sinPoly 0 = fun _ => (0 : ℝ) := by funext t; unfold sinPoly; simp
      have hv : cosPoly 0 x = 0 := by unfold cosPoly; simp
      rw [hf, hv]; exact hasDerivAt_const x 0
  | n + 1, x => by
      have ih := hasDerivAt_sinPoly n x
      have hp : HasDerivAt (fun t : ℝ => t ^ (2 * n + 1)) (((2 * n + 1 : Nat) : ℝ) * x ^ (2 * n)) x := by
        simpa using hasDerivAt_pow (2 * n + 1) x
      have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
          ((-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)) x := by
        have h1 := (hp.const_mul ((-1 : ℝ) ^ n)).div_const (((2 * n + 1).factorial : ℝ))
        have heq : (-1 : ℝ) ^ n * (((2 * n + 1 : Nat) : ℝ) * x ^ (2 * n)) / ((2 * n + 1).factorial : ℝ) =
            (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
          have hf : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne : ((2 * n + 1 : Nat) : ℝ) ≠ 0 := by positivity
          rw [Nat.factorial_succ]; push_cast; field_simp
        rw [heq] at h1; exact h1
      have hfn : sinPoly (n + 1) = fun t => sinPoly n t + (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
        funext t; unfold sinPoly; rw [Finset.sum_range_succ]
      have hval : cosPoly (n + 1) x = cosPoly n x + (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
        unfold cosPoly; rw [Finset.sum_range_succ]
      rw [hfn, hval]; exact ih.add hterm

private lemma hasDerivAt_cosPoly_succ : ∀ (n : Nat) (x : ℝ), HasDerivAt (cosPoly (n + 1)) (-sinPoly n x) x
  | 0, x => by
      have hf : cosPoly 1 = fun _ => (1 : ℝ) := by funext t; unfold cosPoly; simp
      have hv : -sinPoly 0 x = 0 := by unfold sinPoly; simp
      rw [hf, hv]; exact hasDerivAt_const x 1
  | n + 1, x => by
      have ih := hasDerivAt_cosPoly_succ n x
      have hp : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 1))) (((2 * (n + 1) : Nat) : ℝ) * x ^ (2 * n + 1)) x := by
        simpa [Nat.mul_add] using hasDerivAt_pow (2 * (n + 1)) x
      have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ))
          (-((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) x := by
        have h1 := (hp.const_mul ((-1 : ℝ) ^ (n + 1))).div_const (((2 * (n + 1)).factorial : ℝ))
        have heq : (-1 : ℝ) ^ (n + 1) * (((2 * (n + 1) : Nat) : ℝ) * x ^ (2 * n + 1)) / ((2 * (n + 1)).factorial : ℝ) =
            -((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
          have hf2 : (2 * (n + 1)).factorial = (2 * (n + 1)) * (2 * n + 1).factorial := by
            simpa [Nat.mul_add] using Nat.factorial_succ (2 * n + 1)
          have hne1 : ((2 * (n + 1) : Nat) : ℝ) ≠ 0 := by positivity
          have hne2 : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hf2, pow_succ]; push_cast; field_simp
        rw [heq] at h1; exact h1
      have hfn : cosPoly (n + 2) = fun t => cosPoly (n + 1) t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
        funext t; unfold cosPoly; rw [Finset.sum_range_succ]
      have hval : -sinPoly (n + 1) x = -sinPoly n x + -((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
        unfold sinPoly; rw [Finset.sum_range_succ]; ring
      rw [hfn, hval]; exact ih.add hterm

private lemma cos_to_sin_le {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, Real.cos t ≤ cosPoly n t) : Real.sin x ≤ sinPoly n x := by
  have h1 : ∫ t in (0 : ℝ)..x, Real.cos t = Real.sin x := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, cosPoly n t = sinPoly n x := by
    have hcont : Continuous (cosPoly n) := by unfold cosPoly; fun_prop
    have h0 : sinPoly n 0 = 0 := by unfold sinPoly; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_sinPoly n t)
      (hcont.intervalIntegrable 0 x)
  rw [← h1, ← h2]
  exact intervalIntegral.integral_mono_on hx (Real.continuous_cos.intervalIntegrable 0 x)
    ((by unfold cosPoly; fun_prop : Continuous (cosPoly n)).intervalIntegrable 0 x) h

private lemma cos_to_sin_ge {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, cosPoly n t ≤ Real.cos t) : sinPoly n x ≤ Real.sin x := by
  have h1 : ∫ t in (0 : ℝ)..x, Real.cos t = Real.sin x := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, cosPoly n t = sinPoly n x := by
    have hcont : Continuous (cosPoly n) := by unfold cosPoly; fun_prop
    have h0 : sinPoly n 0 = 0 := by unfold sinPoly; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_sinPoly n t)
      (hcont.intervalIntegrable 0 x)
  rw [← h1, ← h2]
  exact intervalIntegral.integral_mono_on hx
    ((by unfold cosPoly; fun_prop : Continuous (cosPoly n)).intervalIntegrable 0 x)
    (Real.continuous_cos.intervalIntegrable 0 x) h

private lemma sin_to_cos_ge {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, Real.sin t ≤ sinPoly n t) : cosPoly (n + 1) x ≤ Real.cos x := by
  have hcont_s : Continuous (fun t : ℝ => -Real.sin t) := by fun_prop
  have hcont_p : Continuous (fun t : ℝ => -sinPoly n t) := by unfold sinPoly; fun_prop
  have h1 : ∫ t in (0 : ℝ)..x, (-Real.sin t) = Real.cos x - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_cos t)
      (hcont_s.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, (-sinPoly n t) = cosPoly (n + 1) x - 1 := by
    have h0 : cosPoly (n + 1) 0 = 1 := by unfold cosPoly; rw [Finset.sum_range_succ']; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosPoly_succ n t)
      (hcont_p.intervalIntegrable 0 x)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (hcont_p.intervalIntegrable 0 x) (hcont_s.intervalIntegrable 0 x) (fun t ht => neg_le_neg (h t ht))
  rw [h1, h2] at hmono; linarith

private lemma sin_to_cos_le {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, sinPoly n t ≤ Real.sin t) : Real.cos x ≤ cosPoly (n + 1) x := by
  have hcont_s : Continuous (fun t : ℝ => -Real.sin t) := by fun_prop
  have hcont_p : Continuous (fun t : ℝ => -sinPoly n t) := by unfold sinPoly; fun_prop
  have h1 : ∫ t in (0 : ℝ)..x, (-Real.sin t) = Real.cos x - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_cos t)
      (hcont_s.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, (-sinPoly n t) = cosPoly (n + 1) x - 1 := by
    have h0 : cosPoly (n + 1) 0 = 1 := by unfold cosPoly; rw [Finset.sum_range_succ']; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosPoly_succ n t)
      (hcont_p.intervalIntegrable 0 x)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (hcont_s.intervalIntegrable 0 x) (hcont_p.intervalIntegrable 0 x) (fun t ht => neg_le_neg (h t ht))
  rw [h1, h2] at hmono; linarith

theorem trig_alternating_bounds :
    ∀ k : Nat, ∀ x : ℝ, 0 ≤ x →
      Real.cos x ≤ cosPoly (2 * k + 1) x ∧
      Real.sin x ≤ sinPoly (2 * k + 1) x ∧
      cosPoly (2 * k + 2) x ≤ Real.cos x ∧
      sinPoly (2 * k + 2) x ≤ Real.sin x
  | 0, x, hx => by
      have hc1 : ∀ t : ℝ, Real.cos t ≤ cosPoly 1 t := fun t => by unfold cosPoly; simpa using Real.cos_le_one t
      have hs1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinPoly 1 t := fun t ht => cos_to_sin_le ht (fun s _ => hc1 s)
      have hc2 : ∀ t : ℝ, 0 ≤ t → cosPoly 2 t ≤ Real.cos t := fun t ht => sin_to_cos_ge ht (fun s hs => hs1 s hs.1)
      have hs2 : sinPoly 2 x ≤ Real.sin x := cos_to_sin_ge hx (fun s hs => hc2 s hs.1)
      exact ⟨hc1 x, hs1 x hx, hc2 x hx, hs2⟩
  | k + 1, x, hx => by
      have ih := trig_alternating_bounds k
      have hc1 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosPoly (2 * (k + 1) + 1) t := fun t ht => by
        have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [this]; exact sin_to_cos_le ht (fun s hs => (ih s hs.1).2.2.2)
      have hs1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinPoly (2 * (k + 1) + 1) t :=
        fun t ht => cos_to_sin_le ht (fun s hs => hc1 s hs.1)
      have hc2 : ∀ t : ℝ, 0 ≤ t → cosPoly (2 * (k + 1) + 2) t ≤ Real.cos t :=
        fun t ht => sin_to_cos_ge ht (fun s hs => hs1 s hs.1)
      have hs2 : sinPoly (2 * (k + 1) + 2) x ≤ Real.sin x :=
        cos_to_sin_ge hx (fun s hs => hc2 s hs.1)
      exact ⟨hc1 x hx, hs1 x hx, hc2 x hx, hs2⟩

theorem pi_bracket_of_cos {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hca : 0 < Real.cos a) (hcb : Real.cos b < 0) :
    2 * a < Real.pi ∧ Real.pi < 2 * b := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hhalf_mem : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have ha_mem : a ∈ Icc (0 : ℝ) Real.pi := ⟨ha0, le_trans ha2 hpi2⟩
  have hb_mem : b ∈ Icc (0 : ℝ) Real.pi := ⟨hb0, le_trans hb2 hpi2⟩
  have hlt1 : a < Real.pi / 2 := by
    by_contra h; have hge : Real.pi / 2 ≤ a := not_lt.mp h
    have : Real.cos a ≤ Real.cos (Real.pi / 2) := Real.strictAntiOn_cos.antitoneOn hhalf_mem ha_mem hge
    rw [Real.cos_pi_div_two] at this; linarith
  have hlt2 : Real.pi / 2 < b := by
    by_contra h; have hle : b ≤ Real.pi / 2 := not_lt.mp h
    have : Real.cos (Real.pi / 2) ≤ Real.cos b := Real.strictAntiOn_cos.antitoneOn hb_mem hhalf_mem hle
    rw [Real.cos_pi_div_two] at this; linarith
  exact ⟨by linarith, by linarith⟩

def cosPolyLoop (base : Nat) (x2 : ScaledIv) : Nat → Nat → ScaledIv → ScaledIv → ScaledIv × ScaledIv
  | 0, _, term, acc => (term, acc)
  | rem + 1, j, term, acc =>
      let acc' := if j % 2 == 0 then acc.add term else acc.sub term
      let term' := (term.mul base x2).divNat ((2 * j + 1) * (2 * j + 2))
      cosPolyLoop base x2 rem (j + 1) term' acc'

def cosNonnegIv (base k : Nat) (u : ScaledIv) : ScaledIv :=
  let x2 := u.sqr base
  let r := cosPolyLoop base x2 (2 * k + 1) 0 (ScaledIv.ofInt base 1) (ScaledIv.ofInt base 0)
  ⟨(r.2.sub r.1).lo, r.2.hi⟩

private lemma neg_one_pow_branch (j : Nat) (v : ℝ) :
    (-1 : ℝ) ^ j * v = if j % 2 == 0 then v else -v := by
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have h1 : (m + m) % 2 = 0 := by omega
    have h2 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp [h1, h2]
  · subst hm
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp [h1, h2]

private theorem cosPolyLoop_sound {base : Nat} (hb : 0 < base) {x2 : ScaledIv} {x : ℝ}
    (hx2 : x2.contains base (x ^ 2)) :
    ∀ (steps j : Nat) (term acc : ScaledIv),
      term.contains base (x ^ (2 * j) / ((2 * j).factorial : ℝ)) →
      acc.contains base (cosPoly j x) →
      let r := cosPolyLoop base x2 steps j term acc
      r.1.contains base (x ^ (2 * (j + steps)) / ((2 * (j + steps)).factorial : ℝ)) ∧
      r.2.contains base (cosPoly (j + steps) x)
  | 0, j, term, acc, ht, ha => by simpa [cosPolyLoop] using ⟨ht, ha⟩
  | steps + 1, j, term, acc, ht, ha => by
      have ha' : (if j % 2 == 0 then acc.add term else acc.sub term).contains base (cosPoly (j + 1) x) := by
        have hstep : cosPoly (j + 1) x =
            if j % 2 == 0 then cosPoly j x + x ^ (2 * j) / ((2 * j).factorial : ℝ)
            else cosPoly j x - x ^ (2 * j) / ((2 * j).factorial : ℝ) := by
          unfold cosPoly
          rw [Finset.sum_range_succ, mul_div_assoc, neg_one_pow_branch]
          split_ifs <;> ring
        rw [hstep]
        split_ifs
        · exact ScaledIv.add_sound ha ht
        · exact ScaledIv.sub_sound ha ht
      have ht' : ((term.mul base x2).divNat ((2 * j + 1) * (2 * j + 2))).contains base
          (x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ)) := by
        have hmul := ScaledIv.mul_sound hb ht hx2
        have hdiv := ScaledIv.divNat_sound (d := (2 * j + 1) * (2 * j + 2)) hb
          (Nat.mul_pos (by omega) (by omega)) hmul
        have heq : x ^ (2 * j) / ((2 * j).factorial : ℝ) * x ^ 2 / (((2 * j + 1) * (2 * j + 2) : Nat) : ℝ) =
            x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
          have hf1 : (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
            have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
            rw [h2, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hp : x ^ (2 * j) * x ^ 2 = x ^ (2 * (j + 1)) := by ring
          have hne1 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : (((2 * j + 1) * (2 * j + 2) : Nat) : ℝ) ≠ 0 := by positivity
          rw [hf1, ← hp]; push_cast; field_simp
        rw [heq] at hdiv; exact hdiv
      have hrec := cosPolyLoop_sound hb hx2 steps (j + 1)
        ((term.mul base x2).divNat ((2 * j + 1) * (2 * j + 2)))
        (if j % 2 == 0 then acc.add term else acc.sub term) ht' ha'
      have hj : j + 1 + steps = j + (steps + 1) := by omega
      simpa [cosPolyLoop, hj] using hrec

theorem cosNonnegIv_sound {base k : Nat} (hb : 0 < base) {u : ScaledIv} {x : ℝ}
    (hx0 : 0 ≤ x) (hu : u.contains base x) :
    (cosNonnegIv base k u).contains base (Real.cos x) := by
  have hx2 : (u.sqr base).contains base (x ^ 2) := by simpa [sq] using ScaledIv.sqr_sound hb hu
  have ht0 : (ScaledIv.ofInt base 1).contains base (x ^ (2 * 0) / ((2 * 0).factorial : ℝ)) := by
    simpa using ScaledIv.ofInt_sound hb 1
  have ha0 : (ScaledIv.ofInt base 0).contains base (cosPoly 0 x) := by
    unfold cosPoly; simpa using ScaledIv.ofInt_sound hb 0
  have hloop := cosPolyLoop_sound hb hx2 (2 * k + 1) 0 (ScaledIv.ofInt base 1) (ScaledIv.ofInt base 0) ht0 ha0
  simp only [Nat.zero_add] at hloop
  have hsub := ScaledIv.sub_sound hloop.2 hloop.1
  have hcs2 : cosPoly (2 * k + 1) x - x ^ (2 * (2 * k + 1)) / ((2 * (2 * k + 1)).factorial : ℝ) =
      cosPoly (2 * k + 2) x := by
    unfold cosPoly
    have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    conv_rhs => rw [h2, Finset.sum_range_succ]
    have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hneg]; ring
  rw [hcs2] at hsub
  have halt := trig_alternating_bounds k x hx0
  exact ⟨le_trans hsub.1 halt.2.2.1, le_trans halt.1 hloop.2.2⟩

def checkPiHalfIv (base k : Nat) (a b : Int) : Bool :=
  let ca := cosNonnegIv base k (ScaledIv.point a)
  let cb := cosNonnegIv base k (ScaledIv.point b)
  decide (0 ≤ a ∧ a ≤ 2 * (base : Int) ∧ 0 ≤ b ∧ b ≤ 2 * (base : Int) ∧ 0 < ca.lo ∧ cb.hi < 0)

theorem checkPiHalfIv_sound {base k : Nat} (hb : 0 < base) {a b : Int}
    (hchk : checkPiHalfIv base k a b = true) :
    (⟨2 * a, 2 * b⟩ : ScaledIv).contains base Real.pi := by
  unfold checkPiHalfIv at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨ha0, ha2, hb0, hb2, hca, hcb⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have ha0r : 0 ≤ scaledVal base a := div_nonneg (by exact_mod_cast ha0) hbr.le
  have hb0r : 0 ≤ scaledVal base b := div_nonneg (by exact_mod_cast hb0) hbr.le
  have ha2r : scaledVal base a ≤ 2 := by unfold scaledVal; rw [div_le_iff₀ hbr]; exact_mod_cast ha2
  have hb2r : scaledVal base b ≤ 2 := by unfold scaledVal; rw [div_le_iff₀ hbr]; exact_mod_cast hb2
  have hcos_a := cosNonnegIv_sound (k := k) hb ha0r (ScaledIv.point_sound base a)
  have hcos_b := cosNonnegIv_sound (k := k) hb hb0r (ScaledIv.point_sound base b)
  have hca_r : 0 < Real.cos (scaledVal base a) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hca) hbr) hcos_a.1
  have hcb_r : Real.cos (scaledVal base b) < 0 :=
    lt_of_le_of_lt hcos_b.2 (div_neg_of_neg_of_pos (by exact_mod_cast hcb) hbr)
  have hpi := pi_bracket_of_cos ha0r ha2r hb0r hb2r hca_r hcb_r
  unfold ScaledIv.contains scaledVal at *
  push_cast
  constructor <;> [rw [mul_div_assoc]; rw [mul_div_assoc]] <;> linarith

end BrezisGallouetC16a
