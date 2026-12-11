module

public import C16a.RowSum

/-!
# C16a.RowSumIdent

Exact 1D row-sum identities for `bgwG μ` and `bgwGDeriv μ` (`μ > 0`), expressing
both 2D lattice sums in terms of `a = 1 / √μ`, the algebraic sum `∑ (1/x - 1/√(x² + a²))`
(and `∑ 1/(x² + a²)^{3/2}`), and exponentially decaying `1/(e^{2π s} - 1)` sums.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set Filter Topology

/-- Algebraic row term `1/x - 1/√(x² + a²)`. -/
noncomputable def algRowTerm (a : ℝ) (x : ℕ) : ℝ :=
  1 / ((x + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((x + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)

/-- Exponential row term `1/(x(e^{2πx}-1)) - 1/(s_x(e^{2π s_x}-1))`. -/
noncomputable def expRowTerm (a : ℝ) (x : ℕ) : ℝ :=
  1 / (((x + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((x + 1 : ℕ) : ℝ)) - 1)) -
  1 / (Real.sqrt (((x + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) *
    (Real.exp (2 * Real.pi * Real.sqrt (((x + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1))

/-- Exact 1D row-sum expression for `bgwG μ` with `a = 1 / √μ`. -/
noncomputable def bgwGRowSum (a : ℝ) : ℝ :=
  (Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1))) +
  2 * Real.pi * ∑' n : ℕ, algRowTerm a n +
  4 * Real.pi * ∑' n : ℕ, expRowTerm a n

/-- Exact 1D row-sum expression for `bgwGDeriv μ` with `a = 1 / √μ`. -/
noncomputable def bgwGDerivRowSum (a : ℝ) : ℝ :=
  1 - (Real.pi * a / 2) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) -
    2 * Real.pi ^ 2 * a ^ 2 * Real.exp (2 * Real.pi * a) / (Real.exp (2 * Real.pi * a) - 1) ^ 2 -
  Real.pi * a ^ 4 * ∑' n : ℕ, 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3 -
  2 * Real.pi * a ^ 4 * ∑' n : ℕ,
    (1 / ((Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3 *
        (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1)) +
     2 * Real.pi * Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) /
        ((((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) *
          (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1) ^ 2))

theorem summable_algRowTerm (a : ℝ) : Summable (algRowTerm a) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_hurwitzTail (p := 3) (by omega) 1).mul_left (a ^ 2))
  · unfold algRowTerm
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsr : ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
      rw [Real.le_sqrt hx.le (by positivity)]; nlinarith [sq_nonneg a]
    linarith [one_div_le_one_div_of_le hx hsr]
  · unfold algRowTerm
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsr : ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
      rw [Real.le_sqrt hx.le (by positivity)]; nlinarith [sq_nonneg a]
    have hsr_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := lt_of_lt_of_le hx hsr
    have hsq : Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2 :=
      Real.sq_sqrt (by positivity)
    have heq : 1 / ((n + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) =
        a ^ 2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) *
          (((n + 1 : ℕ) : ℝ) + Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))) := by
      field_simp [hx.ne', hsr_pos.ne', (by linarith : ((n + 1 : ℕ) : ℝ) + Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) ≠ 0)]
      nlinarith
    have hidx : ((1 + n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, hidx, inv_pow, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) ?_
    have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by nlinarith
    nlinarith

lemma exp_two_pi_sub_one_ge (t : ℝ) (ht : 1 ≤ t) :
    Real.exp (2 * Real.pi * t) / 2 ≤ Real.exp (2 * Real.pi * t) - 1 := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h1 : (2 : ℝ) ≤ Real.exp (2 * Real.pi * t) := by
    have hle : (1 : ℝ) ≤ 2 * Real.pi * t := by nlinarith
    have hadd := Real.add_one_le_exp (2 * Real.pi * t)
    linarith
  linarith

theorem summable_expSingle (c : ℝ) :
    Summable (fun n : ℕ =>
      1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2) *
        (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)) - 1))) := by
  have hgeom : Summable (fun n : ℕ => (2 : ℝ) * (Real.exp (-(2 * Real.pi))) ^ (n + 1)) := by
    have hr : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have h0 := summable_geometric_of_lt_one (Real.exp_pos _).le hr
    exact ((summable_nat_add_iff 1).mpr h0).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
  · have hx : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    have hsr : 1 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
    have he : 1 < Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    positivity
  · have hx : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    have hsr : ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith [sq_nonneg c]
    have hsr1 : 1 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2) := le_trans hx hsr
    have hsub := exp_two_pi_sub_one_ge _ hsr1
    have hexp_mono : Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ≤
        Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsr (by positivity))
    have hpow : (Real.exp (-(2 * Real.pi))) ^ (n + 1) = (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [hpow, ← div_eq_mul_inv]
    have hpos_e : 0 < Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) := Real.exp_pos _
    have hpos_s : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2) *
        (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)) - 1) := by
      have : 0 < Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)) / 2 := by positivity
      have : 0 < Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)) - 1 := by linarith
      positivity
    rw [div_le_div_iff₀ hpos_s hpos_e]
    have h1 : Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ≤
        2 * (Real.exp (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)) - 1) := by linarith
    nlinarith

theorem summable_expRowTerm (a : ℝ) : Summable (expRowTerm a) := by
  have h0 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1))) := by
    refine (summable_expSingle 0).congr fun n => ?_
    have hsr : Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + 0 ^ 2) = ((n + 1 : ℕ) : ℝ) := by
      rw [zero_pow (by omega), add_zero, Real.sqrt_sq (by positivity)]
    rw [hsr]
  exact h0.sub (summable_expSingle a)

/-- Exact row sum for a fixed nonzero `x : ℤ`:
    `∑'_{y : ℤ} 1 / ((x²+y²)(1 + μ(x²+y²))) = π * (1/|x| - 1/√(x²+a²)) + 2π * (expTerm)`. -/
private lemma hasSum_row_nonzero {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    let a := 1 / Real.sqrt μ
    HasSum (fun y : ℤ => 1 / ((((n + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2) *
        (1 + μ * (((n + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2))))
      (Real.pi * algRowTerm a n + 2 * Real.pi * expRowTerm a n) := by
  intro a
  have ha : 0 < a := by positivity
  have ha2 : a ^ 2 = 1 / μ := by
    dsimp only [a]; rw [div_pow, one_pow, Real.sq_sqrt hμ.le]
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set s := Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have h1 := hasSum_inv_sq_add hx
  have h2 := hasSum_inv_sq_add hs
  have hdiff := h1.sub h2
  have hterm : ∀ y : ℤ,
      1 / ((y : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) - 1 / ((y : ℝ) ^ 2 + s ^ 2) =
        1 / ((((n + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2) * (1 + μ * (((n + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2))) := by
    intro y
    rw [hs2, ha2]
    have hd1 : (y : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    have hd2 : (y : ℝ) ^ 2 + (((n + 1 : ℕ) : ℝ) ^ 2 + 1 / μ) ≠ 0 := by positivity
    have hd3 : 1 + μ * (((n + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hμ.ne', hd1, hd2, hd3]
    ring
  have hval : (Real.pi / ((n + 1 : ℕ) : ℝ)) * (1 + 2 / (Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1)) -
      (Real.pi / s) * (1 + 2 / (Real.exp (2 * Real.pi * s) - 1)) =
      Real.pi * algRowTerm a n + 2 * Real.pi * expRowTerm a n := by
    unfold algRowTerm expRowTerm
    have he1 : Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have he2 : Real.exp (2 * Real.pi * s) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * Real.pi * s) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    dsimp only [s] at he2 ⊢
    field_simp [hx.ne', hs.ne', he1, he2]
    ring
  rw [hval] at hdiff
  exact hdiff.congr_fun fun y => (hterm y).symm

/-- Exact `x = 0` row sum: `∑'_{y ≠ 0} 1/(y²(1+μ y²)) = π²/3 + 1/a² - (π/a) coth(π a)`. -/
private lemma hasSum_row_zero {μ : ℝ} (hμ : 0 < μ) :
    let a := 1 / Real.sqrt μ
    HasSum (fun y : ℤ => if y = 0 then (0 : ℝ) else 1 / ((y : ℝ) ^ 2 * (1 + μ * (y : ℝ) ^ 2)))
      (Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1))) := by
  intro a
  have ha : 0 < a := by positivity
  have ha2 : a ^ 2 = 1 / μ := by dsimp only [a]; rw [div_pow, one_pow, Real.sq_sqrt hμ.le]
  have h1 := hasSum_inv_sq_ne_zero
  have h2_all := hasSum_inv_sq_add ha
  -- Subtract `y = 0` term (`1 / a²`) from `h2_all`!
  have h2_ne : HasSum (fun y : ℤ => if y = 0 then (0 : ℝ) else 1 / ((y : ℝ) ^ 2 + a ^ 2))
      ((Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) - 1 / a ^ 2) := by
    have hsingle : HasSum (fun y : ℤ => if y = 0 then 1 / a ^ 2 else (0 : ℝ)) (1 / a ^ 2) :=
      hasSum_ite_eq (0 : ℤ) (1 / a ^ 2)
    have hsub := h2_all.sub hsingle
    refine hsub.congr_fun fun y => ?_
    by_cases hy : y = 0
    · subst hy; simp
    · simp [hy]
  have hdiff := h1.sub h2_ne
  have hval : Real.pi ^ 2 / 3 - ((Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) - 1 / a ^ 2) =
      Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) := by ring
  rw [hval] at hdiff
  refine hdiff.congr_fun fun y => ?_
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    have hy2 : (y : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hy)
    rw [ha2]
    have hd2 : (y : ℝ) ^ 2 + 1 / μ ≠ 0 := by positivity
    have hd3 : 1 + μ * (y : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hμ.ne', hy2, hd2, hd3]
    ring

/-- Main exact 1D row-sum identity for `bgwG μ` (`μ > 0`). -/
theorem bgwG_eq_rowSum {μ : ℝ} (hμ : 0 < μ) :
    bgwG μ = bgwGRowSum (1 / Real.sqrt μ) := by
  set a := 1 / Real.sqrt μ
  have ha : 0 < a := by positivity
  let term : ℤ × ℤ → ℝ := fun k =>
    if k = (0, 0) then 0 else 1 / (kNormSq k * (1 + μ * kNormSq k))
  have hsumm : Summable term := summable_bgwG hμ
  -- Fubini `∑' k : ℤ × ℤ, term k = ∑' x : ℤ, ∑' y : ℤ, term (x, y)`
  have hfub : bgwG μ = ∑' x : ℤ, ∑' y : ℤ, term (x, y) :=
    hsumm.tsum_prod' (fun x => hsumm.comp_injective (fun _ _ h => (Prod.ext_iff.mp h).2))
  rw [hfub]
  let rowVal : ℤ → ℝ := fun x => ∑' y : ℤ, term (x, y)
  have hrow_zero : rowVal 0 =
      Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) := by
    dsimp only [rowVal]
    refine (hasSum_row_zero hμ).congr_fun (fun y => ?_) |>.tsum_eq
    by_cases hy : y = 0
    · simp [term, hy]
    · have hne : ((0 : ℤ), y) ≠ (0, 0) := by intro h; exact hy (congrArg Prod.snd h)
      simp [term, hne, hy, kNormSq]
  have hrow_pos : ∀ n : ℕ, rowVal ((n + 1 : ℕ) : ℤ) =
      Real.pi * algRowTerm a n + 2 * Real.pi * expRowTerm a n := by
    intro n
    dsimp only [rowVal]
    refine (hasSum_row_nonzero hμ n).congr_fun (fun y => ?_) |>.tsum_eq
    have hne : (((n + 1 : ℕ) : ℤ), y) ≠ (0, 0) := by intro h; have := congrArg Prod.fst h; omega
    simp only [term, hne, ↓reduceIte, kNormSq, Int.cast_natCast]
  have hrow_neg : ∀ n : ℕ, rowVal (Int.negSucc n) =
      Real.pi * algRowTerm a n + 2 * Real.pi * expRowTerm a n := by
    intro n
    dsimp only [rowVal]
    refine (hasSum_row_nonzero hμ n).congr_fun (fun y => ?_) |>.tsum_eq
    have hne : (Int.negSucc n, y) ≠ (0, 0) := by intro h; have := congrArg Prod.fst h; omega
    simp only [term, hne, ↓reduceIte, kNormSq, Int.cast_negSucc]
    rw [neg_sq]
  have hsum_alg := (summable_algRowTerm a).hasSum.mul_left Real.pi
  have hsum_exp := (summable_expRowTerm a).hasSum.mul_left (2 * Real.pi)
  have hsum_half : HasSum (fun n : ℕ => Real.pi * algRowTerm a n + 2 * Real.pi * expRowTerm a n)
      (Real.pi * (∑' n, algRowTerm a n) + 2 * Real.pi * (∑' n, expRowTerm a n)) :=
    hsum_alg.add hsum_exp
  set S_half := Real.pi * (∑' n, algRowTerm a n) + 2 * Real.pi * (∑' n, expRowTerm a n)
  have hpos : HasSum (fun k : ℕ => rowVal (k : ℤ)) (rowVal 0 + S_half) := by
    have hsh : HasSum (fun k : ℕ => rowVal (((k + 1 : ℕ) : ℤ))) (rowVal 0 + S_half - ∑ i ∈ range 1, rowVal (i : ℤ)) := by
      have hsub : rowVal 0 + S_half - ∑ i ∈ range 1, rowVal (i : ℤ) = S_half := by
        rw [Finset.sum_range_one]; simp
      rw [hsub]
      exact hsum_half.congr_fun fun k => hrow_pos k
    exact (hasSum_nat_add_iff' (f := fun k : ℕ => rowVal (k : ℤ)) 1).mp hsh
  have hneg : HasSum (fun k : ℕ => rowVal (Int.negSucc k)) S_half :=
    hsum_half.congr_fun fun k => hrow_neg k
  have htot := hasSum_int_of_nat_negSucc (f := rowVal) hpos hneg
  rw [htot.tsum_eq, hrow_zero]
  unfold bgwGRowSum
  dsimp only [S_half]
  ring

end BrezisGallouetC16a
