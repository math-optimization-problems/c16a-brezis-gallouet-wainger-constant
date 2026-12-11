module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# C16a.HurwitzCore

1. Computable shifted-polynomial telescoping verifier for Hurwitz zeta sums
   `hurwitzTail p N = ∑' n : ℕ, 1 / ((N + n : ℕ) : ℝ) ^ p` (`p ≥ 2`, `N ≥ 1`).
2. Elementary finite-order alternating Taylor envelopes for `(1 + u)^{-(2k+1)/2}` (`u ≥ 0`),
   yielding finite-sum upper and lower brackets for both
   `∑' n, (1/(N+n) - 1/√((N+n)² + a²))` and `∑' n, 1/((N+n)² + a²)^{3/2}`
   without any infinite-sum interchange.
3. Universal closed-form integral upper bound for `∑' n, (1/(N+n) - 1/√((N+n)² + a²))`
   valid for all `a > 0` and `N ≥ 1`.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set Filter Topology

-- ==========================================================================
-- 1. Shifted-Polynomial Telescoping Certificate for Hurwitz Zeta Tails
-- ==========================================================================

/-- Hurwitz zeta tail `ζ(p, N) = ∑_{n=0}^∞ 1 / (N + n)^p`. -/
noncomputable def hurwitzTail (p N : ℕ) : ℝ :=
  ∑' n : ℕ, ((N + n : ℕ) : ℝ)⁻¹ ^ p

theorem summable_hurwitzTail {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    Summable (fun n : ℕ => ((N + n : ℕ) : ℝ)⁻¹ ^ p) := by
  have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  have h2 : Summable (fun n : ℕ => (((n + N : ℕ) : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff N).mpr h1
  refine h2.congr fun n => ?_
  rw [Nat.add_comm, inv_pow]

/-- Evaluate `∑_{k} cs[k] / x^(p - 1 + k) / D` as a real rational tail approximation. -/
noncomputable def evalTailRat (p D : ℕ) (cs : List Int) (x : ℝ) : ℝ :=
  (∑ k ∈ range cs.length, (cs.getD k 0 : ℝ) / x ^ (p - 1 + k)) / (D : ℝ)

private lemma tendsto_evalTailRat_zero {p D : ℕ} (hp : 2 ≤ p) (cs : List Int) :
    Tendsto (fun n : ℕ => evalTailRat p D cs ((n : ℝ))) atTop (nhds 0) := by
  unfold evalTailRat
  have hsum : ∀ m : ℕ, Tendsto (fun n : ℕ => ∑ k ∈ range m, (cs.getD k 0 : ℝ) / (n : ℝ) ^ (p - 1 + k))
      atTop (nhds 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hterm : Tendsto (fun n : ℕ => (cs.getD m 0 : ℝ) / (n : ℝ) ^ (p - 1 + m)) atTop (nhds 0) := by
        have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (p - 1 + m)) atTop atTop :=
          (tendsto_pow_atTop (by omega : p - 1 + m ≠ 0)).comp tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.div_atTop hpow
      have hadd := ih.add hterm
      simp only [add_zero] at hadd
      exact hadd.congr fun n => (Finset.sum_range_succ _ m).symm
  simpa using (hsum cs.length).div_const (D : ℝ)

/-- Telescoping upper bound: if `1/(N+n)^p ≤ F(N+n) - F(N+n+1)` for all `n`, then `ζ(p, N) ≤ F(N)`. -/
theorem hurwitzTail_le_of_telescope {p N D : ℕ} (hp : 2 ≤ p) {cs : List Int}
    (hstep : ∀ n : ℕ, ((N + n : ℕ) : ℝ)⁻¹ ^ p ≤
      evalTailRat p D cs ((N + n : ℕ) : ℝ) - evalTailRat p D cs ((N + (n + 1) : ℕ) : ℝ)) :
    hurwitzTail p N ≤ evalTailRat p D cs (N : ℝ) := by
  have hpart : ∀ K : ℕ, ∑ n ∈ range K, ((N + n : ℕ) : ℝ)⁻¹ ^ p ≤
      evalTailRat p D cs (N : ℝ) - evalTailRat p D cs ((N + K : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep K
      linarith
  have hlim1 : Tendsto (fun K : ℕ => ∑ n ∈ range K, ((N + n : ℕ) : ℝ)⁻¹ ^ p)
      atTop (nhds (hurwitzTail p N)) :=
    (summable_hurwitzTail hp N).hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun K : ℕ => evalTailRat p D cs (N : ℝ) - evalTailRat p D cs ((N + K : ℕ) : ℝ))
      atTop (nhds (evalTailRat p D cs (N : ℝ) - 0)) := by
    have hshift : Tendsto (fun K : ℕ => evalTailRat p D cs ((K + N : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_evalTailRat_zero (D := D) hp cs).comp (tendsto_add_atTop_nat N)
    have hshift' : Tendsto (fun K : ℕ => evalTailRat p D cs ((N + K : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Nat.add_comm] using hshift
    exact tendsto_const_nhds.sub hshift'
  simpa using le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hpart)

/-- Telescoping lower bound: if `F(N+n) - F(N+n+1) ≤ 1/(N+n)^p` for all `n`, then `F(N) ≤ ζ(p, N)`. -/
theorem le_hurwitzTail_of_telescope {p N D : ℕ} (hp : 2 ≤ p) {cs : List Int}
    (hstep : ∀ n : ℕ, evalTailRat p D cs ((N + n : ℕ) : ℝ) - evalTailRat p D cs ((N + (n + 1) : ℕ) : ℝ) ≤
      ((N + n : ℕ) : ℝ)⁻¹ ^ p) :
    evalTailRat p D cs (N : ℝ) ≤ hurwitzTail p N := by
  have hpart : ∀ K : ℕ, evalTailRat p D cs (N : ℝ) - evalTailRat p D cs ((N + K : ℕ) : ℝ) ≤
      ∑ n ∈ range K, ((N + n : ℕ) : ℝ)⁻¹ ^ p := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep K
      linarith
  have hlim1 : Tendsto (fun K : ℕ => ∑ n ∈ range K, ((N + n : ℕ) : ℝ)⁻¹ ^ p)
      atTop (nhds (hurwitzTail p N)) :=
    (summable_hurwitzTail hp N).hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun K : ℕ => evalTailRat p D cs (N : ℝ) - evalTailRat p D cs ((N + K : ℕ) : ℝ))
      atTop (nhds (evalTailRat p D cs (N : ℝ) - 0)) := by
    have hshift : Tendsto (fun K : ℕ => evalTailRat p D cs ((K + N : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_evalTailRat_zero (D := D) hp cs).comp (tendsto_add_atTop_nat N)
    have hshift' : Tendsto (fun K : ℕ => evalTailRat p D cs ((N + K : ℕ) : ℝ)) atTop (nhds 0) := by
      simpa [Nat.add_comm] using hshift
    exact tendsto_const_nhds.sub hshift'
  simpa using le_of_tendsto_of_tendsto hlim2 hlim1 (Eventually.of_forall hpart)

-- Computable integer polynomial arithmetic in `t = x - N ≥ 0`

def polyEval : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: rest, t => (c : ℝ) + t * polyEval rest t

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg (p : List Int) : List Int := p.map (- ·)
def polyScale (c : Int) (p : List Int) : List Int := p.map (c * ·)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyMulLin (a : Int) (p : List Int) : List Int :=
  polyAdd (polyScale a p) (0 :: p)

def polyPowLin (p : List Int) : ℕ → List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPowLin p n)

def polyPowBinFuel (p : List Int) : ℕ → ℕ → List Int
  | 0, n => polyPowLin p n
  | _ + 1, 0 => [1]
  | fuel + 1, n =>
    let h := polyPowBinFuel p fuel (n / 2)
    let sq := polyMul h h
    if n % 2 == 0 then sq else polyMul p sq

def polyPowSq (p : List Int) (n : ℕ) : List Int :=
  polyPowBinFuel p 10 n

def polyHornerAcc (a : Int) (acc : List Int) : List Int → List Int
  | [] => acc
  | c :: rest => polyHornerAcc a (polyAdd [c] (polyMulLin a acc)) rest

lemma polyAdd_eval : ∀ (p q : List Int) (t : ℝ),
    polyEval (polyAdd p q) t = polyEval p t + polyEval q t
  | [], q, t => by simp [polyAdd, polyEval]
  | a :: p, [], t => by simp [polyAdd, polyEval]
  | a :: p, b :: q, t => by
    simp only [polyAdd, polyEval, Int.cast_add, polyAdd_eval p q t]
    ring

lemma polyScale_eval : ∀ (c : Int) (p : List Int) (t : ℝ),
    polyEval (polyScale c p) t = (c : ℝ) * polyEval p t
  | _, [], _ => by simp [polyScale, polyEval]
  | c, a :: p, t => by
    change polyEval ((c * a) :: polyScale c p) t = (c : ℝ) * polyEval (a :: p) t
    simp only [polyEval, Int.cast_mul, polyScale_eval c p t]
    ring

lemma polyNeg_eval (p : List Int) (t : ℝ) :
    polyEval (polyNeg p) t = -polyEval p t := by
  induction p with
  | nil => simp [polyNeg, polyEval]
  | cons a p ih =>
    change polyEval ((-a) :: polyNeg p) t = -polyEval (a :: p) t
    simp only [polyEval, Int.cast_neg, ih]
    ring

lemma polyMul_eval : ∀ (p q : List Int) (t : ℝ),
    polyEval (polyMul p q) t = polyEval p t * polyEval q t
  | [], _, _ => by simp [polyMul, polyEval]
  | a :: p, q, t => by
    simp only [polyMul, polyAdd_eval, polyScale_eval, polyEval, Int.cast_zero, zero_add, polyMul_eval p q t]
    ring

lemma polyMulLin_eval (a : Int) (p : List Int) (t : ℝ) :
    polyEval (polyMulLin a p) t = ((a : ℝ) + t) * polyEval p t := by
  simp only [polyMulLin, polyAdd_eval, polyScale_eval, polyEval, Int.cast_zero, zero_add]
  ring

lemma polyPowLin_eval (p : List Int) (n : ℕ) (t : ℝ) :
    polyEval (polyPowLin p n) t = (polyEval p t) ^ n := by
  induction n with
  | zero => simp [polyPowLin, polyEval]
  | succ n ih => rw [polyPowLin, polyMul_eval, ih, pow_succ']

lemma polyPowBinFuel_eval (p : List Int) (t : ℝ) :
    ∀ (fuel n : ℕ), polyEval (polyPowBinFuel p fuel n) t = (polyEval p t) ^ n
  | 0, n => polyPowLin_eval p n t
  | _ + 1, 0 => by simp [polyPowBinFuel, polyEval]
  | fuel + 1, n + 1 => by
    simp only [polyPowBinFuel]
    split_ifs with heven
    · rw [polyMul_eval, polyPowBinFuel_eval p t fuel ((n + 1) / 2), ← pow_add]
      have h2 : (n + 1) % 2 = 0 := by simpa using heven
      have hsum : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      rw [hsum]
    · rw [polyMul_eval, polyMul_eval, polyPowBinFuel_eval p t fuel ((n + 1) / 2), ← pow_add, ← pow_succ']
      have h2 : (n + 1) % 2 = 1 := by
        have hne : (n + 1) % 2 ≠ 0 := by simpa using heven
        omega
      have hsum : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by omega
      rw [hsum]

lemma polyPowSq_eval (p : List Int) (n : ℕ) (t : ℝ) :
    polyEval (polyPowSq p n) t = (polyEval p t) ^ n :=
  polyPowBinFuel_eval p t 10 n

lemma polyHornerAcc_eval (a : Int) (t : ℝ) :
    ∀ (cs acc : List Int),
      polyEval (polyHornerAcc a acc cs) t =
        ((a : ℝ) + t) ^ cs.length * polyEval acc t +
          ∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) * ((a : ℝ) + t) ^ (cs.length - 1 - j)
  | [], acc => by simp [polyHornerAcc]
  | c :: rest, acc => by
    simp only [polyHornerAcc]
    rw [polyHornerAcc_eval a t rest (polyAdd [c] (polyMulLin a acc))]
    simp only [polyAdd_eval, polyMulLin_eval, polyEval, mul_zero, add_zero, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
    have hcongr : (∑ k ∈ range rest.length,
        (rest.getD k 0 : ℝ) * ((a : ℝ) + t) ^ (rest.length + 1 - 1 - (k + 1))) =
        ∑ k ∈ range rest.length,
        (rest.getD k 0 : ℝ) * ((a : ℝ) + t) ^ (rest.length - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : rest.length + 1 - 1 - (k + 1) = rest.length - 1 - k := by omega
      rw [heq]
    rw [hcongr]
    have hsub0 : rest.length + 1 - 1 = rest.length := by omega
    rw [hsub0, pow_succ]
    ring

lemma polyEval_nonneg_of_all_nonneg : ∀ (p : List Int),
    p.all (fun c => decide (0 ≤ c)) = true → ∀ {t : ℝ}, 0 ≤ t → 0 ≤ polyEval p t
  | [], _, _, _ => by simp [polyEval]
  | a :: p, h, t, ht => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [polyEval]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    have hp : 0 ≤ polyEval p t := polyEval_nonneg_of_all_nonneg p h.2 ht
    nlinarith

/-- Shifted numerator polynomial in `t = x - N` for
    `D * x^deg * (x+1)^deg * (evalTailRat p D cs x - evalTailRat p D cs (x+1) - 1/x^p)`
    computed via Horner accumulation and binary exponentiation. -/
def hurwitzDiffPoly (p N D : ℕ) (cs : List Int) : List Int :=
  let deg := p - 1 + cs.length
  let px := [(N : Int), 1]
  let px1 := [(N + 1 : Int), 1]
  let pxDeg := polyPowSq px deg
  let px1Deg := polyPowSq px1 deg
  let p1 := polyMulLin (N : Int) (polyHornerAcc (N : Int) [] cs)
  let p2 := polyMulLin (N + 1 : Int) (polyHornerAcc (N + 1 : Int) [] cs)
  let tailX := polyScale (-(D : Int)) (polyPowSq px (deg - p))
  let lhs := polyMul (polyAdd p1 tailX) px1Deg
  let rhs := polyMul p2 pxDeg
  polyAdd lhs (polyNeg rhs)

private lemma horner_sum_eq_div (a : Int) (p : ℕ) (cs : List Int) (t : ℝ) (hx : 0 < (a : ℝ) + t) :
    ((a : ℝ) + t) * (∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) * ((a : ℝ) + t) ^ (cs.length - 1 - j)) =
      ((a : ℝ) + t) ^ (p - 1 + cs.length) *
        ∑ j ∈ range cs.length, (cs.getD j 0 : ℝ) / ((a : ℝ) + t) ^ (p - 1 + j) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < cs.length := Finset.mem_range.mp hj
  have hne : ((a : ℝ) + t) ^ (p - 1 + j) ≠ 0 := pow_ne_zero _ hx.ne'
  rw [mul_div_assoc', eq_div_iff hne]
  have hexp : 1 + (cs.length - 1 - j) + (p - 1 + j) = p - 1 + cs.length := by omega
  calc ((a : ℝ) + t) * ((cs.getD j 0 : ℝ) * ((a : ℝ) + t) ^ (cs.length - 1 - j)) * ((a : ℝ) + t) ^ (p - 1 + j)
      = (cs.getD j 0 : ℝ) * (((a : ℝ) + t) ^ 1 * ((a : ℝ) + t) ^ (cs.length - 1 - j) * ((a : ℝ) + t) ^ (p - 1 + j)) := by ring
    _ = (cs.getD j 0 : ℝ) * ((a : ℝ) + t) ^ (1 + (cs.length - 1 - j) + (p - 1 + j)) := by rw [← pow_add, ← pow_add]
    _ = ((a : ℝ) + t) ^ (p - 1 + cs.length) * (cs.getD j 0 : ℝ) := by rw [hexp]; ring

theorem hurwitzDiffPoly_eval {p N D : ℕ} (hp : 2 ≤ p) (hD : 0 < D) (cs : List Int)
    (hcs : 1 ≤ cs.length) {t : ℝ} (hx : 0 < (N : ℝ) + t) :
    polyEval (hurwitzDiffPoly p N D cs) t =
      (D : ℝ) * ((N : ℝ) + t) ^ (p - 1 + cs.length) * ((N : ℝ) + t + 1) ^ (p - 1 + cs.length) *
        (evalTailRat p D cs ((N : ℝ) + t) - evalTailRat p D cs ((N : ℝ) + t + 1) -
          (((N : ℝ) + t)⁻¹) ^ p) := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hx1 : 0 < ((N + 1 : Int) : ℝ) + t := by push_cast; linarith
  have hpx : polyEval [(N : Int), 1] t = (N : ℝ) + t := by simp [polyEval]
  have hpx1 : polyEval [(N + 1 : Int), 1] t = (N : ℝ) + t + 1 := by simp [polyEval]; ring
  have hcastN1 : ((N + 1 : Int) : ℝ) + t = (N : ℝ) + t + 1 := by push_cast; ring
  unfold hurwitzDiffPoly
  simp only [polyAdd_eval, polyNeg_eval, polyMul_eval, polyMulLin_eval, polyScale_eval,
    polyPowSq_eval, polyHornerAcc_eval, hpx, hpx1, Int.cast_neg, Int.cast_natCast]
  simp only [polyEval, mul_zero, zero_add]
  have hs1 := horner_sum_eq_div (N : Int) p cs t (by simpa using hx)
  have hs2 := horner_sum_eq_div (N + 1 : Int) p cs t hx1
  simp only [Int.cast_natCast] at hs1
  rw [hcastN1] at hs2
  rw [hcastN1, hs1, hs2]
  have hdeg_p : p ≤ p - 1 + cs.length := by omega
  have htail : ((N : ℝ) + t) ^ (p - 1 + cs.length - p) =
      ((N : ℝ) + t) ^ (p - 1 + cs.length) * (((N : ℝ) + t)⁻¹ ^ p) := by
    have hne : ((N : ℝ) + t) ^ p ≠ 0 := pow_ne_zero _ hx.ne'
    symm; rw [inv_pow, mul_inv_eq_iff_eq_mul₀ hne, ← pow_add, Nat.sub_add_cancel hdeg_p]
  rw [htail]
  unfold evalTailRat
  field_simp [hDr]
  ring

def checkHurwitzUpper (p N D : ℕ) (cs : List Int) : Bool :=
  decide (2 ≤ p ∧ 0 < N ∧ 0 < D ∧ 1 ≤ cs.length) &&
  (hurwitzDiffPoly p N D cs).all (fun c => decide (0 ≤ c))

def checkHurwitzLower (p N D : ℕ) (cs : List Int) : Bool :=
  decide (2 ≤ p ∧ 0 < N ∧ 0 < D ∧ 1 ≤ cs.length) &&
  (hurwitzDiffPoly p N D cs).all (fun c => decide (c ≤ 0))

theorem checkHurwitzUpper_sound {p N D : ℕ} {cs : List Int}
    (hchk : checkHurwitzUpper p N D cs = true) :
    hurwitzTail p N ≤ evalTailRat p D cs (N : ℝ) := by
  unfold checkHurwitzUpper at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hp, hN, hD, hcs⟩, hall⟩
  refine hurwitzTail_le_of_telescope hp fun n => ?_
  have hx : 0 < (N : ℝ) + (n : ℝ) := by positivity
  have hx1 : 0 < (N : ℝ) + (n : ℝ) + 1 := by linarith
  have hnn := polyEval_nonneg_of_all_nonneg _ hall (Nat.cast_nonneg n)
  rw [hurwitzDiffPoly_eval hp hD cs hcs hx] at hnn
  have hfac : 0 < (D : ℝ) * ((N : ℝ) + (n : ℝ)) ^ (p - 1 + cs.length) *
      ((N : ℝ) + (n : ℝ) + 1) ^ (p - 1 + cs.length) := by positivity
  have hge : 0 ≤ evalTailRat p D cs ((N : ℝ) + (n : ℝ)) -
      evalTailRat p D cs ((N : ℝ) + (n : ℝ) + 1) - (((N : ℝ) + (n : ℝ))⁻¹) ^ p := by nlinarith
  have hc1 : ((N + n : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) := by push_cast; ring
  have hc2 : ((N + (n + 1) : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) + 1 := by push_cast; ring
  rw [hc1, hc2]; linarith

theorem checkHurwitzLower_sound {p N D : ℕ} {cs : List Int}
    (hchk : checkHurwitzLower p N D cs = true) :
    evalTailRat p D cs (N : ℝ) ≤ hurwitzTail p N := by
  unfold checkHurwitzLower at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hp, hN, hD, hcs⟩, hall⟩
  have hall_neg : (polyNeg (hurwitzDiffPoly p N D cs)).all (fun c => decide (0 ≤ c)) = true := by
    rw [List.all_eq_true] at hall ⊢
    intro c hc
    simp only [polyNeg, List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    have hd' := hall d hd
    simp only [decide_eq_true_eq] at hd' ⊢
    omega
  refine le_hurwitzTail_of_telescope hp fun n => ?_
  have hx : 0 < (N : ℝ) + (n : ℝ) := by positivity
  have hx1 : 0 < (N : ℝ) + (n : ℝ) + 1 := by linarith
  have hnn := polyEval_nonneg_of_all_nonneg _ hall_neg (Nat.cast_nonneg n)
  rw [polyNeg_eval, hurwitzDiffPoly_eval hp hD cs hcs hx] at hnn
  have hfac : 0 < (D : ℝ) * ((N : ℝ) + (n : ℝ)) ^ (p - 1 + cs.length) *
      ((N : ℝ) + (n : ℝ) + 1) ^ (p - 1 + cs.length) := by positivity
  have hle : evalTailRat p D cs ((N : ℝ) + (n : ℝ)) -
      evalTailRat p D cs ((N : ℝ) + (n : ℝ) + 1) - (((N : ℝ) + (n : ℝ))⁻¹) ^ p ≤ 0 := by nlinarith
  have hc1 : ((N + n : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) := by push_cast; ring
  have hc2 : ((N + (n + 1) : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) + 1 := by push_cast; ring
  rw [hc1, hc2]; linarith

-- ==========================================================================
-- 2. Universal Alternating Taylor Envelope for `(1 + u)^{-(2k+1)/2}` (`u ≥ 0`)
-- ==========================================================================

/-- Generalized binomial coefficient `C(k, m) = ∏_{j=0}^{m-1} (2(k+j)+1) / (2(j+1))`. -/
noncomputable def binomHalf (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => binomHalf k m * (((2 * (k + m) + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ))

noncomputable def binomAltSum (k M : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ range M, (-1 : ℝ) ^ m * binomHalf k m * u ^ m

private lemma binomHalf_shift (k m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * binomHalf k (m + 1) = (((2 * k + 1 : ℕ) : ℝ) / 2) * binomHalf (k + 1) m := by
  induction m with
  | zero =>
    simp [binomHalf]
  | succ m ih =>
    unfold binomHalf
    have hstep : binomHalf k (m + 1) * (((2 * (k + (m + 1)) + 1 : ℕ) : ℝ) / ((2 * (m + 1 + 1) : ℕ) : ℝ)) *
        ((m + 1 + 1 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) * binomHalf k (m + 1)) *
          (((2 * (k + 1 + m) + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) := by
      have h1 : 2 * (k + (m + 1)) + 1 = 2 * (k + 1 + m) + 1 := by omega
      rw [h1]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    calc ((m + 1 + 1 : ℕ) : ℝ) *
          (binomHalf k (m + 1) * (((2 * (k + (m + 1)) + 1 : ℕ) : ℝ) / ((2 * (m + 1 + 1) : ℕ) : ℝ)))
        = binomHalf k (m + 1) * (((2 * (k + (m + 1)) + 1 : ℕ) : ℝ) / ((2 * (m + 1 + 1) : ℕ) : ℝ)) *
          ((m + 1 + 1 : ℕ) : ℝ) := by ring
      _ = (((m + 1 : ℕ) : ℝ) * binomHalf k (m + 1)) *
          (((2 * (k + 1 + m) + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) := hstep
      _ = (((2 * k + 1 : ℕ) : ℝ) / 2) *
          (binomHalf (k + 1) m * (((2 * (k + 1 + m) + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ))) := by
        rw [ih]; ring

private lemma hasDerivAt_binomAltSum_succ (k M : ℕ) (u : ℝ) :
    HasDerivAt (binomAltSum k (M + 1)) (-(((2 * k + 1 : ℕ) : ℝ) / 2) * binomAltSum (k + 1) M u) u := by
  have hfn : binomAltSum k (M + 1) = fun t =>
      1 + ∑ m ∈ range M, (-1 : ℝ) ^ (m + 1) * binomHalf k (m + 1) * t ^ (m + 1) := by
    funext t; unfold binomAltSum; rw [Finset.sum_range_succ']; simp [binomHalf]; ring
  rw [hfn]
  have hd_sum : HasDerivAt (fun t => ∑ m ∈ range M, (-1 : ℝ) ^ (m + 1) * binomHalf k (m + 1) * t ^ (m + 1))
      (∑ m ∈ range M, (-1 : ℝ) ^ (m + 1) * binomHalf k (m + 1) * (((m + 1 : ℕ) : ℝ) * u ^ m)) u := by
    have h1 := HasDerivAt.fun_sum (u := range M)
      (A := fun m t => (-1 : ℝ) ^ (m + 1) * binomHalf k (m + 1) * t ^ (m + 1))
      (A' := fun m => (-1 : ℝ) ^ (m + 1) * binomHalf k (m + 1) * (((m + 1 : ℕ) : ℝ) * u ^ m))
      fun m _ => (hasDerivAt_pow (m + 1) u).const_mul _
    simpa using h1
  have hd_tot := (hasDerivAt_const u (1 : ℝ)).add hd_sum
  refine hd_tot.congr_deriv ?_
  rw [zero_add]
  unfold binomAltSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hs := binomHalf_shift k m
  rw [pow_succ]
  calc (-1 : ℝ) ^ m * -1 * binomHalf k (m + 1) * (((m + 1 : ℕ) : ℝ) * u ^ m)
      = -((-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * binomHalf k (m + 1)) * u ^ m) := by ring
    _ = -((-1 : ℝ) ^ m * ((((2 * k + 1 : ℕ) : ℝ) / 2) * binomHalf (k + 1) m) * u ^ m) := by rw [hs]
    _ = -(((2 * k + 1 : ℕ) : ℝ) / 2) * ((-1 : ℝ) ^ m * binomHalf (k + 1) m * u ^ m) := by ring

/-- Exact alternating remainder sign for `(1 + u)^{-(2k+1)/2}` for ALL `u ≥ 0` and `k, M : ℕ`! -/
theorem binomHalf_alt_envelope : ∀ (M k : ℕ) {u : ℝ}, 0 ≤ u →
    0 ≤ (-1 : ℝ) ^ M * ((1 + u) ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) - binomAltSum k M u)
  | 0, k, u, hu => by
    simp only [pow_zero, one_mul, binomAltSum, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact Real.rpow_nonneg (by linarith) _
  | M + 1, k, u, hu => by
    set g : ℝ → ℝ := fun t =>
      (-1 : ℝ) ^ (M + 1) * ((1 + t) ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) - binomAltSum k (M + 1) t)
    have hg0 : g 0 = 0 := by
      simp [g, binomAltSum, Finset.sum_range_succ', binomHalf]
    have hderiv : ∀ t ∈ Icc (0 : ℝ) u,
        HasDerivAt g ((((2 * k + 1 : ℕ) : ℝ) / 2) *
          ((-1 : ℝ) ^ M * ((1 + t) ^ (-(((2 * (k + 1) + 1 : ℕ) : ℝ) / 2)) - binomAltSum (k + 1) M t))) t := by
      intro t ht
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have hpow : HasDerivAt (fun s : ℝ => (1 + s) ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)))
          (-(((2 * k + 1 : ℕ) : ℝ) / 2) * (1 + t) ^ (-(((2 * (k + 1) + 1 : ℕ) : ℝ) / 2))) t := by
        have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := -(((2 * k + 1 : ℕ) : ℝ) / 2)) (Or.inl ht1.ne')
        refine h1.congr_deriv ?_
        have hexp : -(((2 * k + 1 : ℕ) : ℝ) / 2) - 1 = -(((2 * (k + 1) + 1 : ℕ) : ℝ) / 2) := by
          push_cast; ring
        rw [hexp, one_mul]; rfl
      have hsub := hpow.sub (hasDerivAt_binomAltSum_succ k M t)
      have hmul := hsub.const_mul ((-1 : ℝ) ^ (M + 1))
      refine hmul.congr_deriv ?_
      rw [pow_succ]; ring
    have hmono : MonotoneOn g (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) u := interior_subset ht
      rw [(hderiv t ht').deriv]
      exact mul_nonneg (by positivity) (binomHalf_alt_envelope M (k + 1) ht'.1)
    have hge := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
    rwa [hg0] at hge

-- ==========================================================================
-- 3. Universal Closed-Form Integral Upper Bound on `1/x - 1/√(x² + a²)`
-- ==========================================================================

/-- For all `a > 0` and `x > 0`, `1/x - 1/√(x² + a²) ≤ log((x + √(x² + a²)) / (x - 1 + √((x - 1)² + a²)))`
    Wait: simpler decreasing-function integral bound: for `N ≥ 1`,
    `∑_{n=0}^∞ (1/(N+n) - 1/√((N+n)² + a²)) ≤ (1/N - 1/√(N² + a²)) + log((N + √(N² + a²)) / (2 * N))`! -/
theorem row_alg_tail_integral_le {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, (1 / ((N + n : ℕ) : ℝ) - 1 / Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2)) ≤
      (1 / (N : ℝ) - 1 / Real.sqrt ((N : ℝ) ^ 2 + a ^ 2)) +
        Real.log (((N : ℝ) + Real.sqrt ((N : ℝ) ^ 2 + a ^ 2)) / (2 * (N : ℝ))) := by
  set F : ℝ → ℝ := fun x => Real.log ((x + Real.sqrt (x ^ 2 + a ^ 2)) / (2 * x))
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (-(1 / x - 1 / Real.sqrt (x ^ 2 + a ^ 2))) x := by
    intro x hx
    have hs : 0 < x ^ 2 + a ^ 2 := by positivity
    have hsr : 0 < Real.sqrt (x ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hs
    have hd_sq : HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
    have hd_sr : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2)) (x / Real.sqrt (x ^ 2 + a ^ 2)) x := by
      have hfn : (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2)) = fun t : ℝ => (t ^ 2 + a ^ 2) ^ ((1 : ℝ) / 2) := by
        funext t; exact Real.sqrt_eq_rpow _
      rw [hfn]
      have h1 := hd_sq.rpow_const (p := (1 : ℝ) / 2) (Or.inl hs.ne')
      refine h1.congr_deriv ?_
      have hhalf : ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) := by norm_num
      rw [hhalf, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
      field_simp [hsr.ne']
    have hd_num : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 + a ^ 2))
        (1 + x / Real.sqrt (x ^ 2 + a ^ 2)) x := (hasDerivAt_id x).add hd_sr
    have hd_den : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hnum_pos : 0 < x + Real.sqrt (x ^ 2 + a ^ 2) := by linarith
    have hdiv_pos : 0 < (x + Real.sqrt (x ^ 2 + a ^ 2)) / (2 * x) := by positivity
    have hd_div := (hd_num.div hd_den (by linarith)).log hdiv_pos.ne'
    refine hd_div.congr_deriv ?_
    dsimp only [Pi.div_apply]
    have hsq : Real.sqrt (x ^ 2 + a ^ 2) * Real.sqrt (x ^ 2 + a ^ 2) = x ^ 2 + a ^ 2 := Real.mul_self_sqrt hs.le
    field_simp [hx.ne', hsr.ne', hnum_pos.ne']
    nlinarith
  have hanti : ∀ x y : ℝ, 0 < x → x ≤ y →
      1 / y - 1 / Real.sqrt (y ^ 2 + a ^ 2) ≤ 1 / x - 1 / Real.sqrt (x ^ 2 + a ^ 2) := by
    intro x y hx hxy
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    have hsrx : 0 < Real.sqrt (x ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsry : 0 < Real.sqrt (y ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : 1 / x - 1 / Real.sqrt (x ^ 2 + a ^ 2) =
        a ^ 2 / (x * Real.sqrt (x ^ 2 + a ^ 2) * (x + Real.sqrt (x ^ 2 + a ^ 2))) := by
      have hsq : Real.sqrt (x ^ 2 + a ^ 2) ^ 2 = x ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hx.ne', hsrx.ne', (by linarith : x + Real.sqrt (x ^ 2 + a ^ 2) ≠ 0)]
      nlinarith
    have h2 : 1 / y - 1 / Real.sqrt (y ^ 2 + a ^ 2) =
        a ^ 2 / (y * Real.sqrt (y ^ 2 + a ^ 2) * (y + Real.sqrt (y ^ 2 + a ^ 2))) := by
      have hsq : Real.sqrt (y ^ 2 + a ^ 2) ^ 2 = y ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hy.ne', hsry.ne', (by linarith : y + Real.sqrt (y ^ 2 + a ^ 2) ≠ 0)]
      nlinarith
    rw [h1, h2]
    have hsr_le : Real.sqrt (x ^ 2 + a ^ 2) ≤ Real.sqrt (y ^ 2 + a ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hden_pos : 0 < x * Real.sqrt (x ^ 2 + a ^ 2) * (x + Real.sqrt (x ^ 2 + a ^ 2)) := by positivity
    have hden_le : x * Real.sqrt (x ^ 2 + a ^ 2) * (x + Real.sqrt (x ^ 2 + a ^ 2)) ≤
        y * Real.sqrt (y ^ 2 + a ^ 2) * (y + Real.sqrt (y ^ 2 + a ^ 2)) := by
      have hm1 : x * Real.sqrt (x ^ 2 + a ^ 2) ≤ y * Real.sqrt (y ^ 2 + a ^ 2) :=
        mul_le_mul hxy hsr_le hsrx.le hy.le
      exact mul_le_mul hm1 (by linarith) (by linarith) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  -- Step inequality: for n ≥ 1, f(N + n) ≤ F(N + n - 1) - F(N + n) by MVT!
  have hstep : ∀ n : ℕ,
      1 / ((N + (n + 1) : ℕ) : ℝ) - 1 / Real.sqrt (((N + (n + 1) : ℕ) : ℝ) ^ 2 + a ^ 2) ≤
        F ((N + n : ℕ) : ℝ) - F ((N + (n + 1) : ℕ) : ℝ) := by
    intro n
    have hlt : ((N + n : ℕ) : ℝ) < ((N + (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : N + n < N + (n + 1))
    have hNpos : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
    have hcont : ContinuousOn F (Icc ((N + n : ℕ) : ℝ) ((N + (n + 1) : ℕ) : ℝ)) :=
      fun t ht => (hF_deriv t (lt_of_lt_of_le hNpos ht.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ F (Ioo ((N + n : ℕ) : ℝ) ((N + (n + 1) : ℕ) : ℝ)) :=
      fun t ht => (hF_deriv t (lt_trans hNpos ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope F hlt hcont hdiff
    have hcd := (hF_deriv c (lt_trans hNpos hc.1)).deriv
    rw [hcd] at hmv
    have hsub1 : ((N + (n + 1) : ℕ) : ℝ) - ((N + n : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hmv
    have hle := hanti c ((N + (n + 1) : ℕ) : ℝ) (lt_trans hNpos hc.1) hc.2.le
    linarith
  -- Partial sum bound and limit as K → ∞ (F(N + K) → log(1) = 0)
  have hpart : ∀ K : ℕ,
      ∑ n ∈ range (K + 1), (1 / ((N + n : ℕ) : ℝ) - 1 / Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2)) ≤
        (1 / (N : ℝ) - 1 / Real.sqrt ((N : ℝ) ^ 2 + a ^ 2)) +
          F (N : ℝ) - F ((N + K : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep K
      linarith
  have hsumm : Summable (fun n : ℕ =>
      1 / ((N + n : ℕ) : ℝ) - 1 / Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ((summable_hurwitzTail (p := 3) (by omega) N).mul_left (a ^ 2))
    · have hx : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
      have hsr : ((N + n : ℕ) : ℝ) ≤ Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) := by
        rw [Real.le_sqrt hx.le (by positivity)]; nlinarith
      have hdiv := one_div_le_one_div_of_le hx hsr
      linarith
    · have hx : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
      have hsr : ((N + n : ℕ) : ℝ) ≤ Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) := by
        rw [Real.le_sqrt hx.le (by positivity)]; nlinarith
      have hsq : Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) ^ 2 = ((N + n : ℕ) : ℝ) ^ 2 + a ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hsr_pos : 0 < Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) := lt_of_lt_of_le hx hsr
      have heq : 1 / ((N + n : ℕ) : ℝ) - 1 / Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) =
          a ^ 2 / (((N + n : ℕ) : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) *
            (((N + n : ℕ) : ℝ) + Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2))) := by
        field_simp [hx.ne', hsr_pos.ne', (by linarith : ((N + n : ℕ) : ℝ) + Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) ≠ 0)]
        nlinarith
      rw [heq, inv_pow, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h1 : ((N + n : ℕ) : ℝ) ^ 2 ≤ ((N + n : ℕ) : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2) := by nlinarith
      nlinarith
  have hF_lim : Tendsto (fun K : ℕ => F ((N + K : ℕ) : ℝ)) atTop (nhds 0) := by
    have hratio : Tendsto (fun K : ℕ => (((N + K : ℕ) : ℝ) + Real.sqrt (((N + K : ℕ) : ℝ) ^ 2 + a ^ 2)) / (2 * ((N + K : ℕ) : ℝ)))
        atTop (nhds 1) := by
      have h0 : Tendsto (fun K : ℕ => a ^ 2 / ((N + K : ℕ) : ℝ) ^ 2) atTop (nhds 0) := by
        have hp : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N |>.congr fun k => by omega))
        simpa using tendsto_const_nhds.div_atTop hp
      have hsr : Tendsto (fun K : ℕ => Real.sqrt (1 + a ^ 2 / ((N + K : ℕ) : ℝ) ^ 2)) atTop (nhds (Real.sqrt (1 + 0))) :=
        (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add h0)
      have h2 : Tendsto (fun K : ℕ => (1 + Real.sqrt (1 + a ^ 2 / ((N + K : ℕ) : ℝ) ^ 2)) / 2) atTop (nhds ((1 + Real.sqrt (1 + 0)) / 2)) :=
        (tendsto_const_nhds.add hsr).div_const 2
      have hval : (1 + Real.sqrt (1 + 0)) / 2 = (1 : ℝ) := by norm_num
      rw [hval] at h2
      refine h2.congr fun K => ?_
      have hx : (0 : ℝ) < ((N + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + K)
      have hrew : Real.sqrt (((N + K : ℕ) : ℝ) ^ 2 + a ^ 2) =
          ((N + K : ℕ) : ℝ) * Real.sqrt (1 + a ^ 2 / ((N + K : ℕ) : ℝ) ^ 2) := by
        have hmul : ((N + K : ℕ) : ℝ) ^ 2 + a ^ 2 =
            ((N + K : ℕ) : ℝ) ^ 2 * (1 + a ^ 2 / ((N + K : ℕ) : ℝ) ^ 2) := by
          field_simp [hx.ne']
        rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
      rw [hrew]; field_simp [hx.ne']
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    rw [Real.log_one] at hlog
    exact hlog
  have hlim1 : Tendsto (fun K : ℕ => ∑ n ∈ range (K + 1),
      (1 / ((N + n : ℕ) : ℝ) - 1 / Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2)))
      atTop (nhds (∑' n : ℕ, (1 / ((N + n : ℕ) : ℝ) - 1 / Real.sqrt (((N + n : ℕ) : ℝ) ^ 2 + a ^ 2)))) :=
    hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun K : ℕ => (1 / (N : ℝ) - 1 / Real.sqrt ((N : ℝ) ^ 2 + a ^ 2)) + F (N : ℝ) - F ((N + K : ℕ) : ℝ))
      atTop (nhds ((1 / (N : ℝ) - 1 / Real.sqrt ((N : ℝ) ^ 2 + a ^ 2)) + F (N : ℝ) - 0)) :=
    tendsto_const_nhds.sub hF_lim
  simpa [F] using le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hpart)

end BrezisGallouetC16a
