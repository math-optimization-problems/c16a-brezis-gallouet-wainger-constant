module

public import C16a.CertEvalBase

/-!
# C16a.CertEval

Computable `ScaledIv` evaluators and soundness theorems for:
1. `evalGGdHurwitz`: arbitrary-precision enclosure of `(bgwG μ, bgwGDeriv μ)` using
   the exact 1D row sum + scaled Hurwitz alternating tail (`algRow_tail_alt_bounds`,
   `algDeriv_tail_alt_bounds`) + closed-form exponential tail (`expRowTerm_tail_bounds`,
   `expDerivTerm_tail_bounds`).
2. `evalGUpperIntegral`: fast universal upper bound on `bgwG μ` for arbitrary `μ > 0`
   using `row_alg_tail_integral_le` + `expRowTerm_tail_bounds`.
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set

def ScaledIv.scaleNat (k : Nat) (a : ScaledIv) : ScaledIv :=
  ⟨(k : Int) * a.lo, (k : Int) * a.hi⟩

theorem ScaledIv.scaleNat_sound {base : Nat} (k : Nat) {a : ScaledIv} {x : ℝ}
    (hx : a.contains base x) : (a.scaleNat k).contains base ((k : ℝ) * x) := by
  rcases hx with ⟨hlo, hhi⟩
  unfold ScaledIv.contains ScaledIv.scaleNat scaledVal at *
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  constructor <;> [rw [mul_div_assoc]; rw [mul_div_assoc]]
  · exact mul_le_mul_of_nonneg_left hlo hk
  · exact mul_le_mul_of_nonneg_left hhi hk

-- ==========================================================================
-- 1. Alternating Hurwitz Tail Evaluators (`G` and `G'`)
-- ==========================================================================

def evalAlgTailGLoop (base : Nat) (u : ScaledIv) (hzList : List ScaledIv) :
    Nat → Nat → ScaledIv → ScaledIv → ScaledIv × ScaledIv
  | 0, _, _, acc => (acc, acc)
  | steps + 1, m, uPow, acc =>
    let pq := binom0Pair (m + 1)
    let term := ((ScaledIv.ofRat base (pq.1 : Int) pq.2).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩)
    let acc' := if m % 2 == 0 then acc.add term else acc.sub term
    if steps == 0 then (acc, acc')
    else evalAlgTailGLoop base u hzList steps (m + 1) (uPow.mul base u) acc'

def evalAlgTailGIv (base q : Nat) (u : ScaledIv) (hzList : List ScaledIv) : ScaledIv :=
  let res := evalAlgTailGLoop base u hzList (2 * q + 1) 0 u (ScaledIv.ofInt base 0)
  ⟨res.1.lo, res.2.hi⟩

private lemma neg_one_pow_branch_alt (m : ℕ) (v : ℝ) :
    (-1 : ℝ) ^ m * v = if m % 2 == 0 then v else -v := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have h1 : (k + k) % 2 = 0 := by omega
    have h2 : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp [h1, h2]
  · subst hk
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp [h1, h2]

private lemma evalAlgTailGLoop_sound {base N : Nat} (hb : 0 < base) {u : ScaledIv} {uv : ℝ}
    (hu : u.contains base uv) {hzList : List ScaledIv}
    (hhz : ∀ j < hzList.length, (hzList.getD j ⟨0, 0⟩).contains base
      ((N : ℝ) ^ (2 * (j + 1)) * hurwitzTail (2 * (j + 1) + 1) N)) :
    ∀ (steps m : Nat) (uPow acc : ScaledIv),
      0 < steps → m + steps ≤ hzList.length →
      uPow.contains base (uv ^ (m + 1)) →
      acc.contains base (∑ j ∈ range m, (-1 : ℝ) ^ j * binomHalf 0 (j + 1) * uv ^ (j + 1) *
        ((N : ℝ) ^ (2 * (j + 1)) * hurwitzTail (2 * (j + 1) + 1) N)) →
      let r := evalAlgTailGLoop base u hzList steps m uPow acc
      r.1.contains base (∑ j ∈ range (m + steps - 1), (-1 : ℝ) ^ j * binomHalf 0 (j + 1) * uv ^ (j + 1) *
        ((N : ℝ) ^ (2 * (j + 1)) * hurwitzTail (2 * (j + 1) + 1) N)) ∧
      r.2.contains base (∑ j ∈ range (m + steps), (-1 : ℝ) ^ j * binomHalf 0 (j + 1) * uv ^ (j + 1) *
        ((N : ℝ) ^ (2 * (j + 1)) * hurwitzTail (2 * (j + 1) + 1) N))
  | 0, _, _, _, hpos, _, _, _ => by omega
  | steps + 1, m, uPow, acc, _, hlen, hup, hacc => by
    have hbp := binom0Pair_sound (m + 1)
    rcases hpq : binom0Pair (m + 1) with ⟨p, q⟩
    rw [hpq] at hbp
    have hrat : (ScaledIv.ofRat base (p : Int) q).contains base (binomHalf 0 (m + 1)) := by
      have h1 := ScaledIv.ofRat_sound hb (p : Int) hbp.1
      simpa [hbp.2] using h1
    have hhz_m := hhz m (by omega)
    have hterm := ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hrat hup) hhz_m
    have hacc' : (if m % 2 == 0 then acc.add (((ScaledIv.ofRat base (p : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩))
        else acc.sub (((ScaledIv.ofRat base (p : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩))).contains base
        (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * binomHalf 0 (j + 1) * uv ^ (j + 1) *
          ((N : ℝ) ^ (2 * (j + 1)) * hurwitzTail (2 * (j + 1) + 1) N)) := by
      rw [Finset.sum_range_succ]
      have hbr : (-1 : ℝ) ^ m * binomHalf 0 (m + 1) * uv ^ (m + 1) *
          ((N : ℝ) ^ (2 * (m + 1)) * hurwitzTail (2 * (m + 1) + 1) N) =
          if m % 2 == 0 then binomHalf 0 (m + 1) * uv ^ (m + 1) * ((N : ℝ) ^ (2 * (m + 1)) * hurwitzTail (2 * (m + 1) + 1) N)
          else -(binomHalf 0 (m + 1) * uv ^ (m + 1) * ((N : ℝ) ^ (2 * (m + 1)) * hurwitzTail (2 * (m + 1) + 1) N)) := by
        rw [mul_assoc, mul_assoc, neg_one_pow_branch_alt]; split_ifs <;> ring
      rw [hbr]
      split_ifs
      · exact ScaledIv.add_sound hacc hterm
      · exact ScaledIv.sub_sound hacc hterm
    cases steps with
    | zero =>
      simp only [evalAlgTailGLoop, hpq, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨hacc, hacc'⟩
    | succ s =>
      have hup' : (uPow.mul base u).contains base (uv ^ (m + 1 + 1)) := by
        simpa [pow_succ] using ScaledIv.mul_sound hb hup hu
      have hrec := evalAlgTailGLoop_sound hb hu hhz (s + 1) (m + 1) (uPow.mul base u)
        (if m % 2 == 0 then acc.add (((ScaledIv.ofRat base (p : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩))
          else acc.sub (((ScaledIv.ofRat base (p : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩)))
        (by omega) (by omega) hup' hacc'
      have h1 : m + 1 + (s + 1) - 1 = m + (s + 1 + 1) - 1 := by omega
      have h2 : m + 1 + (s + 1) = m + (s + 1 + 1) := by omega
      simpa [evalAlgTailGLoop, hpq, h1, h2] using hrec

theorem evalAlgTailGIv_sound {base N q : Nat} (hb : 0 < base) (hN : 1 ≤ N)
    {a : ℝ} {u : ScaledIv} (hu : u.contains base (a ^ 2 / (N : ℝ) ^ 2))
    {hzList : List ScaledIv} (hlen : 2 * q + 1 ≤ hzList.length)
    (hhz : ∀ j < hzList.length, (hzList.getD j ⟨0, 0⟩).contains base
      ((N : ℝ) ^ (2 * (j + 1)) * hurwitzTail (2 * (j + 1) + 1) N)) :
    (evalAlgTailGIv base q u hzList).contains base (∑' n : ℕ, algRowTerm a (n + (N - 1))) := by
  have h0 := evalAlgTailGLoop_sound hb hu hhz (2 * q + 1) 0 u (ScaledIv.ofInt base 0)
    (by omega) (by omega) (by simpa using hu) (by simpa using ScaledIv.ofInt_sound hb 0)
  simp only [Nat.zero_add, Nat.add_sub_cancel] at h0
  have halt := algRow_tail_alt_bounds (a := a) hN q
  exact ⟨le_trans h0.1.1 halt.1, le_trans halt.2 h0.2.2⟩

def evalAlgTailGdLoop (base N : Nat) (u : ScaledIv) (hzList : List ScaledIv) :
    Nat → Nat → ScaledIv → ScaledIv → ScaledIv × ScaledIv
  | 0, _, _, acc => (acc, acc)
  | steps + 1, m, uPow, acc =>
    let pq := binom0Pair m
    let cIv := ScaledIv.ofRat base (((2 * m + 1) * pq.1 : Nat) : Int) pq.2
    let term := ((cIv.mul base uPow).mul base (hzList.getD m ⟨0, 0⟩)).divNat (N * N)
    let acc' := if m % 2 == 0 then acc.add term else acc.sub term
    if steps == 0 then (acc, acc')
    else evalAlgTailGdLoop base N u hzList steps (m + 1) (uPow.mul base u) acc'

def evalAlgTailGdIv (base N q : Nat) (u : ScaledIv) (hzList : List ScaledIv) : ScaledIv :=
  let res := evalAlgTailGdLoop base N u hzList (2 * q + 1) 0 (ScaledIv.ofInt base 1) (ScaledIv.ofInt base 0)
  ⟨res.1.lo, res.2.hi⟩

private lemma evalAlgTailGdLoop_sound {base N : Nat} (hb : 0 < base) (hN : 1 ≤ N)
    {u : ScaledIv} {uv : ℝ} (hu : u.contains base uv) {hzList : List ScaledIv}
    (hhz : ∀ j < hzList.length, (hzList.getD j ⟨0, 0⟩).contains base
      ((N : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) N)) :
    ∀ (steps m : Nat) (uPow acc : ScaledIv),
      0 < steps → m + steps ≤ hzList.length →
      uPow.contains base (uv ^ m) →
      acc.contains base (∑ j ∈ range m, (-1 : ℝ) ^ j * binomHalf 1 j * uv ^ j *
        ((N : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) N) / ((N * N : ℕ) : ℝ)) →
      let r := evalAlgTailGdLoop base N u hzList steps m uPow acc
      r.1.contains base (∑ j ∈ range (m + steps - 1), (-1 : ℝ) ^ j * binomHalf 1 j * uv ^ j *
        ((N : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) N) / ((N * N : ℕ) : ℝ)) ∧
      r.2.contains base (∑ j ∈ range (m + steps), (-1 : ℝ) ^ j * binomHalf 1 j * uv ^ j *
        ((N : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) N) / ((N * N : ℕ) : ℝ))
  | 0, _, _, _, hpos, _, _, _ => by omega
  | steps + 1, m, uPow, acc, _, hlen, hup, hacc => by
    have hbp := binom0Pair_sound m
    rcases hpq : binom0Pair m with ⟨p, q⟩
    rw [hpq] at hbp
    have hrat : (ScaledIv.ofRat base (((2 * m + 1) * p : Nat) : Int) q).contains base (binomHalf 1 m) := by
      have h1 := ScaledIv.ofRat_sound hb (((2 * m + 1) * p : Nat) : Int) hbp.1
      rw [binomHalf_one_eq, ← hbp.2]
      have heq : ((((2 * m + 1) * p : Nat) : Int) : ℝ) / (q : ℝ) =
          ((2 * m + 1 : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)) := by push_cast; ring
      rwa [heq] at h1
    have hhz_m := hhz m (by omega)
    have hterm := ScaledIv.divNat_sound hb (Nat.mul_pos hN hN)
      (ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hrat hup) hhz_m)
    have hacc' : (if m % 2 == 0 then
          acc.add ((((ScaledIv.ofRat base (((2 * m + 1) * p : Nat) : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩)).divNat (N * N))
        else
          acc.sub ((((ScaledIv.ofRat base (((2 * m + 1) * p : Nat) : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩)).divNat (N * N))).contains base
        (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * binomHalf 1 j * uv ^ j *
          ((N : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) N) / ((N * N : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hbr : (-1 : ℝ) ^ m * binomHalf 1 m * uv ^ m *
          ((N : ℝ) ^ (2 * m + 2) * hurwitzTail (2 * m + 3) N) / ((N * N : ℕ) : ℝ) =
          if m % 2 == 0 then binomHalf 1 m * uv ^ m * ((N : ℝ) ^ (2 * m + 2) * hurwitzTail (2 * m + 3) N) / ((N * N : ℕ) : ℝ)
          else -(binomHalf 1 m * uv ^ m * ((N : ℝ) ^ (2 * m + 2) * hurwitzTail (2 * m + 3) N) / ((N * N : ℕ) : ℝ)) := by
        rw [mul_div_assoc, mul_assoc, mul_assoc, neg_one_pow_branch_alt]; split_ifs <;> ring
      rw [hbr]
      split_ifs
      · exact ScaledIv.add_sound hacc hterm
      · exact ScaledIv.sub_sound hacc hterm
    cases steps with
    | zero =>
      simp only [evalAlgTailGdLoop, hpq, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨hacc, hacc'⟩
    | succ s =>
      have hup' : (uPow.mul base u).contains base (uv ^ (m + 1)) := by
        simpa [pow_succ] using ScaledIv.mul_sound hb hup hu
      have hrec := evalAlgTailGdLoop_sound hb hN hu hhz (s + 1) (m + 1) (uPow.mul base u)
        (if m % 2 == 0 then
          acc.add ((((ScaledIv.ofRat base (((2 * m + 1) * p : Nat) : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩)).divNat (N * N))
        else
          acc.sub ((((ScaledIv.ofRat base (((2 * m + 1) * p : Nat) : Int) q).mul base uPow).mul base (hzList.getD m ⟨0, 0⟩)).divNat (N * N)))
        (by omega) (by omega) hup' hacc'
      have h1 : m + 1 + (s + 1) - 1 = m + (s + 1 + 1) - 1 := by omega
      have h2 : m + 1 + (s + 1) = m + (s + 1 + 1) := by omega
      simpa [evalAlgTailGdLoop, hpq, h1, h2] using hrec

theorem evalAlgTailGdIv_sound {base N q : Nat} (hb : 0 < base) (hN : 1 ≤ N)
    {a : ℝ} {u : ScaledIv} (hu : u.contains base (a ^ 2 / (N : ℝ) ^ 2))
    {hzList : List ScaledIv} (hlen : 2 * q + 1 ≤ hzList.length)
    (hhz : ∀ j < hzList.length, (hzList.getD j ⟨0, 0⟩).contains base
      ((N : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) N)) :
    (evalAlgTailGdIv base N q u hzList).contains base
      (∑' n : ℕ, 1 / (Real.sqrt (((n + (N - 1) + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3) := by
  have h0 := evalAlgTailGdLoop_sound hb hN hu hhz (2 * q + 1) 0 (ScaledIv.ofInt base 1) (ScaledIv.ofInt base 0)
    (by omega) (by omega) (by simpa using ScaledIv.ofInt_sound hb 1) (by simpa using ScaledIv.ofInt_sound hb 0)
  simp only [Nat.zero_add, Nat.add_sub_cancel] at h0
  have halt := algDeriv_tail_alt_bounds (a := a) hN q
  exact ⟨le_trans h0.1.1 halt.1, le_trans halt.2 h0.2.2⟩

-- ==========================================================================
-- 2. Finite Row Sum Evaluators (`algFin` & `expFin`)
-- ==========================================================================

def evalAlgFinLoop (base : Nat) (a2Iv : ScaledIv) :
    Nat → List ScaledIv → ScaledIv → ScaledIv → Option (ScaledIv × ScaledIv)
  | _, [], accG, accGd => some (accG, accGd)
  | idx, sx :: rest, accG, accGd =>
    let x := idx + 1
    let sx2 := (ScaledIv.ofInt base ((x * x : Nat) : Int)).add a2Iv
    if ScaledIv.checkSqrtNonneg base sx2 sx && decide (0 < sx.lo) then
      let inv_sx := sx.invPos base
      let inv_sx3 := (inv_sx.sqr base).mul base inv_sx
      let accG' := accG.add ((ScaledIv.ofRat base 1 x).sub inv_sx)
      let accGd' := accGd.add inv_sx3
      evalAlgFinLoop base a2Iv (idx + 1) rest accG' accGd'
    else none

private lemma evalAlgFinLoop_sound {base : Nat} (hb : 0 < base) {a2Iv : ScaledIv} {a : ℝ}
    (ha2 : a2Iv.contains base (a ^ 2)) :
    ∀ (idx : Nat) (ws : List ScaledIv) (accG accGd rG rGd : ScaledIv),
      accG.contains base (∑ n ∈ range idx, algRowTerm a n) →
      accGd.contains base (∑ n ∈ range idx, 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3) →
      evalAlgFinLoop base a2Iv idx ws accG accGd = some (rG, rGd) →
      rG.contains base (∑ n ∈ range (idx + ws.length), algRowTerm a n) ∧
      rGd.contains base (∑ n ∈ range (idx + ws.length), 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3)
  | idx, [], accG, accGd, rG, rGd, hG, hGd, heq => by
    simp only [evalAlgFinLoop, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [List.length_nil, Nat.add_zero]
    exact ⟨hG, hGd⟩
  | idx, sx :: rest, accG, accGd, rG, rGd, hG, hGd, heq => by
    dsimp only [evalAlgFinLoop] at heq
    split_ifs at heq with hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hsx2 : ((ScaledIv.ofInt base (((idx + 1) * (idx + 1) : Nat) : Int)).add a2Iv).contains base
        (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
      have h1 := ScaledIv.ofInt_sound hb (((idx + 1) * (idx + 1) : Nat) : Int)
      have hsq : ((((idx + 1) * (idx + 1) : Nat) : Int) : ℝ) = ((idx + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [hsq] at h1
      exact ScaledIv.add_sound h1 ha2
    have hsx := ScaledIv.checkSqrtNonneg_sound hb hsx2 hchk.1
    have hinv := ScaledIv.invPos_sound hb hchk.2 hsx
    have hinv1 : (sx.invPos base).contains base (1 / Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) := by
      simpa [one_div] using hinv
    have hrat : (ScaledIv.ofRat base 1 (idx + 1)).contains base (1 / ((idx + 1 : ℕ) : ℝ)) := by
      simpa using ScaledIv.ofRat_sound hb 1 (Nat.succ_pos idx)
    have hG' : (accG.add ((ScaledIv.ofRat base 1 (idx + 1)).sub (sx.invPos base))).contains base
        (∑ n ∈ range (idx + 1), algRowTerm a n) := by
      rw [Finset.sum_range_succ]; exact ScaledIv.add_sound hG (ScaledIv.sub_sound hrat hinv1)
    have hinv3 : (((sx.invPos base).sqr base).mul base (sx.invPos base)).contains base
        (1 / (Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3) := by
      have h3 := ScaledIv.mul_sound hb (ScaledIv.sqr_sound hb hinv) hinv
      have h3eq : (Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))⁻¹ * (Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))⁻¹ *
          (Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))⁻¹ =
          1 / (Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3 := by
        rw [one_div, ← inv_pow]; ring
      rwa [h3eq] at h3
    have hGd' : (accGd.add (((sx.invPos base).sqr base).mul base (sx.invPos base))).contains base
        (∑ n ∈ range (idx + 1), 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3) := by
      rw [Finset.sum_range_succ]; exact ScaledIv.add_sound hGd hinv3
    have hrec := evalAlgFinLoop_sound hb ha2 (idx + 1) rest _ _ rG rGd hG' hGd' heq
    have hlen : idx + 1 + rest.length = idx + (sx :: rest).length := by simp; omega
    simpa [hlen] using hrec

def evalExpFinLoop (base exp_pow2m exp_m exp_K : Nat) (piIv a2Iv : ScaledIv) :
    Nat → List ScaledIv → ScaledIv → ScaledIv → Option (ScaledIv × ScaledIv)
  | _, [], accG, accGd => some (accG, accGd)
  | idx, sx :: rest, accG, accGd =>
    let x := idx + 1
    let twoPi := piIv.scaleNat 2
    let argX := piIv.scaleNat (2 * x)
    let sx2 := (ScaledIv.ofInt base ((x * x : Nat) : Int)).add a2Iv
    let argS := twoPi.mul base sx
    let lim : Int := (exp_pow2m : Int) * (base : Int)
    if ScaledIv.checkSqrtNonneg base sx2 sx &&
       decide (0 < sx.lo ∧ |argX.lo| ≤ lim ∧ |argX.hi| ≤ lim ∧ |argS.lo| ≤ lim ∧ |argS.hi| ≤ lim) then
      let exm1 := (expIv base exp_pow2m exp_m exp_K argX).sub (ScaledIv.ofInt base 1)
      let esm1 := (expIv base exp_pow2m exp_m exp_K argS).sub (ScaledIv.ofInt base 1)
      if decide (0 < exm1.lo ∧ 0 < esm1.lo) then
        let inv_sx := sx.invPos base
        let inv_sx2 := inv_sx.sqr base
        let inv_sx3 := inv_sx2.mul base inv_sx
        let inv_exm1 := exm1.invPos base
        let inv_esm1 := esm1.invPos base
        let t1 := inv_exm1.divNat x
        let t2 := inv_sx.mul base inv_esm1
        let gdt1 := inv_sx3.mul base inv_esm1
        let es_over_sq := inv_esm1.mul base ((ScaledIv.ofInt base 1).add inv_esm1)
        let gdt2 := (twoPi.mul base inv_sx2).mul base es_over_sq
        evalExpFinLoop base exp_pow2m exp_m exp_K piIv a2Iv (idx + 1) rest
          (accG.add (t1.sub t2)) (accGd.add (gdt1.add gdt2))
      else none
    else none

private lemma evalExpFinLoop_sound {base exp_pow2m exp_m exp_K : Nat} (hb : 0 < base) (hK : 0 < exp_K)
    (hpow : exp_pow2m = 2 ^ exp_m) {piIv a2Iv : ScaledIv} {a : ℝ}
    (hpi : piIv.contains base Real.pi) (ha2 : a2Iv.contains base (a ^ 2)) :
    ∀ (idx : Nat) (ws : List ScaledIv) (accG accGd rG rGd : ScaledIv),
      accG.contains base (∑ n ∈ range idx, expRowTerm a n) →
      accGd.contains base (∑ n ∈ range idx, expDerivTerm a n) →
      evalExpFinLoop base exp_pow2m exp_m exp_K piIv a2Iv idx ws accG accGd = some (rG, rGd) →
      rG.contains base (∑ n ∈ range (idx + ws.length), expRowTerm a n) ∧
      rGd.contains base (∑ n ∈ range (idx + ws.length), expDerivTerm a n)
  | idx, [], accG, accGd, rG, rGd, hG, hGd, heq => by
    simp only [evalExpFinLoop, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [List.length_nil, Nat.add_zero]
    exact ⟨hG, hGd⟩
  | idx, sx :: rest, accG, accGd, rG, rGd, hG, hGd, heq => by
    dsimp only [evalExpFinLoop] at heq
    split_ifs at heq with hchk1 hchk2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk1 hchk2
    rcases hchk1 with ⟨hsqrt_chk, hsx_pos, hax_lo, hax_hi, has_lo, has_hi⟩
    rcases hchk2 with ⟨hexm1_pos, hesm1_pos⟩
    have h2pi : (piIv.scaleNat 2).contains base (2 * Real.pi) := by
      simpa using ScaledIv.scaleNat_sound 2 hpi
    have hargX : (piIv.scaleNat (2 * (idx + 1))).contains base (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) := by
      have h1 := ScaledIv.scaleNat_sound (2 * (idx + 1)) hpi
      have heq1 : ((2 * (idx + 1) : ℕ) : ℝ) * Real.pi = 2 * Real.pi * ((idx + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq1] at h1
    have hsx2 : ((ScaledIv.ofInt base (((idx + 1) * (idx + 1) : Nat) : Int)).add a2Iv).contains base
        (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
      have h1 := ScaledIv.ofInt_sound hb (((idx + 1) * (idx + 1) : Nat) : Int)
      have hsq : ((((idx + 1) * (idx + 1) : Nat) : Int) : ℝ) = ((idx + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [hsq] at h1; exact ScaledIv.add_sound h1 ha2
    have hsx := ScaledIv.checkSqrtNonneg_sound hb hsx2 hsqrt_chk
    set sn := Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)
    have hargS : ((piIv.scaleNat 2).mul base sx).contains base (2 * Real.pi * sn) :=
      ScaledIv.mul_sound hb h2pi hsx
    have hexm1 := ScaledIv.sub_sound (expIv_sound hb hK hpow hax_lo hax_hi hargX) (by simpa using ScaledIv.ofInt_sound hb 1)
    have hesm1 := ScaledIv.sub_sound (expIv_sound hb hK hpow has_lo has_hi hargS) (by simpa using ScaledIv.ofInt_sound hb 1)
    have hinv_sx := ScaledIv.invPos_sound hb hsx_pos hsx
    have hinv_sx2 := ScaledIv.sqr_sound hb hinv_sx
    have hinv_sx3 := ScaledIv.mul_sound hb hinv_sx2 hinv_sx
    have hinv_exm1 := ScaledIv.invPos_sound hb hexm1_pos hexm1
    have hinv_esm1 := ScaledIv.invPos_sound hb hesm1_pos hesm1
    have ht1 : (ScaledIv.divNat (ScaledIv.invPos base ((expIv base exp_pow2m exp_m exp_K (piIv.scaleNat (2 * (idx + 1)))).sub (ScaledIv.ofInt base 1))) (idx + 1)).contains base
        (1 / (((idx + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1))) := by
      have h1 := ScaledIv.divNat_sound hb (Nat.succ_pos idx) hinv_exm1
      have heq1 : (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1)⁻¹ / ((idx + 1 : ℕ) : ℝ) =
          1 / (((idx + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1)) := by
        rw [div_eq_mul_inv, one_div, mul_inv, mul_comm]
      rwa [heq1] at h1
    have ht2 : ((sx.invPos base).mul base (((expIv base exp_pow2m exp_m exp_K ((piIv.scaleNat 2).mul base sx)).sub (ScaledIv.ofInt base 1)).invPos base)).contains base
        (1 / (sn * (Real.exp (2 * Real.pi * sn) - 1))) := by
      have h1 := ScaledIv.mul_sound hb hinv_sx hinv_esm1
      have heq1 : sn⁻¹ * (Real.exp (2 * Real.pi * sn) - 1)⁻¹ = 1 / (sn * (Real.exp (2 * Real.pi * sn) - 1)) := by
        rw [one_div, mul_inv]
      rwa [heq1] at h1
    have hsubG := ScaledIv.sub_sound ht1 ht2
    have hdiff_eq : 1 / (((idx + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1)) -
        1 / (sn * (Real.exp (2 * Real.pi * sn) - 1)) = expRowTerm a idx := rfl
    rw [hdiff_eq] at hsubG
    have hG' := ScaledIv.add_sound hG hsubG
    rw [← Finset.sum_range_succ (fun n => expRowTerm a n) idx] at hG'
    have hgdt1 : ((((sx.invPos base).sqr base).mul base (sx.invPos base)).mul base (((expIv base exp_pow2m exp_m exp_K ((piIv.scaleNat 2).mul base sx)).sub (ScaledIv.ofInt base 1)).invPos base)).contains base
        (1 / (sn ^ 3 * (Real.exp (2 * Real.pi * sn) - 1))) := by
      have h1 := ScaledIv.mul_sound hb hinv_sx3 hinv_esm1
      have heq1 : sn⁻¹ * sn⁻¹ * sn⁻¹ * (Real.exp (2 * Real.pi * sn) - 1)⁻¹ =
          1 / (sn ^ 3 * (Real.exp (2 * Real.pi * sn) - 1)) := by
        rw [one_div, mul_inv, ← inv_pow]; ring
      rwa [heq1] at h1
    have hgdt2 : (((piIv.scaleNat 2).mul base ((sx.invPos base).sqr base)).mul base
        ((((expIv base exp_pow2m exp_m exp_K ((piIv.scaleNat 2).mul base sx)).sub (ScaledIv.ofInt base 1)).invPos base).mul base
          ((ScaledIv.ofInt base 1).add (((expIv base exp_pow2m exp_m exp_K ((piIv.scaleNat 2).mul base sx)).sub (ScaledIv.ofInt base 1)).invPos base)))).contains base
        (2 * Real.pi * Real.exp (2 * Real.pi * sn) / ((((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) * (Real.exp (2 * Real.pi * sn) - 1) ^ 2)) := by
      have h1 := ScaledIv.mul_sound hb (ScaledIv.mul_sound hb h2pi hinv_sx2)
        (ScaledIv.mul_sound hb hinv_esm1 (ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) hinv_esm1))
      have hsn_sq : sn ^ 2 = ((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      have hsn_pos : 0 < sn := Real.sqrt_pos.mpr (by positivity)
      have he_ne : Real.exp (2 * Real.pi * sn) - 1 ≠ 0 := by
        have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * sn); linarith
      have heq1 : 2 * Real.pi * (sn⁻¹ * sn⁻¹) *
          ((Real.exp (2 * Real.pi * sn) - 1)⁻¹ * (1 + (Real.exp (2 * Real.pi * sn) - 1)⁻¹)) =
          2 * Real.pi * Real.exp (2 * Real.pi * sn) / ((((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) := by
        rw [← hsn_sq]; field_simp [hsn_pos.ne', he_ne]; ring
      rwa [heq1] at h1
    have haddGd := ScaledIv.add_sound hgdt1 hgdt2
    have hsum_eq : 1 / (sn ^ 3 * (Real.exp (2 * Real.pi * sn) - 1)) +
        2 * Real.pi * Real.exp (2 * Real.pi * sn) / ((((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) * (Real.exp (2 * Real.pi * sn) - 1) ^ 2) =
        expDerivTerm a idx := rfl
    rw [hsum_eq] at haddGd
    have hGd' := ScaledIv.add_sound hGd haddGd
    rw [← Finset.sum_range_succ (fun n => expDerivTerm a n) idx] at hGd'
    have hrec := evalExpFinLoop_sound hb hK hpow hpi ha2 (idx + 1) rest _ _ rG rGd hG' hGd' heq
    have hlen : idx + 1 + rest.length = idx + (sx :: rest).length := by simp; omega
    simpa [hlen] using hrec

-- ==========================================================================
-- 3. Combined Hurwitz Evaluator `(bgwG μ, bgwGDeriv μ)`
-- ==========================================================================

def evalGGdHurwitz (base N_cut q N_exp exp_pow2m exp_m exp_K tailGUlp tailGdUlp : Nat)
    (piIv : ScaledIv) (hzList : List ScaledIv) (mu_n mu_d : Nat)
    (a_w : ScaledIv) (s_ws : List ScaledIv) : Option (ScaledIv × ScaledIv) :=
  let muIv := ScaledIv.ofRat base (mu_n : Int) mu_d
  let a2Iv := ScaledIv.ofRat base (mu_d : Int) mu_n
  let twoPi := piIv.scaleNat 2
  let fourPi := piIv.scaleNat 4
  let piSq := piIv.sqr base
  let arg0 := twoPi.mul base a_w
  let lim : Int := (exp_pow2m : Int) * (base : Int)
  if decide (0 < mu_n ∧ 0 < mu_d ∧ 1 ≤ N_cut ∧ s_ws.length = N_cut - 1 ∧
      N_exp ≤ s_ws.length ∧ 2 * q + 1 ≤ hzList.length ∧
      0 < a_w.lo ∧ |arg0.lo| ≤ lim ∧ |arg0.hi| ≤ lim ∧
      2 * base ≤ tailGUlp * (534 * 535 ^ N_exp) ∧
      34 * base ≤ tailGdUlp * (534 * 535 ^ N_exp)) &&
     ScaledIv.checkSqrtNonneg base a2Iv a_w then
    let e0m1 := (expIv base exp_pow2m exp_m exp_K arg0).sub (ScaledIv.ofInt base 1)
    if decide (0 < e0m1.lo) then
      let inv_a := a_w.invPos base
      let inv_e0m1 := e0m1.invPos base
      let coth0 := (ScaledIv.ofInt base 1).add (inv_e0m1.scaleNat 2)
      let t0_G := ((piSq.divNat 3).add muIv).sub ((piIv.mul base inv_a).mul base coth0)
      let e0_over_sq := inv_e0m1.mul base ((ScaledIv.ofInt base 1).add inv_e0m1)
      let t0_Gd1 := ((piIv.mul base a_w).divNat 2).mul base coth0
      let t0_Gd2 := (piSq.scaleNat 2).mul base (a2Iv.mul base e0_over_sq)
      let t0_Gd := ((ScaledIv.ofInt base 1).sub t0_Gd1).sub t0_Gd2
      match evalAlgFinLoop base a2Iv 0 s_ws (ScaledIv.ofInt base 0) (ScaledIv.ofInt base 0) with
      | none => none
      | some (salgG0, salgGd0) =>
        match evalExpFinLoop base exp_pow2m exp_m exp_K piIv a2Iv 0 (s_ws.take N_exp)
            (ScaledIv.ofInt base 0) (ScaledIv.ofInt base 0) with
        | none => none
        | some (sexpG0, sexpGd0) =>
          let uIv := a2Iv.divNat (N_cut * N_cut)
          let salgG := salgG0.add (evalAlgTailGIv base q uIv hzList)
          let salgGd := salgGd0.add (evalAlgTailGdIv base N_cut q uIv hzList)
          let sexpG : ScaledIv := ⟨sexpG0.lo, sexpG0.hi + (tailGUlp : Int)⟩
          let sexpGd : ScaledIv := ⟨sexpGd0.lo, sexpGd0.hi + (tailGdUlp : Int)⟩
          let G_iv := (t0_G.add (twoPi.mul base salgG)).add (fourPi.mul base sexpG)
          let a4Iv := a2Iv.sqr base
          let Gd_iv := (t0_Gd.sub ((piIv.mul base a4Iv).mul base salgGd)).sub
            ((twoPi.mul base a4Iv).mul base sexpGd)
          some (G_iv, Gd_iv)
    else none
  else none

theorem evalGGdHurwitz_sound {base N_cut q N_exp exp_pow2m exp_m exp_K tailGUlp tailGdUlp : Nat}
    (hb : 0 < base) (hK : 0 < exp_K) (hpow : exp_pow2m = 2 ^ exp_m)
    {piIv : ScaledIv} (hpi : piIv.contains base Real.pi)
    {hzList : List ScaledIv}
    (hhz : ∀ j < hzList.length, (hzList.getD j ⟨0, 0⟩).contains base
      ((N_cut : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) N_cut))
    {mu_n mu_d : Nat} {a_w : ScaledIv} {s_ws : List ScaledIv} {G_iv Gd_iv : ScaledIv}
    (heq : evalGGdHurwitz base N_cut q N_exp exp_pow2m exp_m exp_K tailGUlp tailGdUlp
      piIv hzList mu_n mu_d a_w s_ws = some (G_iv, Gd_iv)) :
    let μ := (mu_n : ℝ) / (mu_d : ℝ)
    0 < μ ∧ G_iv.contains base (bgwG μ) ∧ Gd_iv.contains base (bgwGDeriv μ) := by
  intro μ
  dsimp only [evalGGdHurwitz] at heq
  split_ifs at heq with hchk1 hchk2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk1 hchk2
  rcases hchk1 with ⟨⟨hmn, hmd, hN1, hslen, hNexp_le, hhz_len, haw_pos, ha0_lo, ha0_hi, htg, htgd⟩, hsqrt_a⟩
  have hμ : 0 < μ := div_pos (Nat.cast_pos.mpr hmn) (Nat.cast_pos.mpr hmd)
  set a := 1 / Real.sqrt μ
  have ha_pos : 0 < a := by positivity
  have ha2_eq : a ^ 2 = (mu_d : ℝ) / (mu_n : ℝ) := by
    dsimp only [a, μ]; rw [div_pow, one_pow, Real.sq_sqrt hμ.le, one_div_div]
  have ha_eq : a = Real.sqrt ((mu_d : ℝ) / (mu_n : ℝ)) := by
    rw [← ha2_eq, Real.sqrt_sq ha_pos.le]
  have hmuIv : (ScaledIv.ofRat base (mu_n : Int) mu_d).contains base μ := by
    simpa [μ] using ScaledIv.ofRat_sound hb (mu_n : Int) hmd
  have ha2Iv : (ScaledIv.ofRat base (mu_d : Int) mu_n).contains base (a ^ 2) := by
    rw [ha2_eq]; simpa using ScaledIv.ofRat_sound hb (mu_d : Int) hmn
  have haIv : a_w.contains base a := by
    have hsq_a : a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
    rw [hsq_a]; exact ScaledIv.checkSqrtNonneg_sound hb ha2Iv hsqrt_a
  have h2pi : (piIv.scaleNat 2).contains base (2 * Real.pi) := by simpa using ScaledIv.scaleNat_sound 2 hpi
  have h4pi : (piIv.scaleNat 4).contains base (4 * Real.pi) := by simpa using ScaledIv.scaleNat_sound 4 hpi
  have hpiSq : (piIv.sqr base).contains base (Real.pi ^ 2) := by simpa [sq] using ScaledIv.sqr_sound hb hpi
  set e0m1Iv := (expIv base exp_pow2m exp_m exp_K ((piIv.scaleNat 2).mul base a_w)).sub (ScaledIv.ofInt base 1)
  have he0m1 : e0m1Iv.contains base (Real.exp (2 * Real.pi * a) - 1) := ScaledIv.sub_sound
    (expIv_sound hb hK hpow ha0_lo ha0_hi (ScaledIv.mul_sound hb h2pi haIv))
    (by simpa using ScaledIv.ofInt_sound hb 1)
  have hinv_a : (a_w.invPos base).contains base (1 / a) := by
    simpa [one_div] using ScaledIv.invPos_sound hb haw_pos haIv
  have hinv_e0m1 : (e0m1Iv.invPos base).contains base (Real.exp (2 * Real.pi * a) - 1)⁻¹ :=
    ScaledIv.invPos_sound hb hchk2 he0m1
  have hcoth0 : ((ScaledIv.ofInt base 1).add ((e0m1Iv.invPos base).scaleNat 2)).contains base
      (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) := by
    have h2e := ScaledIv.scaleNat_sound 2 hinv_e0m1
    have heq2 : ((2 : Nat) : ℝ) * (Real.exp (2 * Real.pi * a) - 1)⁻¹ = 2 / (Real.exp (2 * Real.pi * a) - 1) := by
      push_cast; rw [div_eq_mul_inv]
    rw [heq2] at h2e
    exact ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) h2e
  have ht0_G := ScaledIv.sub_sound
    (ScaledIv.add_sound (ScaledIv.divNat_sound hb (by omega : 0 < 3) hpiSq) hmuIv)
    (ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hpi hinv_a) hcoth0)
  have ht0_G_eq : Real.pi ^ 2 / ((3 : Nat) : ℝ) + μ - Real.pi * (1 / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) =
      Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) := by
    have h1a2 : 1 / a ^ 2 = μ := by rw [ha2_eq, one_div_div]
    rw [h1a2]; push_cast; ring
  rw [ht0_G_eq] at ht0_G
  have h2pi2 : ((piIv.sqr base).scaleNat 2).contains base (2 * Real.pi ^ 2) := by
    simpa using ScaledIv.scaleNat_sound 2 hpiSq
  have ht0_Gd := ScaledIv.sub_sound
    (ScaledIv.sub_sound (by simpa using ScaledIv.ofInt_sound hb 1)
      (ScaledIv.mul_sound hb (ScaledIv.divNat_sound hb (by omega : 0 < 2) (ScaledIv.mul_sound hb hpi haIv)) hcoth0))
    (ScaledIv.mul_sound hb h2pi2
      (ScaledIv.mul_sound hb ha2Iv (ScaledIv.mul_sound hb hinv_e0m1
        (ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) hinv_e0m1))))
  have ht0_Gd_eq : (1 : ℝ) - Real.pi * a / ((2 : Nat) : ℝ) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) -
      2 * Real.pi ^ 2 * (a ^ 2 * ((Real.exp (2 * Real.pi * a) - 1)⁻¹ * (1 + (Real.exp (2 * Real.pi * a) - 1)⁻¹))) =
      1 - (Real.pi * a / 2) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) -
        2 * Real.pi ^ 2 * a ^ 2 * Real.exp (2 * Real.pi * a) / (Real.exp (2 * Real.pi * a) - 1) ^ 2 := by
    have hene : Real.exp (2 * Real.pi * a) - 1 ≠ 0 := by
      have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * a); linarith
    have heinv : (Real.exp (2 * Real.pi * a) - 1)⁻¹ * (1 + (Real.exp (2 * Real.pi * a) - 1)⁻¹) =
        Real.exp (2 * Real.pi * a) / (Real.exp (2 * Real.pi * a) - 1) ^ 2 := by
      field_simp [hene]; ring
    rw [heinv]; push_cast; ring
  rw [ht0_Gd_eq] at ht0_Gd
  -- Unpack both finite-loop matches
  cases halg_m : evalAlgFinLoop base (ScaledIv.ofRat base (mu_d : Int) mu_n) 0 s_ws
      (ScaledIv.ofInt base 0) (ScaledIv.ofInt base 0) with
  | none => rw [halg_m] at heq; cases heq
  | some pAlg =>
    rcases pAlg with ⟨salgG0, salgGd0⟩
    rw [halg_m] at heq
    cases hexp_m : evalExpFinLoop base exp_pow2m exp_m exp_K piIv (ScaledIv.ofRat base (mu_d : Int) mu_n) 0
        (s_ws.take N_exp) (ScaledIv.ofInt base 0) (ScaledIv.ofInt base 0) with
    | none => rw [hexp_m] at heq; cases heq
    | some pExp =>
      rcases pExp with ⟨sexpG0, sexpGd0⟩
      rw [hexp_m] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hAlgFin := evalAlgFinLoop_sound hb ha2Iv 0 s_ws _ _ _ _
        (by simpa using ScaledIv.ofInt_sound hb 0) (by simpa using ScaledIv.ofInt_sound hb 0) halg_m
      have hExpFin := evalExpFinLoop_sound hb hK hpow hpi ha2Iv 0 (s_ws.take N_exp) _ _ _ _
        (by simpa using ScaledIv.ofInt_sound hb 0) (by simpa using ScaledIv.ofInt_sound hb 0) hexp_m
      simp only [Nat.zero_add, hslen] at hAlgFin
      simp only [Nat.zero_add, List.length_take] at hExpFin
      rw [Nat.min_eq_left hNexp_le] at hExpFin
      have huIv : ((ScaledIv.ofRat base (mu_d : Int) mu_n).divNat (N_cut * N_cut)).contains base (a ^ 2 / (N_cut : ℝ) ^ 2) := by
        have h1 := ScaledIv.divNat_sound hb (Nat.mul_pos hN1 hN1) ha2Iv
        have hsq : ((N_cut * N_cut : Nat) : ℝ) = (N_cut : ℝ) ^ 2 := by push_cast; ring
        rwa [hsq] at h1
      have hhzG : ∀ j < hzList.length, (hzList.getD j ⟨0, 0⟩).contains base
          ((N_cut : ℝ) ^ (2 * (j + 1)) * hurwitzTail (2 * (j + 1) + 1) N_cut) := by
        intro j hj
        have h1 : 2 * (j + 1) = 2 * j + 2 := by omega
        have h2 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
        simpa [h1, h2] using hhz j hj
      have hAlgTailG := evalAlgTailGIv_sound hb hN1 huIv hhz_len hhzG
      have hAlgTailGd := evalAlgTailGdIv_sound hb hN1 huIv hhz_len hhz
      have hSalgG : (salgG0.add (evalAlgTailGIv base q ((ScaledIv.ofRat base (mu_d : Int) mu_n).divNat (N_cut * N_cut)) hzList)).contains base (∑' n : ℕ, algRowTerm a n) := by
        rw [← (summable_algRowTerm a).sum_add_tsum_nat_add (N_cut - 1)]
        exact ScaledIv.add_sound hAlgFin.1 hAlgTailG
      have hSalgGd : (salgGd0.add (evalAlgTailGdIv base N_cut q ((ScaledIv.ofRat base (mu_d : Int) mu_n).divNat (N_cut * N_cut)) hzList)).contains base
          (∑' n : ℕ, 1 / (Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) ^ 3) := by
        rw [← (summable_algDerivTerm a).sum_add_tsum_nat_add (N_cut - 1)]
        exact ScaledIv.add_sound hAlgFin.2 hAlgTailGd
      -- Exponential sums + rigorous tail bounds
      have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
      have hSexpG : (⟨sexpG0.lo, sexpG0.hi + (tailGUlp : Int)⟩ : ScaledIv).contains base (∑' n : ℕ, expRowTerm a n) := by
        rw [← (summable_expRowTerm a).sum_add_tsum_nat_add N_exp]
        have ht := expRowTerm_tail_bounds a N_exp
        have htg_r : 2 / ((534 : ℝ) * (535 : ℝ) ^ N_exp) ≤ (tailGUlp : ℝ) / (base : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hbr]
          have hcast : ((2 * base : Nat) : ℝ) ≤ ((tailGUlp * (534 * 535 ^ N_exp) : Nat) : ℝ) := by exact_mod_cast htg
          push_cast at hcast ⊢; linarith
        have he1 := hExpFin.1.1
        have he2 := hExpFin.1.2
        constructor
        · unfold scaledVal at he1 ⊢; linarith [ht.1]
        · unfold scaledVal at he2 ⊢; push_cast; rw [add_div]; linarith [ht.2, htg_r]
      have hSexpGd : (⟨sexpGd0.lo, sexpGd0.hi + (tailGdUlp : Int)⟩ : ScaledIv).contains base (∑' n : ℕ, expDerivTerm a n) := by
        rw [← (summable_expDerivTerm a).sum_add_tsum_nat_add N_exp]
        have ht := expDerivTerm_tail_bounds a N_exp
        have htgd_r : 34 / ((534 : ℝ) * (535 : ℝ) ^ N_exp) ≤ (tailGdUlp : ℝ) / (base : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hbr]
          have hcast : ((34 * base : Nat) : ℝ) ≤ ((tailGdUlp * (534 * 535 ^ N_exp) : Nat) : ℝ) := by exact_mod_cast htgd
          push_cast at hcast ⊢; linarith
        have he1 := hExpFin.2.1
        have he2 := hExpFin.2.2
        constructor
        · unfold scaledVal at he1 ⊢; linarith [ht.1]
        · unfold scaledVal at he2 ⊢; push_cast; rw [add_div]; linarith [ht.2, htgd_r]
      refine ⟨hμ, ?_, ?_⟩
      · rw [bgwG_eq_rowSum hμ]
        unfold bgwGRowSum
        exact ScaledIv.add_sound (ScaledIv.add_sound ht0_G (ScaledIv.mul_sound hb h2pi hSalgG))
          (ScaledIv.mul_sound hb h4pi hSexpG)
      · rw [bgwGDeriv_eq_rowSum hμ]
        unfold bgwGDerivRowSum
        have ha4Iv : ((ScaledIv.ofRat base (mu_d : Int) mu_n).sqr base).contains base (a ^ 4) := by
          have h1 := ScaledIv.sqr_sound hb ha2Iv
          have h4 : a ^ 2 * a ^ 2 = a ^ 4 := by ring
          rwa [h4] at h1
        exact ScaledIv.sub_sound
          (ScaledIv.sub_sound ht0_Gd (ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hpi ha4Iv) hSalgGd))
          (ScaledIv.mul_sound hb (ScaledIv.mul_sound hb h2pi ha4Iv) hSexpGd)

-- ==========================================================================
-- 4. Universal Integral Upper Bound on `bgwG μ` for Large `δ`
-- ==========================================================================

def evalExpUpperLoop (base exp_pow2m exp_m exp_K : Nat) (piIv : ScaledIv) :
    Nat → Nat → ScaledIv → Option ScaledIv
  | 0, _, acc => some acc
  | rem + 1, idx, acc =>
    let x := idx + 1
    let argX := piIv.scaleNat (2 * x)
    let lim : Int := (exp_pow2m : Int) * (base : Int)
    if decide (|argX.lo| ≤ lim ∧ |argX.hi| ≤ lim) then
      let exm1 := (expIv base exp_pow2m exp_m exp_K argX).sub (ScaledIv.ofInt base 1)
      if decide (0 < exm1.lo) then
        let t1 := (exm1.invPos base).divNat x
        evalExpUpperLoop base exp_pow2m exp_m exp_K piIv rem (idx + 1) (acc.add t1)
      else none
    else none

private lemma evalExpUpperLoop_sound {base exp_pow2m exp_m exp_K : Nat} (hb : 0 < base) (hK : 0 < exp_K)
    (hpow : exp_pow2m = 2 ^ exp_m) {piIv : ScaledIv} (hpi : piIv.contains base Real.pi) (a : ℝ) :
    ∀ (rem idx : Nat) (acc res : ScaledIv),
      ∑ n ∈ range idx, expRowTerm a n ≤ scaledVal base acc.hi →
      evalExpUpperLoop base exp_pow2m exp_m exp_K piIv rem idx acc = some res →
      ∑ n ∈ range (idx + rem), expRowTerm a n ≤ scaledVal base res.hi
  | 0, idx, acc, res, hle, heq => by
    simp only [evalExpUpperLoop, Option.some.injEq] at heq; subst heq; simpa using hle
  | rem + 1, idx, acc, res, hle, heq => by
    dsimp only [evalExpUpperLoop] at heq
    split_ifs at heq with hchk1 hchk2
    simp only [decide_eq_true_eq] at hchk1 hchk2
    have hargX : (piIv.scaleNat (2 * (idx + 1))).contains base (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) := by
      have h1 := ScaledIv.scaleNat_sound (2 * (idx + 1)) hpi
      have heq1 : ((2 * (idx + 1) : ℕ) : ℝ) * Real.pi = 2 * Real.pi * ((idx + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [heq1] at h1
    have hexm1 := ScaledIv.sub_sound (expIv_sound hb hK hpow hchk1.1 hchk1.2 hargX)
      (by simpa using ScaledIv.ofInt_sound hb 1)
    have ht1 : let hexm1_iv := (expIv base exp_pow2m exp_m exp_K (piIv.scaleNat (2 * (idx + 1)))).sub (ScaledIv.ofInt base 1)
        ((hexm1_iv.invPos base).divNat (idx + 1)).contains base
        (1 / (((idx + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1))) := by
      have h1 := ScaledIv.divNat_sound hb (Nat.succ_pos idx) (ScaledIv.invPos_sound hb hchk2 hexm1)
      have heq1 : (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1)⁻¹ / ((idx + 1 : ℕ) : ℝ) =
          1 / (((idx + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1)) := by
        rw [div_eq_mul_inv, one_div, mul_inv, mul_comm]
      rwa [heq1] at h1
    have hterm_le : expRowTerm a idx ≤ 1 / (((idx + 1 : ℕ) : ℝ) * (Real.exp (2 * Real.pi * ((idx + 1 : ℕ) : ℝ)) - 1)) := by
      unfold expRowTerm
      have : 0 ≤ 1 / (Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) *
          (Real.exp (2 * Real.pi * Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2)) - 1)) := by
        have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * Real.sqrt (((idx + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))
        positivity
      linarith
    have hle' : ∑ n ∈ range (idx + 1), expRowTerm a n ≤
        scaledVal base (acc.add (((((expIv base exp_pow2m exp_m exp_K (piIv.scaleNat (2 * (idx + 1)))).sub
          (ScaledIv.ofInt base 1)).invPos base).divNat (idx + 1)))).hi := by
      rw [Finset.sum_range_succ]
      have ht1_hi := ht1.2
      unfold ScaledIv.add
      unfold scaledVal at hle ht1_hi ⊢
      push_cast; rw [add_div]
      linarith
    have hrec := evalExpUpperLoop_sound hb hK hpow hpi a rem (idx + 1) _ res hle' heq
    have hadd : idx + 1 + rem = idx + (rem + 1) := by omega
    rwa [hadd] at hrec

def evalGUpperIntegral (base N_int N_exp exp_pow2m exp_m exp_K log_pow2m log_m log_K tailGUlp : Nat)
    (piIv : ScaledIv) (mu_n mu_d : Nat) (a_w : ScaledIv) (s_ws : List ScaledIv)
    (logTail_w : ScaledIv) : Option Int :=
  let muIv := ScaledIv.ofRat base (mu_n : Int) mu_d
  let a2Iv := ScaledIv.ofRat base (mu_d : Int) mu_n
  let twoPi := piIv.scaleNat 2
  let fourPi := piIv.scaleNat 4
  let piSq := piIv.sqr base
  if decide (0 < mu_n ∧ 0 < mu_d ∧ 1 ≤ N_int ∧ s_ws.length = N_int ∧
      0 < a_w.lo ∧ 2 * base ≤ tailGUlp * (534 * 535 ^ N_exp)) &&
     ScaledIv.checkSqrtNonneg base a2Iv a_w then
    let st_w := s_ws.getD (N_int - 1) ⟨0, 0⟩
    let st2 := (ScaledIv.ofInt base ((N_int * N_int : Nat) : Int)).add a2Iv
    let ratio := ((ScaledIv.ofInt base (N_int : Int)).add st_w).divNat (2 * N_int)
    if ScaledIv.checkSqrtNonneg base st2 st_w &&
       checkLogIv base log_pow2m log_m log_K ratio logTail_w then
      match evalAlgFinLoop base a2Iv 0 s_ws (ScaledIv.ofInt base 0) (ScaledIv.ofInt base 0) with
      | none => none
      | some (salgFin, _) =>
        match evalExpUpperLoop base exp_pow2m exp_m exp_K piIv N_exp 0 (ScaledIv.ofInt base 0) with
        | none => none
        | some sexpFin =>
          let t0_hi := (((piSq.divNat 3).add muIv).sub (piIv.mul base (a_w.invPos base))).hi
          let salg_hi := salgFin.hi + logTail_w.hi
          let sexp_hi := sexpFin.hi + (tailGUlp : Int)
          let p1 := (twoPi.mul base ⟨0, salg_hi⟩).hi
          let p2 := (fourPi.mul base ⟨0, sexp_hi⟩).hi
          if decide (0 ≤ salg_hi ∧ 0 ≤ sexp_hi) then
            some (t0_hi + p1 + p2)
          else none
    else none
  else none

theorem evalGUpperIntegral_sound {base N_int N_exp exp_pow2m exp_m exp_K log_pow2m log_m log_K tailGUlp : Nat}
    (hb : 0 < base) (hKe : 0 < exp_K) (hpe : exp_pow2m = 2 ^ exp_m)
    (hKl : 0 < log_K) (hpl : log_pow2m = 2 ^ log_m)
    {piIv : ScaledIv} (hpi : piIv.contains base Real.pi)
    {mu_n mu_d : Nat} {a_w : ScaledIv} {s_ws : List ScaledIv} {logTail_w : ScaledIv} {G_hi : Int}
    (heq : evalGUpperIntegral base N_int N_exp exp_pow2m exp_m exp_K log_pow2m log_m log_K tailGUlp
      piIv mu_n mu_d a_w s_ws logTail_w = some G_hi) :
    let μ := (mu_n : ℝ) / (mu_d : ℝ)
    0 < μ ∧ bgwG μ ≤ scaledVal base G_hi := by
  intro μ
  dsimp only [evalGUpperIntegral] at heq
  split_ifs at heq with hchk1 hchk2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk1 hchk2
  rcases hchk1 with ⟨⟨hmn, hmd, hN1, hslen, haw_pos, htg⟩, hsqrt_a⟩
  rcases hchk2 with ⟨hsqrt_st, hlog_chk⟩
  have hμ : 0 < μ := div_pos (Nat.cast_pos.mpr hmn) (Nat.cast_pos.mpr hmd)
  set a := 1 / Real.sqrt μ
  have ha_pos : 0 < a := by positivity
  have ha2_eq : a ^ 2 = (mu_d : ℝ) / (mu_n : ℝ) := by
    dsimp only [a, μ]; rw [div_pow, one_pow, Real.sq_sqrt hμ.le, one_div_div]
  have ha_eq : a = Real.sqrt ((mu_d : ℝ) / (mu_n : ℝ)) := by
    rw [← ha2_eq, Real.sqrt_sq ha_pos.le]
  have hmuIv : (ScaledIv.ofRat base (mu_n : Int) mu_d).contains base μ := by
    simpa [μ] using ScaledIv.ofRat_sound hb (mu_n : Int) hmd
  have ha2Iv : (ScaledIv.ofRat base (mu_d : Int) mu_n).contains base (a ^ 2) := by
    rw [ha2_eq]; simpa using ScaledIv.ofRat_sound hb (mu_d : Int) hmn
  have haIv : a_w.contains base a := by
    have hsq_a : a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
    rw [hsq_a]; exact ScaledIv.checkSqrtNonneg_sound hb ha2Iv hsqrt_a
  have h2pi : (piIv.scaleNat 2).contains base (2 * Real.pi) := by simpa using ScaledIv.scaleNat_sound 2 hpi
  have h4pi : (piIv.scaleNat 4).contains base (4 * Real.pi) := by simpa using ScaledIv.scaleNat_sound 4 hpi
  have hpiSq : (piIv.sqr base).contains base (Real.pi ^ 2) := by simpa [sq] using ScaledIv.sqr_sound hb hpi
  cases halg_m : evalAlgFinLoop base (ScaledIv.ofRat base (mu_d : Int) mu_n) 0 s_ws
      (ScaledIv.ofInt base 0) (ScaledIv.ofInt base 0) with
  | none => rw [halg_m] at heq; cases heq
  | some pAlg =>
    rcases pAlg with ⟨salgFin, _⟩
    rw [halg_m] at heq
    cases hexp_m : evalExpUpperLoop base exp_pow2m exp_m exp_K piIv N_exp 0 (ScaledIv.ofInt base 0) with
    | none => rw [hexp_m] at heq; cases heq
    | some sexpFin =>
      rw [hexp_m] at heq
      dsimp only at heq
      split_ifs at heq with hnn
      simp only [decide_eq_true_eq, Option.some.injEq] at hnn heq
      subst heq
      have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
      -- 1) x = 0 upper bound
      have ht0_le : Real.pi ^ 2 / 3 + 1 / a ^ 2 - (Real.pi / a) * (1 + 2 / (Real.exp (2 * Real.pi * a) - 1)) ≤
          scaledVal base ((((piIv.sqr base).divNat 3).add (ScaledIv.ofRat base (mu_n : Int) mu_d)).sub
            (piIv.mul base (a_w.invPos base))).hi := by
        have h1a2 : 1 / a ^ 2 = μ := by rw [ha2_eq, one_div_div]
        have hinv_a : (a_w.invPos base).contains base (1 / a) := by
          simpa [one_div] using ScaledIv.invPos_sound hb haw_pos haIv
        have hsub := ScaledIv.sub_sound
          (ScaledIv.add_sound (ScaledIv.divNat_sound hb (by omega : 0 < 3) hpiSq) hmuIv)
          (ScaledIv.mul_sound hb hpi hinv_a)
        have he : 0 ≤ (Real.pi / a) * (2 / (Real.exp (2 * Real.pi * a) - 1)) := by
          have := Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * a); positivity
        have hpia : Real.pi * (1 / a) = Real.pi / a := by ring
        rw [h1a2]; linarith [hsub.2]
      -- 2) Algebraic sum upper bound via `row_alg_tail_integral_le` at `N_int`
      have hAlgFin := evalAlgFinLoop_sound hb ha2Iv 0 s_ws _ _ _ _
        (by simpa using ScaledIv.ofInt_sound hb 0) (by simpa using ScaledIv.ofInt_sound hb 0) halg_m
      simp only [Nat.zero_add, hslen] at hAlgFin
      have hst2 : ((ScaledIv.ofInt base ((N_int * N_int : Nat) : Int)).add (ScaledIv.ofRat base (mu_d : Int) mu_n)).contains base
          ((N_int : ℝ) ^ 2 + a ^ 2) := by
        have h1 := ScaledIv.ofInt_sound hb ((N_int * N_int : Nat) : Int)
        have hsq : (((N_int * N_int : Nat) : Int) : ℝ) = (N_int : ℝ) ^ 2 := by push_cast; ring
        rw [hsq] at h1; exact ScaledIv.add_sound h1 ha2Iv
      have hst := ScaledIv.checkSqrtNonneg_sound hb hst2 hsqrt_st
      have hratio : (((ScaledIv.ofInt base (N_int : Int)).add (s_ws.getD (N_int - 1) ⟨0, 0⟩)).divNat (2 * N_int)).contains base
          (((N_int : ℝ) + Real.sqrt ((N_int : ℝ) ^ 2 + a ^ 2)) / (2 * (N_int : ℝ))) := by
        have h1 := ScaledIv.divNat_sound hb (by omega : 0 < 2 * N_int)
          (ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb (N_int : Int)) hst)
        have h2 : ((2 * N_int : Nat) : ℝ) = 2 * (N_int : ℝ) := by push_cast; ring
        rwa [h2] at h1
      have hlog := checkLogIv_sound hb hKl hpl hratio hlog_chk
      have halg_le : ∑' n : ℕ, algRowTerm a n ≤ scaledVal base (salgFin.hi + logTail_w.hi) := by
        rw [← (summable_algRowTerm a).sum_add_tsum_nat_add (N_int - 1)]
        have htail_eq : (∑' n : ℕ, algRowTerm a (n + (N_int - 1))) =
            ∑' n : ℕ, (1 / ((N_int + n : ℕ) : ℝ) - 1 / Real.sqrt (((N_int + n : ℕ) : ℝ) ^ 2 + a ^ 2)) := by
          congr 1; funext n; unfold algRowTerm
          have hidx : n + (N_int - 1) + 1 = N_int + n := by omega
          rw [hidx]
        rw [htail_eq]
        have hint := row_alg_tail_integral_le (N := N_int) ha_pos hN1
        have hsplit_fin : ∑ n ∈ range N_int, algRowTerm a n =
            (∑ n ∈ range (N_int - 1), algRowTerm a n) +
            (1 / (N_int : ℝ) - 1 / Real.sqrt ((N_int : ℝ) ^ 2 + a ^ 2)) := by
          have hsucc : N_int = (N_int - 1) + 1 := by omega
          conv_lhs => rw [hsucc, Finset.sum_range_succ]
          unfold algRowTerm
          have hidx : N_int - 1 + 1 = N_int := by omega
          rw [hidx]
        have h1 : ∑ n ∈ range N_int, algRowTerm a n ≤ scaledVal base salgFin.hi := hAlgFin.1.2
        have h2 : Real.log (((N_int : ℝ) + Real.sqrt ((N_int : ℝ) ^ 2 + a ^ 2)) / (2 * (N_int : ℝ))) ≤
            scaledVal base logTail_w.hi := hlog.2
        have hcomb : (∑ n ∈ range (N_int - 1), algRowTerm a n) +
            ∑' n : ℕ, (1 / ((N_int + n : ℕ) : ℝ) - 1 / Real.sqrt (((N_int + n : ℕ) : ℝ) ^ 2 + a ^ 2)) ≤
            scaledVal base salgFin.hi + scaledVal base logTail_w.hi := by
          linarith [hint, hsplit_fin, h1, h2]
        have hsc_add : scaledVal base salgFin.hi + scaledVal base logTail_w.hi =
            scaledVal base (salgFin.hi + logTail_w.hi) := by
          unfold scaledVal; push_cast; rw [add_div]
        linarith
      -- 3) Exponential sum upper bound
      have hExpFin := evalExpUpperLoop_sound hb hKe hpe hpi a N_exp 0 (ScaledIv.ofInt base 0) sexpFin
        (by unfold ScaledIv.ofInt scaledVal; simp) hexp_m
      simp only [Nat.zero_add] at hExpFin
      have hexp_le : ∑' n : ℕ, expRowTerm a n ≤ scaledVal base (sexpFin.hi + (tailGUlp : Int)) := by
        rw [← (summable_expRowTerm a).sum_add_tsum_nat_add N_exp]
        have ht := expRowTerm_tail_bounds a N_exp
        have htg_r : 2 / ((534 : ℝ) * (535 : ℝ) ^ N_exp) ≤ (tailGUlp : ℝ) / (base : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hbr]
          have hcast : ((2 * base : Nat) : ℝ) ≤ ((tailGUlp * (534 * 535 ^ N_exp) : Nat) : ℝ) := by exact_mod_cast htg
          push_cast at hcast ⊢; linarith
        unfold scaledVal at hExpFin ⊢; push_cast; rw [add_div]; linarith [ht.2]
      -- 4) Combine!
      have halg_nn : 0 ≤ ∑' n : ℕ, algRowTerm a n := tsum_nonneg fun n => by
        unfold algRowTerm
        have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hsr : ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + a ^ 2) := by
          rw [Real.le_sqrt hx.le (by positivity)]; nlinarith [sq_nonneg a]
        linarith [one_div_le_one_div_of_le hx hsr]
      have hexp_nn : 0 ≤ ∑' n : ℕ, expRowTerm a n := tsum_nonneg fun n => expRowTerm_nonneg n
      have hmul1 := ScaledIv.mul_sound hb h2pi
        (show (⟨0, salgFin.hi + logTail_w.hi⟩ : ScaledIv).contains base (∑' n : ℕ, algRowTerm a n) from
          ⟨by unfold scaledVal; simp [halg_nn], halg_le⟩)
      have hmul2 := ScaledIv.mul_sound hb h4pi
        (show (⟨0, sexpFin.hi + (tailGUlp : Int)⟩ : ScaledIv).contains base (∑' n : ℕ, expRowTerm a n) from
          ⟨by unfold scaledVal; simp [hexp_nn], hexp_le⟩)
      refine ⟨hμ, ?_⟩
      rw [bgwG_eq_rowSum hμ]
      unfold bgwGRowSum
      have ha_eq2 : 1 / Real.sqrt μ = a := rfl
      simp only [ha_eq2]
      have hm1 := hmul1.2
      have hm2 := hmul2.2
      unfold scaledVal at ht0_le hm1 hm2 ⊢
      push_cast; rw [add_div, add_div]
      linarith

end BrezisGallouetC16a
