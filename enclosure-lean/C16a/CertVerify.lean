module

public import C16a.CertEval

/-!
# C16a.CertVerify

High-level certificate checkers and soundness proofs connecting `evalGGdHurwitz` /
`evalGUpperIntegral` directly to:
1. Unconditional 50-digit lower bound `∀ L, IsValidBGWConstant L → c16aLB ≤ L` (`lb_of_checkLB`).
2. Peak concavity `bgwPeakDeriv2 ≤ -1/500` on `[39272/10000, 39308/10000]` (`peak_concave_of_check`).
3. Global 50-digit peak upper bound on `[39272/10000, 39308/10000]` (`peak_ub_of_check`).
4. Contiguous list-cover upper bound `∀ δ ∈ [start, end], ∃ μ > 0, bgwPhi μ δ ≤ c16aUB`
   (`cover_ub_of_checkChain`) using flat `List CoverStep` (zero tree types).
-/

@[expose] public section

namespace BrezisGallouetC16a

open Finset Set

def base58 : Nat := 10 ^ 58
def base20 : Nat := 10 ^ 20
def lbTarget58 : Int := 215622552815421295612277864548108101727619762889530 * (10 ^ 8)
def ubTarget58 : Int := 215622552815421295612277864548108101727619762889531 * (10 ^ 8)
def ubTarget20 : Int := 215622552815421295612

lemma c16aLB_eq_scaled58 : c16aLB = scaledVal base58 lbTarget58 := by
  unfold c16aLB scaledVal base58 lbTarget58; norm_num

lemma c16aUB_eq_scaled58 : c16aUB = scaledVal base58 ubTarget58 := by
  unfold c16aUB scaledVal base58 ubTarget58; norm_num

lemma scaled20_ub_le_c16aUB : scaledVal base20 ubTarget20 ≤ c16aUB := by
  unfold c16aUB scaledVal base20 ubTarget20; norm_num

-- ==========================================================================
-- 1. 50-Digit Unconditional Lower Bound Verifier
-- ==========================================================================

def checkLB58 (piIv G_iv Gd_iv lnd_w ln1d_w : ScaledIv) (mu_n mu_d : Nat) : Bool :=
  let muIv := ScaledIv.ofRat base58 (mu_n : Int) mu_d
  let S1_iv := G_iv.add (muIv.mul base58 Gd_iv)
  let S2_iv := Gd_iv.neg
  let piS1 := piIv.mul base58 S1_iv
  if decide (0 < mu_n ∧ 0 < mu_d ∧ 0 < S1_iv.lo ∧ 0 < piS1.lo) then
    let d_iv := S2_iv.mul base58 (S1_iv.invPos base58)
    let oneLnd := (ScaledIv.ofInt base58 1).add lnd_w
    if checkLogIv base58 4 2 36 d_iv lnd_w && checkLogIv base58 4 2 36 oneLnd ln1d_w then
      let L_iv := (((G_iv.sqr base58).mul base58 (piS1.invPos base58)).sub lnd_w).sub ln1d_w
      decide (lbTarget58 ≤ L_iv.lo)
    else false
  else false

theorem lb_of_checkLB58 {piIv G_iv Gd_iv lnd_w ln1d_w : ScaledIv} {mu_n mu_d : Nat}
    (hpi : piIv.contains base58 Real.pi)
    (hG : G_iv.contains base58 (bgwG ((mu_n : ℝ) / (mu_d : ℝ))))
    (hGd : Gd_iv.contains base58 (bgwGDeriv ((mu_n : ℝ) / (mu_d : ℝ))))
    (hchk : checkLB58 piIv G_iv Gd_iv lnd_w ln1d_w mu_n mu_d = true) :
    ∀ L : ℝ, IsValidBGWConstant L → c16aLB ≤ L := by
  have hb : 0 < base58 := by unfold base58; positivity
  have hbr : (0 : ℝ) < (base58 : ℝ) := Nat.cast_pos.mpr hb
  unfold checkLB58 at hchk
  dsimp only at hchk
  split_ifs at hchk with h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 hchk
  rcases h1 with ⟨hmn, hmd, hS1pos, hpiS1pos⟩
  rcases h2 with ⟨hlog1, hlog2⟩
  set μ := (mu_n : ℝ) / (mu_d : ℝ)
  have hμ : 0 < μ := div_pos (Nat.cast_pos.mpr hmn) (Nat.cast_pos.mpr hmd)
  have hmuIv : (ScaledIv.ofRat base58 (mu_n : Int) mu_d).contains base58 μ := by
    simpa [μ] using ScaledIv.ofRat_sound hb (mu_n : Int) hmd
  have hS1 := ScaledIv.add_sound hG (ScaledIv.mul_sound hb hmuIv hGd)
  have hS2 := ScaledIv.neg_sound hGd
  have hpiS1 := ScaledIv.mul_sound hb hpi hS1
  have hd : ((Gd_iv.neg).mul base58 ((G_iv.add ((ScaledIv.ofRat base58 (mu_n : Int) mu_d).mul base58 Gd_iv)).invPos base58)).contains base58
      (-bgwGDeriv μ / (bgwG μ + μ * bgwGDeriv μ)) := by
    simpa [div_eq_mul_inv] using ScaledIv.mul_sound hb hS2 (ScaledIv.invPos_sound hb hS1pos hS1)
  have hlnd := checkLogIv_sound hb (by omega : 0 < 36) (rfl : (4 : Nat) = 2 ^ 2) hd hlog1
  have h1lnd := ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) hlnd
  have hln1d := checkLogIv_sound hb (by omega : 0 < 36) (rfl : (4 : Nat) = 2 ^ 2) h1lnd hlog2
  have hG2 : (G_iv.sqr base58).contains base58 (bgwG μ ^ 2) := by
    simpa [sq] using ScaledIv.sqr_sound hb hG
  set S1_iv := G_iv.add ((ScaledIv.ofRat base58 (mu_n : Int) mu_d).mul base58 Gd_iv)
  set L_iv := (((G_iv.sqr base58).mul base58 ((piIv.mul base58 S1_iv).invPos base58)).sub lnd_w).sub ln1d_w
  have hL : L_iv.contains base58
      (bgwG μ ^ 2 / (Real.pi * (bgwG μ + μ * bgwGDeriv μ)) -
        Real.log (-bgwGDeriv μ / (bgwG μ + μ * bgwGDeriv μ)) -
        Real.log (1 + Real.log (-bgwGDeriv μ / (bgwG μ + μ * bgwGDeriv μ)))) := by
    have hq := ScaledIv.mul_sound hb hG2 (ScaledIv.invPos_sound hb hpiS1pos hpiS1)
    rw [← div_eq_mul_inv] at hq
    exact ScaledIv.sub_sound (ScaledIv.sub_sound hq hlnd) hln1d
  intro L hLval
  have hlb := lb_of_witness_mu hμ hLval
  dsimp only at hlb
  have hsc : scaledVal base58 lbTarget58 ≤ scaledVal base58 L_iv.lo :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk) hbr.le
  rw [c16aLB_eq_scaled58]
  exact le_trans (le_trans hsc hL.1) hlb

-- ==========================================================================
-- 2. Peak Concavity (`H''(δ) ≤ -1/500`) & 50-Digit Global Peak Upper Bound
-- ==========================================================================

def c1Num : Int := -5357926
def c1Den : Nat := 100000000

def evalHddBox20 (piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box : ScaledIv) : ScaledIv :=
  let G_box : ScaledIv := ⟨G_R.lo, G_L.hi⟩
  let Gd_box : ScaledIv := ⟨Gd_L.lo, Gd_R.hi⟩
  let slope_hi := ((Gd_L.sub Gd_P).mul base20 (ScaledIv.ofInt base20 10000)).hi
  let Gdd_box : ScaledIv := ⟨0, slope_hi⟩
  let d_box : ScaledIv := ⟨39272 * (10 ^ 16), 39308 * (10 ^ 16)⟩
  let mu_box : ScaledIv := ⟨1220 * (10 ^ 16), 1222 * (10 ^ 16)⟩
  let c1_20 := ScaledIv.ofRat base20 c1Num c1Den
  let oneLnd := (ScaledIv.ofInt base20 1).add lnd_box
  let twoLnd := (ScaledIv.ofInt base20 2).add lnd_box
  let dSq := d_box.sqr base20
  let den2 := dSq.mul base20 (oneLnd.sqr base20)
  let invPi := piIv20.invPos base20
  let termA := ((c1_20.sqr base20).mul base20 Gdd_box).mul base20
    ((ScaledIv.ofInt base20 1).add (mu_box.mul base20 d_box))
  let termB := ((c1_20.scaleNat 2).mul base20 Gd_box).mul base20
    ((c1_20.mul base20 d_box).add mu_box)
  let termC := (c1_20.scaleNat 2).mul base20 G_box
  ((invPi.mul base20 ((termA.add termB).add termC)).add (dSq.invPos base20)).add
    (twoLnd.mul base20 (den2.invPos base20))

def checkPeakConcave20 (piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box : ScaledIv) : Bool :=
  let slope_hi := ((Gd_L.sub Gd_P).mul base20 (ScaledIv.ofInt base20 10000)).hi
  let d_box : ScaledIv := ⟨39272 * (10 ^ 16), 39308 * (10 ^ 16)⟩
  let oneLnd := (ScaledIv.ofInt base20 1).add lnd_box
  let dSq := d_box.sqr base20
  let den2 := dSq.mul base20 (oneLnd.sqr base20)
  decide (0 ≤ slope_hi ∧ 0 < piIv20.lo ∧ 0 < dSq.lo ∧ 0 < den2.lo) &&
  checkLogIv base20 4 2 18 d_box lnd_box &&
  decide ((evalHddBox20 piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box).hi * 500 ≤ -(base20 : Int))

theorem peak_concave_of_check {piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box : ScaledIv}
    {μ₀ δ₀ : ℝ}
    (hpi : piIv20.contains base20 Real.pi)
    (hGL : G_L.contains base20 (bgwG (1220 / 10000)))
    (hGdL : Gd_L.contains base20 (bgwGDeriv (1220 / 10000)))
    (hGR : G_R.contains base20 (bgwG (1222 / 10000)))
    (hGdR : Gd_R.contains base20 (bgwGDeriv (1222 / 10000)))
    (hGdP : Gd_P.contains base20 (bgwGDeriv (1219 / 10000)))
    (hmu_lo : (1220 / 10000 : ℝ) ≤ μ₀ + ((c1Num : ℝ) / (c1Den : ℝ)) * ((39308 / 10000 : ℝ) - δ₀))
    (hmu_hi : μ₀ + ((c1Num : ℝ) / (c1Den : ℝ)) * ((39272 / 10000 : ℝ) - δ₀) ≤ (1222 / 10000 : ℝ))
    (hchk : checkPeakConcave20 piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box = true) :
    ∀ δ ∈ Icc (39272 / 10000 : ℝ) (39308 / 10000 : ℝ),
      0 < μ₀ + ((c1Num : ℝ) / (c1Den : ℝ)) * (δ - δ₀) ∧
      bgwPeakDeriv2 μ₀ δ₀ ((c1Num : ℝ) / (c1Den : ℝ)) δ ≤ -(1 / 500 : ℝ) := by
  have hb : 0 < base20 := by unfold base20; positivity
  have hbr : (0 : ℝ) < (base20 : ℝ) := Nat.cast_pos.mpr hb
  unfold checkPeakConcave20 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hslope_nn, hpi_pos, hdSq_pos, hden2_pos⟩, hlog_chk⟩, hhi_le⟩
  set c1 : ℝ := (c1Num : ℝ) / (c1Den : ℝ)
  have hc1_neg : c1 ≤ 0 := by unfold c1 c1Num c1Den; norm_num
  intro δ hδ
  set μ := μ₀ + c1 * (δ - δ₀)
  have hμ_ge : (1220 / 10000 : ℝ) ≤ μ := by dsimp only [μ]; nlinarith [hδ.2]
  have hμ_le : μ ≤ (1222 / 10000 : ℝ) := by dsimp only [μ]; nlinarith [hδ.1]
  have hμ_pos : 0 < μ := by linarith
  refine ⟨hμ_pos, ?_⟩
  have hG_box : (⟨G_R.lo, G_L.hi⟩ : ScaledIv).contains base20 (bgwG μ) :=
    ⟨le_trans hGR.1 (bgwG_antitone hμ_pos hμ_le), le_trans (bgwG_antitone (by norm_num) hμ_ge) hGL.2⟩
  have hGd_box : (⟨Gd_L.lo, Gd_R.hi⟩ : ScaledIv).contains base20 (bgwGDeriv μ) :=
    ⟨le_trans hGdL.1 (bgwGDeriv_monotone (by norm_num) hμ_ge), le_trans (bgwGDeriv_monotone hμ_pos hμ_le) hGdR.2⟩
  have hGdd_nn : 0 ≤ bgwGDeriv2 μ := by
    unfold bgwGDeriv2
    exact tsum_nonneg fun k => by
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [hk, ↓reduceIte]; have := kNormSq_ge_one hk; positivity
  have hGdd_le_slope : bgwGDeriv2 μ ≤ (bgwGDeriv (1220 / 10000) - bgwGDeriv (1219 / 10000)) * 10000 := by
    have h1 := bgwGDeriv2_antitone (by norm_num : (0 : ℝ) < 1220 / 10000) hμ_ge
    have h2 := bgwGDeriv2_le_slope (by norm_num : (0 : ℝ) < 1219 / 10000) (by norm_num : (1219 / 10000 : ℝ) < 1220 / 10000)
    have hdiv : (bgwGDeriv (1220 / 10000) - bgwGDeriv (1219 / 10000)) / (1220 / 10000 - 1219 / 10000) =
        (bgwGDeriv (1220 / 10000) - bgwGDeriv (1219 / 10000)) * 10000 := by ring
    linarith
  have hslope_iv := ScaledIv.mul_sound hb (ScaledIv.sub_sound hGdL hGdP) (by simpa using ScaledIv.ofInt_sound hb 10000)
  have hGdd_box : (⟨0, ((Gd_L.sub Gd_P).mul base20 (ScaledIv.ofInt base20 10000)).hi⟩ : ScaledIv).contains base20 (bgwGDeriv2 μ) :=
    ⟨by unfold scaledVal; simp [hGdd_nn], le_trans hGdd_le_slope hslope_iv.2⟩
  set d_box : ScaledIv := ⟨39272 * (10 ^ 16), 39308 * (10 ^ 16)⟩
  set mu_box : ScaledIv := ⟨1220 * (10 ^ 16), 1222 * (10 ^ 16)⟩
  have hd_box : d_box.contains base20 δ := by
    unfold ScaledIv.contains scaledVal base20 d_box
    have h1 : ((39272 * (10 ^ 16) : Int) : ℝ) / ((10 ^ 20 : Nat) : ℝ) = 39272 / 10000 := by norm_num
    have h2 : ((39308 * (10 ^ 16) : Int) : ℝ) / ((10 ^ 20 : Nat) : ℝ) = 39308 / 10000 := by norm_num
    rw [h1, h2]; exact hδ
  have hmu_box : mu_box.contains base20 μ := by
    unfold ScaledIv.contains scaledVal base20 mu_box
    have h1 : ((1220 * (10 ^ 16) : Int) : ℝ) / ((10 ^ 20 : Nat) : ℝ) = 1220 / 10000 := by norm_num
    have h2 : ((1222 * (10 ^ 16) : Int) : ℝ) / ((10 ^ 20 : Nat) : ℝ) = 1222 / 10000 := by norm_num
    rw [h1, h2]; exact ⟨hμ_ge, hμ_le⟩
  have hc1_iv : (ScaledIv.ofRat base20 c1Num c1Den).contains base20 c1 :=
    ScaledIv.ofRat_sound hb c1Num (by unfold c1Den; omega)
  have hlnd := checkLogIv_sound hb (by omega : 0 < 18) (rfl : (4 : Nat) = 2 ^ 2) hd_box hlog_chk
  have h1lnd := ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) hlnd
  have h2lnd := ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 2) hlnd
  set dSq := d_box.sqr base20
  set oneLnd := (ScaledIv.ofInt base20 1).add lnd_box
  set den2 := dSq.mul base20 (oneLnd.sqr base20)
  have hdSq : dSq.contains base20 (δ ^ 2) := by
    simpa [sq] using ScaledIv.sqr_sound hb hd_box
  have h1lndSq : (oneLnd.sqr base20).contains base20 ((1 + Real.log δ) ^ 2) := by
    simpa [sq] using ScaledIv.sqr_sound hb h1lnd
  have hden2 : den2.contains base20 (δ ^ 2 * (1 + Real.log δ) ^ 2) := ScaledIv.mul_sound hb hdSq h1lndSq
  have hinvPi : (piIv20.invPos base20).contains base20 (1 / Real.pi) := by
    simpa [one_div] using ScaledIv.invPos_sound hb hpi_pos hpi
  have hc1_2 : ((ScaledIv.ofRat base20 c1Num c1Den).scaleNat 2).contains base20 (2 * c1) := by
    simpa using ScaledIv.scaleNat_sound 2 hc1_iv
  have hc1_sq : ((ScaledIv.ofRat base20 c1Num c1Den).sqr base20).contains base20 (c1 ^ 2) := by
    simpa [sq] using ScaledIv.sqr_sound hb hc1_iv
  have htA := ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hc1_sq hGdd_box)
    (ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) (ScaledIv.mul_sound hb hmu_box hd_box))
  have htB := ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hc1_2 hGd_box)
    (ScaledIv.add_sound (ScaledIv.mul_sound hb hc1_iv hd_box) hmu_box)
  have htC := ScaledIv.mul_sound hb hc1_2 hG_box
  have hpart1 := ScaledIv.mul_sound hb hinvPi (ScaledIv.add_sound (ScaledIv.add_sound htA htB) htC)
  have hpart2 : (dSq.invPos base20).contains base20 (1 / δ ^ 2) := by
    simpa [one_div] using ScaledIv.invPos_sound hb hdSq_pos hdSq
  have hpart3 : (((ScaledIv.ofInt base20 2).add lnd_box).mul base20 (den2.invPos base20)).contains base20
      ((2 + Real.log δ) / (δ ^ 2 * (1 + Real.log δ) ^ 2)) := by
    simpa [div_eq_mul_inv] using ScaledIv.mul_sound hb h2lnd (ScaledIv.invPos_sound hb hden2_pos hden2)
  have htot : (evalHddBox20 piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box).contains base20
      ((1 / Real.pi) * (c1 ^ 2 * bgwGDeriv2 μ * (1 + μ * δ) + 2 * c1 * bgwGDeriv μ * (c1 * δ + μ) + 2 * c1 * bgwG μ) +
        1 / δ ^ 2 + (2 + Real.log δ) / (δ ^ 2 * (1 + Real.log δ) ^ 2)) :=
    ScaledIv.add_sound (ScaledIv.add_sound hpart1 hpart2) hpart3
  have hpeak_eq : bgwPeakDeriv2 μ₀ δ₀ c1 δ =
      (1 / Real.pi) * (c1 ^ 2 * bgwGDeriv2 μ * (1 + μ * δ) + 2 * c1 * bgwGDeriv μ * (c1 * δ + μ) + 2 * c1 * bgwG μ) +
      1 / δ ^ 2 + (2 + Real.log δ) / (δ ^ 2 * (1 + Real.log δ) ^ 2) := rfl
  rw [hpeak_eq]
  have hle500 : scaledVal base20 (evalHddBox20 piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box).hi ≤ -(1 / 500 : ℝ) := by
    unfold scaledVal
    rw [div_le_iff₀ hbr]
    have hcast : ((evalHddBox20 piIv20 G_L Gd_L G_R Gd_R Gd_P lnd_box).hi : ℝ) * 500 ≤ -(base20 : ℝ) := by
      exact_mod_cast hhi_le
    linarith
  exact le_trans htot.2 hle500

def checkPeakUB58 (piIv G_iv Gd_iv lnd0_w ln1d0_w : ScaledIv) (mu_n mu_d d0_n d0_d : Nat) : Bool :=
  let muIv := ScaledIv.ofRat base58 (mu_n : Int) mu_d
  let d0Iv := ScaledIv.ofRat base58 (d0_n : Int) d0_d
  let c1Iv := ScaledIv.ofRat base58 c1Num c1Den
  let oneLnd0 := (ScaledIv.ofInt base58 1).add lnd0_w
  let d0OneLnd0 := d0Iv.mul base58 oneLnd0
  if decide (0 < mu_n ∧ 0 < mu_d ∧ 0 < d0_n ∧ 0 < d0_d ∧ 0 < piIv.lo ∧ 0 < d0Iv.lo ∧ 0 < d0OneLnd0.lo) &&
     checkLogIv base58 4 2 36 d0Iv lnd0_w && checkLogIv base58 4 2 36 oneLnd0 ln1d0_w then
    let invPi := piIv.invPos base58
    let oneMuD0 := (ScaledIv.ofInt base58 1).add (muIv.mul base58 d0Iv)
    let H0_iv := (((invPi.mul base58 G_iv).mul base58 oneMuD0).sub lnd0_w).sub ln1d0_w
    let t1 := (c1Iv.mul base58 Gd_iv).mul base58 oneMuD0
    let t2 := G_iv.mul base58 ((c1Iv.mul base58 d0Iv).add muIv)
    let Hp0_iv := ((invPi.mul base58 (t1.add t2)).sub (d0Iv.invPos base58)).sub (d0OneLnd0.invPos base58)
    let H_ub := H0_iv.add ((ScaledIv.ofInt base58 250).mul base58 (Hp0_iv.sqr base58))
    decide (H_ub.hi ≤ ubTarget58)
  else false

theorem peak_ub_of_check {piIv G_iv Gd_iv lnd0_w ln1d0_w : ScaledIv} {mu_n mu_d d0_n d0_d : Nat}
    (hpi : piIv.contains base58 Real.pi)
    (hG : G_iv.contains base58 (bgwG ((mu_n : ℝ) / (mu_d : ℝ))))
    (hGd : Gd_iv.contains base58 (bgwGDeriv ((mu_n : ℝ) / (mu_d : ℝ))))
    (hd0_mem : ((d0_n : ℝ) / (d0_d : ℝ)) ∈ Icc (39272 / 10000 : ℝ) (39308 / 10000 : ℝ))
    (hconc : ∀ δ ∈ Icc (39272 / 10000 : ℝ) (39308 / 10000 : ℝ),
      0 < (mu_n : ℝ) / (mu_d : ℝ) + ((c1Num : ℝ) / (c1Den : ℝ)) * (δ - (d0_n : ℝ) / (d0_d : ℝ)) ∧
      bgwPeakDeriv2 ((mu_n : ℝ) / (mu_d : ℝ)) ((d0_n : ℝ) / (d0_d : ℝ)) ((c1Num : ℝ) / (c1Den : ℝ)) δ ≤ -(1 / 500 : ℝ))
    (hchk : checkPeakUB58 piIv G_iv Gd_iv lnd0_w ln1d0_w mu_n mu_d d0_n d0_d = true) :
    ∀ δ ∈ Icc (39272 / 10000 : ℝ) (39308 / 10000 : ℝ), ∃ μ : ℝ, 0 < μ ∧ bgwPhi μ δ ≤ c16aUB := by
  have hb : 0 < base58 := by unfold base58; positivity
  have hbr : (0 : ℝ) < (base58 : ℝ) := Nat.cast_pos.mpr hb
  unfold checkPeakUB58 at hchk
  dsimp only at hchk
  split_ifs at hchk with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hchk
  rcases hcond with ⟨⟨⟨hmn, hmd, hd0n, hd0d, hpi_pos, hd0_pos, hd0l_pos⟩, hlog1⟩, hlog2⟩
  set μ₀ := (mu_n : ℝ) / (mu_d : ℝ)
  set δ₀ := (d0_n : ℝ) / (d0_d : ℝ)
  set c1 := (c1Num : ℝ) / (c1Den : ℝ)
  have hmuIv : (ScaledIv.ofRat base58 (mu_n : Int) mu_d).contains base58 μ₀ := by
    simpa [μ₀] using ScaledIv.ofRat_sound hb (mu_n : Int) hmd
  have hd0Iv : (ScaledIv.ofRat base58 (d0_n : Int) d0_d).contains base58 δ₀ := by
    simpa [δ₀] using ScaledIv.ofRat_sound hb (d0_n : Int) hd0d
  have hc1Iv : (ScaledIv.ofRat base58 c1Num c1Den).contains base58 c1 :=
    ScaledIv.ofRat_sound hb c1Num (by unfold c1Den; omega)
  have hlnd0 := checkLogIv_sound hb (by omega : 0 < 36) (rfl : (4 : Nat) = 2 ^ 2) hd0Iv hlog1
  have h1lnd0 := ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) hlnd0
  have hln1d0 := checkLogIv_sound hb (by omega : 0 < 36) (rfl : (4 : Nat) = 2 ^ 2) h1lnd0 hlog2
  have hinvPi : (piIv.invPos base58).contains base58 (1 / Real.pi) := by
    simpa [one_div] using ScaledIv.invPos_sound hb hpi_pos hpi
  set muIv := ScaledIv.ofRat base58 (mu_n : Int) mu_d
  set d0Iv := ScaledIv.ofRat base58 (d0_n : Int) d0_d
  set c1Iv := ScaledIv.ofRat base58 c1Num c1Den
  set oneLnd0 := (ScaledIv.ofInt base58 1).add lnd0_w
  set d0OneLnd0 := d0Iv.mul base58 oneLnd0
  set invPi := piIv.invPos base58
  set oneMuD0 := (ScaledIv.ofInt base58 1).add (muIv.mul base58 d0Iv)
  set H0_iv := (((invPi.mul base58 G_iv).mul base58 oneMuD0).sub lnd0_w).sub ln1d0_w
  set t1_iv := (c1Iv.mul base58 Gd_iv).mul base58 oneMuD0
  set t2_iv := G_iv.mul base58 ((c1Iv.mul base58 d0Iv).add muIv)
  set Hp0_iv := ((invPi.mul base58 (t1_iv.add t2_iv)).sub (d0Iv.invPos base58)).sub (d0OneLnd0.invPos base58)
  set H_ub := H0_iv.add ((ScaledIv.ofInt base58 250).mul base58 (Hp0_iv.sqr base58))
  have h1md : oneMuD0.contains base58 (1 + μ₀ * δ₀) :=
    ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) (ScaledIv.mul_sound hb hmuIv hd0Iv)
  have hH0 : H0_iv.contains base58 (bgwPeak μ₀ δ₀ c1 δ₀) := by
    have h1 := ScaledIv.sub_sound (ScaledIv.sub_sound (ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hinvPi hG) h1md) hlnd0) hln1d0
    simpa [bgwPeak, bgwPhi] using h1
  have hinvD0 : (d0Iv.invPos base58).contains base58 (1 / δ₀) := by
    simpa [one_div] using ScaledIv.invPos_sound hb hd0_pos hd0Iv
  have hinvD0L : (d0OneLnd0.invPos base58).contains base58 (1 / (δ₀ * (1 + Real.log δ₀))) := by
    simpa [one_div] using ScaledIv.invPos_sound hb hd0l_pos (ScaledIv.mul_sound hb hd0Iv h1lnd0)
  have hHp0 : Hp0_iv.contains base58 (bgwPeakDeriv μ₀ δ₀ c1 δ₀) := by
    have ht1 := ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hc1Iv hGd) h1md
    have ht2 := ScaledIv.mul_sound hb hG (ScaledIv.add_sound (ScaledIv.mul_sound hb hc1Iv hd0Iv) hmuIv)
    have h1 := ScaledIv.sub_sound (ScaledIv.sub_sound (ScaledIv.mul_sound hb hinvPi (ScaledIv.add_sound ht1 ht2)) hinvD0) hinvD0L
    simpa [bgwPeakDeriv] using h1
  have hHub : H_ub.contains base58
      (bgwPeak μ₀ δ₀ c1 δ₀ + (bgwPeakDeriv μ₀ δ₀ c1 δ₀) ^ 2 / (2 * (1 / 500 : ℝ))) := by
    have hsq : (Hp0_iv.sqr base58).contains base58 ((bgwPeakDeriv μ₀ δ₀ c1 δ₀) ^ 2) := by
      simpa [sq] using ScaledIv.sqr_sound hb hHp0
    have h250 := ScaledIv.mul_sound hb (by simpa using ScaledIv.ofInt_sound hb 250) hsq
    have hadd := ScaledIv.add_sound hH0 h250
    have heq : bgwPeak μ₀ δ₀ c1 δ₀ + 250 * bgwPeakDeriv μ₀ δ₀ c1 δ₀ ^ 2 =
        bgwPeak μ₀ δ₀ c1 δ₀ + bgwPeakDeriv μ₀ δ₀ c1 δ₀ ^ 2 / (2 * (1 / 500 : ℝ)) := by ring
    rwa [heq] at hadd
  have hquad := bgwPeak_le_of_concave (m := 1 / 500) (by norm_num) (by norm_num) hd0_mem
    (fun δ hδ => (hconc δ hδ).1) (fun δ hδ => (hconc δ hδ).2)
  intro δ hδ
  refine ⟨μ₀ + c1 * (δ - δ₀), (hconc δ hδ).1, ?_⟩
  have hle1 := hquad δ hδ
  have hle2 : scaledVal base58 H_ub.hi ≤ scaledVal base58 ubTarget58 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk) hbr.le
  rw [c16aUB_eq_scaled58]
  exact le_trans (le_trans hle1 hHub.2) hle2

-- ==========================================================================
-- 3. Contiguous Flat-List Cover Verifier (`[1, 3.9272]` and `[3.9308, 2^22]`)
-- ==========================================================================

/-- Single cover interval `[dL, dR]` with rational multiplier `μ = mu_n / mu_d` and precomputed witnesses. -/
structure CoverStep where
  dL_n : Nat
  dL_d : Nat
  dR_n : Nat
  dR_d : Nat
  mu_n : Nat
  mu_d : Nat
  useIntegral : Bool
  a_w : ScaledIv
  s_ws : List ScaledIv
  logTail_w : ScaledIv
  logL_w : ScaledIv
  log1L_w : ScaledIv
  logR_w : ScaledIv
  log1R_w : ScaledIv

def checkPhiUpper20 (piIv20 : ScaledIv) (G_hi : Int) (mu_n mu_d d_n d_d : Nat)
    (lnd_w ln1d_w : ScaledIv) : Bool :=
  let muIv := ScaledIv.ofRat base20 (mu_n : Int) mu_d
  let dIv := ScaledIv.ofRat base20 (d_n : Int) d_d
  let oneLnd := (ScaledIv.ofInt base20 1).add lnd_w
  if decide (0 < mu_n ∧ 0 < mu_d ∧ 0 < d_n ∧ 0 < d_d ∧ 0 ≤ G_hi ∧ 0 < piIv20.lo) &&
     checkLogIv base20 16 4 18 dIv lnd_w && checkLogIv base20 16 4 18 oneLnd ln1d_w then
    let invPi := piIv20.invPos base20
    let lhs := (invPi.mul base20 ⟨0, G_hi⟩).mul base20 ((ScaledIv.ofInt base20 1).add (muIv.mul base20 dIv))
    decide (lhs.hi - lnd_w.lo - ln1d_w.lo ≤ ubTarget20)
  else false

private lemma checkPhiUpper20_sound {piIv20 : ScaledIv} {G_hi : Int} {mu_n mu_d d_n d_d : Nat}
    {lnd_w ln1d_w : ScaledIv}
    (hpi : piIv20.contains base20 Real.pi)
    (hG_nn : 0 ≤ bgwG ((mu_n : ℝ) / (mu_d : ℝ)))
    (hG_le : bgwG ((mu_n : ℝ) / (mu_d : ℝ)) ≤ scaledVal base20 G_hi)
    (hchk : checkPhiUpper20 piIv20 G_hi mu_n mu_d d_n d_d lnd_w ln1d_w = true) :
    bgwPhi ((mu_n : ℝ) / (mu_d : ℝ)) ((d_n : ℝ) / (d_d : ℝ)) ≤ c16aUB := by
  have hb : 0 < base20 := by unfold base20; positivity
  have hbr : (0 : ℝ) < (base20 : ℝ) := Nat.cast_pos.mpr hb
  unfold checkPhiUpper20 at hchk
  dsimp only at hchk
  split_ifs at hchk with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hchk
  rcases hcond with ⟨⟨⟨hmn, hmd, hdn, hdd, hGhi_nn, hpi_pos⟩, hlog1⟩, hlog2⟩
  set μ := (mu_n : ℝ) / (mu_d : ℝ)
  set δ := (d_n : ℝ) / (d_d : ℝ)
  have hmuIv : (ScaledIv.ofRat base20 (mu_n : Int) mu_d).contains base20 μ := by
    simpa [μ] using ScaledIv.ofRat_sound hb (mu_n : Int) hmd
  have hdIv : (ScaledIv.ofRat base20 (d_n : Int) d_d).contains base20 δ := by
    simpa [δ] using ScaledIv.ofRat_sound hb (d_n : Int) hdd
  have hlnd := checkLogIv_sound hb (by omega : 0 < 18) (rfl : (16 : Nat) = 2 ^ 4) hdIv hlog1
  have h1lnd := ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) hlnd
  have hln1d := checkLogIv_sound hb (by omega : 0 < 18) (rfl : (16 : Nat) = 2 ^ 4) h1lnd hlog2
  have hinvPi : (piIv20.invPos base20).contains base20 (1 / Real.pi) := by
    simpa [one_div] using ScaledIv.invPos_sound hb hpi_pos hpi
  have hGiv : (⟨0, G_hi⟩ : ScaledIv).contains base20 (bgwG μ) := ⟨by unfold scaledVal; simp [hG_nn], hG_le⟩
  have hlhs := ScaledIv.mul_sound hb (ScaledIv.mul_sound hb hinvPi hGiv)
    (ScaledIv.add_sound (by simpa using ScaledIv.ofInt_sound hb 1) (ScaledIv.mul_sound hb hmuIv hdIv))
  set lhsIv := ((piIv20.invPos base20).mul base20 ⟨0, G_hi⟩).mul base20
    ((ScaledIv.ofInt base20 1).add ((ScaledIv.ofRat base20 (mu_n : Int) mu_d).mul base20
      (ScaledIv.ofRat base20 (d_n : Int) d_d)))
  have hsc : scaledVal base20 (lhsIv.hi - lnd_w.lo - ln1d_w.lo) ≤ scaledVal base20 ubTarget20 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk) hbr.le
  unfold bgwPhi
  have h1 : (1 / Real.pi) * bgwG μ * (1 + μ * δ) ≤ scaledVal base20 lhsIv.hi := hlhs.2
  have h2 : scaledVal base20 lnd_w.lo ≤ Real.log δ := hlnd.1
  have h3 : scaledVal base20 ln1d_w.lo ≤ Real.log (1 + Real.log δ) := hln1d.1
  have hdiff : (1 / Real.pi) * bgwG μ * (1 + μ * δ) - Real.log δ - Real.log (1 + Real.log δ) ≤
      scaledVal base20 (lhsIv.hi - lnd_w.lo - ln1d_w.lo) := by
    unfold scaledVal at h1 h2 h3 ⊢; push_cast; rw [sub_div, sub_div]; linarith
  exact le_trans (le_trans hdiff hsc) scaled20_ub_le_c16aUB

def checkCoverStep (piIv20 : ScaledIv) (hz20 : List ScaledIv) (s : CoverStep) : Bool :=
  let gOpt : Option Int :=
    if s.useIntegral then
      evalGUpperIntegral base20 16 2 32 5 18 16 4 18 2000000000000 piIv20 s.mu_n s.mu_d s.a_w s.s_ws s.logTail_w
    else
      match evalGGdHurwitz base20 20 4 8 64 6 18 1 1 piIv20 hz20 s.mu_n s.mu_d s.a_w s.s_ws with
      | some (gIv, _) => some gIv.hi
      | none => none
  match gOpt with
  | none => false
  | some gHi =>
    decide (0 < s.dL_d ∧ 0 < s.dR_d ∧ s.dL_d ≤ s.dL_n ∧ s.dL_n * s.dR_d ≤ s.dR_n * s.dL_d) &&
    checkPhiUpper20 piIv20 gHi s.mu_n s.mu_d s.dL_n s.dL_d s.logL_w s.log1L_w &&
    checkPhiUpper20 piIv20 gHi s.mu_n s.mu_d s.dR_n s.dR_d s.logR_w s.log1R_w

theorem checkCoverStep_sound {piIv20 : ScaledIv} {hz20 : List ScaledIv} {s : CoverStep}
    (hpi : piIv20.contains base20 Real.pi)
    (hhz : ∀ j < hz20.length, (hz20.getD j ⟨0, 0⟩).contains base20
      ((20 : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) 20))
    (hchk : checkCoverStep piIv20 hz20 s = true) :
    ∀ δ ∈ Icc ((s.dL_n : ℝ) / (s.dL_d : ℝ)) ((s.dR_n : ℝ) / (s.dR_d : ℝ)),
      ∃ μ : ℝ, 0 < μ ∧ bgwPhi μ δ ≤ c16aUB := by
  have hb : 0 < base20 := by unfold base20; positivity
  unfold checkCoverStep at hchk
  -- Extract G_hi and soundness from whichever branch ran
  have hG_ex : ∃ gHi : Int,
      0 < (s.mu_n : ℝ) / (s.mu_d : ℝ) ∧
      bgwG ((s.mu_n : ℝ) / (s.mu_d : ℝ)) ≤ scaledVal base20 gHi ∧
      (0 < s.dL_d ∧ 0 < s.dR_d ∧ s.dL_d ≤ s.dL_n ∧ s.dL_n * s.dR_d ≤ s.dR_n * s.dL_d) ∧
      checkPhiUpper20 piIv20 gHi s.mu_n s.mu_d s.dL_n s.dL_d s.logL_w s.log1L_w = true ∧
      checkPhiUpper20 piIv20 gHi s.mu_n s.mu_d s.dR_n s.dR_d s.logR_w s.log1R_w = true := by
    cases hu : s.useIntegral with
    | true =>
      simp only [hu, ↓reduceIte] at hchk
      cases hg : evalGUpperIntegral base20 16 2 32 5 18 16 4 18 2000000000000 piIv20 s.mu_n s.mu_d s.a_w s.s_ws s.logTail_w with
      | none => rw [hg] at hchk; simp at hchk
      | some gHi =>
        rw [hg] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hsnd := evalGUpperIntegral_sound hb (by omega : 0 < 18) (rfl : (32 : Nat) = 2 ^ 5)
          (by omega : 0 < 18) (rfl : (16 : Nat) = 2 ^ 4) hpi hg
        exact ⟨gHi, hsnd.1, hsnd.2, hchk.1.1, hchk.1.2, hchk.2⟩
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hg : evalGGdHurwitz base20 20 4 8 64 6 18 1 1 piIv20 hz20 s.mu_n s.mu_d s.a_w s.s_ws with
      | none => rw [hg] at hchk; simp at hchk
      | some pair =>
        rcases pair with ⟨gIv, gdIv⟩
        rw [hg] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hsnd := evalGGdHurwitz_sound hb (by omega : 0 < 18) (rfl : (64 : Nat) = 2 ^ 6) hpi hhz hg
        exact ⟨gIv.hi, hsnd.1, hsnd.2.1.2, hchk.1.1, hchk.1.2, hchk.2⟩
  rcases hG_ex with ⟨gHi, hμ_pos, hG_le, ⟨hdLd, hdRd, hge1, _⟩, hL, hR⟩
  have hG_nn : 0 ≤ bgwG ((s.mu_n : ℝ) / (s.mu_d : ℝ)) := (bgwG_pos hμ_pos).le
  have hPhiL := checkPhiUpper20_sound hpi hG_nn hG_le hL
  have hPhiR := checkPhiUpper20_sound hpi hG_nn hG_le hR
  have h1 : (1 : ℝ) ≤ (s.dL_n : ℝ) / (s.dL_d : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hdLd)]; exact_mod_cast hge1
  intro δ hδ
  exact ⟨(s.mu_n : ℝ) / (s.mu_d : ℝ), hμ_pos, bgwPhi_le_of_endpoints h1 hPhiL hPhiR δ hδ⟩

def checkCoverChain (piIv20 : ScaledIv) (hz20 : List ScaledIv) :
    Nat → Nat → Nat → Nat → List CoverStep → Bool
  | _, _, _, _, [] => false
  | cur_n, cur_d, end_n, end_d, [s] =>
    decide (0 < cur_d ∧ 0 < s.dL_d ∧ 0 < s.dR_d ∧ 0 < end_d ∧
      cur_n * s.dL_d = s.dL_n * cur_d ∧ s.dR_n * end_d = end_n * s.dR_d) &&
    checkCoverStep piIv20 hz20 s
  | cur_n, cur_d, end_n, end_d, s :: s2 :: rest =>
    decide (0 < cur_d ∧ 0 < s.dL_d ∧ cur_n * s.dL_d = s.dL_n * cur_d) &&
    checkCoverStep piIv20 hz20 s &&
    checkCoverChain piIv20 hz20 s.dR_n s.dR_d end_n end_d (s2 :: rest)

private lemma nat_div_eq_of_cross {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) :
    (a : ℝ) / (b : ℝ) = (c : ℝ) / (d : ℝ) := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hd.ne')]
  exact_mod_cast h

theorem cover_ub_of_checkChain {piIv20 : ScaledIv} {hz20 : List ScaledIv}
    (hpi : piIv20.contains base20 Real.pi)
    (hhz : ∀ j < hz20.length, (hz20.getD j ⟨0, 0⟩).contains base20
      ((20 : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) 20)) :
    ∀ (cur_n cur_d end_n end_d : Nat) (steps : List CoverStep),
      checkCoverChain piIv20 hz20 cur_n cur_d end_n end_d steps = true →
      ∀ δ ∈ Icc ((cur_n : ℝ) / (cur_d : ℝ)) ((end_n : ℝ) / (end_d : ℝ)),
        ∃ μ : ℝ, 0 < μ ∧ bgwPhi μ δ ≤ c16aUB
  | _, _, _, _, [], hchk, _, _ => by simp [checkCoverChain] at hchk
  | cur_n, cur_d, end_n, end_d, [s], hchk, δ, hδ => by
    unfold checkCoverChain at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hcd, hLd, hRd, hed, h1, h2⟩, hstep⟩
    have hL : (cur_n : ℝ) / (cur_d : ℝ) = (s.dL_n : ℝ) / (s.dL_d : ℝ) := nat_div_eq_of_cross hcd hLd h1
    have hR : (s.dR_n : ℝ) / (s.dR_d : ℝ) = (end_n : ℝ) / (end_d : ℝ) := nat_div_eq_of_cross hRd hed h2
    exact checkCoverStep_sound hpi hhz hstep δ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  | cur_n, cur_d, end_n, end_d, s :: s2 :: rest, hchk, δ, hδ => by
    unfold checkCoverChain at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hcd, hLd, h1⟩, hstep⟩, htail⟩
    have hL : (cur_n : ℝ) / (cur_d : ℝ) = (s.dL_n : ℝ) / (s.dL_d : ℝ) := nat_div_eq_of_cross hcd hLd h1
    rcases le_total δ ((s.dR_n : ℝ) / (s.dR_d : ℝ)) with hle | hge
    · exact checkCoverStep_sound hpi hhz hstep δ ⟨by linarith [hδ.1], hle⟩
    · exact cover_ub_of_checkChain hpi hhz s.dR_n s.dR_d end_n end_d (s2 :: rest) htail δ ⟨hge, hδ.2⟩

end BrezisGallouetC16a
