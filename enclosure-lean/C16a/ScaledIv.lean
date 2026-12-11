module

public import Mathlib.Analysis.Real.Sqrt

/-!
# C16a.ScaledIv

Arbitrary-precision integer-scaled closed interval arithmetic (`ScaledIv = ⟨lo, hi⟩` at
scaling `base > 0`) using only `Int` arithmetic and `Nat.div` for kernel-verified enclosures.
-/

@[expose] public section

namespace BrezisGallouetC16a

/-- Closed interval `[lo / base, hi / base]` at positive integer scale `base`. -/
structure ScaledIv where
  lo : Int
  hi : Int
deriving Repr, DecidableEq

/-- Real interpretation `n / base`. -/
noncomputable def scaledVal (base : Nat) (n : Int) : ℝ :=
  (n : ℝ) / (base : ℝ)

/-- Containment predicate `x ∈ [iv.lo / base, iv.hi / base]`. -/
def ScaledIv.contains (base : Nat) (iv : ScaledIv) (x : ℝ) : Prop :=
  scaledVal base iv.lo ≤ x ∧ x ≤ scaledVal base iv.hi

/-- Floor division `⌊a / d⌋` toward `-∞` for `d > 0`. -/
def floorDivNat (a : Int) (d : Nat) : Int :=
  match a with
  | Int.ofNat m => Int.ofNat (m / d)
  | Int.negSucc m => Int.negSucc (m / d)

/-- Ceiling division `⌈a / d⌉ = -⌊(-a) / d⌋` toward `+∞` for `d > 0`. -/
def ceilDivNat (a : Int) (d : Nat) : Int :=
  -floorDivNat (-a) d

private lemma floorDivNat_mul_le (a : Int) {d : Nat} (hd : 0 < d) :
    floorDivNat a d * (d : Int) ≤ a := by
  cases a with
  | ofNat m =>
    simp only [floorDivNat, Int.ofNat_eq_natCast]
    exact_mod_cast Nat.div_mul_le_self m d
  | negSucc m =>
    simp only [floorDivNat, Int.negSucc_eq]
    have hdm : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have hmod : m % d < d := Nat.mod_lt m hd
    have hle : m + 1 ≤ (m / d + 1) * d := by nlinarith
    have hleZ : ((m + 1 : Nat) : Int) ≤ (((m / d + 1) * d : Nat) : Int) := by exact_mod_cast hle
    simp only [Int.natCast_add, Int.natCast_mul, Nat.cast_one] at hleZ
    linarith

lemma floorDivNat_le (a : Int) {d : Nat} (hd : 0 < d) :
    (floorDivNat a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdr]
  have hm := floorDivNat_mul_le a hd
  have hcast : ((floorDivNat a d * (d : Int) : Int) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hm
  simpa using hcast

lemma le_ceilDivNat (a : Int) {d : Nat} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (ceilDivNat a d : ℝ) := by
  unfold ceilDivNat
  have hfl := floorDivNat_le (-a) hd
  push_cast at hfl ⊢
  rw [neg_div] at hfl
  linarith

def ScaledIv.point (n : Int) : ScaledIv := ⟨n, n⟩

def ScaledIv.ofRat (base : Nat) (p : Int) (q : Nat) : ScaledIv :=
  let scaled := p * Int.ofNat base
  ⟨floorDivNat scaled q, ceilDivNat scaled q⟩

def ScaledIv.ofInt (base : Nat) (k : Int) : ScaledIv :=
  let v := k * Int.ofNat base
  ⟨v, v⟩

def ScaledIv.neg (a : ScaledIv) : ScaledIv := ⟨-a.hi, -a.lo⟩
def ScaledIv.add (a b : ScaledIv) : ScaledIv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def ScaledIv.sub (a b : ScaledIv) : ScaledIv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def ScaledIv.widen (a : ScaledIv) (eps : Int) : ScaledIv := ⟨a.lo - eps, a.hi + eps⟩

def ScaledIv.divNat (a : ScaledIv) (d : Nat) : ScaledIv :=
  ⟨floorDivNat a.lo d, ceilDivNat a.hi d⟩

def ScaledIv.mul (base : Nat) (a b : ScaledIv) : ScaledIv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨floorDivNat mn base, ceilDivNat mx base⟩

def ScaledIv.sqr (base : Nat) (a : ScaledIv) : ScaledIv :=
  let p1 := a.lo * a.lo
  let p2 := a.hi * a.hi
  let lo_sq := if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min p1 p2
  let hi_sq := max p1 p2
  ⟨floorDivNat lo_sq base, ceilDivNat hi_sq base⟩

def ScaledIv.pow2m (base : Nat) : Nat → ScaledIv → ScaledIv
  | 0, a => a
  | m + 1, a => ScaledIv.pow2m base m (a.sqr base)

def ScaledIv.invPos (base : Nat) (a : ScaledIv) : ScaledIv :=
  let num : Nat := base * base
  let hiN : Nat := a.hi.toNat
  let loN : Nat := a.lo.toNat
  ⟨Int.ofNat (num / hiN), Int.ofNat ((num + loN - 1) / loN)⟩

def ScaledIv.checkInvPos (base : Nat) (x y : ScaledIv) : Bool :=
  decide (0 < x.lo ∧ x.lo ≤ x.hi ∧ 0 < y.lo ∧
    y.lo * x.hi ≤ (base : Int) * (base : Int) ∧
    (base : Int) * (base : Int) ≤ y.hi * x.lo)

def ScaledIv.checkSqrtNonneg (base : Nat) (x y : ScaledIv) : Bool :=
  decide (0 ≤ x.lo ∧ 0 ≤ y.lo ∧ y.lo ≤ y.hi ∧
    y.lo * y.lo ≤ x.lo * (base : Int) ∧
    x.hi * (base : Int) ≤ y.hi * y.hi)

theorem ScaledIv.point_sound (base : Nat) (n : Int) :
    (ScaledIv.point n).contains base (scaledVal base n) :=
  ⟨le_refl _, le_refl _⟩

theorem ScaledIv.ofInt_sound {base : Nat} (hb : 0 < base) (k : Int) :
    (ScaledIv.ofInt base k).contains base (k : ℝ) := by
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  unfold ScaledIv.contains ScaledIv.ofInt scaledVal
  simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
  have heq : (k : ℝ) * (base : ℝ) / (base : ℝ) = (k : ℝ) := mul_div_cancel_right₀ _ hbr.ne'
  rw [heq]; exact ⟨le_refl _, le_refl _⟩

theorem ScaledIv.ofRat_sound {base : Nat} (hb : 0 < base) (p : Int) {q : Nat} (hq : 0 < q) :
    (ScaledIv.ofRat base p q).contains base ((p : ℝ) / (q : ℝ)) := by
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hfl := floorDivNat_le (p * Int.ofNat base) hq
  have hce := le_ceilDivNat (p * Int.ofNat base) hq
  have heq : ((p * Int.ofNat base : Int) : ℝ) / (q : ℝ) / (base : ℝ) = (p : ℝ) / (q : ℝ) := by
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
    field_simp
  constructor
  · unfold ScaledIv.ofRat scaledVal
    calc (floorDivNat (p * Int.ofNat base) q : ℝ) / (base : ℝ)
        ≤ (((p * Int.ofNat base : Int) : ℝ) / (q : ℝ)) / (base : ℝ) :=
          div_le_div_of_nonneg_right hfl hbr.le
      _ = (p : ℝ) / (q : ℝ) := heq
  · unfold ScaledIv.ofRat scaledVal
    calc (p : ℝ) / (q : ℝ)
        = (((p * Int.ofNat base : Int) : ℝ) / (q : ℝ)) / (base : ℝ) := heq.symm
      _ ≤ (ceilDivNat (p * Int.ofNat base) q : ℝ) / (base : ℝ) :=
          div_le_div_of_nonneg_right hce hbr.le

theorem ScaledIv.neg_sound {base : Nat} {a : ScaledIv} {x : ℝ} (hx : a.contains base x) :
    a.neg.contains base (-x) := by
  rcases hx with ⟨hlo, hhi⟩
  constructor <;> unfold ScaledIv.neg scaledVal at * <;> push_cast <;> rw [neg_div] <;> linarith

theorem ScaledIv.add_sound {base : Nat} {a b : ScaledIv} {x y : ℝ}
    (hx : a.contains base x) (hy : b.contains base y) :
    (a.add b).contains base (x + y) := by
  rcases hx with ⟨h1, h2⟩; rcases hy with ⟨h3, h4⟩
  unfold ScaledIv.contains ScaledIv.add scaledVal at *
  push_cast; constructor <;> rw [add_div] <;> linarith

theorem ScaledIv.sub_sound {base : Nat} {a b : ScaledIv} {x y : ℝ}
    (hx : a.contains base x) (hy : b.contains base y) :
    (a.sub b).contains base (x - y) := by
  rcases hx with ⟨h1, h2⟩; rcases hy with ⟨h3, h4⟩
  unfold ScaledIv.contains ScaledIv.sub scaledVal at *
  push_cast; constructor <;> rw [sub_div] <;> linarith

theorem ScaledIv.divNat_sound {base : Nat} (hb : 0 < base) {a : ScaledIv} {x : ℝ}
    {d : Nat} (hd : 0 < d) (hx : a.contains base x) :
    (a.divNat d).contains base (x / (d : ℝ)) := by
  rcases hx with ⟨hlo, hhi⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold ScaledIv.contains ScaledIv.divNat scaledVal at *
  constructor
  · calc (floorDivNat a.lo d : ℝ) / (base : ℝ)
        ≤ ((a.lo : ℝ) / (d : ℝ)) / (base : ℝ) :=
          div_le_div_of_nonneg_right (floorDivNat_le a.lo hd) hbr.le
      _ = ((a.lo : ℝ) / (base : ℝ)) / (d : ℝ) := by ring
      _ ≤ x / (d : ℝ) := div_le_div_of_nonneg_right hlo hdr.le
  · calc x / (d : ℝ)
        ≤ ((a.hi : ℝ) / (base : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right hhi hdr.le
      _ = ((a.hi : ℝ) / (d : ℝ)) / (base : ℝ) := by ring
      _ ≤ (ceilDivNat a.hi d : ℝ) / (base : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat a.hi hd) hbr.le

theorem ScaledIv.widen_sound {base : Nat} {a : ScaledIv} {x e : ℝ}
    {eps : Int} (hx : a.contains base x) (he : |e| ≤ scaledVal base eps) :
    (a.widen eps).contains base (x + e) := by
  rcases hx with ⟨h1, h2⟩
  have habs := abs_le.mp he
  unfold ScaledIv.contains ScaledIv.widen scaledVal at *
  push_cast; constructor <;> [rw [sub_div]; rw [add_div]] <;> linarith

private lemma real_mul_bounds {a₁ a₂ b₁ b₂ x y : ℝ}
    (hax : a₁ ≤ x) (hxa : x ≤ a₂) (hby : b₁ ≤ y) (hyb : y ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ x * y ∧
    x * y ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  have hx_lin : min (a₁ * y) (a₂ * y) ≤ x * y ∧ x * y ≤ max (a₁ * y) (a₂ * y) := by
    by_cases hy : 0 ≤ y
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hax hy),
             le_trans (mul_le_mul_of_nonneg_right hxa hy) (le_max_right _ _)⟩
    · have hy' : y ≤ 0 := le_of_not_ge hy
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hxa hy'),
             le_trans (mul_le_mul_of_nonpos_right hax hy') (le_max_left _ _)⟩
  have h1 : min (a₁ * b₁) (a₁ * b₂) ≤ a₁ * y ∧ a₁ * y ≤ max (a₁ * b₁) (a₁ * b₂) := by
    by_cases ha : 0 ≤ a₁
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hby ha),
             le_trans (mul_le_mul_of_nonneg_left hyb ha) (le_max_right _ _)⟩
    · have ha' : a₁ ≤ 0 := le_of_not_ge ha
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyb ha'),
             le_trans (mul_le_mul_of_nonpos_left hby ha') (le_max_left _ _)⟩
  have h2 : min (a₂ * b₁) (a₂ * b₂) ≤ a₂ * y ∧ a₂ * y ≤ max (a₂ * b₁) (a₂ * b₂) := by
    by_cases ha : 0 ≤ a₂
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hby ha),
             le_trans (mul_le_mul_of_nonneg_left hyb ha) (le_max_right _ _)⟩
    · have ha' : a₂ ≤ 0 := le_of_not_ge ha
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyb ha'),
             le_trans (mul_le_mul_of_nonpos_left hby ha') (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min h1.1 h2.1) hx_lin.1, le_trans hx_lin.2 (max_le_max h1.2 h2.2)⟩

private lemma min_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

private lemma max_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

theorem ScaledIv.mul_sound {base : Nat} (hb : 0 < base) {a b : ScaledIv} {x y : ℝ}
    (hx : a.contains base x) (hy : b.contains base y) :
    (a.mul base b).contains base (x * y) := by
  rcases hx with ⟨hax, hxa⟩; rcases hy with ⟨hby, hyb⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hb2 : (0 : ℝ) < (base : ℝ) * (base : ℝ) := mul_pos hbr hbr
  have hmb := real_mul_bounds hax hxa hby hyb
  have hmul : ∀ (u v : Int),
      scaledVal base u * scaledVal base v = ((u * v : Int) : ℝ) / ((base : ℝ) * (base : ℝ)) := by
    intro u v; unfold scaledVal; push_cast; ring
  simp only [hmul] at hmb
  set p1 := a.lo * b.lo; set p2 := a.lo * b.hi; set p3 := a.hi * b.lo; set p4 := a.hi * b.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hmn : (mn : ℝ) / ((base : ℝ) * (base : ℝ)) ≤ x * y := by
    have : (mn : ℝ) / ((base : ℝ) * (base : ℝ)) =
        min (min ((p1 : ℝ) / ((base : ℝ) * (base : ℝ))) ((p2 : ℝ) / ((base : ℝ) * (base : ℝ))))
            (min ((p3 : ℝ) / ((base : ℝ) * (base : ℝ))) ((p4 : ℝ) / ((base : ℝ) * (base : ℝ)))) := by
      simp only [mn, Int.cast_min, min_div_nonneg hb2.le]
    rw [this]; exact hmb.1
  have hmx : x * y ≤ (mx : ℝ) / ((base : ℝ) * (base : ℝ)) := by
    have : (mx : ℝ) / ((base : ℝ) * (base : ℝ)) =
        max (max ((p1 : ℝ) / ((base : ℝ) * (base : ℝ))) ((p2 : ℝ) / ((base : ℝ) * (base : ℝ))))
            (max ((p3 : ℝ) / ((base : ℝ) * (base : ℝ))) ((p4 : ℝ) / ((base : ℝ) * (base : ℝ)))) := by
      simp only [mx, Int.cast_max, max_div_nonneg hb2.le]
    rw [this]; exact hmb.2
  unfold ScaledIv.contains ScaledIv.mul scaledVal
  constructor
  · calc (floorDivNat mn base : ℝ) / (base : ℝ)
        ≤ ((mn : ℝ) / (base : ℝ)) / (base : ℝ) := div_le_div_of_nonneg_right (floorDivNat_le mn hb) hbr.le
      _ = (mn : ℝ) / ((base : ℝ) * (base : ℝ)) := by ring
      _ ≤ x * y := hmn
  · calc x * y
        ≤ (mx : ℝ) / ((base : ℝ) * (base : ℝ)) := hmx
      _ = ((mx : ℝ) / (base : ℝ)) / (base : ℝ) := by ring
      _ ≤ (ceilDivNat mx base : ℝ) / (base : ℝ) := div_le_div_of_nonneg_right (le_ceilDivNat mx hb) hbr.le

theorem ScaledIv.sqr_sound {base : Nat} (hb : 0 < base) {a : ScaledIv} {x : ℝ}
    (hx : a.contains base x) :
    (a.sqr base).contains base (x * x) := by
  rcases hx with ⟨hlo, hhi⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hb2 : (0 : ℝ) < (base : ℝ) * (base : ℝ) := mul_pos hbr hbr
  have hsq : ∀ u : Int,
      scaledVal base u * scaledVal base u = ((u * u : Int) : ℝ) / ((base : ℝ) * (base : ℝ)) := by
    intro u; unfold scaledVal; push_cast; ring
  have hhi_b : x * x ≤ ((max (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) / ((base : ℝ) * (base : ℝ)) := by
    have h1 : x * x ≤ max (scaledVal base a.lo * scaledVal base a.lo) (scaledVal base a.hi * scaledVal base a.hi) := by
      by_cases h0 : 0 ≤ x
      · exact le_trans (mul_le_mul hhi hhi h0 (le_trans h0 hhi)) (le_max_right _ _)
      · have hx0 : x ≤ 0 := le_of_not_ge h0
        have hlo0 : scaledVal base a.lo ≤ 0 := le_trans hlo hx0
        exact le_trans (by nlinarith) (le_max_left _ _)
    rw [hsq, hsq] at h1
    rw [Int.cast_max, max_div_nonneg hb2.le]; exact h1
  set lo_sq : Int := if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min (a.lo * a.lo) (a.hi * a.hi)
  have hlo_b : (lo_sq : ℝ) / ((base : ℝ) * (base : ℝ)) ≤ x * x := by
    dsimp only [lo_sq]
    split_ifs with hstr
    · simp; exact mul_self_nonneg x
    · have hcase : 0 < a.lo ∨ a.hi < 0 := by omega
      have h1 : min (scaledVal base a.lo * scaledVal base a.lo) (scaledVal base a.hi * scaledVal base a.hi) ≤ x * x := by
        rcases hcase with hp | hn
        · have hlp : (0 : ℝ) ≤ scaledVal base a.lo := by unfold scaledVal; positivity
          exact le_trans (min_le_left _ _) (mul_le_mul hlo hlo hlp (le_trans hlp hlo))
        · have hhn : scaledVal base a.hi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn.le) hbr.le
          exact le_trans (min_le_right _ _) (by nlinarith)
      rw [hsq, hsq] at h1
      rw [Int.cast_min, min_div_nonneg hb2.le]
      exact h1
  unfold ScaledIv.contains ScaledIv.sqr scaledVal
  constructor
  · calc (floorDivNat lo_sq base : ℝ) / (base : ℝ)
        ≤ ((lo_sq : ℝ) / (base : ℝ)) / (base : ℝ) :=
          div_le_div_of_nonneg_right (floorDivNat_le lo_sq hb) hbr.le
      _ = (lo_sq : ℝ) / ((base : ℝ) * (base : ℝ)) := by ring
      _ ≤ x * x := hlo_b
  · calc x * x
        ≤ ((max (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) / ((base : ℝ) * (base : ℝ)) := hhi_b
      _ = (((max (a.lo * a.lo) (a.hi * a.hi) : Int) : ℝ) / (base : ℝ)) / (base : ℝ) := by ring
      _ ≤ (ceilDivNat _ base : ℝ) / (base : ℝ) := div_le_div_of_nonneg_right (le_ceilDivNat _ hb) hbr.le

theorem ScaledIv.pow2m_sound {base : Nat} (hb : 0 < base) :
    ∀ (m : Nat) {a : ScaledIv} {x : ℝ}, a.contains base x →
      (a.pow2m base m).contains base (x ^ (2 ^ m))
  | 0, _, _, hx => by simpa [ScaledIv.pow2m] using hx
  | m + 1, a, x, hx => by
    have hsq : (a.sqr base).contains base (x * x) := ScaledIv.sqr_sound hb hx
    have hrec := ScaledIv.pow2m_sound hb m hsq
    have hpow : (x * x) ^ (2 ^ m) = x ^ (2 ^ (m + 1)) := by
      rw [← sq, ← pow_mul, pow_succ, mul_comm (2 ^ m) 2]
    simpa [ScaledIv.pow2m, hpow] using hrec

theorem ScaledIv.invPos_sound {base : Nat} (hb : 0 < base) {a : ScaledIv} {x : ℝ}
    (hpos : 0 < a.lo) (hx : a.contains base x) :
    (a.invPos base).contains base (x⁻¹) := by
  rcases hx with ⟨hlo, hhi⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hlo_r : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hlo_val : 0 < scaledVal base a.lo := div_pos hlo_r hbr
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_val hlo
  have hle_lh : a.lo ≤ a.hi := by
    have : scaledVal base a.lo ≤ scaledVal base a.hi := le_trans hlo hhi
    unfold scaledVal at this
    exact_mod_cast (div_le_div_iff_of_pos_right hbr).mp this
  have hhi_pos : 0 < a.hi := lt_of_lt_of_le hpos hle_lh
  have hloN_eq : (a.lo.toNat : Int) = a.lo := Int.toNat_of_nonneg hpos.le
  have hhiN_eq : (a.hi.toNat : Int) = a.hi := Int.toNat_of_nonneg hhi_pos.le
  have hloN_pos : 0 < a.lo.toNat := by omega
  constructor
  · unfold ScaledIv.invPos scaledVal
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have hdiv_le := Nat.div_mul_le_self (base * base) a.hi.toNat
    have hdiv_r : ((base * base / a.hi.toNat : Nat) : ℝ) * (a.hi : ℝ) ≤ (base : ℝ) * (base : ℝ) := by
      have hc : ((base * base / a.hi.toNat : Nat) : ℝ) * (a.hi.toNat : ℝ) ≤ ((base * base : Nat) : ℝ) := by exact_mod_cast hdiv_le
      have hh : (a.hi.toNat : ℝ) = (a.hi : ℝ) := by exact_mod_cast hhiN_eq
      rw [hh] at hc; simpa using hc
    have hhi_r : (0 : ℝ) < (a.hi : ℝ) := by exact_mod_cast hhi_pos
    have hs1 : ((base * base / a.hi.toNat : Nat) : ℝ) / (base : ℝ) ≤ (scaledVal base a.hi)⁻¹ := by
      unfold scaledVal; rw [inv_div, div_le_div_iff₀ hbr hhi_r]; exact hdiv_r
    exact le_trans hs1 (inv_anti₀ hx_pos hhi)
  · unfold ScaledIv.invPos scaledVal
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have hdiv_ge : base * base ≤ ((base * base + a.lo.toNat - 1) / a.lo.toNat) * a.lo.toNat := by
      set d := a.lo.toNat; set num := base * base
      have hdm := Nat.div_add_mod (num + d - 1) d
      have hr := Nat.mod_lt (num + d - 1) hloN_pos
      have hcomm := Nat.mul_comm d ((num + d - 1) / d)
      omega
    have hdiv_r : (base : ℝ) * (base : ℝ) ≤ (((base * base + a.lo.toNat - 1) / a.lo.toNat : Nat) : ℝ) * (a.lo : ℝ) := by
      have hc : ((base * base : Nat) : ℝ) ≤ (((base * base + a.lo.toNat - 1) / a.lo.toNat : Nat) : ℝ) * (a.lo.toNat : ℝ) := by exact_mod_cast hdiv_ge
      have hl : (a.lo.toNat : ℝ) = (a.lo : ℝ) := by exact_mod_cast hloN_eq
      rw [hl] at hc; simpa using hc
    have hs2 : (scaledVal base a.lo)⁻¹ ≤ (((base * base + a.lo.toNat - 1) / a.lo.toNat : Nat) : ℝ) / (base : ℝ) := by
      unfold scaledVal; rw [inv_div, div_le_div_iff₀ hlo_r hbr]; linarith
    exact le_trans (inv_anti₀ hlo_val hlo) hs2

theorem ScaledIv.checkInvPos_sound {base : Nat} (hb : 0 < base) {x y : ScaledIv} {v : ℝ}
    (hv : x.contains base v) (hc : ScaledIv.checkInvPos base x y = true) :
    y.contains base (v⁻¹) := by
  simp only [ScaledIv.checkInvPos, decide_eq_true_eq] at hc
  rcases hc with ⟨hxpos, hxle, _hypos, hlo_m, hhi_m⟩
  rcases hv with ⟨hlo, hhi⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hxl_r : (0 : ℝ) < (x.lo : ℝ) := by exact_mod_cast hxpos
  have hxh_r : (0 : ℝ) < (x.hi : ℝ) := by exact_mod_cast (lt_of_lt_of_le hxpos hxle)
  have hxv : 0 < v := lt_of_lt_of_le (div_pos hxl_r hbr) hlo
  constructor
  · have h1 : scaledVal base y.lo ≤ (scaledVal base x.hi)⁻¹ := by
      unfold scaledVal; rw [inv_div, div_le_div_iff₀ hbr hxh_r]
      exact_mod_cast hlo_m
    exact le_trans h1 (inv_anti₀ hxv hhi)
  · have h2 : (scaledVal base x.lo)⁻¹ ≤ scaledVal base y.hi := by
      unfold scaledVal; rw [inv_div, div_le_div_iff₀ hxl_r hbr]
      exact_mod_cast hhi_m
    exact le_trans (inv_anti₀ (div_pos hxl_r hbr) hlo) h2

theorem ScaledIv.checkSqrtNonneg_sound {base : Nat} (hb : 0 < base) {x y : ScaledIv} {v : ℝ}
    (hv : x.contains base v) (hc : ScaledIv.checkSqrtNonneg base x y = true) :
    y.contains base (Real.sqrt v) := by
  simp only [ScaledIv.checkSqrtNonneg, decide_eq_true_eq] at hc
  rcases hc with ⟨hxnn, hynn, hyle, hlo_sq, hhi_sq⟩
  rcases hv with ⟨hlo, hhi⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hylo_nn : (0 : ℝ) ≤ scaledVal base y.lo := div_nonneg (by exact_mod_cast hynn) hbr.le
  have hyhi_nn : (0 : ℝ) ≤ scaledVal base y.hi := div_nonneg (by exact_mod_cast (le_trans hynn hyle)) hbr.le
  have hv_nn : (0 : ℝ) ≤ v := le_trans (div_nonneg (by exact_mod_cast hxnn) hbr.le) hlo
  constructor
  · rw [Real.le_sqrt hylo_nn hv_nn]
    have hstep : (scaledVal base y.lo) ^ 2 ≤ scaledVal base x.lo := by
      unfold scaledVal; rw [div_pow, div_le_div_iff₀ (by positivity) hbr]
      have hcast : (y.lo : ℝ) * (y.lo : ℝ) ≤ (x.lo : ℝ) * (base : ℝ) := by exact_mod_cast hlo_sq
      nlinarith
    exact le_trans hstep hlo
  · rw [Real.sqrt_le_left hyhi_nn]
    have hstep : scaledVal base x.hi ≤ (scaledVal base y.hi) ^ 2 := by
      unfold scaledVal; rw [div_pow, div_le_div_iff₀ hbr (by positivity)]
      have hcast : (x.hi : ℝ) * (base : ℝ) ≤ (y.hi : ℝ) * (y.hi : ℝ) := by exact_mod_cast hhi_sq
      nlinarith
    exact le_trans hhi hstep

end BrezisGallouetC16a
