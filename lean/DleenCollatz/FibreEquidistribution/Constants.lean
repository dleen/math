import Mathlib

/-!
# Paper 24: exact exponents and the two-block feasibility threshold

All constants use natural logarithms. Decimal certificates below are obtained
from Mathlib's proved logarithm series, using rational kernel arithmetic.
-/

namespace Collatz.FibreEquidistribution

noncomputable section

open Real Finset

def L₃ : ℝ := log 3 / log 2
def κ : ℝ := 1 - L₃ / 2
def θ : ℝ := κ / (1 + κ)
def a : ℝ := 1 / L₃ - 1 / 2
def bStar : ℝ := a ^ 2 / (2 * a + 1 / 2)
def ρStar : ℝ := bStar * L₃ / (1 + bStar * L₃)
def rStar : ℝ := bStar / (1 + bStar)
def Δ : ℝ := rStar * (L₃ - 1)
def δCritical : ℝ := bStar * ((3 / 4) * L₃ - 1) / (3 / 4 + bStar)
def countExponent : ℝ := 1 / (1 + bStar)

/-- A rational certificate for log 2 with much more precision than needed. -/
theorem log_two_bounds :
    0.693147180559945309417232121458 < log 2 ∧
      log 2 < 0.693147180559945309417232121459 := by
  have hl := sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 40
  have hu := log_div_le_sum_range_add (x := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) 40
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

/-- A rational certificate for log 3. -/
theorem log_three_bounds :
    1.098612288668109691395245236922 < log 3 ∧
      log 3 < 1.098612288668109691395245236923 := by
  have hl := sum_range_le_log_div (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 60
  have hu := log_div_le_sum_range_add (x := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) 60
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem L₃_bounds :
    1.58496250072115618145373894394 < L₃ ∧
      L₃ < 1.58496250072115618145373894395 := by
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have hp : 0 < log 2 := log_pos (by norm_num)
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith only [h2.2, h3.1]
  · apply (div_lt_iff₀ hp).mpr
    nlinarith only [h2.1, h3.2]

theorem L₃_pos : 0 < L₃ := lt_trans (by norm_num) L₃_bounds.1

theorem L₃_gt_one : 1 < L₃ := lt_trans (by norm_num) L₃_bounds.1

theorem L₃_lt_two : L₃ < 2 := lt_trans L₃_bounds.2 (by norm_num)

theorem κ_pos : 0 < κ := by unfold κ; linarith [L₃_lt_two]

theorem a_pos : 0 < a := by
  unfold a
  have : (1 / 2 : ℝ) < 1 / L₃ := (lt_div_iff₀ L₃_pos).mpr (by linarith [L₃_lt_two])
  linarith

theorem a_lt_one : a < 1 := by
  unfold a
  have : 1 / L₃ < (1 : ℝ) := (div_lt_one L₃_pos).mpr L₃_gt_one
  linarith

theorem bStar_pos : 0 < bStar := by
  unfold bStar
  exact div_pos (sq_pos_of_pos a_pos) (by linarith [a_pos])

theorem bStar_lt_a : bStar < a := by
  unfold bStar
  apply (div_lt_iff₀ (by linarith [a_pos] : 0 < 2 * a + 1 / 2)).mpr
  nlinarith [a_pos, sq_nonneg a]

theorem θ_pos : 0 < θ := div_pos κ_pos (by linarith [κ_pos])
theorem ρStar_pos : 0 < ρStar := by
  unfold ρStar
  exact div_pos (mul_pos bStar_pos L₃_pos) (by nlinarith [bStar_pos, L₃_pos])

theorem exponent_balance : κ * (1 - θ) = θ := by
  unfold θ
  field_simp [ne_of_gt (by linarith [κ_pos] : 0 < 1 + κ)]
  ring

/-- Balancing the two sieve scales gives exactly the paper's theta. -/
theorem prime_scale_iff {r : ℝ} : r < κ * (1 - r) ↔ r < θ := by
  unfold θ
  rw [lt_div_iff₀ (by linarith [κ_pos] : 0 < 1 + κ)]
  constructor <;> intro h <;> nlinarith only [h]

/-- The strict ternary source range is precisely the interval allowing depth t. -/
theorem ternary_scale_iff {ρ : ℝ} :
    ρ / (L₃ * bStar) < 1 - ρ ↔ ρ < ρStar := by
  have hp : 0 < L₃ * bStar := mul_pos L₃_pos bStar_pos
  unfold ρStar
  rw [div_lt_iff₀ hp, lt_div_iff₀ (by nlinarith : 0 < 1 + bStar * L₃)]
  constructor <;> intro h <;> nlinarith only [h]

theorem exists_ternary_depth {ρ : ℝ} (hρ : ρ < ρStar) :
    ∃ t : ℝ, ρ / (L₃ * bStar) < t ∧ t < 1 - ρ :=
  exists_between (ternary_scale_iff.mpr hρ)

/-- The endpoint core proportions. -/
def coreX : ℝ := a / (2 * a + 1 / 2)
def coreY : ℝ := 1 - coreX

theorem core_identities : a * coreX = bStar ∧ a * coreY = bStar + coreX / 2 := by
  have hd : 2 * a + 1 / 2 ≠ 0 := ne_of_gt (by linarith [a_pos])
  have hx : coreX * (2 * a + 1 / 2) = a := div_mul_cancel₀ a hd
  have hb : a * coreX = bStar := by unfold coreX bStar; ring
  refine ⟨hb, ?_⟩
  unfold coreY
  nlinarith only [hx,hb]

/-- The exact threshold for two movable independent cores, equation (room). -/
theorem two_block_room_iff {b : ℝ} :
    (∃ x y : ℝ, x + y < 1 ∧ b < a * x ∧ b + x / 2 < a * y) ↔ b < bStar := by
  have ha := a_pos
  have hd : 0 < 2 * a + 1 / 2 := by linarith
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    unfold bStar
    apply (lt_div_iff₀ hd).mpr
    have h₁ := mul_lt_mul_of_pos_left hx (by linarith : 0 < a + 1 / 2)
    have h₂ := mul_lt_mul_of_pos_left hy ha
    have h₃ := mul_lt_mul_of_pos_left hxy (sq_pos_of_pos ha)
    nlinarith only [h₁,h₂,h₃]
  · intro hb
    refine ⟨coreX, coreY - (bStar - b) / (2 * a), ?_, ?_, ?_⟩
    · have he : 0 < (bStar - b) / (2 * a) := div_pos (sub_pos.mpr hb) (by linarith)
      unfold coreY
      linarith
    · rwa [core_identities.1]
    · have he : a * ((bStar - b) / (2 * a)) = (bStar - b) / 2 := by field_simp
      nlinarith [core_identities.2]

theorem endpoint_count_identity : 1 - rStar = countExponent := by
  unfold rStar countExponent
  field_simp [ne_of_gt (by linarith [bStar_pos] : 0 < 1 + bStar)]
  ring

theorem endpoint_excursion_identity : rStar * (log 3 - log 2) = Δ * log 2 := by
  unfold Δ L₃
  field_simp

/-- Exactly the admissibility condition for the early tilted crossing count. -/
theorem early_cap_iff {δ : ℝ} :
    (3 / 4 : ℝ) * (δ / ((3 / 4) * L₃ - 1)) ≤
      bStar * (1 - δ / ((3 / 4) * L₃ - 1)) ↔ δ ≤ δCritical := by
  have hv : 0 < (3 / 4 : ℝ) * L₃ - 1 := by linarith [L₃_bounds.1]
  have hd : 0 < (3 / 4 : ℝ) + bStar := by linarith [bStar_pos]
  unfold δCritical
  rw [le_div_iff₀ hd]
  generalize (3 / 4 : ℝ) * L₃ - 1 = v at *
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h hv.le
    have he : δ / v * v = δ := div_mul_cancel₀ δ hv.ne'
    have he' : bStar * (δ / v) * v = bStar * δ := by rw [mul_assoc, he]
    nlinarith only [hm, he, he']
  · intro h
    apply (mul_le_mul_iff_right₀ hv).mp
    have he : δ / v * v = δ := div_mul_cancel₀ δ hv.ne'
    have he' : bStar * (δ / v) * v = bStar * δ := by rw [mul_assoc, he]
    nlinarith only [h, he, he']

/-- Monotonicity needed for exact rational interval certificates. -/
theorem square_ratio_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x ^ 2 / (2 * x + 1 / 2) < y ^ 2 / (2 * y + 1 / 2) := by
  have hy : 0 < y := hx.trans hxy
  apply (div_lt_div_iff₀ (by linarith : 0 < 2*x+1/2)
    (by linarith : 0 < 2*y+1/2)).mpr
  have hp := mul_pos (sub_pos.mpr hxy)
    (show 0 < 2*x*y+(x+y)/2 by positivity)
  nlinarith only [hp]

theorem fraction_strictMono {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x < y) :
    x / (c + x) < y / (c + y) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < c+x) (by linarith : 0 < c+y)).mpr
  nlinarith [mul_pos hc (sub_pos.mpr hxy)]

theorem positive_mul_bounds {x y xl xu yl yu : ℝ}
    (hx : xl < x ∧ x < xu) (hy : yl < y ∧ y < yu) (hxl : 0 ≤ xl) (hyl : 0 ≤ yl) :
    xl * yl < x * y ∧ x * y < xu * yu := by
  have hp : 0 < y := lt_of_le_of_lt hyl hy.1
  have hxp : 0 < xu := lt_trans (lt_of_le_of_lt hxl hx.1) hx.2
  constructor
  · exact (mul_le_mul_of_nonneg_left hy.1.le hxl).trans_lt
      (mul_lt_mul_of_pos_right hx.1 hp)
  · exact (mul_lt_mul_of_pos_right hx.2 hp).trans
      (mul_lt_mul_of_pos_left hy.2 hxp)

theorem a_bounds :
    0.13092975357145743709952711433 < a ∧ a < 0.13092975357145743709952711435 := by
  unfold a
  constructor
  · have h := (lt_div_iff₀ L₃_pos).mpr
      (show (0.13092975357145743709952711433 + 1/2) * L₃ < 1 by
        nlinarith only [L₃_bounds.2])
    linarith
  · have h := (div_lt_iff₀ L₃_pos).mpr
      (show 1 < (0.13092975357145743709952711435 + 1/2) * L₃ by
        nlinarith only [L₃_bounds.1])
    linarith

theorem bStar_bounds :
    0.02250099947504736460044261947 < bStar ∧
      bStar < 0.02250099947504736460044261949 := by
  have hl := square_ratio_strictMono (by norm_num) a_bounds.1
  have hu := square_ratio_strictMono a_pos a_bounds.2
  change _ < bStar at hl
  change bStar < _ at hu
  constructor
  · exact lt_trans (by norm_num) hl
  · exact lt_trans hu (by norm_num)

theorem rStar_bounds :
    0.02200584594694713396318359181 < rStar ∧
      rStar < 0.02200584594694713396318359184 := by
  have hl := fraction_strictMono (c := 1) (by norm_num) (by norm_num) bStar_bounds.1
  have hu := fraction_strictMono (c := 1) (by norm_num) bStar_pos.le bStar_bounds.2
  change _ < rStar at hl
  change rStar < _ at hu
  constructor
  · exact lt_trans (by norm_num) hl
  · exact lt_trans hu (by norm_num)

/-- The paper's prime-modulus exponent, certified to 20 decimal places. -/
theorem θ_bounds : 0.17185550924272541579 < θ ∧ θ < 0.17185550924272541580 := by
  have hk : 0.20751874963942190927313052802 < κ ∧
      κ < 0.20751874963942190927313052804 := by
    unfold κ
    constructor <;> linarith [L₃_bounds.1,L₃_bounds.2]
  have hl := fraction_strictMono (c := 1) (by norm_num) (by norm_num) hk.1
  have hu := fraction_strictMono (c := 1) (by norm_num) κ_pos.le hk.2
  change _ < θ at hl
  change θ < _ at hu
  constructor
  · exact lt_trans (by norm_num) hl
  · exact lt_trans hu (by norm_num)

/-- The ternary source exponent, certified to 20 decimal places. -/
theorem ρStar_bounds :
    0.03443517062847203308 < ρStar ∧ ρStar < 0.03443517062847203309 := by
  have hm := positive_mul_bounds bStar_bounds L₃_bounds (by norm_num) (by norm_num)
  have hl := fraction_strictMono (c := 1) (by norm_num) (by norm_num) hm.1
  have hu := fraction_strictMono (c := 1) (by norm_num) (mul_nonneg bStar_pos.le L₃_pos.le) hm.2
  change _ < ρStar at hl
  change ρStar < _ at hu
  constructor
  · exact lt_trans (by norm_num) hl
  · exact lt_trans hu (by norm_num)

/-- In particular this proves the strict decimal claimed for the limsup. -/
theorem excursion_exponent_bounds :
    1.01287259467561071468 < 1 + Δ ∧ 1 + Δ < 1.01287259467561071469 := by
  have hL : 0.58496250072115618145373894394 < L₃ - 1 ∧
      L₃ - 1 < 0.58496250072115618145373894395 := by
    constructor <;> linarith [L₃_bounds.1,L₃_bounds.2]
  have hm := positive_mul_bounds rStar_bounds hL (by norm_num) (by norm_num)
  change _ < Δ ∧ Δ < _ at hm
  norm_num at hm
  constructor <;> linarith [hm.1,hm.2]

theorem δCritical_bounds :
    0.00549699071633650347 < δCritical ∧ δCritical < 0.00549699071633650348 := by
  have hL : 0.18872187554086713609030420795 < (3/4:ℝ)*L₃-1 ∧
      (3/4:ℝ)*L₃-1 < 0.18872187554086713609030420797 := by
    constructor <;> linarith [L₃_bounds.1,L₃_bounds.2]
  have hl := fraction_strictMono (c := 3/4) (by norm_num) (by norm_num) bStar_bounds.1
  have hu := fraction_strictMono (c := 3/4) (by norm_num) bStar_pos.le bStar_bounds.2
  have hm := positive_mul_bounds ⟨hl,hu⟩ hL (by norm_num) (by norm_num)
  have he : bStar / (3/4+bStar) * ((3/4)*L₃-1) = δCritical := by
    unfold δCritical; ring
  rw [he] at hm
  norm_num at hm
  constructor <;> linarith [hm.1,hm.2]

theorem countExponent_bounds :
    0.97799415405305286603 < countExponent ∧ countExponent < 0.97799415405305286604 := by
  rw [← endpoint_count_identity]
  constructor <;> linarith [rStar_bounds.1,rStar_bounds.2]

/-- The alternate exact logarithmic expression for the large-sieve exponent. -/
theorem θ_log_formula : θ = log (4/3:ℝ) / log (16/3:ℝ) := by
  have hnum : log (4/3:ℝ) = 2*log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num)]
    have h := log_pow (2:ℝ) 2
    norm_num at h
    rw [h]
  have hden : log (16/3:ℝ) = 4*log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num)]
    have h := log_pow (2:ℝ) 4
    norm_num at h
    rw [h]
  rw [hnum,hden]
  unfold θ
  apply (div_eq_div_iff (ne_of_gt (by linarith [κ_pos] : 0 < 1+κ))
    (ne_of_gt (by linarith [log_two_bounds.1, log_three_bounds.2] : 0 < 4*log 2-log 3))).mpr
  unfold κ L₃
  field_simp
  ring

end
end Collatz.FibreEquidistribution
