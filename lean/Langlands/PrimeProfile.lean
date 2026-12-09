import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Collatz.SeamAffineWord

/-!
# Prime detection in a positive profile

The source is `results/prime-inertia.md`; the chronology calculations are from
`results/active-prime-lag-controls.md` and
`results/active-prime-chronology-test.md`.  This module separates the algebraic
chord inequality, the finite positive-product argument, and the actual arithmetic
of the four charges.  In particular, the pointwise modulus inequality and the
inertia interpretation are not assumed to have been established merely by
proving their finite-product consequence.
-/

namespace Langlands.PrimeProfile

open scoped BigOperators

/-! ## The algebra behind the chord comparison -/

/-- The sign factorization used in the cubic-rotation chord comparison. -/
theorem chord_sign_identity (A B C D : ℝ) :
    C * D * (A + B) ^ 2 - A * B * (C + D) ^ 2 =
      (A * D - B * C) * (A * C - B * D) := by
  ring

/-- The rotated squared chord ratio is strictly larger when both of the
source's cross-comparisons have the indicated orientation.  The elliptic
function in the source is inverse to the cube of this ratio. -/
theorem chord_ratio_square_increases {A B C D : ℝ}
    (hC : 0 < C) (hD : 0 < D)
    (hAD : A * D < B * C) (hAC : A * C < B * D) :
    ((A + B) / (C + D)) ^ 2 <
      (A ^ 2 + B ^ 2 - A * B) / (C ^ 2 + D ^ 2 - C * D) := by
  have hCD : 0 < C ^ 2 + D ^ 2 - C * D := by
    have hid : C ^ 2 + D ^ 2 - C * D = (C - D) ^ 2 + C * D := by ring
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hC hD)
  have hsum : 0 < C + D := by linarith
  have hfact : 0 < (A * D - B * C) * (A * C - B * D) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hAD) (sub_neg.mpr hAC)
  have hsign : 0 < C * D * (A + B) ^ 2 - A * B * (C + D) ^ 2 := by
    rw [chord_sign_identity]
    exact hfact
  rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hsum) hCD]
  apply sub_pos.mp
  have hid : (A ^ 2 + B ^ 2 - A * B) * (C + D) ^ 2 -
      (A + B) ^ 2 * (C ^ 2 + D ^ 2 - C * D) =
      3 * (C * D * (A + B) ^ 2 - A * B * (C + D) ^ 2) := by ring
  rw [hid]
  exact mul_pos (by norm_num) hsign

/-- A complex phase with cubic-rotation coordinates has the squared chord
modulus used above.  The assumptions hold for either primitive cube root. -/
theorem normSq_linear_cubic_phase (A B : ℝ) (ζ : ℂ)
    (hre : ζ.re = -(1 / 2 : ℝ)) (hnorm : Complex.normSq ζ = 1) :
    Complex.normSq ((A : ℂ) * ζ + B) = A ^ 2 + B ^ 2 - A * B := by
  rw [Complex.normSq_apply] at hnorm ⊢
  have him : ζ.im * ζ.im = (3 / 4 : ℝ) := by rw [hre] at hnorm; linarith only [hnorm]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im]
  rw [hre]
  calc
    (A * (-(1 / 2 : ℝ)) - 0 * ζ.im + B) *
        (A * (-(1 / 2 : ℝ)) - 0 * ζ.im + B) +
        (A * ζ.im + 0 * (-(1 / 2 : ℝ)) + 0) *
        (A * ζ.im + 0 * (-(1 / 2 : ℝ)) + 0) =
      A ^ 2 * (ζ.im * ζ.im) + A ^ 2 / 4 + B ^ 2 - A * B := by ring
    _ = A ^ 2 + B ^ 2 - A * B := by rw [him]; ring

/-- Both nontrivial cubic roots have exactly the phase coordinates used by
the chord comparison. -/
theorem primitive_cubic_phase_coordinates (ζ : ℂ) (hζ : ζ ^ 3 = 1)
    (hne : ζ ≠ 1) : ζ.re = -(1 / 2 : ℝ) ∧ Complex.normSq ζ = 1 := by
  have hfact : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
    calc
      (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
      _ = 0 := by rw [hζ]; ring
  have hquad : ζ ^ 2 + ζ + 1 = 0 :=
    (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hne)
  have hre0 := congrArg Complex.re hquad
  have him0 := congrArg Complex.im hquad
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] at hre0 him0
  have himne : ζ.im ≠ 0 := by
    intro him
    rw [him] at hre0
    nlinarith only [hre0, sq_nonneg (ζ.re + (1 / 2 : ℝ))]
  have himprod : (2 * ζ.re + 1) * ζ.im = 0 := by
    calc
      (2 * ζ.re + 1) * ζ.im = ζ.re * ζ.im + ζ.im * ζ.re + ζ.im := by ring
      _ = 0 := by linarith only [him0]
  have hline := (mul_eq_zero.mp himprod).resolve_right himne
  have hre : ζ.re = -(1 / 2 : ℝ) := by linarith only [hline]
  refine ⟨hre, ?_⟩
  rw [Complex.normSq_apply, hre]
  rw [hre] at hre0
  nlinarith only [hre0]

/-- The exact complex chord inequality, before invoking the geometric chord
identity which relates this ratio to the elliptic function. -/
theorem cubic_phase_chord_increases {A B C D : ℝ} (ζ : ℂ)
    (hre : ζ.re = -(1 / 2 : ℝ)) (hnorm : Complex.normSq ζ = 1)
    (hC : 0 < C) (hD : 0 < D)
    (hAD : A * D < B * C) (hAC : A * C < B * D) :
    ((A + B) / (C + D)) ^ 2 <
      Complex.normSq (((A : ℂ) * ζ + B) / ((C : ℂ) * ζ + D)) := by
  rw [Complex.normSq_div, normSq_linear_cubic_phase A B ζ hre hnorm,
    normSq_linear_cubic_phase C D ζ hre hnorm]
  exact chord_ratio_square_increases hC hD hAD hAC

/-- The chord comparison applies to either literal primitive cube root. -/
theorem primitive_cubic_chord_increases {A B C D : ℝ} (ζ : ℂ)
    (hζ : ζ ^ 3 = 1) (hne : ζ ≠ 1)
    (hC : 0 < C) (hD : 0 < D)
    (hAD : A * D < B * C) (hAC : A * C < B * D) :
    ((A + B) / (C + D)) ^ 2 <
      Complex.normSq (((A : ℂ) * ζ + B) / ((C : ℂ) * ζ + D)) := by
  obtain ⟨hre, hnorm⟩ := primitive_cubic_phase_coordinates ζ hζ hne
  exact cubic_phase_chord_increases ζ hre hnorm hC hD hAD hAC

/-- The chord identity has the factor on the opposite side of the cube.  A
larger chord modulus therefore forces the corresponding elliptic factor to
have smaller modulus, provided the unrotated factor is nonzero. -/
theorem factor_loss_of_chord_cube {r₀ r₁ f₀ f₁ k : ℂ}
    (hf₀ : f₀ ≠ 0) (hchord : ‖r₀‖ < ‖r₁‖)
    (h₀ : r₀ ^ 3 * f₀ = k) (h₁ : r₁ ^ 3 * f₁ = k) :
    ‖f₁‖ < ‖f₀‖ := by
  have heq : ‖r₀‖ ^ 3 * ‖f₀‖ = ‖r₁‖ ^ 3 * ‖f₁‖ := by
    simpa only [Complex.norm_mul, Complex.norm_pow] using
      congrArg (fun z : ℂ => ‖z‖) (h₀.trans h₁.symm)
  have hpow : ‖r₀‖ ^ 3 < ‖r₁‖ ^ 3 :=
    pow_lt_pow_left₀ hchord (norm_nonneg _) (by norm_num)
  have hfpos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀
  by_contra hnot
  have hf : ‖f₀‖ ≤ ‖f₁‖ := le_of_not_gt hnot
  have hlt : ‖r₀‖ ^ 3 * ‖f₀‖ < ‖r₁‖ ^ 3 * ‖f₁‖ :=
    (mul_lt_mul_of_pos_right hpow hfpos).trans_le
      (mul_le_mul_of_nonneg_left hf (pow_nonneg (norm_nonneg _) _))
  exact (ne_of_lt hlt) heq

/-- The two algebraic inputs combine into the single-site factor loss.  The
two cube equations are the remaining geometric chord-identity inputs. -/
theorem primitive_cubic_chord_forces_factor_loss {A B C D : ℝ} (ζ : ℂ)
    (hζ : ζ ^ 3 = 1) (hne : ζ ≠ 1)
    (hC : 0 < C) (hD : 0 < D)
    (hAD : A * D < B * C) (hAC : A * C < B * D)
    {f₀ f₁ k : ℂ} (hf₀ : f₀ ≠ 0)
    (h₀ : (((A + B) / (C + D) : ℝ) : ℂ) ^ 3 * f₀ = k)
    (h₁ : (((A : ℂ) * ζ + B) / ((C : ℂ) * ζ + D)) ^ 3 * f₁ = k) :
    ‖f₁‖ < ‖f₀‖ := by
  have hsq := primitive_cubic_chord_increases ζ hζ hne hC hD hAD hAC
  have hleft : ‖(((A + B) / (C + D) : ℝ) : ℂ)‖ ^ 2 =
      ((A + B) / (C + D)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]
    ring
  have hnorm : ‖(((A + B) / (C + D) : ℝ) : ℂ)‖ <
      ‖((A : ℂ) * ζ + B) / ((C : ℂ) * ζ + D)‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hleft, ← Complex.normSq_eq_norm_sq]
    exact hsq
  exact factor_loss_of_chord_cube hf₀ hnorm h₀ h₁

/-! ## Survival in a finite positive product -/

variable {K ι : Type*} [Field K]

/-- The actual profile may have repeated observations: `weight i` is the
positive multiplicity of the site indexed by `i`. -/
def finiteProduct (sites : Finset ι) (a : ι → K) (weight : ι → ℕ) : K :=
  ∏ i ∈ sites, a i ^ weight i

/-- A strict decrease of complex modulus survives every nonzero integral power,
including negative powers of the whole product. -/
theorem zpow_ne_of_norm_lt (z w : ℂ) (h : ‖z‖ < ‖w‖)
    (j : ℤ) (hj : j ≠ 0) : z ^ j ≠ w ^ j := by
  intro heq
  have hnorm : ‖z‖ ^ j = ‖w‖ ^ j := by
    simpa only [Complex.norm_zpow] using congrArg (fun u : ℂ => ‖u‖) heq
  exact (ne_of_lt h) ((zpow_left_inj₀ (norm_nonneg z) (norm_nonneg w) hj).mp hnorm)

/-- The pointwise inputs needed by the finite-product step.  In the intended
application `σ` is the chosen inertia rotation and `active` is the arithmetic
predicate defined below.  This structure does not assert that those inputs
hold for the elliptic factors. -/
structure RotationControl (sites : Finset ι) (a : ι → K)
    (σ : K ≃+* K) (e : K →+* ℂ) (active : ι → Prop) : Prop where
  rotated_pos : ∀ i ∈ sites, 0 < ‖e (σ (a i))‖
  rotated_le : ∀ i ∈ sites, ‖e (σ (a i))‖ ≤ ‖e (a i)‖
  active_lt : ∀ i ∈ sites, active i → ‖e (σ (a i))‖ < ‖e (a i)‖
  inactive_fixed : ∀ i ∈ sites, ¬ active i → σ (a i) = a i

/-- A single active site causes strict loss in the entire original positive
product; no other site can compensate it. -/
theorem finiteProduct_norm_strict
    (sites : Finset ι) (a : ι → K) (weight : ι → ℕ)
    (σ : K ≃+* K) (e : K →+* ℂ) (active : ι → Prop)
    (h : RotationControl sites a σ e active)
    (hw : ∀ i ∈ sites, 0 < weight i)
    (ha : ∃ i ∈ sites, active i) :
    ‖e (σ (finiteProduct sites a weight))‖ < ‖e (finiteProduct sites a weight)‖ := by
  simp only [finiteProduct, map_prod, map_pow, Complex.norm_prod, Complex.norm_pow]
  have hnn : ∀ (f g : ι → ℝ), (∀ i ∈ sites, 0 < f i) → (∀ i ∈ sites, f i ≤ g i) →
      (∃ i ∈ sites, f i < g i) → ∏ i ∈ sites, f i < ∏ i ∈ sites, g i := by
    classical
    intro f g hpos hle ⟨i₀, hi₀, hlt⟩
    rw [← Finset.mul_prod_erase sites f hi₀, ← Finset.mul_prod_erase sites g hi₀]
    have hrest_pos : 0 < ∏ i ∈ sites.erase i₀, f i :=
      Finset.prod_pos (fun i hi => hpos i (Finset.mem_of_mem_erase hi))
    have hrest_le : ∏ i ∈ sites.erase i₀, f i ≤ ∏ i ∈ sites.erase i₀, g i := by
      have hind : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ f i) → (∀ i ∈ t, f i ≤ g i) →
          ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := by
        intro t
        induction t using Finset.induction_on with
        | empty => intros; simp
        | @insert a t ha ih =>
          intro hf hfg
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
            (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
            (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
            ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
      exact hind (sites.erase i₀)
        (fun i hi => (hpos i (Finset.mem_of_mem_erase hi)).le)
        (fun i hi => hle i (Finset.mem_of_mem_erase hi))
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hrest_pos)
      (mul_le_mul_of_nonneg_left hrest_le ((hpos i₀ hi₀).trans hlt).le)
  apply hnn
  · intro i hi
    exact pow_pos (h.rotated_pos i hi) _
  · intro i hi
    exact pow_le_pow_left₀ (h.rotated_pos i hi).le (h.rotated_le i hi) _
  · obtain ⟨i, hi, hactive⟩ := ha
    exact ⟨i, hi, pow_lt_pow_left₀ (h.active_lt i hi hactive)
      (h.rotated_pos i hi).le (ne_of_gt (hw i hi))⟩

/-- Inactivity at every included site fixes the product, not merely its
modulus. -/
theorem finiteProduct_fixed
    (sites : Finset ι) (a : ι → K) (weight : ι → ℕ)
    (σ : K ≃+* K) (e : K →+* ℂ) (active : ι → Prop)
    (h : RotationControl sites a σ e active)
    (ha : ∀ i ∈ sites, ¬ active i) :
    σ (finiteProduct sites a weight) = finiteProduct sites a weight := by
  simp only [finiteProduct, map_prod, map_pow]
  exact Finset.prod_congr rfl (fun i hi => by rw [h.inactive_fixed i hi (ha i hi)])

/-- With the pointwise inputs supplied, a nonzero integral power is moved by
the rotation exactly when a positively weighted included site is active. -/
theorem finiteProduct_zpow_moved_iff
    (sites : Finset ι) (a : ι → K) (weight : ι → ℕ)
    (σ : K ≃+* K) (e : K →+* ℂ) (active : ι → Prop)
    (h : RotationControl sites a σ e active)
    (hw : ∀ i ∈ sites, 0 < weight i) (j : ℤ) (hj : j ≠ 0) :
    σ (finiteProduct sites a weight ^ j) ≠ finiteProduct sites a weight ^ j ↔
      ∃ i ∈ sites, active i := by
  classical
  constructor
  · intro hmoved
    by_contra hnone
    have hf := finiteProduct_fixed sites a weight σ e active h (by simpa using hnone)
    apply hmoved
    simpa only [map_zpow₀] using congrArg (fun x : K => x ^ j) hf
  · intro ha heq
    have hlt := finiteProduct_norm_strict sites a weight σ e active h hw ha
    have hne := zpow_ne_of_norm_lt _ _ hlt j hj
    apply hne
    simpa only [map_zpow₀] using congrArg e heq

/-! ## The four actual charges and the minimum-lag catalogue -/

/-- For an ordinary `110` middle `x`, `b = (x + 1) / 2`; these are
`b`, `d = b + 2`, `c = 2b + 9`, and `z = 3b - 1`, in that order. -/
def charge (i : Fin 4) (b : ℤ) : ℤ := ![b, b + 2, 2 * b + 9, 3 * b - 1] i

def chargeSlope (i : Fin 4) : ℤ := ![1, 1, 2, 3] i
def chargeOffset (i : Fin 4) : ℤ := ![0, 2, 9, -1] i

/-- The numerator coefficients of eight times the target charges, when
`8b' = 9b + 3`. -/
def returnSlope (i : Fin 4) : ℤ := ![9, 9, 18, 27] i
def returnOffset (i : Fin 4) : ℤ := ![3, 19, 78, 1] i

def returnDet (i j : Fin 4) : ℤ :=
  chargeSlope i * returnOffset j - returnSlope j * chargeOffset i

theorem charge_affine (i : Fin 4) (b : ℤ) :
    charge i b = chargeSlope i * b + chargeOffset i := by
  fin_cases i <;> simp [charge, chargeSlope, chargeOffset, sub_eq_add_neg]

theorem return_charge_affine (j : Fin 4) (b b' : ℤ) (h : 8 * b' = 9 * b + 3) :
    8 * charge j b' = returnSlope j * b + returnOffset j := by
  fin_cases j <;> simp [charge, returnSlope, returnOffset] <;> linarith

/-- A prime shared by the source and target charges divides their explicit
resultant.  No primality or positivity is needed for this identity. -/
theorem returnDet_dvd_of_shared {p : ℕ} {b b' : ℤ} (i j : Fin 4)
    (h : 8 * b' = 9 * b + 3)
    (hi : (p : ℤ) ∣ charge i b) (hj : (p : ℤ) ∣ charge j b') :
    (p : ℤ) ∣ returnDet i j := by
  have hid : chargeSlope i * (8 * charge j b') -
      returnSlope j * charge i b = returnDet i j := by
    rw [return_charge_affine j b b' h, charge_affine i b]
    simp only [returnDet]
    ring
  rw [← hid]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hj 8) _)
    (dvd_mul_of_dvd_right hi _)

/-- The displayed four-by-four table in the source, row by row. -/
theorem returnDet_table :
    (fun i j => returnDet i j) =
      ![![3, 19, 78, 1], ![-15, 1, 42, -53],
        ![-75, -43, -6, -241], ![18, 66, 252, 30]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [returnDet, chargeSlope, chargeOffset, returnSlope, returnOffset]

/-- Every pair of consecutive determinant edges has gcd dividing 30.  This is
a finite exact identity about the displayed table, not an orbit enumeration. -/
theorem consecutive_returnDet_gcd_dvd_30 (i j k : Fin 4) :
    Nat.gcd (returnDet i j).natAbs (returnDet j k).natAbs ∣ 30 := by
  revert i j k
  decide

private theorem returnDet_divides_catalog_product (i j : Fin 4) :
    (returnDet i j).natAbs ∣
      2 * 2 * 3 * 3 * 5 * 5 * 7 * 11 * 13 * 19 * 43 * 53 * 241 := by
  revert i j
  decide

/-- The only primes above seven that divide a lag-three resultant are the six
listed in the source. -/
theorem returnDet_large_prime_catalog {p : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    (i j : Fin 4) (h : (p : ℤ) ∣ returnDet i j) :
    p = 11 ∨ p = 13 ∨ p = 19 ∨ p = 43 ∨ p = 53 ∨ p = 241 := by
  have hprod : p ∣ 2 * 2 * 3 * 3 * 5 * 5 * 7 * 11 * 13 * 19 * 43 * 53 * 241 :=
    dvd_trans (Int.natCast_dvd.mp h) (returnDet_divides_catalog_product i j)
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 53),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 241)] at hprod
  omega

/-- A prime larger than five cannot divide a charge at three successive
lag-three middles.  The premise is stronger than activity and so does not
rely on any valuation cancellation convention. -/
theorem no_three_lagThree_charge_occurrences {p : ℕ} (hp : p.Prime)
    (hlarge : 5 < p) {b₀ b₁ b₂ : ℤ}
    (h₀₁ : 8 * b₁ = 9 * b₀ + 3) (h₁₂ : 8 * b₂ = 9 * b₁ + 3)
    (i j k : Fin 4) (h₀ : (p : ℤ) ∣ charge i b₀)
    (h₁ : (p : ℤ) ∣ charge j b₁) (h₂ : (p : ℤ) ∣ charge k b₂) : False := by
  have hdet₀₁ := returnDet_dvd_of_shared i j h₀₁ h₀ h₁
  have hdet₁₂ := returnDet_dvd_of_shared j k h₁₂ h₁ h₂
  have hgcd : p ∣ Nat.gcd (returnDet i j).natAbs (returnDet j k).natAbs :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hdet₀₁) (Int.natCast_dvd.mp hdet₁₂)
  have h30 : p ∣ 2 * 3 * 5 := by
    simpa using dvd_trans hgcd (consecutive_returnDet_gcd_dvd_30 i j k)
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)] at h30
  omega

/-- Arithmetic activity uses the difference of valuations before reduction
modulo three, allowing cancellation within `c/z` at the prime 29. -/
noncomputable def ActiveAt (p : ℕ) (b : ℤ) : Prop :=
  ((padicValInt p (charge 0 b) : ℤ) - padicValInt p (charge 1 b)) % 3 ≠ 0 ∨
  ((padicValInt p (charge 2 b) : ℤ) - padicValInt p (charge 3 b)) % 3 ≠ 0

/-- Activity implies divisibility of at least one literal charge. -/
theorem active_has_charge_divisor {p : ℕ} {b : ℤ} (h : ActiveAt p b) :
    ∃ i : Fin 4, (p : ℤ) ∣ charge i b := by
  by_contra hn
  have hn' : ∀ i : Fin 4, ¬ (p : ℤ) ∣ charge i b := fun i hi => hn ⟨i, hi⟩
  have h₀ := padicValInt.eq_zero_of_not_dvd (hn' 0)
  have h₁ := padicValInt.eq_zero_of_not_dvd (hn' 1)
  have h₂ := padicValInt.eq_zero_of_not_dvd (hn' 2)
  have h₃ := padicValInt.eq_zero_of_not_dvd (hn' 3)
  simp [ActiveAt, h₀, h₁, h₂, h₃] at h

/-- The other charge in the same valuation ratio. -/
def mate (i : Fin 4) : Fin 4 := ![1, 0, 3, 2] i

private theorem padicValInt_eq_of_dvd_not_next {p : ℕ} [Fact p.Prime]
    {n : ℤ} (k : ℕ) (hn : n ≠ 0) (hk : (p : ℤ) ^ k ∣ n)
    (hnext : ¬ (p : ℤ) ^ (k + 1) ∣ n) : padicValInt p n = k := by
  have hle : k ≤ padicValInt p n :=
    ((padicValInt_dvd_iff (p := p) k n).mp hk).resolve_left hn
  have hnot : ¬ k + 1 ≤ padicValInt p n := fun h =>
    hnext ((padicValInt_dvd_iff (p := p) (k + 1) n).mpr (Or.inr h))
  omega

/-- A valuation-one charge with a prime-free mate is genuinely active. -/
theorem active_of_single_valuation_one {p : ℕ} [Fact p.Prime] (i : Fin 4) (b : ℤ)
    (hn : charge i b ≠ 0) (h₁ : (p : ℤ) ∣ charge i b)
    (h₂ : ¬ (p : ℤ) ^ 2 ∣ charge i b)
    (hmate : ¬ (p : ℤ) ∣ charge (mate i) b) : ActiveAt p b := by
  have hi : padicValInt p (charge i b) = 1 :=
    padicValInt_eq_of_dvd_not_next 1 hn (by simpa using h₁) h₂
  have hm := padicValInt.eq_zero_of_not_dvd hmate
  fin_cases i
  · change padicValInt p (charge 0 b) = 1 at hi
    change padicValInt p (charge 1 b) = 0 at hm
    simp [ActiveAt, hi, hm]
  · change padicValInt p (charge 1 b) = 1 at hi
    change padicValInt p (charge 0 b) = 0 at hm
    simp [ActiveAt, hi, hm]
  · change padicValInt p (charge 2 b) = 1 at hi
    change padicValInt p (charge 3 b) = 0 at hm
    simp [ActiveAt, hi, hm]
  · change padicValInt p (charge 3 b) = 1 at hi
    change padicValInt p (charge 2 b) = 0 at hm
    simp [ActiveAt, hi, hm]

/-- At 29, both `c` and `z` can be divisible while their valuation difference
cancels.  This is one exact admitted-residue control, not an orbit claim. -/
theorem twentyNine_common_charges_can_cancel :
    (29 : ℤ) ∣ charge 2 39 ∧ (29 : ℤ) ∣ charge 3 39 ∧ ¬ ActiveAt 29 39 := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have hb : padicValInt 29 (charge 0 39) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by decide)
  have hd : padicValInt 29 (charge 1 39) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by decide)
  have hc : padicValInt 29 (charge 2 39) = 1 :=
    padicValInt_eq_of_dvd_not_next 1 (by decide) (by decide) (by decide)
  have hz : padicValInt 29 (charge 3 39) = 1 :=
    padicValInt_eq_of_dvd_not_next 1 (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, ?_⟩
  norm_num [ActiveAt, hb, hd, hc, hz]

/-- Divisibility of both `c` and `z` at 29 does not by itself imply
inactivity: here their valuations are two and one. -/
theorem twentyNine_common_charges_can_be_active :
    (29 : ℤ) ∣ charge 2 1257 ∧ (29 : ℤ) ∣ charge 3 1257 ∧ ActiveAt 29 1257 := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have hc : padicValInt 29 (charge 2 1257) = 2 :=
    padicValInt_eq_of_dvd_not_next 2 (by decide) (by decide) (by decide)
  have hz : padicValInt 29 (charge 3 1257) = 1 :=
    padicValInt_eq_of_dvd_not_next 1 (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, Or.inr ?_⟩
  norm_num [hc, hz]

/-- Six concrete arithmetic witnesses, one for each prime in the catalogue.
They are finite controls, independent of the general upper and no-three
theorems. -/
def lagWitnessPrime (t : Fin 6) : ℕ := ![11, 13, 19, 43, 53, 241] t
def lagWitnessSource (t : Fin 6) : ℤ := ![477, 429, 285, 189, 1005, 6141] t
def lagWitnessTarget (t : Fin 6) : ℤ := ![537, 483, 321, 213, 1131, 6909] t
def lagWitnessSourceIndex (t : Fin 6) : Fin 4 := ![3, 0, 0, 2, 1, 2] t
def lagWitnessTargetIndex (t : Fin 6) : Fin 4 := ![1, 2, 1, 1, 3, 3] t

theorem lagThree_catalog_witnesses (t : Fin 6) :
    (lagWitnessPrime t).Prime ∧ 7 < lagWitnessPrime t ∧
    lagWitnessSource t % 48 = 45 ∧
    8 * lagWitnessTarget t = 9 * lagWitnessSource t + 3 ∧
    ActiveAt (lagWitnessPrime t) (lagWitnessSource t) ∧
    ActiveAt (lagWitnessPrime t) (lagWitnessTarget t) := by
  have hp : (lagWitnessPrime t).Prime := by
    fin_cases t <;> norm_num [lagWitnessPrime]
  have : Fact (lagWitnessPrime t).Prime := ⟨hp⟩
  have hs : ActiveAt (lagWitnessPrime t) (lagWitnessSource t) := by
    apply active_of_single_valuation_one (lagWitnessSourceIndex t)
    all_goals fin_cases t <;> decide
  have ht : ActiveAt (lagWitnessPrime t) (lagWitnessTarget t) := by
    apply active_of_single_valuation_one (lagWitnessTargetIndex t)
    all_goals fin_cases t <;> decide
  refine ⟨hp, ?_, ?_, ?_, hs, ht⟩ <;> fin_cases t <;> decide

/-- No prime larger than five is active at three consecutive minimum-lag middles. -/
theorem no_three_lagThree_active {p : ℕ} (hp : p.Prime) (hlarge : 5 < p)
    {b₀ b₁ b₂ : ℤ} (h₀₁ : 8 * b₁ = 9 * b₀ + 3)
    (h₁₂ : 8 * b₂ = 9 * b₁ + 3) :
    ¬ (ActiveAt p b₀ ∧ ActiveAt p b₁ ∧ ActiveAt p b₂) := by
  rintro ⟨h₀, h₁, h₂⟩
  obtain ⟨i, hi⟩ := active_has_charge_divisor h₀
  obtain ⟨j, hj⟩ := active_has_charge_divisor h₁
  obtain ⟨k, hk⟩ := active_has_charge_divisor h₂
  exact no_three_lagThree_charge_occurrences hp hlarge h₀₁ h₁₂ i j k hi hj hk

/-! ## The separate rational scalar can cancel -/

/-- The rational scalar from `active-prime-chronology-test.md`.  It is a
distinct observable from the elliptic positive product. -/
noncomputable def scalarG (x : ℚ) : ℚ := 3 * (x + 1) * (x + 10) / ((x + 5) * (3 * x + 1))

noncomputable def relativeValBD (p : ℕ) (b : ℤ) : ℤ :=
  (padicValInt p (charge 0 b) : ℤ) - padicValInt p (charge 1 b)

noncomputable def relativeValCZ (p : ℕ) (b : ℤ) : ℤ :=
  (padicValInt p (charge 2 b) : ℤ) - padicValInt p (charge 3 b)

theorem active_iff_relativeVals (p : ℕ) (b : ℤ) :
    ActiveAt p b ↔ relativeValBD p b % 3 ≠ 0 ∨ relativeValCZ p b % 3 ≠ 0 := Iff.rfl

theorem scalarG_numerator_identity (x : ℚ) :
    3 * (x + 1) * (x + 10) = (x + 5) * (3 * x + 1) + (17 * x + 25) := by
  ring

theorem scalarG_gt_one {x : ℚ} (hx : 0 < x) : 1 < scalarG x := by
  have hd : 0 < (x + 5) * (3 * x + 1) :=
    mul_pos (by linarith) (by linarith)
  rw [scalarG, lt_div_iff₀ hd, one_mul, scalarG_numerator_identity]
  linarith only [hx]

/-- The scalar in `b` coordinates.  No denominator condition is needed for
this identity because both sides use the same totalized field division. -/
theorem scalarG_in_b (b : ℚ) :
    scalarG (2 * b - 1) = 3 * b * (2 * b + 9) / (2 * (b + 2) * (3 * b - 1)) := by
  have hn : 3 * (2 * b - 1 + 1) * (2 * b - 1 + 10) =
      2 * (3 * b * (2 * b + 9)) := by ring
  have hd : (2 * b - 1 + 5) * (3 * (2 * b - 1) + 1) =
      2 * (2 * (b + 2) * (3 * b - 1)) := by ring
  rw [scalarG, hn, hd, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]

/-- The same-time resultant of two of the four charges. -/
def sameTimeDet (i j : Fin 4) : ℤ :=
  chargeSlope i * chargeOffset j - chargeSlope j * chargeOffset i

theorem sameTimeDet_dvd_of_shared {p : ℕ} (b : ℤ) (i j : Fin 4)
    (hi : (p : ℤ) ∣ charge i b) (hj : (p : ℤ) ∣ charge j b) :
    (p : ℤ) ∣ sameTimeDet i j := by
  have hid : chargeSlope i * charge j b - chargeSlope j * charge i b =
      sameTimeDet i j := by
    rw [charge_affine i b, charge_affine j b]
    simp only [sameTimeDet]
    ring
  rw [← hid]
  exact dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hi _)

/-- The general chronological resultant: a divisor appearing in both linear
charges divides the explicit word-dependent determinant. -/
theorem affine_resultant_dvd (d x y A C P u v u' v' : ℤ)
    (hword : P * y = A * x + C) (hx : d ∣ u * x + v)
    (hy : d ∣ u' * y + v') : d ∣ u * u' * C - u' * A * v + u * P * v' := by
  have hid : u * (P * (u' * y + v')) - (u' * A) * (u * x + v) =
      u * u' * C - u' * A * v + u * P * v' := by
    calc
      _ = u * u' * (P * y - A * x) - u' * A * v + u * P * v' := by ring
      _ = _ := by rw [hword]; ring
  rw [← hid]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hy P) u)
    (dvd_mul_of_dvd_right hx _)

private theorem crossDet_dvd_315 (i j : Fin 4)
    (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    (sameTimeDet i j).natAbs ∣ 3 * 3 * 5 * 7 := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

/-- Outside the fixed small-prime panel the `b/d` and `c/z` supports are
disjoint.  The prime 29 may still divide both `c` and `z`. -/
theorem relative_supports_disjoint {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) (b : ℤ) :
    ¬ (((p : ℤ) ∣ charge 0 b ∨ (p : ℤ) ∣ charge 1 b) ∧
      ((p : ℤ) ∣ charge 2 b ∨ (p : ℤ) ∣ charge 3 b)) := by
  rintro ⟨hbd, hcz⟩
  obtain ⟨i, hi, hdi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ (p : ℤ) ∣ charge i b := by
    rcases hbd with h | h
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨1, Or.inr rfl, h⟩
  obtain ⟨j, hj, hdj⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ (p : ℤ) ∣ charge j b := by
    rcases hcz with h | h
    · exact ⟨2, Or.inl rfl, h⟩
    · exact ⟨3, Or.inr rfl, h⟩
  have hdet := sameTimeDet_dvd_of_shared b i j hdi hdj
  have hprod : p ∣ 3 * 3 * 5 * 7 :=
    dvd_trans (Int.natCast_dvd.mp hdet) (crossDet_dvd_315 i j hi hj)
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)] at hprod
  omega

theorem relativeVals_disjoint {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) (b : ℤ) :
    relativeValBD p b = 0 ∨ relativeValCZ p b = 0 := by
  by_cases hbd : (p : ℤ) ∣ charge 0 b ∨ (p : ℤ) ∣ charge 1 b
  · have hcz : ¬ ((p : ℤ) ∣ charge 2 b ∨ (p : ℤ) ∣ charge 3 b) :=
      fun h => relative_supports_disjoint hp hlarge b ⟨hbd, h⟩
    have hc := padicValInt.eq_zero_of_not_dvd (fun h => hcz (Or.inl h))
    have hz := padicValInt.eq_zero_of_not_dvd (fun h => hcz (Or.inr h))
    right
    simp only [relativeValCZ, hc, hz, Nat.cast_zero, sub_self]
  · have hb := padicValInt.eq_zero_of_not_dvd (fun h => hbd (Or.inl h))
    have hd := padicValInt.eq_zero_of_not_dvd (fun h => hbd (Or.inr h))
    left
    simp only [relativeValBD, hb, hd, Nat.cast_zero, sub_self]

private theorem ratVal_int_eq_of_dvd_not_next {p : ℕ} [Fact p.Prime]
    {n : ℤ} (k : ℕ) (hn : n ≠ 0) (hk : (p : ℤ) ^ k ∣ n)
    (hnext : ¬ (p : ℤ) ^ (k + 1) ∣ n) :
    padicValRat p (n : ℚ) = (k : ℤ) := by
  rw [padicValRat.of_int, padicValInt_eq_of_dvd_not_next k hn hk hnext]

private theorem ratVal_int_zero_of_not_dvd {p : ℕ} {n : ℤ}
    (h : ¬ (p : ℤ) ∣ n) : padicValRat p (n : ℚ) = 0 := by
  simp only [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero]

/-- For a positive integer `b`, the valuation of the actual rational scalar
is exactly the sum of the two relative charge valuations. -/
theorem scalarG_valuation {p : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    {b : ℤ} (hb : 0 < b) :
    padicValRat p (scalarG (2 * (b : ℚ) - 1)) =
      relativeValBD p b + relativeValCZ p b := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero₀ : charge 0 b ≠ 0 := by change b ≠ 0; omega
  have hzero₁ : charge 1 b ≠ 0 := by change b + 2 ≠ 0; omega
  have hzero₂ : charge 2 b ≠ 0 := by change 2 * b + 9 ≠ 0; omega
  have hzero₃ : charge 3 b ≠ 0 := by change 3 * b - 1 ≠ 0; omega
  have hq₀ : ((charge 0 b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hzero₀
  have hq₁ : ((charge 1 b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hzero₁
  have hq₂ : ((charge 2 b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hzero₂
  have hq₃ : ((charge 3 b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hzero₃
  have hnot₂ : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    have hn : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    have hl := Nat.le_of_dvd (by norm_num : 0 < 2) hn
    omega
  have hnot₃ : ¬ (p : ℤ) ∣ (3 : ℤ) := by
    intro h
    have hn : p ∣ 3 := Int.natCast_dvd_natCast.mp h
    have hl := Nat.le_of_dvd (by norm_num : 0 < 3) hn
    omega
  have hv₂ : padicValRat p (2 : ℚ) = 0 := by
    change padicValRat p ((2 : ℤ) : ℚ) = 0
    exact ratVal_int_zero_of_not_dvd hnot₂
  have hv₃ : padicValRat p (3 : ℚ) = 0 := by
    change padicValRat p ((3 : ℤ) : ℚ) = 0
    exact ratVal_int_zero_of_not_dvd hnot₃
  have hrewrite : scalarG (2 * (b : ℚ) - 1) =
      (3 * ((charge 0 b : ℤ) : ℚ) * ((charge 2 b : ℤ) : ℚ)) /
      (2 * ((charge 1 b : ℤ) : ℚ) * ((charge 3 b : ℤ) : ℚ)) := by
    rw [scalarG_in_b]
    change (3 * (b : ℚ) * (2 * (b : ℚ) + 9)) /
        (2 * ((b : ℚ) + 2) * (3 * (b : ℚ) - 1)) =
      (3 * ((b : ℤ) : ℚ) * ((2 * b + 9 : ℤ) : ℚ)) /
        (2 * ((b + 2 : ℤ) : ℚ) * ((3 * b - 1 : ℤ) : ℚ))
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  rw [hrewrite,
    padicValRat.div (mul_ne_zero (mul_ne_zero (by norm_num) hq₀) hq₂)
      (mul_ne_zero (mul_ne_zero (by norm_num) hq₁) hq₃),
    padicValRat.mul (mul_ne_zero (by norm_num) hq₀) hq₂,
    padicValRat.mul (by norm_num) hq₀,
    padicValRat.mul (mul_ne_zero (by norm_num) hq₁) hq₃,
    padicValRat.mul (by norm_num) hq₁, hv₃, hv₂]
  simp only [padicValRat.of_int, relativeValBD, relativeValCZ]
  ring

/-- On the admitted positive domain, activity is exactly nonzero valuation of
the scalar `G` modulo three.  The disjoint-support lemma prevents cancellation
between its two relative ratios, while retaining cancellation within `c/z`. -/
theorem active_iff_scalarG_valuation {p : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    {b : ℤ} (hb : 0 < b) :
    ActiveAt p b ↔ padicValRat p (scalarG (2 * (b : ℚ) - 1)) % 3 ≠ 0 := by
  rw [active_iff_relativeVals, scalarG_valuation hp hlarge hb]
  rcases relativeVals_disjoint hp hlarge b with hbd | hcz
  · simp [hbd]
  · simp [hcz]

/-- The same equivalence in the original odd-middle coordinate `x`. -/
theorem active_iff_scalarG_valuation_at_middle {p : ℕ}
    (hp : p.Prime) (hlarge : 7 < p) {x : ℤ} (hx : 0 < x) (hodd : Odd x) :
    ActiveAt p ((x + 1) / 2) ↔ padicValRat p (scalarG (x : ℚ)) % 3 ≠ 0 := by
  have hb : 0 < (x + 1) / 2 := by obtain ⟨k, hk⟩ := hodd; omega
  have hcoord : 2 * ((x + 1) / 2) - 1 = x := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hcast : 2 * (((x + 1) / 2 : ℤ) : ℚ) - 1 = (x : ℚ) := by
    exact_mod_cast hcoord
  rw [← hcast]
  exact active_iff_scalarG_valuation hp hlarge hb

/-- At the concrete consecutive middles 377 and 425, the 43-adic charges of
the rational scalars cancel even though 43 is active at both elliptic sites. -/
theorem scalarG_43_cancellation_control :
    padicValRat 43 (scalarG 377) = 1 ∧
    padicValRat 43 (scalarG 425) = -1 ∧
    padicValRat 43 (scalarG 377 * scalarG 425) = 0 ∧
    ActiveAt 43 189 ∧ ActiveAt 43 213 := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have hn₁ : padicValRat 43 (219429 : ℚ) = 1 := by
    change padicValRat 43 ((219429 : ℤ) : ℚ) = 1
    exact ratVal_int_eq_of_dvd_not_next 1 (by decide) (by decide) (by decide)
  have hd₁ : padicValRat 43 (216212 : ℚ) = 0 := by
    change padicValRat 43 ((216212 : ℤ) : ℚ) = 0
    exact ratVal_int_zero_of_not_dvd (by decide)
  have hn₂ : padicValRat 43 (1917 : ℚ) = 0 := by
    change padicValRat 43 ((1917 : ℤ) : ℚ) = 0
    exact ratVal_int_zero_of_not_dvd (by decide)
  have hd₂ : padicValRat 43 (1892 : ℚ) = 1 := by
    change padicValRat 43 ((1892 : ℤ) : ℚ) = 1
    exact ratVal_int_eq_of_dvd_not_next 1 (by decide) (by decide) (by decide)
  have hg₁ : scalarG 377 = (219429 : ℚ) / 216212 := by norm_num [scalarG]
  have hg₂ : scalarG 425 = (1917 : ℚ) / 1892 := by norm_num [scalarG]
  have hv₁ : padicValRat 43 (scalarG 377) = 1 := by
    rw [hg₁, padicValRat.div (by norm_num) (by norm_num), hn₁, hd₁]
    norm_num
  have hv₂ : padicValRat 43 (scalarG 425) = -1 := by
    rw [hg₂, padicValRat.div (by norm_num) (by norm_num), hn₂, hd₂]
    norm_num
  have hvprod : padicValRat 43 (scalarG 377 * scalarG 425) = 0 := by
    rw [padicValRat.mul (by rw [hg₁]; norm_num) (by rw [hg₂]; norm_num), hv₁, hv₂]
    norm_num
  have ha₁ : ActiveAt 43 189 := by
    apply active_of_single_valuation_one 2 189 <;> decide
  have ha₂ : ActiveAt 43 213 := by
    apply active_of_single_valuation_one 1 213 <;> decide
  exact ⟨hv₁, hv₂, hvprod, ha₁, ha₂⟩

/-! ## Binding the minimum-lag arithmetic to the actual shortcut -/

open Collatz.SeamAffineWord

/-- The general resultant is attached to the actual shortcut word and its
actual signed carry.  Nonvanishing and a size bound are separate inputs. -/
theorem actual_word_shared_charge_divides_resultant (w : Word) (x : ℤ)
    (hword : Admissible w x) (d u v u' v' : ℤ)
    (hx : d ∣ u * x + v)
    (hy : d ∣ u' * (shortcut^[w.length]) x + v') :
    d ∣ u * u' * wordC w - u' * wordQ w * v + u * wordP w * v' :=
  affine_resultant_dvd d x ((shortcut^[w.length]) x)
    (wordQ w) (wordC w) (wordP w) u v u' v' (integer_affine w x hword) hx hy

/-- The actual `101` shortcut word has the source's affine action. -/
theorem actual_101_affine (x : ℤ) (h : Admissible [true, false, true] x) :
    8 * (shortcut^[3]) x = 9 * x + 7 := by
  have hf := integer_affine [true, false, true] x h
  simpa [wordP, wordQ, wordC, oddCount, Collatz.FirstReturn.ones] using hf

/-- If both endpoints are odd, the actual word gives exactly the relation
used in the determinant table. -/
theorem actual_lagThree_charge_relation (x : ℤ)
    (h : Admissible [true, false, true] x)
    (hend : Odd ((shortcut^[3]) x)) :
    8 * (((shortcut^[3]) x + 1) / 2) = 9 * ((x + 1) / 2) + 3 := by
  have hstart : Odd x := of_decide_eq_true h.1
  have haff := actual_101_affine x h
  obtain ⟨u, hu⟩ := hstart
  obtain ⟨v, hv⟩ := hend
  omega

/-- The no-three result for two successive actual `101` words.  The final
oddness is the middle-site condition; positivity is not needed here. -/
theorem no_three_actual_lagThree_active {p : ℕ} (hp : p.Prime) (hlarge : 5 < p)
    (x : ℤ) (h₀ : Admissible [true, false, true] x)
    (h₁ : Admissible [true, false, true] ((shortcut^[3]) x))
    (h₂ : Odd ((shortcut^[3]) ((shortcut^[3]) x))) :
    ¬ (ActiveAt p ((x + 1) / 2) ∧
      ActiveAt p (((shortcut^[3]) x + 1) / 2) ∧
      ActiveAt p (((shortcut^[3]) ((shortcut^[3]) x) + 1) / 2)) := by
  have h₁odd : Odd ((shortcut^[3]) x) := of_decide_eq_true h₁.1
  exact no_three_lagThree_active hp hlarge
    (actual_lagThree_charge_relation x h₀ h₁odd)
    (actual_lagThree_charge_relation ((shortcut^[3]) x) h₁ h₂)

/-- Each of the six explicit catalogue witnesses is an actual ordinary
shortcut cylinder with the displayed next middle. -/
theorem lagThree_catalog_actual_cylinders (t : Fin 6) :
    Admissible [true, false, true, true, false] (2 * lagWitnessSource t - 1) ∧
    (shortcut^[3]) (2 * lagWitnessSource t - 1) = 2 * lagWitnessTarget t - 1 := by
  have ha : Admissible [true, false, true, true, false]
      (2 * lagWitnessSource t - 1) := by
    apply (admissible_iff_dvd _ _).mpr
    fin_cases t <;> decide
  have hshort : Admissible [true, false, true] (2 * lagWitnessSource t - 1) :=
    ⟨ha.1, ha.2.1, ha.2.2.1, trivial⟩
  have haff := actual_101_affine (2 * lagWitnessSource t - 1) hshort
  have hrelation := (lagThree_catalog_witnesses t).2.2.2.1
  refine ⟨ha, ?_⟩
  omega

/-- The 43-adic cancellation control occurs on the actual shortcut path
starting at 251; the exact scalar and activity statements were proved above. -/
theorem scalarG_43_actual_control :
    shortcut 251 = 377 ∧
    Admissible [true, false, true, true, false] 377 ∧
    (shortcut^[3]) 377 = 425 ∧
    padicValRat 43 (scalarG 377 * scalarG 425) = 0 ∧
    ActiveAt 43 189 ∧ ActiveAt 43 213 := by
  have hpair := lagThree_catalog_actual_cylinders (3 : Fin 6)
  change Admissible [true, false, true, true, false] 377 ∧
    (shortcut^[3]) 377 = 425 at hpair
  exact ⟨by decide, hpair.1, hpair.2,
    scalarG_43_cancellation_control.2.2.1,
    scalarG_43_cancellation_control.2.2.2.1,
    scalarG_43_cancellation_control.2.2.2.2⟩

/-- The terminating source from the paper already has three active primes
at its `110` middle 341.  This is a single finite check, not an escape claim. -/
theorem terminating_227_control :
    shortcut 227 = 341 ∧ shortcut 341 = 512 ∧ (shortcut^[11]) 227 = 1 ∧
    ActiveAt 13 171 ∧ ActiveAt 19 171 ∧ ActiveAt 173 171 := by
  have h13 : ActiveAt 13 171 := by
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    apply active_of_single_valuation_one 2 171 <;> decide
  have h19 : ActiveAt 19 171 := by
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    apply active_of_single_valuation_one 0 171 <;> decide
  have h173 : ActiveAt 173 171 := by
    have : Fact (Nat.Prime 173) := ⟨by norm_num⟩
    apply active_of_single_valuation_one 1 171 <;> decide
  exact ⟨by decide, by decide, by decide, h13, h19, h173⟩

end Langlands.PrimeProfile
