import Mathlib

/-!
# Paper 24: correlation moments and closed-event prime domination

The inputs for Evans, RH short intervals and upper prime-pair sieves are
exposed at the level of finite density moments. No Brownian path comparison
or prime number theorem is built into the definitions of the conclusions.
-/

namespace Collatz.FibreEquidistribution

noncomputable section
open Finset Filter Real
open scoped Topology

section Moments
variable {α : Type*} [Fintype α]

def weightedMean (w f : α → ℝ) : ℝ := ∑ x, w x * f x
def weightedSecond (w f : α → ℝ) : ℝ := ∑ x, w x * (f x)^2
def weightedL1 (w f : α → ℝ) : ℝ := ∑ x, w x * |f x - 1|

theorem weighted_variance_identity (w f : α → ℝ) (hw : ∑ x, w x = 1) :
    (∑ x, w x * (f x - 1)^2) = weightedSecond w f - 2*weightedMean w f + 1 := by
  calc
    _ = ∑ x, (w x*(f x)^2 - 2*(w x*f x) + w x) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hw]; rfl

/-- L2 flattening implies L1 flattening for a finite probability reference. -/
theorem weightedL1_sq_le_variance (w f : α → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) :
    (weightedL1 w f)^2 ≤ weightedSecond w f - 2*weightedMean w f + 1 := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset α)
    (r := fun x => w x * |f x - 1|) (f := w) (g := fun x => w x*(f x-1)^2)
    (fun x _ => hw0 x) (fun x _ => mul_nonneg (hw0 x) (sq_nonneg _))
    (fun x _ => by rw [mul_pow, sq_abs]; ring_nf; rfl)
  rw [hw1, one_mul, weighted_variance_identity w f hw1] at h
  exact h

/-- This also gives the whole-path square-root domination from a bounded
second moment, by taking f to be the translated-source density. -/
theorem event_domination_of_second_moment (w f : α → ℝ) (E : Finset α)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ E, w x*f x)^2 ≤ (∑ x ∈ E, w x) * weightedSecond w f := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul E
    (r := fun x => w x*f x) (f := w) (g := fun x => w x*(f x)^2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  have hs : ∑ x ∈ E, w x*(f x)^2 ≤ weightedSecond w f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (hw x) (sq_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_left hs (sum_nonneg fun x _ => hw x))

end Moments

/-- Normalized correlation inputs: the diagonal and exceptional-shift
contributions vanish and the principal off-diagonal term tends to one.
These are the exact moment obligations supplied by the cited prime estimates. -/
structure CorrelationMomentInput {α : ℕ → Type*} [∀ X, Fintype (α X)]
    (w f : (X : ℕ) → α X → ℝ) (diagonal principal exceptional : ℕ → ℝ) : Prop where
  weight_nonneg : ∀ X x, 0 ≤ w X x
  weight_sum : ∀ X, ∑ x, w X x = 1
  mean_limit : Tendsto (fun X => weightedMean (w X) (f X)) atTop (𝓝 1)
  second_bound : ∀ X, weightedSecond (w X) (f X) ≤ diagonal X + principal X + exceptional X
  diagonal_limit : Tendsto diagonal atTop (𝓝 0)
  principal_limit : Tendsto principal atTop (𝓝 1)
  exceptional_limit : Tendsto exceptional atTop (𝓝 0)

/-- The finite second-moment step in the semiprime and RH-prime transfers. -/
theorem correlation_L1_limit {α : ℕ → Type*} [∀ X, Fintype (α X)]
    {w f : (X : ℕ) → α X → ℝ} {d p e : ℕ → ℝ}
    (input : CorrelationMomentInput w f d p e) :
    Tendsto (fun X => weightedL1 (w X) (f X)) atTop (𝓝 0) := by
  have hv : Tendsto (fun X => d X + p X + e X - 2*weightedMean (w X) (f X) + 1)
      atTop (𝓝 0) := by
    have h := (((input.diagonal_limit.add input.principal_limit).add input.exceptional_limit).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul input.mean_limit)).add (tendsto_const_nhds (x := (1:ℝ)))
    norm_num at h
    exact h
  have hs := (continuous_sqrt.tendsto 0).comp hv
  simp only [sqrt_zero] at hs
  apply squeeze_zero (fun X => sum_nonneg fun x _ =>
    mul_nonneg (input.weight_nonneg X x) (abs_nonneg _)) _ hs
  intro X
  apply le_sqrt_of_sq_le
  have h := weightedL1_sq_le_variance (w X) (f X) (input.weight_nonneg X) (input.weight_sum X)
  change (weightedL1 (w X) (f X))^2 ≤ _
  exact h.trans (by linarith [input.second_bound X])

/-- Scheffe's elementary finite identity, used in the RH short-interval route. -/
theorem abs_sub_one_identity {x : ℝ} : |x-1| = x-1 + 2*max (1-x) 0 := by
  by_cases h : x ≤ 1
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring

/-- Optimizing lambda gives precisely the cube-root closed-set comparison.
Here L is the limiting upper probability and p the reference closed-set mass. -/
theorem prime_cube_root_bound {A L p : ℝ} (hA : 0 ≤ A) (hL : L ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbound : ∀ ell : ℝ, 0 < ell → ell < 1 → L ≤ A*sqrt ell + 2*p/ell) :
    L ≤ (A+2)*p^(1/3 : ℝ) := by
  rcases eq_or_lt_of_le hp0 with hp | hp
  · have hpzero : p = 0 := hp.symm
    subst p
    have ht : Tendsto (fun n : ℕ => (1 : ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hs : Tendsto (fun n : ℕ => A*sqrt ((1:ℝ)/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((continuous_sqrt.tendsto 0).comp ht)
    have hz : L ≤ 0 := ge_of_tendsto hs (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
      simpa using hbound (1/((n:ℝ)+1)) (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))⟩)
    simpa using hz
  · rcases eq_or_lt_of_le hp1 with hpone | hpone
    · subst p
      simpa using hL.trans (by linarith : (1:ℝ) ≤ A+2)
    · have hell0 : 0 < p^(2/3:ℝ) := rpow_pos_of_pos hp _
      have hell1 : p^(2/3:ℝ) < 1 := rpow_lt_one hp.le hpone (by norm_num)
      have hs : sqrt (p^(2/3:ℝ)) = p^(1/3:ℝ) := by
        rw [sqrt_eq_rpow, ← rpow_mul hp.le]
        norm_num
      have hd : p / p^(2/3:ℝ) = p^(1/3:ℝ) := by
        calc
          p / p^(2/3:ℝ) = p^((1:ℝ)-(2/3:ℝ)) := by rw [rpow_sub hp, rpow_one]
          _ = p^(1/3:ℝ) := by norm_num
      have hb := hbound (p^(2/3:ℝ)) hell0 hell1
      rw [hs, show 2*p/p^(2/3:ℝ) = 2*(p/p^(2/3:ℝ)) by ring, hd] at hb
      nlinarith only [hb]

/-- The constant A(s0) in Theorem (primepaths). -/
def primeDominationConstant (B₀ s₀ : ℝ) : ℝ :=
  8*B₀/(2-s₀) * sqrt (2*log 2/s₀)

theorem restricted_constant_identity {B₀ s₀ : ℝ} (hs : 0 < s₀) (hs' : s₀ ≤ 1) :
    4*B₀/(1-s₀/2)*sqrt (log 2/(s₀/2)) = primeDominationConstant B₀ s₀ := by
  unfold primeDominationConstant
  have hd : 2-s₀ ≠ 0 := ne_of_gt (by linarith)
  have he : log 2/(s₀/2) = 2*log 2/s₀ := by ring
  rw [he]
  field_simp
  ring

end
end Collatz.FibreEquidistribution
