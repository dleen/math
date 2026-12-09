import Mathlib

/-!
# The critical finite-cell estimate in N04 stationary uniqueness

This module formalizes the complex finite-cell estimate in §§5–6 of
`artifacts/reset-control-1007/no-divergence/stationary-uniqueness-proof.md`.
It is an implication from explicit energy and critical-collision hypotheses.
It does not construct the raw kernel, prove its Haar energy bound, or prove
nonatomicity of conditional offset laws.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Collatz.N04CriticalCollision

/-- Pair a finite nonnegative mass vector with complex cell values. -/
def cellPairing {ι : Type*} [Fintype ι] (a : ι → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ i, (a i : ℂ) * f i

/-- The unnormalized collision mass of a finite mass vector. -/
def collision {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  ∑ i, a i ^ 2

theorem collision_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    0 ≤ collision a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Complex Cauchy–Schwarz for cell masses; no probability normalization is needed. -/
theorem cellPairing_sq_le {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (f : ι → ℂ) (ha : ∀ i, 0 ≤ a i) :
    ‖cellPairing a f‖ ^ 2 ≤ collision a * ∑ i, ‖f i‖ ^ 2 := by
  have hnorm : ‖cellPairing a f‖ ≤ ∑ i, a i * ‖f i‖ := by
    calc
      ‖cellPairing a f‖ ≤ ∑ i, ‖(a i : ℂ) * f i‖ := norm_sum_le _ _
      _ = ∑ i, a i * ‖f i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, Complex.norm_of_nonneg (ha i)]
  calc
    ‖cellPairing a f‖ ^ 2 ≤ (∑ i, a i * ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ collision a * ∑ i, ‖f i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => ‖f i‖)

/-- Joint precision `q` has exactly `2^(2q)` cells. -/
abbrev JointCell (q : ℕ) := Fin (2 ^ (2 * q))

theorem jointCell_card (q : ℕ) : Fintype.card (JointCell q) = 2 ^ (2 * q) :=
  Fintype.card_fin _

/-- The squared Haar energy of complex values on the equal-mass joint grid.
Each cell has Haar mass `1 / (2^q)^2`. -/
def haarEnergy (q : ℕ) (f : JointCell q → ℂ) : ℝ :=
  (∑ i, ‖f i‖ ^ 2) / ((2 : ℝ) ^ q) ^ 2

/-- The energy normalization really is the uniform average over all joint cells. -/
theorem haarEnergy_eq_uniform_average (q : ℕ) (f : JointCell q → ℂ) :
    haarEnergy q f = (∑ i, ‖f i‖ ^ 2) / (Fintype.card (JointCell q) : ℝ) := by
  unfold haarEnergy
  rw [jointCell_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hd : ((2 : ℝ) ^ q) ^ 2 = (2 : ℝ) ^ (2 * q) := by
    rw [Nat.mul_comm 2 q, pow_mul]
  rw [hd]

/-- The critical rescaling of joint cell collisions. -/
def criticalCollision (q : ℕ) (a : JointCell q → ℝ) : ℝ :=
  (2 : ℝ) ^ q * collision a

theorem criticalCollision_nonneg (q : ℕ) (a : JointCell q → ℝ) :
    0 ≤ criticalCollision q a :=
  mul_nonneg (by positivity) (collision_nonneg a)

/-- Finite conditional-cell version of (U6).

`σ l` is the level-cell mass and `p l d` its conditional offset-cell mass.
The density bound is supplied as `2^q * σ l ≤ K`. Disintegration, Haar cell
masses, and convergence of conditional probabilities are external obligations. -/
theorem conditional_collision_le {Level Offset : Type*}
    [Fintype Level] [Fintype Offset]
    (q : ℕ) (K : ℝ) (σ : Level → ℝ) (p : Level → Offset → ℝ)
    (hσ : ∀ l, 0 ≤ σ l) (hcap : ∀ l, (2 : ℝ) ^ q * σ l ≤ K) :
    (2 : ℝ) ^ q * (∑ l, ∑ d, (σ l * p l d) ^ 2) ≤
      K * (∑ l, σ l * ∑ d, p l d ^ 2) := by
  have hpoint (l : Level) (d : Offset) :
      (2 : ℝ) ^ q * (σ l * p l d) ^ 2 ≤ K * (σ l * p l d ^ 2) := by
    calc
      (2 : ℝ) ^ q * (σ l * p l d) ^ 2 =
          ((2 : ℝ) ^ q * σ l) * (σ l * p l d ^ 2) := by ring
      _ ≤ K * (σ l * p l d ^ 2) :=
        mul_le_mul_of_nonneg_right (hcap l) (mul_nonneg (hσ l) (sq_nonneg _))
  calc
    (2 : ℝ) ^ q * (∑ l, ∑ d, (σ l * p l d) ^ 2) =
        ∑ l, ∑ d, (2 : ℝ) ^ q * (σ l * p l d) ^ 2 := by
          simp only [Finset.mul_sum]
    _ ≤ ∑ l, ∑ d, K * (σ l * p l d ^ 2) := by
      apply Finset.sum_le_sum
      intro l _
      exact Finset.sum_le_sum fun d _ => hpoint l d
    _ = K * (∑ l, σ l * ∑ d, p l d ^ 2) := by
      simp only [Finset.mul_sum]

/-- The exact cancellation of the `n`-dependent dyadic factors. -/
theorem dyadic_scaling (n q₀ : ℕ) (C : ℝ) :
    (C / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (n + q₀)) ^ 2 =
      (C * (2 : ℝ) ^ q₀) * (2 : ℝ) ^ (n + q₀) := by
  rw [pow_add]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hn]

/-- The decisive N04 bound at the exact precision `q = n + q₀`.

Squared Haar energy `≤ C / 2^n` meets the critical collision scale without
any residual factor growing with `n`. -/
theorem critical_pairing_sq_le (n q₀ : ℕ) (C : ℝ)
    (a : JointCell (n + q₀) → ℝ) (f : JointCell (n + q₀) → ℂ)
    (ha : ∀ i, 0 ≤ a i)
    (henergy : haarEnergy (n + q₀) f ≤ C / (2 : ℝ) ^ n) :
    ‖cellPairing a f‖ ^ 2 ≤
      (C * (2 : ℝ) ^ q₀) * criticalCollision (n + q₀) a := by
  have hden : 0 < ((2 : ℝ) ^ (n + q₀)) ^ 2 := by positivity
  have hsum : (∑ i, ‖f i‖ ^ 2) ≤
      (C / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (n + q₀)) ^ 2 :=
    (div_le_iff₀ hden).mp henergy
  calc
    ‖cellPairing a f‖ ^ 2 ≤ collision a * ∑ i, ‖f i‖ ^ 2 :=
      cellPairing_sq_le a f ha
    _ ≤ collision a *
        ((C / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (n + q₀)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (collision_nonneg a)
    _ = (C * (2 : ℝ) ^ q₀) * criticalCollision (n + q₀) a := by
      rw [dyadic_scaling]
      unfold criticalCollision
      ring

/-- The equivalent unsquared Cauchy–Schwarz bound. -/
theorem critical_pairing_norm_le (n q₀ : ℕ) (C : ℝ)
    (a : JointCell (n + q₀) → ℝ) (f : JointCell (n + q₀) → ℂ)
    (ha : ∀ i, 0 ≤ a i)
    (henergy : haarEnergy (n + q₀) f ≤ C / (2 : ℝ) ^ n) :
    ‖cellPairing a f‖ ≤
      Real.sqrt ((C * (2 : ℝ) ^ q₀) * criticalCollision (n + q₀) a) := by
  have h := Real.sqrt_le_sqrt (critical_pairing_sq_le n q₀ C a f ha henergy)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

/-- A general square-bound limit lemma for complex numbers. -/
theorem tendsto_zero_of_norm_sq_le (z : ℕ → ℂ) (r : ℕ → ℝ) (D : ℝ)
    (hbound : ∀ n, ‖z n‖ ^ 2 ≤ D * r n)
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => ‖z n‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) hbound
    simpa only [mul_zero] using hr.const_mul D
  have hnorm : Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Critical collision decay and the exact Haar rate force all these pairings to zero.

The cell type changes with `n`; no fixed-grid limit or uniformity over growing
input characters is assumed. -/
theorem pairing_tendsto_zero (q₀ : ℕ) (C : ℝ)
    (a : (n : ℕ) → JointCell (n + q₀) → ℝ)
    (f : (n : ℕ) → JointCell (n + q₀) → ℂ)
    (ha : ∀ n i, 0 ≤ a n i)
    (henergy : ∀ n, haarEnergy (n + q₀) (f n) ≤ C / (2 : ℝ) ^ n)
    (hcollision : Tendsto (fun n => criticalCollision (n + q₀) (a n))
      atTop (𝓝 0)) :
    Tendsto (fun n => cellPairing (a n) (f n)) atTop (𝓝 0) := by
  exact tendsto_zero_of_norm_sq_le _ _ (C * (2 : ℝ) ^ q₀)
    (fun n => critical_pairing_sq_le n q₀ C (a n) (f n) (ha n) (henergy n))
    hcollision

/-- If stationarity identifies the pairings with a fixed mean, that mean is zero.
This is conditional on the supplied finite-cell representation of stationarity. -/
theorem stationary_mean_eq_zero (q₀ : ℕ) (C : ℝ)
    (a : (n : ℕ) → JointCell (n + q₀) → ℝ)
    (f : (n : ℕ) → JointCell (n + q₀) → ℂ)
    (ha : ∀ n i, 0 ≤ a n i)
    (henergy : ∀ n, haarEnergy (n + q₀) (f n) ≤ C / (2 : ℝ) ^ n)
    (hcollision : Tendsto (fun n => criticalCollision (n + q₀) (a n))
      atTop (𝓝 0))
    (m : ℂ) (hstationary : ∀ n, cellPairing (a n) (f n) = m) : m = 0 := by
  have hm : Tendsto (fun _ : ℕ => m) atTop (𝓝 0) := by
    simpa only [hstationary] using pairing_tendsto_zero q₀ C a f ha henergy hcollision
  exact tendsto_nhds_unique tendsto_const_nhds hm

/-- The two successive limits used for an unbounded level density.

For each fixed truncation `K`, its complex contribution `z K n` vanishes as
`n → ∞`. The residual bound is uniform in `n`, and only then does `K → ∞`.
The truncated law need not itself be stationary. -/
theorem mean_eq_zero_of_vanishing_truncations (m : ℂ)
    (z : ℕ → ℕ → ℂ) (ε : ℕ → ℝ) (B : ℝ)
    (hz : ∀ K, Tendsto (z K) atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (herror : ∀ K n, ‖m - z K n‖ ≤ B * ε K) : m = 0 := by
  have hK (K : ℕ) : ‖m‖ ≤ B * ε K := by
    have hznorm : Tendsto (fun n => ‖z K n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hz K).norm
    have hlim : Tendsto (fun n => B * ε K + ‖z K n‖) atTop (𝓝 (B * ε K)) := by
      simpa only [add_zero] using hznorm.const_add (B * ε K)
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    calc
      ‖m‖ = ‖(m - z K n) + z K n‖ := by rw [sub_add_cancel]
      _ ≤ ‖m - z K n‖ + ‖z K n‖ := norm_add_le _ _
      _ ≤ B * ε K + ‖z K n‖ := add_le_add (herror K n) le_rfl
  have hm : ‖m‖ ≤ 0 := by
    have hlim : Tendsto (fun K => B * ε K) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul B
    exact ge_of_tendsto hlim (Eventually.of_forall hK)
  exact norm_eq_zero.mp (le_antisymm hm (norm_nonneg m))

end Collatz.N04CriticalCollision
