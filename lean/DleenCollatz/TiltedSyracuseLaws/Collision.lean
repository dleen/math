import DleenCollatz.TiltedSyracuseLaws.Information

/-!
# Identical-word collision obstruction (P12, Proposition `prop:collision`)

All collision lower bounds below refer to the constructed cylinder laws of an
arbitrary positive-gap PMF. The geometric square sum is evaluated separately.
-/
noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace Collatz.TiltedSyracuseLaws.Collision
open Arithmetic Information DataProcessing

/-- Sum of the squared atom masses of the gap law. -/
def gapCollision (p : PMF ℕ+) : ℝ := ∑' a, (p a).toReal ^ 2

private theorem pmf_real_le_one {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (PMF.coe_le_one p a)

private theorem pmf_real_summable {α : Type*} (p : PMF α) :
    Summable (fun a => (p a).toReal) := by
  apply ENNReal.summable_toReal
  rw [PMF.tsum_coe]
  exact ENNReal.one_ne_top

private theorem pmf_real_square_summable {α : Type*} (p : PMF α) :
    Summable (fun a => (p a).toReal ^ 2) :=
  (pmf_real_summable p).of_nonneg_of_le (fun _ => sq_nonneg _) (fun a => by
    have h0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
    nlinarith [pmf_real_le_one p a])

/-- Grouping countably many atoms into finitely many cells increases collisions. -/
theorem collision_map_ge {α β : Type*} [Fintype β] (p : PMF α) (F : α → β) :
    (∑' a, (p a).toReal ^ 2) ≤ ∑ b, ((p.map F) b).toReal ^ 2 := by
  have hm (b : β) : ((p.map F) b).toReal =
      ∑' a, if b = F a then (p a).toReal else 0 := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro a
      split_ifs <;> rfl
    · intro a
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  apply (pmf_real_square_summable p).tsum_le_of_sum_le
  intro s
  calc
    (∑ a ∈ s, (p a).toReal ^ 2) =
        ∑ b, ∑ a ∈ s, (if b = F a then (p a).toReal else 0) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp
    _ ≤ ∑ b, (∑ a ∈ s, if b = F a then (p a).toReal else 0) ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun a _ => by split_ifs <;> positivity)
    _ ≤ ∑ b, ((p.map F) b).toReal ^ 2 := by
      apply Finset.sum_le_sum
      intro b _
      have hs : (∑ a ∈ s, if b = F a then (p a).toReal else 0) ≤
          ((p.map F) b).toReal := by
        rw [hm]
        exact (pmf_real_summable p).of_nonneg_of_le
          (fun a => by split_ifs <;> positivity)
          (fun a => by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg) |>.sum_le_tsum s (fun a _ => by
            split_ifs <;> positivity)
      have h0 : 0 ≤ ∑ a ∈ s, if b = F a then (p a).toReal else 0 :=
        Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
      nlinarith

/-- Each full transfer row has at least the identical-gap collision mass. -/
theorem kernel_collision_ge (p : PMF ℕ+) (n : ℕ) (x : Residue n) :
    gapCollision p ≤ ∑ y, kernel p n x y ^ 2 :=
  collision_map_ge p (step n x)

/-- Unnormalized cylinder collision probability. -/
def cylinderCollision (p : PMF ℕ+) (n : ℕ) : ℝ :=
  ∑ x, mass p n x ^ 2

/-- Keeping identical input atoms and identical gaps gives the one-step bound. -/
theorem cylinderCollision_succ_ge (p : PMF ℕ+) (n : ℕ) :
    gapCollision p * cylinderCollision p n ≤ cylinderCollision p (n + 1) := by
  unfold cylinderCollision
  rw [mass_succ_push]
  calc
    gapCollision p * ∑ x, mass p n x ^ 2 ≤
        ∑ x, mass p n x ^ 2 * ∑ y, kernel p n x y ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      simpa only [mul_comm (gapCollision p)] using
        mul_le_mul_of_nonneg_left (kernel_collision_ge p n x) (sq_nonneg (mass p n x))
    _ = ∑ y, ∑ x, (mass p n x * kernel p n x y) ^ 2 := by
      simp_rw [Finset.mul_sum, mul_pow]
      rw [Finset.sum_comm]
    _ ≤ ∑ y, push (kernel p n) (mass p n) y ^ 2 := by
      apply Finset.sum_le_sum
      intro y _
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun x _ =>
        mul_nonneg (mass_nonneg p n x) (kernel_nonneg p n x y))

theorem cylinderCollision_zero (p : PMF ℕ+) : cylinderCollision p 0 = 1 := by
  unfold cylinderCollision mass
  let : Subsingleton (Residue 0) := ZMod.subsingleton_iff.mpr (by norm_num)
  have h (x : Residue 0) : x = 0 := Subsingleton.elim _ _
  simp [CylinderLaw.law, h]

/-- Proposition `prop:collision`, before the Haar normalization. -/
theorem cylinderCollision_ge_pow (p : PMF ℕ+) (n : ℕ) :
    gapCollision p ^ n ≤ cylinderCollision p n := by
  induction n with
  | zero => simp [cylinderCollision_zero]
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (tsum_nonneg fun _ => sq_nonneg _)).trans
      (cylinderCollision_succ_ge p n)

/-- Squared L² norm of the actual cylinder density with respect to uniform Haar. -/
def cylinderEnergy (p : PMF ℕ+) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ n * cylinderCollision p n

/-- `cylinderEnergy` is the exact uniform mean square of the cylinder density. -/
theorem cylinderEnergy_eq_uniform_mean_square (p : PMF ℕ+) (n : ℕ) :
    cylinderEnergy p n = (∑ x : Residue n, CylinderLaw.density p n x ^ 2) / (3 : ℝ) ^ n := by
  unfold cylinderEnergy cylinderCollision CylinderLaw.density mass
  simp_rw [mul_pow, ← Finset.mul_sum]
  field_simp

/-- P12, Proposition `prop:collision`: `‖W_n‖₂² ≥ (3 s₂)^n`. -/
theorem cylinderEnergy_ge_pow (p : PMF ℕ+) (n : ℕ) :
    (3 * gapCollision p) ^ n ≤ cylinderEnergy p n := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (cylinderCollision_ge_pow p n) (by positivity)

/-- Exact geometric square sum, indexed by `g-1`. -/
theorem geometric_square_hasSum {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasSum (fun k : ℕ => (θ * (1 - θ) ^ k) ^ 2) (θ / (2 - θ)) := by
  have hq0 : 0 ≤ (1 - θ) ^ 2 := sq_nonneg _
  have hq1 : (1 - θ) ^ 2 < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (θ ^ 2)
  have hd : 1 - (1 - θ) ^ 2 ≠ 0 := by nlinarith
  have he : θ ^ 2 * (1 - (1 - θ) ^ 2)⁻¹ = θ / (2 - θ) := by
    field_simp [hd, show 2 - θ ≠ 0 by linarith]
    ring
  rw [he] at h
  convert h using 1
  funext k
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k 2]

/-- The identical-word obstruction is supercritical exactly above one half. -/
theorem geometric_supercritical_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 < 3 * θ / (2 - θ) ↔ 1 / 2 < θ := by
  rw [lt_div_iff₀ (by linarith : 0 < 2 - θ)]
  constructor <;> intro h <;> linarith

end Collatz.TiltedSyracuseLaws.Collision
