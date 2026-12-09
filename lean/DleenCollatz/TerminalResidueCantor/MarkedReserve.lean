import DleenCollatz.TerminalResidueCantor.HarmonicCharge

/-!
# Finite marked-fan coarsening and the safe harmonic reserve

These are the algebraic producers of the `44 r ε` error and the safe-set
reserve. The inverse construction must still produce the marked incidences,
the original fine reserve, and the fixed-conductor error census.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Collatz.TerminalResidueCantor

def finiteMarkedFan {Z : Type*} (g : ℕ → Z → ℝ) (J : ℕ) (z : Z) : ℝ :=
  ∑ j ∈ range J, (1 / 4 : ℝ) ^ j * g j z

private theorem quarter_geom_sum_le (J : ℕ) :
    (∑ j ∈ range J, (1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have heq : (∑ j ∈ range J, (1 / 4 : ℝ) ^ j) =
      (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ J) := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) J]

/-- Coarsening the fine marks costs at most `44 r ε`, because the
geometric fan has mass at most `4/3` and each census costs `33 r ε`. -/
theorem finite_marked_fan_coarsening {Z : Type*} [Fintype Z]
    (fine coarse : ℕ → Z → ℝ) (v W : Z → ℝ) (J : ℕ) (r ε : ℝ)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hv : ∀ z, 0 ≤ v z) (hvW : ∀ z, v z ≤ W z)
    (hcensus : ∀ j ∈ range J, (∑ z, W z * |fine j z - coarse j z|) ≤ 33 * r * ε) :
    (∑ z, v z * finiteMarkedFan fine J z) ≤
      (∑ z, v z * finiteMarkedFan coarse J z) + 44 * r * ε := by
  have hpoint (j : ℕ) (hj : j ∈ range J) :
      (∑ z, v z * fine j z) ≤ (∑ z, v z * coarse j z) + 33 * r * ε := by
    have hdiff : (∑ z, v z * fine j z) ≤
        (∑ z, v z * coarse j z) + ∑ z, W z * |fine j z - coarse j z| := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro z _
      have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (fine j z - coarse j z)) (hv z)
      have h₂ := mul_le_mul_of_nonneg_right (hvW z) (abs_nonneg (fine j z - coarse j z))
      nlinarith
    exact hdiff.trans (add_le_add le_rfl (hcensus j hj))
  have hsum := sum_le_sum (s := range J) fun j hj =>
    mul_le_mul_of_nonneg_left (hpoint j hj) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j)
  have hexchange (g : ℕ → Z → ℝ) :
      (∑ z, v z * finiteMarkedFan g J z) =
        ∑ j ∈ range J, (1 / 4 : ℝ) ^ j * ∑ z, v z * g j z := by
    simp only [finiteMarkedFan, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro z _
    ring
  rw [hexchange, hexchange]
  calc
    _ ≤ (∑ j ∈ range J, (1 / 4 : ℝ) ^ j * ∑ z, v z * coarse j z) +
        (∑ j ∈ range J, (1 / 4 : ℝ) ^ j) * (33 * r * ε) := by
      simpa only [mul_add, sum_add_distrib, sum_mul] using hsum
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (quarter_geom_sum_le J)
        (show 0 ≤ 33 * r * ε by positivity)
      linarith

/-- Exact-height charging enlarges to the safe shell while retaining the
safe-set restriction. The marked fine reserve and error bound are finite. -/
theorem safe_harmonic_reserve_from_marked_family
    {Z Owner : Type*} [Fintype Z] [Fintype Owner]
    (owner : Z → Owner) (source : Z → ℕ) (potential : Owner → ℝ)
    (v W fine coarse : Z → ℝ) (F : ℕ → ℝ) (safeShell : Finset ℕ) (r ε : ℝ)
    (hinj : Function.Injective (fun z => (owner z, source z)))
    (hpotential : ∀ i, 0 ≤ potential i) (hpot : (∑ i, potential i) = r)
    (hsource : ∀ z, 0 < source z) (hsourceMem : ∀ z, source z ∈ safeShell)
    (hv : ∀ z, 0 ≤ v z) (hvW : ∀ z, v z ≤ W z)
    (hcharge : ∀ z, (source z : ℝ) * W z ≤ potential (owner z))
    (hF : ∀ x, 0 ≤ F x) (henvelope : ∀ z, coarse z ≤ F (source z))
    (hreserve : (2 / 3 : ℝ) ≤ ∑ z, v z * fine z)
    (hcoarse : (∑ z, v z * fine z) ≤ (∑ z, v z * coarse z) + 44 * r * ε) :
    (2 / 3 : ℝ) ≤ r * (∑ x ∈ safeShell, F x / x) + 44 * r * ε := by
  have hr : 0 ≤ r := hpot ▸ sum_nonneg fun i _ => hpotential i
  have hc := harmonic_source_charge owner source potential W F hinj hpotential hF hsource hcharge
  rw [hpot] at hc
  have hsub : univ.image source ⊆ safeShell := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact hsourceMem z
  have hs := sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => div_nonneg (hF x) (Nat.cast_nonneg x))
  have hm : (∑ z, v z * coarse z) ≤ ∑ z, W z * F (source z) := by
    apply sum_le_sum
    intro z _
    exact (mul_le_mul_of_nonneg_left (henvelope z) (hv z)).trans
      (mul_le_mul_of_nonneg_right (hvW z) (hF _))
  exact hreserve.trans (hcoarse.trans
    (add_le_add (hm.trans (hc.trans (mul_le_mul_of_nonneg_left hs hr))) le_rfl))

end Collatz.TerminalResidueCantor
