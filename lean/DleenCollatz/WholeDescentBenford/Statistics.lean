import DleenCollatz.WholeDescentBenford.Relative
import DleenCollatz.WholeDescentBenford.Thin

/-!
# Paper 23: empirical interval-and-word laws and their marginals

The joint and valuation convergence statements are predicates on the actual
orbit samples. This file proves their marginal and relative-density consequences;
it does not postulate an unconditional instance of the joint law.
-/

namespace Collatz.WholeDescentBenford

open Finset Filter
open scoped Topology Classical

noncomputable def fairMass (j : ℕ) : ℝ := 1 / (2 : ℝ) ^ j

noncomputable def intervalMass (B : ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (∑ k ∈ range (stop n), if a ≤ mantissa B (orbit n k) ∧ mantissa B (orbit n k) < b
    then (1 : ℝ) else 0) / stop n

noncomputable def jointMass (B : ℝ) (j n : ℕ) (u : Fin j → Bool) (a b : ℝ) : ℝ :=
  (∑ k ∈ range (stop n), if parityWord j n k = u then
    if a ≤ mantissa B (orbit n k) ∧ mantissa B (orbit n k) < b then (1 : ℝ) else 0
    else 0) / stop n

noncomputable def wordMass (j n : ℕ) (u : Fin j → Bool) : ℝ :=
  (∑ k ∈ range (stop n), if parityWord j n k = u then (1 : ℝ) else 0) / stop n

@[simp] theorem jointMass_empty (B : ℝ) (j n : ℕ) (u : Fin j → Bool)
    (a b : ℝ) (hn : stop n = 0) : jointMass B j n u a b = 0 := by
  simp [jointMass, hn]

theorem sum_jointMass (B : ℝ) (j n : ℕ) (a b : ℝ) :
    ∑ u : Fin j → Bool, jointMass B j n u a b = intervalMass B n a b := by
  unfold jointMass intervalMass
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp

theorem jointMass_full_interval (B : ℝ) (j n : ℕ) (u : Fin j → Bool) :
    jointMass B j n u 0 1 = wordMass j n u := by
  simp [jointMass, wordMass, mantissa, Int.fract_nonneg, Int.fract_lt_one]

theorem fairMass_sum (j : ℕ) : ∑ _ : Fin j → Bool, fairMass j = 1 := by
  simp [fairMass, Nat.cast_pow]

def UnitInterval (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ b ∧ b ≤ 1

/-- Interval-uniform joint convergence, equivalent to the paper's finite max/sup form. -/
def JointLaw (B : ℝ) (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun X => (naturalSource X).mass
    {n | ∃ (u : Fin j → Bool) (a b : ℝ), UnitInterval a b ∧
      ε < |jointMass B j n u a b - fairMass j * (b - a)|}) atTop (𝓝 0)

/-- Benford's law for extreme half-open intervals; discrepancy is zero on empty samples. -/
def BenfordLaw (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun X => (naturalSource X).mass
    {n | stop n ≠ 0 ∧ ∃ a b : ℝ, UnitInterval a b ∧ ε < |intervalMass B n a b - (b - a)|})
      atTop (𝓝 0)

/-- The joint law implies the fair-coin word marginal. -/
theorem JointLaw.parity {B : ℝ} {j : ℕ} (h : JointLaw B j) (u : Fin j → Bool) :
    ConvergesInDensity (fun n => wordMass j n u) (fairMass j) := by
  intro ε hε
  apply squeeze_zero (fun X => (naturalSource X).nonneg _) _ (h ε hε)
  intro X
  apply (naturalSource X).mono
  intro n hn
  refine ⟨u, 0, 1, by norm_num [UnitInterval], ?_⟩
  simpa [jointMass_full_interval] using hn

/-- Summing the finitely many words gives the unmarked interval error bound. -/
theorem interval_error_le_sum (B : ℝ) (j n : ℕ) (a b : ℝ) :
    |intervalMass B n a b - (b - a)| ≤
      ∑ u : Fin j → Bool, |jointMass B j n u a b - fairMass j * (b - a)| := by
  have heq : intervalMass B n a b - (b - a) =
      ∑ u : Fin j → Bool, (jointMass B j n u a b - fairMass j * (b - a)) := by
    rw [sum_sub_distrib, sum_jointMass, ← sum_mul, fairMass_sum, one_mul]
  rw [heq]
  exact abs_sum_le_sum_abs _ _

/-- The joint product law implies Benford's law, including uniformity in the interval. -/
theorem JointLaw.benford {B : ℝ} {j : ℕ} (h : JointLaw B j) : BenfordLaw B := by
  intro ε hε
  let M : ℝ := Fintype.card (Fin j → Bool)
  have hM : 0 < M := by dsimp [M]; positivity
  apply squeeze_zero (fun X => (naturalSource X).nonneg _) _ (h (ε / M) (div_pos hε hM))
  intro X
  apply (naturalSource X).mono
  rintro n ⟨_hn, a, b, hab, hbad⟩
  by_contra hn
  have hsmall : ∀ u : Fin j → Bool,
      |jointMass B j n u a b - fairMass j * (b - a)| ≤ ε / M := by
    intro u
    by_contra hu
    exact hn ⟨u, a, b, hab, lt_of_not_ge hu⟩
  have hsum := Finset.sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin j → Bool))) => hsmall u)
  have hbound := interval_error_le_sum B j n a b
  have heq : (∑ _ : Fin j → Bool, ε / M) = ε := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    change M * (ε / M) = ε
    field_simp
  rw [heq] at hsum
  linarith

/-- Residue frequencies are exactly parity-word frequencies, with the word supplied by Terras. -/
theorem residue_frequency_eq_word (j n : ℕ) (r : ZMod (2 ^ j)) :
    (∑ k ∈ range (stop n), if (orbit n k : ZMod (2 ^ j)) = r then (1 : ℝ) else 0) /
        stop n = wordMass j n (Terras.parityPrefixOfResidue j r) := by
  unfold wordMass parityWord
  simp only [Terras.natCast_eq_residue_iff_parityPrefix_eq]

theorem JointLaw.residue {B : ℝ} {j : ℕ} (h : JointLaw B j) (r : ZMod (2 ^ j)) :
    ConvergesInDensity
      (fun n => (∑ k ∈ range (stop n),
        if (orbit n k : ZMod (2 ^ j)) = r then (1 : ℝ) else 0) / stop n) (fairMass j) := by
  simp only [residue_frequency_eq_word]
  exact h.parity _

end Collatz.WholeDescentBenford
