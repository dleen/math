import Langlands.History
import Mathlib.RingTheory.Localization.Integer

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.History

/-- Algebraicity forces a finite relation among the Frobenius powers over the base field. -/
private theorem rational_frobenius_relation (w : Series)
    (hw : IsAlgebraic Base (w : Laurent)) :
    ∃ (d : ℕ) (c : ℕ → Base), (∃ i < d, c i ≠ 0) ∧
      (∑ i ∈ Finset.range d, algebraMap Base Laurent (c i) *
        (w : Laurent) ^ (2 ^ i)) = 0 := by
  classical
  let K : IntermediateField Base Laurent := IntermediateField.adjoin Base {(w : Laurent)}
  have hwK : (w : Laurent) ∈ K :=
    IntermediateField.subset_adjoin Base _ (Set.mem_singleton _)
  let x : K := ⟨(w : Laurent), hwK⟩
  let : FiniteDimensional Base K := IntermediateField.adjoin.finiteDimensional hw.isIntegral
  let v : ℕ → K := fun i => x ^ (2 ^ i)
  have hn : ¬ LinearIndependent Base v := Module.Finite.not_linearIndependent_of_infinite v
  obtain ⟨s, g, hs, i, hi, hg⟩ := not_linearIndependent_iff.mp hn
  let d := s.sup id + 1
  have hsub : s ⊆ Finset.range d := by
    intro j hj
    apply Finset.mem_range.mpr
    have hj' := Finset.le_sup (f := id) hj
    dsimp [d] at *
    omega
  let c : ℕ → Base := fun i => if i ∈ s then g i else 0
  refine ⟨d, c, ⟨i, Finset.mem_range.mp (hsub hi), ?_⟩, ?_⟩
  · simpa [c, hi] using hg
  · have hsL : (∑ j ∈ s, algebraMap Base Laurent (g j) *
        (w : Laurent) ^ (2 ^ j)) = 0 := by
      have hmap := congrArg K.val hs
      simp only [map_sum, map_zero] at hmap
      change (∑ j ∈ s, algebraMap Base Laurent (g j) *
        (w : Laurent) ^ (2 ^ j)) = 0 at hmap
      exact hmap
    have heq : (∑ j ∈ Finset.range d, algebraMap Base Laurent (c j) *
        (w : Laurent) ^ (2 ^ j)) = 0 := by
      calc
        _ = ∑ j ∈ s, algebraMap Base Laurent (c j) * (w : Laurent) ^ (2 ^ j) := by
          symm
          apply Finset.sum_subset hsub
          intro j _ hj
          simp [c, hj]
        _ = ∑ j ∈ s, algebraMap Base Laurent (g j) * (w : Laurent) ^ (2 ^ j) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [c, hj]
        _ = 0 := hsL
    exact heq

/-- Every algebraic power series satisfies a nontrivial polynomial-coefficient
relation among finitely many Frobenius powers. -/
theorem algebraic_frobenius_relation (w : Series)
    (hw : IsAlgebraic Base (w : Laurent)) :
    ∃ (d : ℕ) (P : ℕ → Polynomial F₂), (∃ i < d, P i ≠ 0) ∧
      (∑ i ∈ Finset.range d, ((P i : Polynomial F₂) : Series) * w ^ (2 ^ i)) = 0 := by
  classical
  obtain ⟨d, c, ⟨i, hi, hci⟩, hc⟩ := rational_frobenius_relation w hw
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial F₂)) (Finset.range d) c
  let P : ℕ → Polynomial F₂ := fun j =>
    if hj : j ∈ Finset.range d then Classical.choose (hb j hj) else 0
  have hP (j : ℕ) (hj : j ∈ Finset.range d) :
      algebraMap (Polynomial F₂) Base (P j) = (b : Polynomial F₂) • c j := by
    dsimp only [P]
    rw [dif_pos hj]
    exact Classical.choose_spec (hb j hj)
  have hb0 : (b : Polynomial F₂) ≠ 0 := nonZeroDivisors.ne_zero b.property
  have hbBase : algebraMap (Polynomial F₂) Base (b : Polynomial F₂) ≠ 0 := by
    intro h
    apply hb0
    apply RatFunc.algebraMap_injective F₂
    simpa only [map_zero] using h
  refine ⟨d, P, ⟨i, hi, ?_⟩, ?_⟩
  · intro hz
    have hh := hP i (Finset.mem_range.mpr hi)
    rw [hz, map_zero, Algebra.smul_def] at hh
    exact (mul_ne_zero hbBase hci) hh.symm
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F₂)
    have hm := congrArg (fun z : Laurent => algebraMap Base Laurent
      (algebraMap (Polynomial F₂) Base (b : Polynomial F₂)) * z) hc
    simp only [mul_zero] at hm
    simp only [map_sum, map_mul, map_pow, map_zero]
    convert hm using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hp' : algebraMap (Polynomial F₂) Base (P j) =
        algebraMap (Polynomial F₂) Base (b : Polynomial F₂) * c j := by
      simpa only [Algebra.smul_def] using hP j hj
    have hpL : (HahnSeries.ofPowerSeries ℤ F₂) ((P j : Polynomial F₂) : Series) =
        algebraMap Base Laurent (algebraMap (Polynomial F₂) Base (P j)) := by
      rw [RatFunc.coe_coe]
      rfl
    rw [hpL, hp', map_mul]
    ring

end Langlands.History
