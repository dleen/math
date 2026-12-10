import DleenCollatz.MazurPositiveDensityBridge
import Langlands.CartierBasinDistance

/-!
# Paper 09: the Mazur positive-density bridge

The explicit Mazur bound supplies the positive lower density of every ordinary
predecessor basin whose target is positive and not divisible by three.
-/

namespace Langlands.DirichletCartierRange

open Collatz Collatz.MazurPositiveDensityBridge CartierFluxCost
open scoped Classical

/-- The explicit predecessor count gives a positive lower density after absorbing the floor. -/
theorem mazurPositiveDensityHyp_proved : MazurPositiveDensityHyp := by
  intro a ha ha₃
  let count (X : ℕ) :=
    ((Finset.range X).filter (fun n => 0 < n ∧ ∃ k : ℕ, Collatz.step^[k] n = a)).card
  have lowerBound (c : ℝ) (hc : 0 < c) (hcount : ∀ X : ℕ, ⌊c * (X : ℝ)⌋₊ ≤ count X) :
      ∃ c' : ℝ, 0 < c' ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c' * (X : ℝ) ≤ count X := by
    obtain ⟨X₀, hX₀⟩ := exists_nat_ge (2 / c)
    refine ⟨c / 2, div_pos hc zero_lt_two, X₀, ?_⟩
    intro X hX
    have hscale : 2 ≤ (X : ℝ) * c :=
      (div_le_iff₀ hc).mp (hX₀.trans (Nat.cast_le.mpr hX))
    have hfloor : c / 2 * (X : ℝ) ≤ (⌊c * (X : ℝ)⌋₊ : ℝ) := by
      linarith only [hscale, Nat.lt_floor_add_one (c * (X : ℝ))]
    exact hfloor.trans (Nat.cast_le.mpr (hcount X))
  refine lowerBound (collatzDensityDep a) ?_ ?_
  · rw [CollatzPosDens.collatzDensityDep_eq]
    exact one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ha) _)
      (Nat.cast_pos.mpr CollatzPosDens.towerConstant_pos))
  · intro X
    refine (explicit_positive_density_reaches_not_three_dvd ha₃ X).trans (Finset.card_le_card ?_)
    intro n hn
    obtain ⟨hnX, hodd, ⟨k, _, hk⟩, _⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnX, hodd.pos, k, ?_⟩
    rw [← TaoBridge.col_eq_step, ← collatz_iterate_eq_tao]
    exact hk

/-- Every positive shortcut component has divergent log-Dirichlet mass for `η ≤ 1`. -/
theorem component_dirichlet_not_summable_unconditional {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : η ≤ 1) :
    ¬ Summable (fun m : ℕ+ => if SameComp m.1 n then (dirWeight η m.1)⁻¹ else 0) :=
  component_dirichlet_not_summable_of_mazur mazurPositiveDensityHyp_proved hn hη

/-- Every positive shortcut component has divergent zeta series at `1`. -/
theorem component_zeta_one_diverges_unconditional {n : ℕ} (hn : 0 < n) :
    ¬ Summable (fun m : ℕ+ => if SameComp m.1 n then ((m.1 : ℝ)⁻¹) else 0) :=
  component_zeta_one_diverges_of_mazur mazurPositiveDensityHyp_proved hn

/-- The range of `I - Q` is dense for `η ≤ 1`. -/
theorem range_sub_cartierOp_dense_unconditional {η : ℝ} (hη : η ≤ 1) :
    (LinearMap.range (subCartierOp η).toLinearMap).topologicalClosure = ⊤ :=
  range_sub_cartierOp_dense mazurPositiveDensityHyp_proved hη

/-- Paper 09's critical trichotomy with the Mazur density input discharged. -/
theorem dirichlet_cartier_critical_trichotomy_unconditional {η : ℝ}
    (hlo : -1 ≤ η) (hhi : η ≤ 1) :
    (LinearMap.range (subCartierOp η).toLinearMap).topologicalClosure = ⊤ ∧
    ¬ IsClosed (LinearMap.range (subCartierOp η).toLinearMap : Set L2N) ∧
    (∀ n : ℕ+, dirMonomial η n ∉ LinearMap.range (subCartierOp η).toLinearMap) ∧
    (∀ p : ℕ+ →₀ ℂ,
      dirEmbed η p ∈ LinearMap.range (subCartierOp η).toLinearMap ↔
        ∀ x : ℕ+, ∑ m ∈ p.support.filter (fun m => SameComp m.1 x.1), p m = 0) ∧
    (∀ n : ℕ+,
      (∃ j : ℕ, Collatz.step^[j] n.1 = 1) ↔
        (dirMonomial η n - dirMonomial η 1) ∈
          LinearMap.range (subCartierOp η).toLinearMap) :=
  dirichlet_cartier_critical_trichotomy mazurPositiveDensityHyp_proved hlo hhi

end Langlands.DirichletCartierRange

namespace Langlands.CartierBasinDistance

open Collatz.PredecessorDensity DirichletCartierRange Filter
open scoped Topology

/-- Normalized trial residuals with limit at most one force every positive orbit to reach one. -/
theorem collatz_of_cartier_trial_vectors_unconditional
    (η : ℕ → ℝ) (u : ℕ → L2N) (hη₀ : ∀ k, 1 < η k)
    (hη : Tendsto η atTop (𝓝[>] 1)) {L : ℝ} (hL : L ≤ 1)
    (ht : Tendsto (fun k => ‖dirMonomial (η k) 1 - subCartierOp (η k) (u k)‖ ^ 2 /
      (η k - 1)) atTop (𝓝 L)) :
    ∀ n : ℕ, 0 < n → ReachesOne n :=
  collatz_of_cartier_trial_vectors mazurPositiveDensityHyp_proved η u hη₀ hη hL ht

end Langlands.CartierBasinDistance
