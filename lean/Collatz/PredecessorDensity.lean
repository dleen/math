import Collatz.Basic
import Collatz.ShellDensity

/-!
# Conditional density amplification for ordinary Collatz dynamics

This module ports the elementary predecessor and nonconvergence bookkeeping from
upstream `collatz-predecessor-density` to the actual map `Collatz.step`.
The analytic positive-density input is deliberately an explicit premise; this
file does not assert it.  Upstream source: Apache-2.0 project
`collatz-predecessor-density`, especially
`Erdos1135/StoppingTime.lean`,
`Erdos1135/ND/PositiveDensity/GeneralTargetSeedNonreturn.lean`, and
`Erdos1135/ND/PositiveDensity/NonconvergenceDensityAmplification.lean`.
Durable source copy and license: `artifacts/upstream-density-formal-20260907/upstream`.
This is an adaptation for Lean 4.33.1 and the repository's actual `Collatz.step`.
-/
namespace Collatz.PredecessorDensity

open Collatz.ShellDensity
noncomputable section

/-- Reachability for the ordinary Collatz map. -/
def Reaches (n a : ℕ) : Prop := ∃ k : ℕ, Collatz.step^[k] n = a

@[simp] theorem reaches_refl (n : ℕ) : Reaches n n := ⟨0, by simp⟩

theorem Reaches.trans {a b c : ℕ} (hab : Reaches a b) (hbc : Reaches b c) :
    Reaches a c := by
  rcases hab with ⟨m, hm⟩
  rcases hbc with ⟨k, hk⟩
  refine ⟨k + m, ?_⟩
  rw [Function.iterate_add_apply, hm]
  exact hk

theorem reaches_of_step {a b : ℕ} (h : Collatz.step a = b) : Reaches a b :=
  ⟨1, by simpa using h⟩

/-- Every dyadic multiple reaches its odd part by repeated halving. -/
theorem reaches_powTwo_mul (k M : ℕ) : Reaches (2 ^ k * M) M := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hEven : Even (2 ^ (k + 1) * M) := by
        refine ⟨2 ^ k * M, ?_⟩
        rw [Nat.pow_succ]
        ring
      have hs : Collatz.step (2 ^ (k + 1) * M) = 2 ^ k * M := by
        rw [Collatz.step, ite_eq_left hEven, Nat.pow_succ]
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          (Nat.mul_div_left (2 ^ k * M) (n := 2) (by decide))
      exact (reaches_of_step hs).trans ih

/-- The odd ordinary step reaches the corresponding target. -/
theorem reaches_odd_step {M : ℕ} (hodd : Odd M) :
    Reaches M (3 * M + 1) := by
  apply reaches_of_step
  simp [Collatz.step, Nat.not_even_iff_odd.mpr hodd]

/-- Two visits to a target have the same clock when the target has no return. -/
theorem hit_time_unique_of_no_return {α : Type*} {f : α → α}
    {source target : α} {d e : ℕ}
    (hreturn : ∀ k : ℕ, 0 < k → (f^[k]) target ≠ target)
    (hd : (f^[d]) source = target) (he : (f^[e]) source = target) : d = e := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hde | hed
  · apply hreturn (e - d) (by omega)
    have heq : e = (e - d) + d := by omega
    rw [heq, Function.iterate_add_apply, hd] at he
    exact he
  · apply hreturn (d - e) (by omega)
    have hdq : d = (d - e) + e := by omega
    rw [hdq, Function.iterate_add_apply, he] at hd
    exact hd

/-- Generic reachability used by the finite-bound lemma. -/
def ReachesWith (f : ℕ → ℕ) (n a : ℕ) : Prop := ∃ k : ℕ, (f^[k]) n = a

/-- Beyond a finite bound, an ancestor of any target cannot be periodic. -/
theorem exists_bound_predecessor_no_return (f : ℕ → ℕ) (a : ℕ) :
    ∃ B : ℕ, ∀ r : ℕ, B < r → ReachesWith f r a →
      ∀ k : ℕ, 0 < k → (f^[k]) r ≠ r := by
  classical
  by_cases hperiodic : ∃ p : ℕ, 0 < p ∧ (f^[p]) a = a
  · obtain ⟨p, hp, hpa⟩ := hperiodic
    let B := (Finset.range p).sup (fun j => (f^[j]) a)
    refine ⟨B, ?_⟩
    intro r hr ⟨m, hm⟩ k hk hkr
    have hmp : m ≤ m * k := by
      simpa using Nat.mul_le_mul_left m (show 1 ≤ k by omega)
    have hback : (f^[m * k - m]) a = r := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hmp]
      exact (show Function.IsPeriodicPt f k r from hkr).const_mul m
    have hres : (f^[(m * k - m) % p]) a = r := by
      rw [(show Function.IsPeriodicPt f p a from hpa).iterate_mod_apply]
      exact hback
    have hle : (f^[(m * k - m) % p]) a ≤ B := by
      exact Finset.le_sup (f := fun j => (f^[j]) a)
        (Finset.mem_range.mpr (Nat.mod_lt _ hp))
    rw [hres] at hle
    omega
  · refine ⟨0, ?_⟩
    intro r _ ⟨m, hm⟩ k hk hkr
    apply hperiodic
    have ha := (show Function.IsPeriodicPt f k r from hkr).apply_iterate m
    rw [hm] at ha
    exact ⟨k, hk, ha⟩

/-- Reaching one is invariant under taking a later ordinary iterate. -/
def ReachesOne (n : ℕ) : Prop := Reaches n 1

theorem reachesOne_step_of_reachesOne {n : ℕ} (h : ReachesOne n) :
    ReachesOne (Collatz.step n) := by
  rcases h with ⟨m, hm⟩
  cases m with
  | zero =>
      have hn : n = 1 := by simpa using hm
      subst n
      refine ⟨2, ?_⟩
      norm_num [Function.iterate_succ_apply', Collatz.step, even_iff_two_dvd]
  | succ m =>
      refine ⟨m, ?_⟩
      simpa only [Function.iterate_succ_apply] using hm

theorem reachesOne_iterate_of_reachesOne {n : ℕ} (h : ReachesOne n) (m : ℕ) :
    ReachesOne (Collatz.step^[m] n) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      simpa [Function.iterate_succ_apply'] using reachesOne_step_of_reachesOne ih

theorem reachesOne_tail_of_reachesOne_of_iterate_eq {a b : ℕ} {m : ℕ}
    (hiter : Collatz.step^[m] a = b) (h : ReachesOne a) : ReachesOne b := by
  simpa [hiter] using reachesOne_iterate_of_reachesOne h m

/-- Positive starts that do not reach one. -/
def positiveNonconvergentSet : Set ℕ :=
  {n : ℕ | 0 < n ∧ ¬ ReachesOne n}

/-- Positive ordinary predecessors of a target. -/
def ordinaryPredecessorSet (a : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ Reaches n a}

/-- The target-density premise used in this module: every positive target outside
`3ℕ` has dense ordinary predecessors. It is supplied by
`G1SourcePredecessorCount.all_unit_targets_positive_density` in the later G1 port. -/
def AllUnitTargetsPositiveDensity : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → HasPositiveLowerDensity (ordinaryPredecessorSet a)

/-- Every positive bad start reaches a positive target outside `3ℕ`. -/
theorem exists_positive_nonthree_target {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ, 0 < a ∧ ¬ 3 ∣ a ∧ Reaches n a := by
  obtain ⟨k, M, hodd, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  refine ⟨3 * M + 1, by omega, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    omega
  · rw [hfactor]
    exact (reaches_powTwo_mul k M).trans (reaches_odd_step hodd)

/-- Every ordinary predecessor of a bad target is nonconvergent. -/
theorem ordinaryPredecessorSet_subset_positiveNonconvergentSet
    {a : ℕ} (hbad : ¬ ReachesOne a) :
    ordinaryPredecessorSet a ⊆ positiveNonconvergentSet := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hx_one
  obtain ⟨m, hm⟩ := hx.2
  exact hbad (reachesOne_tail_of_reachesOne_of_iterate_eq hm hx_one)

theorem positive_nonconvergence_lower_density_of_counterexample
    (hAll : AllUnitTargetsPositiveDensity)
    (hbad : ∃ n : ℕ, 0 < n ∧ ¬ ReachesOne n) :
    HasPositiveLowerDensity positiveNonconvergentSet := by
  obtain ⟨n, hn, hn_bad⟩ := hbad
  obtain ⟨a, ha, hthree, hreach⟩ := exists_positive_nonthree_target hn
  have ha_bad : ¬ ReachesOne a := by
    intro h
    exact hn_bad (hreach.trans h)
  obtain ⟨c, hc, X0, hX0⟩ := hAll a ha hthree
  refine ⟨c, hc, X0, ?_⟩
  intro X hX
  exact (hX0 X hX).trans (by
    exact_mod_cast countBelow_mono
      (ordinaryPredecessorSet_subset_positiveNonconvergentSet ha_bad) X)

/-- A subsequential natural-density-one premise for convergence predecessors. -/
def ArbitrarilyDenseConvergence : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ 0 < X ∧
    (1 - ε) * (X : ℝ) ≤
      (countBelow (ordinaryPredecessorSet 1) X : ℝ)

/-- Conditional universal convergence from arbitrarily dense convergence
subsequences and the explicit target-density premise. -/
theorem universal_reaches_one_of_arbitrarily_dense_convergence
    (hAll : AllUnitTargetsPositiveDensity)
    (hstat : ArbitrarilyDenseConvergence) :
    ∀ n : ℕ, 0 < n → ReachesOne n := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨c, hc, X0, hbad⟩ :=
    positive_nonconvergence_lower_density_of_counterexample hAll hnot
  obtain ⟨X, hX0, hXpos, hgood⟩ := hstat (c / 2) (by positivity) X0
  have hb := hbad X hX0
  have hd : Disjoint positiveNonconvergentSet (ordinaryPredecessorSet 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 hy.2
  have hsum : countBelow positiveNonconvergentSet X +
      countBelow (ordinaryPredecessorSet 1) X ≤ X := by
    classical
    let A := (Finset.range X).filter (· ∈ positiveNonconvergentSet)
    let B := (Finset.range X).filter (· ∈ ordinaryPredecessorSet 1)
    have hdis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hA hB
      exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hA).2
        (Finset.mem_filter.mp hB).2
    have hun : A ∪ B ⊆ Finset.range X := by
      intro x hx
      exact (Finset.mem_union.mp hx).elim
        (fun h => (Finset.mem_filter.mp h).1)
        (fun h => (Finset.mem_filter.mp h).1)
    change A.card + B.card ≤ X
    calc
      A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdis).symm
      _ ≤ (Finset.range X).card := Finset.card_le_card hun
      _ = X := Finset.card_range X
  have hsumR : (countBelow positiveNonconvergentSet X : ℝ) +
      (countBelow (ordinaryPredecessorSet 1) X : ℝ) ≤ X := by
    exact_mod_cast hsum
  have hXp : (0 : ℝ) < X := by exact_mod_cast hXpos
  nlinarith [mul_pos hc hXp]

end
end Collatz.PredecessorDensity
