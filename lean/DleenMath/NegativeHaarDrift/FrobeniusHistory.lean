import DleenMath.NegativeHaarDrift.ExactRaw
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Integer

/-! # A general polynomial-coefficient relation forced by algebraicity

This lemma applies to arbitrary characteristic and arbitrary Frobenius base.
It uses linear dependence in the actual finite simple extension, followed by
one common-denominator clearing step.
-/
namespace DleenMath.NegativeHaarDrift.FrobeniusHistory
open scoped Polynomial LaurentSeries RatFunc
open Finset
variable {k : Type*} [Field k]

/-- Algebraicity forces a finite nontrivial polynomial-coefficient relation
among the `q`-power iterates. -/
theorem algebraic_relation (q : ℕ) (w : PowerSeries k)
    (hw : IsAlgebraic (RatFunc k) (w : LaurentSeries k)) :
    ∃ (d : ℕ) (P : ℕ → Polynomial k), (∃ i < d, P i ≠ 0) ∧
      (∑ i ∈ range d, (P i : PowerSeries k) * w ^ (q ^ i)) = 0 := by
  classical
  let E : IntermediateField (RatFunc k) (LaurentSeries k) :=
    IntermediateField.adjoin (RatFunc k) {(w : LaurentSeries k)}
  have hwE : (w : LaurentSeries k) ∈ E :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  let x : E := ⟨(w : LaurentSeries k), hwE⟩
  let : FiniteDimensional (RatFunc k) E := IntermediateField.adjoin.finiteDimensional hw.isIntegral
  let v : ℕ → E := fun i => x ^ (q ^ i)
  have hlin : ¬ LinearIndependent (RatFunc k) v := Module.Finite.not_linearIndependent_of_infinite v
  obtain ⟨s, c, hs, i, hi, hci⟩ := not_linearIndependent_iff.mp hlin
  let d := s.sup id + 1
  have hsub : s ⊆ range d := by
    intro j hj
    have hh := Finset.le_sup (f := id) hj
    dsimp only [id] at hh
    exact mem_range.mpr (by dsimp [d]; omega)
  let a : ℕ → RatFunc k := fun j => if j ∈ s then c j else 0
  have ha : (∑ j ∈ range d, algebraMap (RatFunc k) (LaurentSeries k) (a j) *
      (w : LaurentSeries k) ^ (q ^ j)) = 0 := by
    have hh := congrArg E.val hs
    simp only [map_sum, map_zero] at hh
    change (∑ j ∈ s, algebraMap (RatFunc k) (LaurentSeries k) (c j) *
      (w : LaurentSeries k) ^ (q ^ j)) = 0 at hh
    calc
      _ = ∑ j ∈ s, algebraMap (RatFunc k) (LaurentSeries k) (a j) *
          (w : LaurentSeries k) ^ (q ^ j) := by
        symm
        apply Finset.sum_subset hsub
        intro j _ hj
        simp [a, hj]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [a, hj]
      _ = 0 := hh
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial k)) (range d) a
  let P : ℕ → Polynomial k := fun j =>
    if hj : j ∈ range d then Classical.choose (hb j hj) else 0
  have hP (j : ℕ) (hj : j ∈ range d) :
      algebraMap (Polynomial k) (RatFunc k) (P j) = (b : Polynomial k) • a j := by
    dsimp only [P]
    rw [dite_eq_left hj]
    exact Classical.choose_spec (hb j hj)
  have hb0 : (b : Polynomial k) ≠ 0 := nonZeroDivisors.ne_zero b.property
  have hbR : algebraMap (Polynomial k) (RatFunc k) (b : Polynomial k) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hb0
  refine ⟨d, P, ⟨i, mem_range.mp (hsub hi), ?_⟩, ?_⟩
  · intro hz
    have hh := hP i (hsub hi)
    rw [hz, map_zero, Algebra.smul_def] at hh
    have hai : a i ≠ 0 := by simpa [a, hi] using hci
    exact (mul_ne_zero hbR hai) hh.symm
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
    have hm := congrArg (fun z : LaurentSeries k => algebraMap (RatFunc k) (LaurentSeries k)
      (algebraMap (Polynomial k) (RatFunc k) (b : Polynomial k)) * z) ha
    simp only [mul_zero] at hm
    simp only [map_sum, map_mul, map_pow, map_zero]
    convert hm using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hp' : algebraMap (Polynomial k) (RatFunc k) (P j) =
        algebraMap (Polynomial k) (RatFunc k) (b : Polynomial k) * a j := by
      simpa only [Algebra.smul_def] using hP j hj
    have hpL : (HahnSeries.ofPowerSeries ℤ k) ((P j : Polynomial k) : PowerSeries k) =
        algebraMap (RatFunc k) (LaurentSeries k) (algebraMap (Polynomial k) (RatFunc k) (P j)) := by
      rw [RatFunc.coe_coe]
      rfl
    rw [hpL, hp', map_mul]
    ring

/-- Uniqueness of a prime-power times a prime-to-`p` part. -/
theorem prime_power_parts_unique {p a b u v : ℕ} (hp : 0 < p)
    (hu : ¬ p ∣ u) (hv : ¬ p ∣ v) (h : p ^ a * u = p ^ b * v) : a = b ∧ u = v := by
  have hnot : ∀ a b u v : ℕ, (¬ p ∣ u) → a < b → p ^ a * u = p ^ b * v → False := by
    intro a b u v hu hab he
    have hb : b = a + (b - a) := by omega
    rw [hb, pow_add, mul_assoc] at he
    have hc := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) he
    apply hu
    rw [hc]
    apply dvd_mul_of_dvd_left
    exact dvd_pow_self p (by omega : b - a ≠ 0)
  have hab : a = b := by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (hnot a b u v hu hab h).elim
    · exact hab
    · exact (hnot b a v u hv hab h.symm).elim
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) h⟩

end DleenMath.NegativeHaarDrift.FrobeniusHistory
