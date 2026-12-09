import Langlands.HistoryUnitCriterion
import Langlands.HistoryLattice
import Mathlib.FieldTheory.SeparableClosure

/-!
# The quadratic subfield of the unit history

Every non-base element of the quartic unit history field generates a field
containing its distinguished Artin--Schreier element.
-/

open scoped Polynomial LaurentSeries RatFunc
open Polynomial

namespace Langlands.History

section Quadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Two roots of the same Artin--Schreier equation differ by a prime-field
constant, so either root lies in every intermediate field containing the other. -/
theorem mem_of_same_artinSchreier [CharP L 2] (E : IntermediateField K L) {a v : L}
    (hv : v ∈ E) (he : a ^ 2 + a = v ^ 2 + v) : a ∈ E := by
  have hp : (a + v) * (a + v + 1) = 0 := by
    calc
      (a + v) * (a + v + 1) = (a + v) ^ 2 + (a + v) := by ring
      _ = (a ^ 2 + a) + (v ^ 2 + v) := by rw [CharTwo.add_sq]; ring
      _ = 0 := by rw [he]; exact CharTwo.add_self_eq_zero _
  rcases mul_eq_zero.mp hp with h | h
  · have ha : a = v := CharTwo.add_eq_zero.mp h
    rwa [ha]
  · have ha : a = v + 1 := by
      apply CharTwo.add_eq_zero.mp
      simpa only [add_assoc] using h
    rw [ha]
    exact E.add_mem hv E.one_mem

/-- A separable quadratic generator can be scaled to a non-base
Artin--Schreier root inside its generated field. -/
theorem exists_artinSchreier_of_degree_two [CharP K 2] (y : L) (hy : IsSeparable K y)
    (hdeg : (minpoly K y).natDegree = 2)
    (hnot : y ∉ Set.range (algebraMap K L)) :
    ∃ (v : L) (b : K), v ∈ IntermediateField.adjoin K {y} ∧
      v ∉ Set.range (algebraMap K L) ∧ v ^ 2 + v = algebraMap K L b := by
  let c := (minpoly K y).coeff 1
  let d := (minpoly K y).coeff 0
  have hm : minpoly K y = X ^ 2 + C c * X + C d := by
    have hh := (minpoly.monic hy.isIntegral).as_sum
    rw [hdeg] at hh
    simpa [Finset.sum_range_succ, c, d, add_assoc, add_comm, add_left_comm] using hh
  have hc : c ≠ 0 := by
    intro hc
    have hd := hy.aeval_derivative_ne_zero (minpoly.aeval K y)
    simp [hm, hc, CharTwo.add_self_eq_zero] at hd
  have hcL : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hc
  have he : y ^ 2 + algebraMap K L c * y + algebraMap K L d = 0 := by
    have h := minpoly.aeval K y
    simpa only [hm, map_add, map_mul, map_pow, aeval_X, aeval_C] using h
  let v := y / algebraMap K L c
  refine ⟨v, -d / c ^ 2, ?_, ?_, ?_⟩
  · exact (IntermediateField.adjoin K {y}).div_mem
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton y))
      ((IntermediateField.adjoin K {y}).algebraMap_mem c)
  · rintro ⟨w, hw⟩
    apply hnot
    refine ⟨w * c, ?_⟩
    rw [map_mul, hw]
    exact div_mul_cancel₀ y hcL
  · dsimp [v]
    rw [map_div₀, map_neg, map_pow]
    field_simp
    linear_combination he

/-- A separable quartic extension with just one nontrivial Artin--Schreier
class has a distinguished quadratic field in every nontrivial simple subfield. -/
theorem mem_adjoin_of_quartic_unique_artinSchreier [CharP K 2] [CharP L 2]
    (E : IntermediateField K L) [FiniteDimensional K E]
    (hdim : Module.finrank K E = 4)
    (hsep : ∀ y ∈ E, IsSeparable K y)
    (a : L) (a₀ : K) (ha : a ∈ E) (haq : a ^ 2 + a = algebraMap K L a₀)
    (hclass : ∀ v ∈ E, v ∉ Set.range (algebraMap K L) →
      ∀ b : K, v ^ 2 + v = algebraMap K L b → ∃ w : K, w ^ 2 + w = a₀ + b)
    (y : L) (hy : y ∈ E) (hnot : y ∉ Set.range (algebraMap K L)) :
    a ∈ IntermediateField.adjoin K {y} := by
  let F := IntermediateField.adjoin K {y}
  have hle : F ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy)
  have hys := hsep y hy
  have hyi := hys.isIntegral
  have hdvd : (minpoly K y).natDegree ∣ 4 := by
    rw [← IntermediateField.adjoin.finrank hyi, ← hdim]
    exact IntermediateField.finrank_dvd_of_le_right hle
  have hlow : 2 ≤ (minpoly K y).natDegree := (minpoly.two_le_natDegree_iff hyi).mpr hnot
  have hdegrees : (minpoly K y).natDegree = 2 ∨ (minpoly K y).natDegree = 4 := by
    obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show (minpoly K y).natDegree ∣ 2 ^ 2 from hdvd)
    interval_cases j <;> simp_all
  rcases hdegrees with htwo | hfour
  · obtain ⟨v, b, hv, hvnot, hvq⟩ := exists_artinSchreier_of_degree_two y hys htwo hnot
    obtain ⟨w, hw⟩ := hclass v (hle hv) hvnot b hvq
    have hwm : algebraMap K L w ∈ F := F.algebraMap_mem w
    apply mem_of_same_artinSchreier F (F.add_mem hv hwm)
    have hw' := congrArg (algebraMap K L) hw
    simp only [map_add, map_pow] at hw'
    rw [CharTwo.add_sq]
    calc
      a ^ 2 + a = algebraMap K L a₀ := haq
      _ = (v ^ 2 + v) + ((algebraMap K L w) ^ 2 + algebraMap K L w) := by
        rw [hvq, hw']
        simp [add_left_comm, CharTwo.add_self_eq_zero]
      _ = v ^ 2 + (algebraMap K L w) ^ 2 + (v + algebraMap K L w) := by ring
  · have hFE : F = E := IntermediateField.eq_of_le_of_finrank_eq hle (by
      change Module.finrank K (IntermediateField.adjoin K {y}) = Module.finrank K E
      rw [IntermediateField.adjoin.finrank hyi, hdim, hfour])
    change a ∈ F
    rwa [hFE]

end Quadratic

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

private theorem unit_leastLag : LeastLag shortcut 1 2 := by
  rintro ⟨t, p, hp, hlt, he⟩
  have hp1 : p = 1 := by omega
  rcases HistoryDetector.unit_orbit_states t with h | h
  · rw [hp1, Function.iterate_one, h] at he
    norm_num [shortcut, Collatz.shortcutStep] at he
  · rw [hp1, Function.iterate_one, h] at he
    norm_num [shortcut, Collatz.shortcutStep] at he

/-- The actual unit history has its literal quartic minimal polynomial. -/
theorem minpoly_unit_history : minpoly Base (W 1 : Laurent) =
    X ^ 4 + X + C (RatFunc.X : Base) := by
  have h := minpoly_eq_eventual 1 0 2 (by decide) (by decide)
    (by simp) unit_leastLag
  have hr : (eventualRhs shortcut 1 0 2 : Base) = RatFunc.X := by
    norm_num [eventualRhs, headPolynomial, Finset.sum_range_succ,
      Function.iterate_succ_apply, shortcut, Collatz.shortcutStep]
  simpa only [hr, show 2 ^ 2 = 4 by decide, laurentHistory, W] using h

/-- Every non-base element in the actual unit history field generates a
subfield containing the distinguished quadratic element `A`. -/
theorem A_mem_adjoin_of_nonbase_mem_unit (y : Laurent)
    (hy : y ∈ historyField shortcut 1)
    (hnot : y ∉ Set.range (algebraMap Base Laurent)) :
    (A : Laurent) ∈ IntermediateField.adjoin Base {y} := by
  have hx : IsIntegral Base (W 1 : Laurent) :=
    (periodic_algebraic shortcut 1 2 (by decide) shortcut_unit_cycle).isIntegral
  let : FiniteDimensional Base (historyField shortcut 1) :=
    IntermediateField.adjoin.finiteDimensional hx
  have hdim : Module.finrank Base (historyField shortcut 1) = 4 := by
    simpa using historyField_finrank_of_leastLag 1 0 2 (by decide) (by decide)
      (by simp) unit_leastLag
  have hxsep : IsSeparable Base (W 1 : Laurent) := by
    change (minpoly Base (W 1 : Laurent)).Separable
    rw [minpoly_unit_history]
    simpa using Polynomial.separable_C_mul_X_pow_add_C_mul_X_add_C'
      2 4 (1 : Base) 1 RatFunc.X (by decide) (isUnit_one : IsUnit (1 : Base))
  have hsep : ∀ z ∈ historyField shortcut 1, IsSeparable Base z := by
    have hle : historyField shortcut 1 ≤ separableClosure Base Laurent :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (mem_separableClosure_iff.mpr hxsep))
    exact fun z hz => mem_separableClosure_iff.mp (hle hz)
  have hAq : (A : Laurent) ^ 2 + (A : Laurent) =
      algebraMap Base Laurent (RatFunc.X : Base) := by
    have he := congrArg (HahnSeries.ofPowerSeries ℤ F₂) A_equation
    simp only [map_pow, map_add] at he
    rw [he]
    change ((PowerSeries.X : Series) : Laurent) = ((RatFunc.X : Base) : Laurent)
    rw [PowerSeries.coe_X, RatFunc.coe_X]
  apply mem_adjoin_of_quartic_unique_artinSchreier
    (historyField shortcut 1) hdim hsep (A : Laurent) RatFunc.X
    (A_mem_of_reachesOne 1 ⟨0, rfl⟩) hAq ?_ y hy hnot
  intro v hv hvnot b hvq
  apply quadratic_class_of_coordinates (p := 2) (by decide) hx
    (by simpa only [show 2 ^ 2 = 4 by decide] using minpoly_unit_history) hv hvq hvnot

/-- Meeting the unit history field outside the rational base detects exactly
the positive sources whose shortcut orbit reaches one. -/
theorem actual_unit_intersection_iff_reachesOne (n : ℕ) (hn : 0 < n) :
    historyField shortcut n ⊓ historyField shortcut 1 ≠ ⊥ ↔ ReachesOne n := by
  constructor
  · intro hne
    have hex : ∃ y : Laurent, y ∈ historyField shortcut n ∧
        y ∈ historyField shortcut 1 ∧ y ∉ Set.range (algebraMap Base Laurent) := by
      by_contra h
      push Not at h
      apply hne
      apply le_antisymm ?_ bot_le
      intro y hy
      exact IntermediateField.mem_bot.mpr (h y hy.1 hy.2)
    obtain ⟨y, hyn, hy1, hybase⟩ := hex
    have hA := A_mem_adjoin_of_nonbase_mem_unit y hy1 hybase
    have hle : IntermediateField.adjoin Base {y} ≤ historyField shortcut n :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyn)
    exact (actual_A_mem_iff_reachesOne n hn).mp (hle hA)
  · intro hn1 hbot
    have hA : (A : Laurent) ∈ historyField shortcut n ⊓ historyField shortcut 1 :=
      ⟨A_mem_of_reachesOne n hn1, A_mem_of_reachesOne 1 ⟨0, rfl⟩⟩
    rw [hbot] at hA
    exact HistoryDetector.A_not_in_base (IntermediateField.mem_bot.mp hA)

end Langlands.History
