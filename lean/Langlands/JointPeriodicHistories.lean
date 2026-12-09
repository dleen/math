import Langlands.JointPeriodicDegree
import Langlands.JointIsolation
import Langlands.HistoryClassification

/-!
# Disjoint periodic histories have full joint degree

These are the actual shortcut histories inside `F₂((z))`. The polynomial
relations are their proved primitive equations. Disjoint actual orbit supports
supply short additive independence; the relative-minpoly argument then gives
the product degree and trivial intersection. No Galois model is an input.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.History

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- Two disjoint positive periodic components have the full product degree,
including arbitrary finite heads. -/
theorem disjoint_periodic_history_joint_finrank
    (n m t u p q : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hp : 0 < p) (hq : 0 < q)
    (hncycle : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n)
    (hmcycle : (shortcut^[q]) ((shortcut^[u]) m) = (shortcut^[u]) m)
    (hnleast : LeastLag shortcut n p) (hmleast : LeastLag shortcut m q)
    (hdisjoint : ∀ i j, (shortcut^[i]) n ≠ (shortcut^[j]) m) :
    Module.finrank Base ↥(historyField shortcut n ⊔ historyField shortcut m) = 2 ^ (p + q) := by
  have hyq : laurentHistory shortcut m ^ (2 ^ q) + laurentHistory shortcut m =
      algebraMap Base Laurent (eventualRhs shortcut m u q : Base) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ F₂)
      (eventual_rhs_equation shortcut m u q hmcycle)
    simpa only [laurentHistory, map_add, map_pow, RatFunc.coe_coe] using h
  apply JointPeriodicDegree.joint_finrank
    (laurentHistory shortcut n) (laurentHistory shortcut m) p q hp hq
    (eventualRhs shortcut n t p : Base) (eventualRhs shortcut m u q : Base)
    (eventually_periodic_algebraic shortcut n t p hp hncycle).isIntegral
    (eventually_periodic_algebraic shortcut m u q hq hmcycle).isIntegral
    (minpoly_eq_eventual n t p hn hp hncycle hnleast) hyq
  intro P Q R h
  apply shortcut_joint_rational_frobenius_coefficients_eq_zero n m p q hn hm
    hdisjoint hnleast hmleast P Q R
  simpa only [W, laurentHistory] using h

noncomputable local instance (f : ℕ → ℕ) (n : ℕ) : Algebra Base (historyField f n) :=
  (historyField f n).toSubalgebra.algebra

/-- The history fields of two disjoint positive eventually periodic sources
are linearly disjoint over the literal rational base. -/
theorem disjoint_periodic_history_linearDisjoint (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnperiodic : EventuallyPeriodic shortcut n) (hmperiodic : EventuallyPeriodic shortcut m)
    (hdisjoint : ∀ i j, (shortcut^[i]) n ≠ (shortcut^[j]) m) :
    (historyField shortcut n).LinearDisjoint (historyField shortcut m) := by
  obtain ⟨t, p, hp, hncycle, hnleast⟩ := exists_least_eventual_lag hnperiodic
  obtain ⟨u, q, hq, hmcycle, hmleast⟩ := exists_least_eventual_lag hmperiodic
  let : FiniteDimensional Base (historyField shortcut n) :=
    IntermediateField.adjoin.finiteDimensional
      (eventually_periodic_algebraic shortcut n t p hp hncycle).isIntegral
  let : FiniteDimensional Base (historyField shortcut m) :=
    IntermediateField.adjoin.finiteDimensional
      (eventually_periodic_algebraic shortcut m u q hq hmcycle).isIntegral
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  rw [historyField_finrank_of_leastLag n t p hn hp hncycle hnleast,
    historyField_finrank_of_leastLag m u q hm hq hmcycle hmleast, ← pow_add]
  exact disjoint_periodic_history_joint_finrank n m t u p q hn hm hp hq
    hncycle hmcycle hnleast hmleast hdisjoint

/-- Distinct periodic components intersect only in `F₂(z)`. -/
theorem disjoint_periodic_history_inf_eq_bot (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnperiodic : EventuallyPeriodic shortcut n) (hmperiodic : EventuallyPeriodic shortcut m)
    (hdisjoint : ∀ i j, (shortcut^[i]) n ≠ (shortcut^[j]) m) :
    historyField shortcut n ⊓ historyField shortcut m = ⊥ :=
  (disjoint_periodic_history_linearDisjoint n m hn hm hnperiodic hmperiodic hdisjoint).inf_eq_bot

end Langlands.History
