import Langlands.HistoryClassification
import Langlands.HistoryASCoordinates
import Langlands.HistoryASDescent
import Langlands.HistoryOddPole
import Langlands.Dynamics

/-!
# Which quadratic equations acquire a root in a shortcut history field?

A periodic history admits only its own Artin–Schreier class, in addition
to roots already in the rational base. The class of X selects exactly the
unit basin. No meeting classification, construction of a normal closure, or
claim that all histories contain this root is assumed.
-/

open scoped Polynomial LaurentSeries RatFunc
namespace Langlands.History

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- A non-base quadratic root in these primitive coordinates must represent
the Artin–Schreier class of the actual cycle equation. -/
theorem quadratic_class_of_coordinates {x y : Laurent} {a b : Base} {p : ℕ}
    (hp : 0 < p) (hx : IsIntegral Base x)
    (hmin : minpoly Base x = Polynomial.X ^ (2^p) + Polynomial.X + Polynomial.C a)
    (hy : y ∈ IntermediateField.adjoin Base {x})
    (hyq : y ^ 2 + y = algebraMap Base Laurent b)
    (hnot : y ∉ Set.range (algebraMap Base Laurent)) :
    ∃ w : Base, w ^ 2 + w = a+b := by
  obtain ⟨g,hg,hdeg⟩ := exists_reduced_polynomial_of_mem_adjoin x y hx hy
  have hq : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
  have hgd : g.natDegree < 2^p := by
    rw [hmin, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt] at hdeg
    · simpa using hdeg
    · simpa using hq
  have hder := HistoryASCoordinates.coordinate_hasseDeriv_eq_C_constant x p hp a hmin g hgd b
    (by simpa only [hg] using hyq)
  exact as_descent_of_prime_hasse_coefficients x y a b p hp hmin g hg hgd hyq hder hnot

/-- A complete base-field test for a quadratic equation on a primitive
periodic component, including any finite preperiod. -/
theorem periodic_quadratic_root_iff (n t p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hc : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n)
    (hl : LeastLag shortcut n p) (b : Base) :
    (∃ y : Laurent, y ∈ historyField shortcut n ∧ y ^ 2 + y = algebraMap Base Laurent b) ↔
      (∃ w : Base, w ^ 2 + w = b) ∨
      ∃ w : Base, w ^ 2 + w = (eventualRhs shortcut n t p : Base) + b := by
  let x := laurentHistory shortcut n
  let a : Base := eventualRhs shortcut n t p
  have hx : IsIntegral Base x := (eventually_periodic_algebraic shortcut n t p hp hc).isIntegral
  have hmin := minpoly_eq_eventual n t p hn hp hc hl
  have hxq : x ^ (2^p) + x = algebraMap Base Laurent a := by
    have he := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (eventual_rhs_equation shortcut n t p hc)
    simpa only [x, a, laurentHistory, map_add, map_pow, RatFunc.coe_coe] using he
  constructor
  · rintro ⟨y,hy,hyq⟩
    by_cases hybase : y ∈ Set.range (algebraMap Base Laurent)
    · obtain ⟨w,rfl⟩ := hybase
      exact Or.inl ⟨w, (algebraMap Base Laurent).injective (by simpa using hyq)⟩
    exact Or.inr (quadratic_class_of_coordinates hp hx hmin hy hyq hybase)
  · rintro (⟨w,hw⟩ | ⟨w,hw⟩)
    · exact ⟨_, (historyField shortcut n).algebraMap_mem w,
        by simpa using congrArg (algebraMap Base Laurent) hw⟩
    · let z := HistoryLattice.tracePrefix p x
      have hz : z ^ 2 + z = algebraMap Base Laurent a :=
        (HistoryLattice.wp_tracePrefix p x).trans hxq
      have hxm : x ∈ historyField shortcut n := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      have hzm : z ∈ historyField shortcut n :=
        (historyField shortcut n).sum_mem (fun (i : ℕ) _ => (historyField shortcut n).pow_mem hxm (2^i : ℕ))
      refine ⟨z + algebraMap Base Laurent w,
        (historyField shortcut n).add_mem hzm ((historyField shortcut n).algebraMap_mem w), ?_⟩
      have hw' : (algebraMap Base Laurent w)^2 + algebraMap Base Laurent w =
          algebraMap Base Laurent a + algebraMap Base Laurent b := by
        simpa only [map_pow, map_add] using congrArg (algebraMap Base Laurent) hw
      calc
        _ = (z^2+z) + ((algebraMap Base Laurent w)^2+algebraMap Base Laurent w) := by
          rw [CharTwo.add_sq]; abel
        _ = _ := by rw [hz, hw', ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The actual quadratic element belongs to exactly the histories of sources
that reach one. Both the transcendental and nonunit-periodic exclusions are
proved here. -/
theorem actual_quadratic_detector : QuadraticDetectorImport := by
  intro n hn hA
  have hp := HistoryDetector.eventuallyPeriodic_of_A_mem actual_aperiodic_transcendence n hn hA
  obtain ⟨t,p,hp,hc,hl⟩ := exists_least_eventual_lag hp
  let m := (shortcut^[t]) n
  have hmpos : 0 < m := by
    have hpos : ∀ i, 0 < (shortcut^[i]) n := by
      intro i; induction i with
      | zero => exact hn
      | succ i ih => rw [Function.iterate_succ_apply']; exact Collatz.shortcutStep_pos ih
    exact hpos t
  have Am : (A : Laurent) ∈ historyField shortcut m := by
    rwa [← historyField_eq_periodic_future shortcut n t p hp hc]
  have hAq : (A : Laurent)^2 + (A : Laurent) = algebraMap Base Laurent RatFunc.X := by
    have he := congrArg (HahnSeries.ofPowerSeries ℤ F₂) A_equation
    simp only [map_pow, map_add] at he
    rw [he]
    change ((PowerSeries.X : Series) : Laurent) = ((RatFunc.X : Base) : Laurent)
    rw [PowerSeries.coe_X, RatFunc.coe_X]
  have classes := (periodic_quadratic_root_iff m 0 p hmpos hp (by simpa [m] using hc)
    (leastLag_tail hl t) RatFunc.X).mp ⟨A,Am,hAq⟩
  rcases classes with ⟨w,hw⟩ | ⟨w,hw⟩
  · exact False.elim (HistoryDetector.no_rational_quadratic_root w hw)
  · by_contra hno
    have hmno : ¬ ReachesOne m := by
      rintro ⟨i,hi⟩
      exact hno ⟨i+t, by simpa only [Function.iterate_add_apply] using hi⟩
    apply nonunit_headPolynomial_add_X_not_wp m p hmno
    have h0 : headPolynomial shortcut m 0 = 0 := by simp [headPolynomial]
    have hr : eventualRhs shortcut m 0 p = headPolynomial shortcut m p := by
      simp [eventualRhs, h0]
    rw [hr] at hw
    exact ⟨w, hw.symm⟩

/-- The unit-history criterion, without either of the former classification inputs. -/
theorem actual_A_mem_iff_reachesOne (n : ℕ) (hn : 0 < n) :
    (A : Laurent) ∈ historyField shortcut n ↔ ReachesOne n :=
  A_mem_iff_reachesOne actual_quadratic_detector n hn

/-- Pointwise criterion for the original, unaccelerated Collatz map. -/
theorem A_mem_iff_ordinary_hits_one (n : ℕ) (hn : 0 < n) :
    (A : Laurent) ∈ historyField shortcut n ↔ ∃ j, (Collatz.step^[j]) n = 1 := by
  rw [actual_A_mem_iff_reachesOne n hn]
  constructor
  · exact Collatz.step_terminates_of_shortcut_terminates
  · rintro ⟨j,hj⟩
    obtain ⟨k,hk⟩ := Dynamics.ordinary_iterate_dominates_shortcut n j
    rw [hj] at hk
    have hpos : ∀ t, 0 < (shortcut^[t]) n := by
      intro t; induction t with
      | zero => exact hn
      | succ t ih => rw [Function.iterate_succ_apply']; exact Collatz.shortcutStep_pos ih
    exact ⟨k, Nat.le_antisymm hk (hpos k)⟩

end Langlands.History
