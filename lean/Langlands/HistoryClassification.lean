import Langlands.HistoryRecurrence
import Langlands.HistoryDegree
import Langlands.FrobeniusRelation
import Langlands.FrobeniusDegreeRelation
import Langlands.AdditiveSupport
import Langlands.HistoryDetector

/-!
# Aperiodic transcendence and the exact primitive cycle polynomial

The recurrence theorem rules out every polynomial-coefficient Frobenius
relation without a positive return. On a periodic component the minimal
polynomial is itself additive up to its constant term. Therefore its top
Frobenius index cannot be smaller than the least eventual return lag.
-/

open scoped Polynomial LaurentSeries RatFunc
namespace Langlands.History

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- The former aperiodic transcendence input is a theorem for the actual
positive shortcut histories. -/
theorem actual_aperiodic_transcendence : AperiodicTranscendenceImport := by
  intro n hn hbad ha
  obtain ⟨d, P, hP, he⟩ := algebraic_frobenius_relation (W n) ha
  obtain ⟨t, p, hp, _, ht⟩ := short_return_of_frobenius_relation shortcut n d
    (exists_odd_clock_ge n hn) P 0 hP (by simpa [W] using he)
  exact hbad ⟨t, p, hp, ht⟩

theorem actual_history_algebraic_iff (n : ℕ) (hn : 0 < n) :
    IsAlgebraic Base (laurentHistory shortcut n) ↔ EventuallyPeriodic shortcut n :=
  history_algebraic_iff_eventuallyPeriodic actual_aperiodic_transcendence n hn

/-- The fixed polynomial on the base when a return occurs after a head:
the added head does not change the Frobenius lag. -/
noncomputable def eventualRhs (f : ℕ → ℕ) (n t p : ℕ) : Polynomial F₂ :=
  headPolynomial f n t ^ (2^p) + headPolynomial f n t +
    headPolynomial f ((f^[t]) n) p ^ (2^t)

theorem eventual_rhs_equation (f : ℕ → ℕ) (n t p : ℕ)
    (hc : (f^[p]) ((f^[t]) n) = (f^[t]) n) :
    history f n ^ (2^p) + history f n = (eventualRhs f n t p : Series) := by
  let v := history f ((f^[t]) n)
  have hv : v ^ (2^p) + v = head f ((f^[t]) n) p := periodic_equation _ _ _ hc
  have hswap : (v ^ (2^t)) ^ (2^p) = (v ^ (2^p)) ^ (2^t) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2^t) (2^p)]
  rw [history_head f n t]
  change (head f n t + v^(2^t))^(2^p) + (head f n t + v^(2^t)) = _
  simp only [eventualRhs, Polynomial.coe_add, Polynomial.coe_pow, coe_headPolynomial,
    ← hv, add_pow_char_pow, hswap]
  abel

/-- No eventual return of smaller positive lag; the start need not be on
the primitive cycle. -/
def LeastLag (f : ℕ → ℕ) (n p : ℕ) : Prop :=
  ¬ ShortReturn f n p

theorem exists_least_eventual_lag {f : ℕ → ℕ} {n : ℕ} (h : EventuallyPeriodic f n) :
    ∃ t p : ℕ, 0 < p ∧ (f^[p]) ((f^[t]) n) = (f^[t]) n ∧ LeastLag f n p := by
  classical
  have hex : ∃ p : ℕ, 0 < p ∧ ∃ t : ℕ, (f^[p]) ((f^[t]) n) = (f^[t]) n := by
    obtain ⟨t, p, hp, he⟩ := h
    exact ⟨p, hp, t, he⟩
  obtain ⟨hp, t, he⟩ := Nat.find_spec hex
  refine ⟨t, Nat.find hex, hp, he, ?_⟩
  rintro ⟨s, q, hq, hlt, hr⟩
  exact Nat.find_min hex hlt ⟨hq, s, hr⟩

theorem leastLag_tail {f : ℕ → ℕ} {n p : ℕ} (h : LeastLag f n p) (t : ℕ) :
    LeastLag f ((f^[t]) n) p := by
  rintro ⟨s, q, hq, hlt, he⟩
  exact h ⟨s+t, q, hq, hlt, by simpa only [Function.iterate_add_apply] using he⟩

/-- Over the original rational function field the exact minimal polynomial
has degree `2^p` for primitive eventual lag `p`, including every finite head. -/
theorem minpoly_eq_eventual_of_cofinal_odd (f : ℕ → ℕ) (n t p : ℕ)
    (hodd : ∀ N : ℕ, ∃ j ≥ N, Odd ((f^[j]) n)) (hp : 0 < p)
    (hcycle : (f^[p]) ((f^[t]) n) = (f^[t]) n)
    (hleast : LeastLag f n p) :
    minpoly Base (laurentHistory f n) =
      Polynomial.X ^ (2^p) + Polynomial.X +
        Polynomial.C (eventualRhs f n t p : Base) := by
  let x := laurentHistory f n
  let a : Base := eventualRhs f n t p
  let M := minpoly Base x
  let Q : Base[X] := Polynomial.X ^ (2^p) + Polynomial.X + Polynomial.C a
  have hseries := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (eventual_rhs_equation f n t p hcycle)
  have hxq : x ^ (2^p) + x = algebraMap Base Laurent a := by
    simpa only [x, a, laurentHistory, map_add, map_pow, RatFunc.coe_coe] using hseries
  have hx : IsIntegral Base x :=
    (eventually_periodic_algebraic f n t p hp hcycle).isIntegral
  have hH := HistoryDegree.minpoly_hasseDeriv_eq_C x hx p hp a hxq
  have hm : M.Monic := minpoly.monic hx
  obtain ⟨b, hb⟩ := AdditiveSupport.natDegree_eq_two_pow_of_hasseDeriv_eq_C M hH
    (minpoly.natDegree_pos hx)
  have hsupp := AdditiveSupport.coeff_eq_two_pow_of_hasseDeriv_eq_C M hH
  obtain ⟨P, B, hPb, he⟩ := frobenius_relation_of_power_support (history f n) M b
    (minpoly.aeval Base x) hb (Polynomial.leadingCoeff_ne_zero.mpr hm.ne_zero) hsupp
  obtain ⟨s, q, hq, hlt, hr⟩ := short_return_of_frobenius_relation f n (b+1)
    hodd P B ⟨b, by omega, hPb⟩ he
  have hpb : p ≤ b := by
    by_contra! h
    exact hleast ⟨s,q,hq,by omega,hr⟩
  have htwo : 1 < 2^p := one_lt_pow₀ (by decide) hp.ne'
  have hdegQ : Q.natDegree = 2^p := by
    dsimp only [Q]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using htwo
  have hmonQ : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegQ]
    simp [Q, Polynomial.coeff_X_of_ne_one htwo.ne', Polynomial.coeff_C_of_ne_zero (by omega : 2^p ≠ 0)]
  have hdvd : M ∣ Q := by
    apply minpoly.dvd
    simp only [Q, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hxq]
    exact CharTwo.add_self_eq_zero _
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm hmonQ hdvd
    (by rw [hdegQ, hb]; exact Nat.pow_le_pow_right (by decide) hpb)).symm

/-- Specialize the general history-degree theorem to every positive Collatz
source with the indicated least eventual lag. -/
theorem minpoly_eq_eventual (n t p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hcycle : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n)
    (hleast : LeastLag shortcut n p) :
    minpoly Base (laurentHistory shortcut n) =
      Polynomial.X ^ (2^p) + Polynomial.X +
        Polynomial.C (eventualRhs shortcut n t p : Base) :=
  minpoly_eq_eventual_of_cofinal_odd shortcut n t p (exists_odd_clock_ge n hn) hp hcycle hleast

/-- The degree of the literal embedded field reads off the primitive period;
the preperiod and the magnitudes of the vertices do not enter it. -/
theorem historyField_finrank_of_leastLag (n t p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hc : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n)
    (hl : LeastLag shortcut n p) :
    Module.finrank Base (historyField shortcut n) = 2^p := by
  rw [historyField, IntermediateField.adjoin.finrank
    (eventually_periodic_algebraic shortcut n t p hp hc).isIntegral, minpoly_eq_eventual n t p hn hp hc hl,
    add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne')

end Langlands.History
