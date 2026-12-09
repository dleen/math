import Langlands.HistoryRelationDecision
import Langlands.HistoryStoppingHeight

/-!
# The exact cost of a bounded stopping certificate

A quartic relation selects the unit cycle. For sources reaching it, the
floor of the binary logarithm of the least possible coefficient degree of *any* relation
is exactly the first shortcut hitting time. Thus the degree and the height
detect different features: the eventual period and the transient clock.
-/

open scoped Polynomial LaurentSeries RatFunc
namespace Langlands.History

private theorem iterate_pos' {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < (shortcut^[t]) n := by
  induction t with
  | zero => exact hn
  | succ t ih => rw [Function.iterate_succ_apply']; exact Collatz.shortcutStep_pos ih

private theorem no_positive_fixed {x : ℕ} (hx : 0 < x) : shortcut x ≠ x := by
  unfold shortcut Collatz.shortcutStep
  split <;> omega

private theorem leastLag_two {n : ℕ} (hn : 0 < n) : LeastLag shortcut n 2 := by
  rintro ⟨s,q,hq,hlt,he⟩
  have h : q = 1 := by omega
  subst q
  exact no_positive_fixed (iterate_pos' hn s) (by simpa using he)

private theorem two_cycle_states {x : ℕ} (hx : 0 < x) (he : (shortcut^[2]) x = x) :
    x = 1 ∨ x = 2 := by
  change shortcut (shortcut x) = x at he
  unfold shortcut Collatz.shortcutStep at he
  split_ifs at he <;> omega

/-- A nonzero bivariate annihilator of coefficient degree at most `h`. -/
def HasHeightRelation (n h : ℕ) : Prop :=
  ∃ P : Polynomial (Polynomial F₂), P ≠ 0 ∧ (∀ i, (P.coeff i).natDegree ≤ h) ∧
    Polynomial.aeval (laurentHistory shortcut n) (overBase P) = 0

private theorem unit_factor_degree (n t : ℕ) : (collisionPolynomial n t 2).natDegree = 4 := by
  unfold collisionPolynomial
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

private theorem unit_factor_coeff_bound (n t : ℕ) (i : ℕ) :
    ((collisionPolynomial n t 2).coeff i).natDegree ≤ (eventualRhs shortcut n t 2).natDegree := by
  by_cases h0 : i = 0
  · subst i; simp [collisionPolynomial]
  by_cases h1 : i = 1
  · subst i; simp [collisionPolynomial]
  by_cases h4 : i = 4
  · subst i; norm_num [collisionPolynomial, Polynomial.coeff_X]
  simp [collisionPolynomial, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C, h0, Ne.symm h1, h4]

private theorem unit_factor_annihilates {n t : ℕ} (hn : 0<n) (hit : (shortcut^[t]) n=1) :
    Polynomial.aeval (laurentHistory shortcut n) (overBase (collisionPolynomial n t 2)) = 0 := by
  have hm := minpoly_eq_eventual n t 2 hn (by decide) (by rw [hit]; exact shortcut_unit_cycle)
    (leastLag_two hn)
  have hf : overBase (collisionPolynomial n t 2) = minpoly Base (laurentHistory shortcut n) := by
    rw [hm]; simp [collisionPolynomial, overBase, RatFunc.coePolynomial_eq_algebraMap]
  rw [hf, minpoly.aeval]

private theorem rhs_height_le_of_annihilator {n t h : ℕ} (hn : 0<n)
    (hit : (shortcut^[t]) n=1) (has : HasHeightRelation n h) :
    (eventualRhs shortcut n t 2).natDegree ≤ h := by
  obtain ⟨P,hP,hdeg,he⟩ := has
  have hm := minpoly_eq_eventual n t 2 hn (by decide) (by rw [hit]; exact shortcut_unit_cycle)
    (leastLag_two hn)
  have hd := minpoly.dvd Base (laurentHistory shortcut n) he
  rw [hm] at hd
  exact relation_coefficient_height_bound P _ _ h (by decide) hP hdeg hd

/-- The monic quartic attains the least height even if the competitor is
allowed arbitrary degree in the history variable. Its base-two floor logarithm gives the
first hit exactly. -/
theorem first_hit_eq_log2_least_relation_height (n t : ℕ) (hn : 0 < n)
    (hit : (shortcut^[t]) n = 1) (first : ∀ j < t, (shortcut^[j]) n ≠ 1) :
    IsLeast {h | HasHeightRelation n h} (eventualRhs shortcut n t 2).natDegree ∧
      (eventualRhs shortcut n t 2).natDegree.log2 = t := by
  refine ⟨⟨?_,fun h hh => rhs_height_le_of_annihilator hn hit hh⟩, ?_⟩
  · refine ⟨collisionPolynomial n t 2, ?_, unit_factor_coeff_bound n t,
      unit_factor_annihilates hn hit⟩
    intro hz
    have hd := unit_factor_degree n t
    simp [hz] at hd
  · exact log2_eventualRhs_natDegree_eq_first_hit n t hit first

/-- Quartic and height bounds together are an exact certificate for a hit
by the specified shortcut clock, for every positive source. -/
theorem hit_by_iff_quartic_relation (n k : ℕ) (hn : 0 < n) :
    (∃ t ≤ k, (shortcut^[t]) n = 1) ↔
    ∃ P : Polynomial (Polynomial F₂), P ≠ 0 ∧ P.natDegree ≤ 4 ∧
      (∀ i, (P.coeff i).natDegree < 2^(k+1)) ∧
        Polynomial.aeval (laurentHistory shortcut n) (overBase P) = 0 := by
  classical
  constructor
  · rintro ⟨t,ht,hit⟩
    have hex : ∃ j, (shortcut^[j]) n = 1 := ⟨t,hit⟩
    let a := Nat.find hex
    have hfirst : ∀ j < a, (shortcut^[j]) n ≠ 1 := fun _ hj => Nat.find_min hex hj
    have hhit : (shortcut^[a]) n = 1 := Nat.find_spec hex
    have hak : a ≤ k := (Nat.find_min' hex hit).trans ht
    have hd := unit_factor_degree n a
    refine ⟨collisionPolynomial n a 2,?_,hd.le,?_,unit_factor_annihilates hn hhit⟩
    · intro hz; simp [hz] at hd
    · intro i
      exact (unit_factor_coeff_bound n a i).trans_lt
        ((first_hit_one_natDegree_bounds n a hhit hfirst).2.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
  · rintro ⟨P,hP,hy,hz,he⟩
    let H := 2^(k+1)-1
    have hheight : ∀ i, (P.coeff i).natDegree ≤ H := by
      intro i; have := hz i; dsimp [H]; omega
    obtain ⟨s,p,_,hc,hd⟩ := (relation_iff_sharp_first_collision n hn P H hP hheight).mp he
    have hdegree : (collisionPolynomial n s p).natDegree = 2^p := by
      dsimp only [collisionPolynomial]
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simpa using (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hc.pos.ne')
    have hpow := (Polynomial.natDegree_le_of_dvd hd hP).trans hy
    rw [hdegree] at hpow
    have hple : p ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hpow
    have hpeq : p=2 := by
      have := hc.pos
      by_contra hne
      have he1 : p=1 := by omega
      have hret := hc.returns
      rw [he1, Function.iterate_one] at hret
      exact no_positive_fixed (iterate_pos' hn s) hret
    have hret := hc.returns
    rw [hpeq] at hret
    have hreach : ∃ t, (shortcut^[t]) n = 1 := by
      rcases two_cycle_states (iterate_pos' hn s) hret with h1 | h2
      · exact ⟨s,h1⟩
      · exact ⟨s+1, by rw [Function.iterate_succ_apply',h2]; decide⟩
    let t := Nat.find hreach
    have hit : (shortcut^[t]) n=1 := Nat.find_spec hreach
    have hf : ∀ j<t, (shortcut^[j]) n ≠ 1 := fun _ hj => Nat.find_min hreach hj
    have hb := rhs_height_le_of_annihilator hn hit (show HasHeightRelation n H from ⟨P,hP,hheight,he⟩)
    have hlow := (first_hit_one_natDegree_bounds n t hit hf).1
    have hlt : (2:ℕ)^t < 2^(k+1) := by
      have hpos : 0 < (2:ℕ)^(k+1) := by positivity
      dsimp [H] at hb; omega
    exact ⟨t, by have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hlt; omega, hit⟩

end Langlands.History
