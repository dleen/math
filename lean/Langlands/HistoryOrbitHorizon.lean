import Langlands.HistoryClassification

/-!
# The first orbit repetition is bounded by the history polynomial height

Before the first repeated state, every odd event survives in the polynomial
right-hand side of the history equation. The weighted state `2^j * T^j(n)`
is unchanged during an even coast and grows by a factor at most four at an
odd departure. Its value at the first repeat is therefore at most four times
the exponent of the last surviving odd event.
-/

open scoped Polynomial PowerSeries.WithPiTopology

namespace Langlands.History

/-- Every odd event before the first repeated state has coefficient one in
the actual polynomial right-hand side. -/
theorem coeff_eventualRhs_of_injective_event (f : ℕ → ℕ) (n t p j : ℕ)
    (hp : 0 < p) (hc : (f^[p]) ((f^[t]) n) = (f^[t]) n)
    (hinj : Set.InjOn (fun k : ℕ => (f^[k]) n) (Set.Iio (t + p)))
    (hj : j < t + p) (ho : Odd ((f^[j]) n)) :
    (eventualRhs f n t p).coeff (2 ^ j * ((f^[j]) n)) = 1 := by
  classical
  let m := 2 ^ j * ((f^[j]) n)
  have hbase : PowerSeries.coeff m (history f n) = 1 := by
    have he : ∃ k : ℕ, Odd ((f^[k]) n) ∧ 2 ^ (k + 0) * ((f^[k]) n) = m :=
      ⟨j, ho, by simp [m]⟩
    simpa only [pow_zero, pow_one, if_pos he] using coeff_history_pow_event f n 0 m
  have hshift : PowerSeries.coeff m ((history f n) ^ (2 ^ p)) = 0 := by
    rw [coeff_history_pow_event]
    apply if_neg
    rintro ⟨k, hok, hk⟩
    obtain ⟨hclock, hstate⟩ := odd_dyadic_unique hok ho hk
    have hkj : k = j := hinj (by change k < t + p; omega) hj hstate
    omega
  have he := congrArg (PowerSeries.coeff m) (eventual_rhs_equation f n t p hc)
  rw [map_add, hshift, hbase, zero_add, Polynomial.coeff_coe] at he
  exact he.symm

/-- The exponent of each odd event before the first repeat is bounded by
the degree of the actual history polynomial. -/
theorem odd_event_le_eventualRhs_natDegree (f : ℕ → ℕ) (n t p j : ℕ)
    (hp : 0 < p) (hc : (f^[p]) ((f^[t]) n) = (f^[t]) n)
    (hinj : Set.InjOn (fun k : ℕ => (f^[k]) n) (Set.Iio (t + p)))
    (hj : j < t + p) (ho : Odd ((f^[j]) n)) :
    2 ^ j * ((f^[j]) n) ≤ (eventualRhs f n t p).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [coeff_eventualRhs_of_injective_event f n t p j hp hc hinj hj ho]
  exact one_ne_zero

private theorem shortcut_iterate_positive (n k : ℕ) (hn : 0 < n) :
    0 < (shortcut^[k]) n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Collatz.shortcutStep_pos ih

/-- Every positive periodic component contains an odd departure. -/
theorem exists_odd_event_in_cycle (n t p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hc : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n) :
    ∃ j, t ≤ j ∧ j < t + p ∧ Odd ((shortcut^[j]) n) := by
  obtain ⟨k, _, hk⟩ := exists_odd_clock_ge ((shortcut^[t]) n)
    (shortcut_iterate_positive n t hn) 0
  refine ⟨k % p + t, by omega, by have := Nat.mod_lt k hp; omega, ?_⟩
  rw [Function.iterate_add_apply]
  exact (show Function.IsPeriodicPt shortcut p ((shortcut^[t]) n) from hc).iterate_mod_apply k ▸ hk

/-- Even departures preserve the clock-weighted state. -/
theorem weighted_shortcut_even (n j : ℕ) (he : Even ((shortcut^[j]) n)) :
    2 ^ (j + 1) * ((shortcut^[j + 1]) n) = 2 ^ j * ((shortcut^[j]) n) := by
  have hh : 2 * (((shortcut^[j]) n) / 2) = ((shortcut^[j]) n) := by
    obtain ⟨a, ha⟩ := he
    omega
  rw [Function.iterate_succ_apply',
    show shortcut ((shortcut^[j]) n) = ((shortcut^[j]) n) / 2 from
      Collatz.shortcutStep_of_even he, pow_succ]
  calc
    2 ^ j * 2 * (((shortcut^[j]) n) / 2) =
        2 ^ j * (2 * (((shortcut^[j]) n) / 2)) := by ring
    _ = _ := by rw [hh]

/-- Odd departures satisfy the exact affine weighted-state identity. -/
theorem weighted_shortcut_odd (n j : ℕ) (ho : Odd ((shortcut^[j]) n)) :
    2 ^ (j + 1) * ((shortcut^[j + 1]) n) =
      3 * (2 ^ j * ((shortcut^[j]) n)) + 2 ^ j := by
  have hh : 2 * ((3 * ((shortcut^[j]) n) + 1) / 2) = 3 * ((shortcut^[j]) n) + 1 := by
    obtain ⟨a, ha⟩ := ho
    omega
  rw [Function.iterate_succ_apply',
    show shortcut ((shortcut^[j]) n) = (3 * ((shortcut^[j]) n) + 1) / 2 from
      Collatz.shortcutStep_of_odd ho, pow_succ]
  calc
    2 ^ j * 2 * ((3 * ((shortcut^[j]) n) + 1) / 2) =
        2 ^ j * (2 * ((3 * ((shortcut^[j]) n) + 1) / 2)) := by ring
    _ = _ := by rw [hh]; ring

/-- The clock-weighted state at the first repeat is bounded by four times
the degree of the literal eventual history polynomial. -/
theorem first_repeat_weighted_horizon_le_four_natDegree (n t p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hc : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n)
    (hinj : Set.InjOn (fun k : ℕ => (shortcut^[k]) n) (Set.Iio (t + p))) :
    2 ^ (t + p) * ((shortcut^[t + p]) n) ≤
      4 * (eventualRhs shortcut n t p).natDegree := by
  classical
  let S := (Finset.range (t + p)).filter (fun j => Odd ((shortcut^[j]) n))
  have hS : S.Nonempty := by
    obtain ⟨j, _, hj, ho⟩ := exists_odd_event_in_cycle n t p hn hp hc
    exact ⟨j, by simp [S, hj, ho]⟩
  obtain ⟨j, hjS, hmax⟩ := S.exists_max_image id hS
  have hj : j < t + p := (Finset.mem_filter.mp hjS).1 |> Finset.mem_range.mp
  have ho : Odd ((shortcut^[j]) n) := (Finset.mem_filter.mp hjS).2
  have hcoast : ∀ k, j + 1 ≤ k → k ≤ t + p →
      2 ^ k * ((shortcut^[k]) n) = 2 ^ (j + 1) * ((shortcut^[j + 1]) n) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
        intro hkt
        have he : Even ((shortcut^[k]) n) := by
          apply Nat.not_odd_iff_even.mp
          intro hok
          have hkS : k ∈ S := by simp [S, hok, show k < t + p by omega]
          have hkj := hmax k hkS
          dsimp only [id_eq] at hkj
          omega
        rw [weighted_shortcut_even n k he]
        exact ih (by omega)
  have hend := hcoast (t + p) (by omega) le_rfl
  rw [weighted_shortcut_odd n j ho] at hend
  have hjpos := shortcut_iterate_positive n j hn
  have hjpow : 2 ^ j ≤ 2 ^ j * ((shortcut^[j]) n) := Nat.le_mul_of_pos_right _ hjpos
  have hdegree := odd_event_le_eventualRhs_natDegree shortcut n t p j hp hc hinj hj ho
  omega

/-- The first repeated-state horizon is exponentially bounded by the degree
of the literal polynomial defining its eventual history equation. -/
theorem first_repeat_horizon_le_four_natDegree (n t p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hc : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n)
    (hinj : Set.InjOn (fun k : ℕ => (shortcut^[k]) n) (Set.Iio (t + p))) :
    2 ^ (t + p) ≤ 4 * (eventualRhs shortcut n t p).natDegree :=
  (Nat.le_mul_of_pos_right _ (shortcut_iterate_positive n (t + p) hn)).trans
    (first_repeat_weighted_horizon_le_four_natDegree n t p hn hp hc hinj)

/-- Starting above one, the first repeated state is at least two: a repeat
at one would already repeat its unique shortcut predecessor. This sharpens
the horizon bound by a factor of two. -/
theorem first_repeat_horizon_le_two_natDegree (n t p : ℕ) (hn : 1 < n) (hp : 0 < p)
    (hc : (shortcut^[p]) ((shortcut^[t]) n) = (shortcut^[t]) n)
    (hinj : Set.InjOn (fun k : ℕ => (shortcut^[k]) n) (Set.Iio (t + p))) :
    2 ^ (t + p) ≤ 2 * (eventualRhs shortcut n t p).natDegree := by
  have hpre (x : ℕ) (hx : shortcut x = 1) : x = 2 := by
    change (if Even x then x / 2 else (3 * x + 1) / 2) = 1 at hx
    split_ifs at hx with he
    · obtain ⟨a, ha⟩ := he
      omega
    · omega
  have hrepeat : (shortcut^[t + p]) n = (shortcut^[t]) n := by
    rw [Nat.add_comm t p, Function.iterate_add_apply]
    exact hc
  have hnot : (shortcut^[t + p]) n ≠ 1 := by
    intro h1
    have ht1 : (shortcut^[t]) n = 1 := hrepeat.symm.trans h1
    by_cases ht : t = 0
    · simp only [ht, Function.iterate_zero, id_eq] at ht1
      omega
    have htpre : (shortcut^[t - 1]) n = 2 := by
      apply hpre
      rw [← Function.iterate_succ_apply' shortcut, Nat.succ_eq_add_one,
        show t - 1 + 1 = t by omega]
      exact ht1
    have hlastpre : (shortcut^[t + p - 1]) n = 2 := by
      apply hpre
      rw [← Function.iterate_succ_apply' shortcut, Nat.succ_eq_add_one,
        show t + p - 1 + 1 = t + p by omega]
      exact h1
    have hij := hinj (by change t - 1 < t + p; omega)
      (by change t + p - 1 < t + p; omega) (htpre.trans hlastpre.symm)
    omega
  have hpos := shortcut_iterate_positive n (t + p) (by omega)
  have htwo : 2 ≤ (shortcut^[t + p]) n := by omega
  have hweighted := first_repeat_weighted_horizon_le_four_natDegree n t p (by omega) hp hc hinj
  have hmul := Nat.mul_le_mul_left (2 ^ (t + p)) htwo
  omega

end Langlands.History
