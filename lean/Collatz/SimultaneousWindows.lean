import Collatz.ShortcutPairIntegerCount

/-!
# Deterministic synchronization of finite Collatz windows

This module isolates the finite deterministic mechanism used after adjacent
shortcut pairs have absorbed.  Pair absorption supplies collisions at possibly
different ordinary-map times; determinism moves all of them to one prescribed
clock.  A separate elementary size inequality then shows that a sufficiently
small later iterate occurs only after that synchronization clock.
-/

namespace Collatz.SimultaneousWindows

/-- Once two orbits of a deterministic map agree, they agree at every later time. -/
theorem iterate_eq_of_eq_at_le {α : Type*} (f : α → α) (x y : α) {k T : ℕ}
    (hkT : k ≤ T) (hk : f^[k] x = f^[k] y) :
    f^[T] x = f^[T] y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkT
  calc
    f^[k + r] x = f^[r + k] x := by rw [Nat.add_comm]
    _ = f^[r] (f^[k] x) := Function.iterate_add_apply _ _ _ _
    _ = f^[r] (f^[k] y) := congrArg (f^[r]) hk
    _ = f^[r + k] y := (Function.iterate_add_apply _ _ _ _).symm
    _ = f^[k + r] y := by rw [Nat.add_comm]

/-- Adjacent collisions by time `T` synchronize the whole finite block from
time `T` onward. -/
theorem adjacent_collisions_synchronize (f : ℕ → ℕ) (n L T : ℕ)
    (hcoll : ∀ d < L, ∃ k ≤ T, f^[k] (n + d) = f^[k] (n + d + 1)) :
    ∀ S, T ≤ S → ∀ d ≤ L, f^[S] (n + d) = f^[S] n := by
  intro S hTS d hd
  induction d with
  | zero => simp
  | succ d ih =>
      have hdL : d < L := by omega
      obtain ⟨k, hkT, hk⟩ := hcoll d hdL
      have hedge : f^[S] (n + d) = f^[S] (n + d + 1) :=
        iterate_eq_of_eq_at_le f (n + d) (n + d + 1) (hkT.trans hTS) hk
      calc
        f^[S] (n + (d + 1)) = f^[S] (n + d + 1) := by simp [Nat.add_assoc]
        _ = f^[S] (n + d) := hedge.symm
        _ = f^[S] n := ih (by omega)

/-- Actual adjacent shortcut-pair absorption by horizon `h` synchronizes the
ordinary Collatz iterates of the whole positive block from time `2*h` onward. -/
theorem adjacent_absorptions_synchronize (n L h : ℕ) (hn : 0 < n)
    (habs : ∀ d < L,
      ShortcutPair.integerStateAt 0 1 ((n + d : ℕ) : ℤ) h = ShortcutPair.absorbed) :
    ∀ S, 2 * h ≤ S → ∀ d ≤ L,
      Collatz.step^[S] (n + d) = Collatz.step^[S] n := by
  apply adjacent_collisions_synchronize Collatz.step n L (2 * h)
  intro d hd
  obtain ⟨k, hk, heq⟩ := ShortcutPair.absorption_same_clock 1 ((n + d : ℕ) : ℤ) h
    (by exact_mod_cast (show 0 < n + d by omega))
    (by exact_mod_cast (show 0 < n + d + 1 by omega))
    (habs d hd)
  refine ⟨k, by omega, ?_⟩
  have hr : ((n + d : ℕ) : ℤ) + 1 = ((n + d + 1 : ℕ) : ℤ) := by
    norm_num
  rw [hr] at heq
  simpa only [Int.toNat_natCast] using heq

/-- One ordinary Collatz step loses at most one factor of two. -/
theorem le_two_mul_step (n : ℕ) : n ≤ 2 * Collatz.step n := by
  by_cases hn : Even n
  · obtain ⟨m, rfl⟩ := hn
    rw [Collatz.step, ite_eq_left (show Even (m + m) from ⟨m, rfl⟩)]
    omega
  · simp only [Collatz.step, hn, ite_false]
    omega

/-- After `k` ordinary Collatz steps, multiplying the endpoint by `2^k`
recovers an upper bound for the starting value.  This includes the seed zero. -/
theorem le_pow_mul_iterate (n k : ℕ) :
    n ≤ 2 ^ k * (Collatz.step^[k] n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        n ≤ 2 ^ k * (Collatz.step^[k] n) := ih
        _ ≤ 2 ^ k * (2 * Collatz.step (Collatz.step^[k] n)) :=
          Nat.mul_le_mul_left _ (le_two_mul_step _)
        _ = 2 ^ (k + 1) * (Collatz.step^[k + 1] n) := by
          rw [Function.iterate_succ_apply', pow_succ]
          ring

/-- A value below `B` cannot occur by time `T` when the initial value is at
least `2^T * B`. -/
theorem time_lt_of_iterate_lt (n B T k : ℕ)
    (hscale : 2 ^ T * B ≤ n) (hsmall : Collatz.step^[k] n < B) :
    T < k := by
  by_contra hnot
  have hkT : k ≤ T := by omega
  have hpow : 2 ^ k ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hkT
  have hlt : n < n := calc
    n ≤ 2 ^ k * (Collatz.step^[k] n) := le_pow_mul_iterate n k
    _ < 2 ^ k * B :=
      (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ k)).mpr hsmall
    _ ≤ 2 ^ T * B := Nat.mul_le_mul_right B hpow
    _ ≤ n := hscale
  exact (Nat.lt_irrefl n) hlt

/-- Under adjacent early collisions, one sufficiently late small iterate is a
same-time small iterate for every member of the finite block. -/
theorem simultaneous_small_witness (n L T B k d : ℕ)
    (hcoll : ∀ e < L, ∃ j ≤ T,
      Collatz.step^[j] (n + e) = Collatz.step^[j] (n + e + 1))
    (hscale : 2 ^ T * B ≤ n) (hd : d ≤ L)
    (hsmall : Collatz.step^[k] (n + d) < B) :
    T < k ∧ ∀ e ≤ L,
      Collatz.step^[k] (n + e) = Collatz.step^[k] (n + d) ∧
        Collatz.step^[k] (n + e) < B := by
  have hscale' : 2 ^ T * B ≤ n + d := hscale.trans (Nat.le_add_right n d)
  have hTk : T < k := time_lt_of_iterate_lt (n + d) B T k hscale' hsmall
  have hsync := adjacent_collisions_synchronize Collatz.step n L T hcoll k
    (Nat.le_of_lt hTk)
  refine ⟨hTk, ?_⟩
  intro e he
  have heq : Collatz.step^[k] (n + e) = Collatz.step^[k] (n + d) :=
    (hsync e he).trans (hsync d hd).symm
  exact ⟨heq, heq ▸ hsmall⟩

/-- A concrete nonvacuity control: `28` and `29` merge at `22` after three
steps, and their common seventeenth iterate is below `3`. -/
theorem concrete_window_28_29 :
    ∀ e ≤ 1, Collatz.step^[17] (28 + e) < 3 := by
  have hcoll : ∀ e < 1, ∃ j ≤ 3,
      Collatz.step^[j] (28 + e) = Collatz.step^[j] (28 + e + 1) := by
    intro e he
    interval_cases e
    refine ⟨3, by norm_num, ?_⟩
    norm_num [Collatz.step, Function.iterate_succ_apply]
  have h := simultaneous_small_witness 28 1 3 3 17 0 hcoll
    (by norm_num) (by norm_num)
    (by norm_num [Collatz.step, Function.iterate_succ_apply])
  intro e he
  exact (h.2 e he).2


end Collatz.SimultaneousWindows
