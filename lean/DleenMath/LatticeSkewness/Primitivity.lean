import DleenMath.LatticeSkewness.Basic

/-!
# Finite aperiodicity and primitivity from distinct windows
-/

namespace DleenMath.LatticeSkewness

/-- The actual finite input used for `N` windows of width `ℓ`. -/
def finiteInput (w : ℕ → Bool) (ℓ N : ℕ) : List Bool :=
  List.ofFn (fun i : Fin (N + ℓ - 1) => w i.val)

private theorem repeated_prefix {α : Type*} (s : List α) (k : ℕ) :
    (List.replicate k s).flatten <+: s ++ (List.replicate k s).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    exact (List.prefix_append_right_inj s).mpr ih

/-- A repeated finite block has the block length as a period. -/
theorem repeated_hasPeriod {α : Type*} (s : List α) (k : ℕ) :
    List.HasPeriod (List.replicate k s).flatten s.length := by
  cases k with
  | zero => simp
  | succ k =>
    change (List.replicate (k + 1) s).flatten <+:
      List.take s.length (List.replicate (k + 1) s).flatten ++ (List.replicate (k + 1) s).flatten
    have ht : List.take s.length (List.replicate (k + 1) s).flatten = s := by
      simp [List.replicate_succ]
    rw [ht]
    exact repeated_prefix s (k + 1)

/-- The manuscript's finite input has no positive period below the count. -/
theorem distinctWindows_not_hasPeriod {w : ℕ → Bool} {ℓ N p : ℕ}
    (hw : DistinctWindows w ℓ N) (hp : 0 < p) (hpN : p < N) :
    ¬ List.HasPeriod (finiteInput w ℓ N) p := by
  intro hperiod
  apply distinctWindows_not_period hw hp hpN
  intro j hj
  have h₀ : j < (finiteInput w ℓ N).length := by simp [finiteInput]; omega
  have h₁ : j + p < (finiteInput w ℓ N).length := by simpa [finiteInput] using hj
  have he := List.hasPeriod_iff_getElem?.mp hperiod j (by simp [finiteInput] at *; omega)
  rw [List.getElem?_eq_getElem h₀, List.getElem?_eq_getElem h₁, Option.some.injEq] at he
  simpa [finiteInput] using he.symm

/-- Distinct windows at an admissible count rule out every proper power,
with primitivity expressed as an equality of actual finite lists. -/
theorem distinctWindows_primitive {w : ℕ → Bool} {ℓ N : ℕ}
    (hw : DistinctWindows w ℓ N) (hN : ℓ + 2 ≤ N)
    (s : List Bool) {k : ℕ} (hk : 2 ≤ k) :
    finiteInput w ℓ N ≠ (List.replicate k s).flatten := by
  intro heq
  have hlen : N + ℓ - 1 = k * s.length := by
    have he := congrArg List.length heq
    simpa [finiteInput, List.length_flatten, List.map_replicate, List.sum_replicate] using he
  have hs : 0 < s.length := by
    by_contra h
    have hz : s.length = 0 := by omega
    rw [hz, Nat.mul_zero] at hlen
    omega
  have hsN : s.length < N := by
    have hh := Nat.mul_le_mul_right s.length hk
    omega
  exact distinctWindows_not_hasPeriod hw hs hsN (heq ▸ repeated_hasPeriod s k)

end DleenMath.LatticeSkewness
