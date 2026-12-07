import Mathlib

/-!
# Children of `1` in the backward tree of `U_q`: the prime non-Wieferich case

This module formalizes the prime-`q` case of Theorem T1 (children bijection) of
`artifacts/crandall-large-q-0926/proof.md`.

Let `q` be a prime and `ℓ` a natural number with `q ∣ 2^ℓ - 1` and
`q^2 ∤ 2^ℓ - 1` (the non-Wieferich hypothesis for this `ℓ`).  Put

  `f t := (2^(ℓ t) - 1) / q ∈ ℤ`   (exact division).

When `ℓ = ord_q 2`, the odd children of `1` under `x ↦ x/2`, `x ↦ (q x + 1)/2`
are exactly the `f t` with `t ≥ 1`.

* `pow_dvd_f_iff`: `q^k ∣ f m ↔ q^k ∣ m` (odd-prime lifting the exponent,
  `Int.emultiplicity_pow_sub_pow`).
* `f_sub_dvd_iff` / `f_sub_dvd_iff_int`: `q^k ∣ f t - f s ↔ q^k ∣ t - s`,
  so `t ↦ f t` is well defined and injective modulo `q^k`.
* `f_block_surj`: every block of `q^k` consecutive `t` meets every residue
  class mod `q^k` (so each class is met for infinitely many `t`), and
  `f_surj_mod`: for every `k` and every `c : ℤ` some `t ≥ 1` has
  `q^k ∣ f t - c`; the children of `1` meet every residue class mod `q^k`.
* `wieferich_stuck`: if `q^2 ∣ 2^ℓ - 1` then `q ∣ f t` for every `t`
  (only `q ≠ 0` is needed), and `surj_iff_not_wieferich` packages the
  dichotomy for prime `q`.

The hypotheses `ℓ ≥ 1` and `q` odd are not assumed: both follow from the prime
`q` dividing `2^ℓ - 1` while `q^2` does not (`ell_ne_zero`, `odd_of_nonWieferich`).

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Collatz.CrandallTree

/-- `f q ℓ t = (2^(ℓ t) - 1) / q`, an exact division whenever `q ∣ 2^ℓ - 1`
(see `mul_f`). -/
def f (q ℓ t : ℕ) : ℤ := ((2 : ℤ) ^ (ℓ * t) - 1) / (q : ℤ)

variable {q ℓ : ℕ}

/-- `2^n - 1 ∣ 2^(n t) - 1`. -/
theorem two_pow_sub_one_dvd (n t : ℕ) : ((2 : ℤ) ^ n - 1) ∣ (2 : ℤ) ^ (n * t) - 1 := by
  have h := sub_dvd_pow_sub_pow ((2 : ℤ) ^ n) 1 t
  rwa [one_pow, ← pow_mul] at h

/-- The defining identity `q * f t = 2^(ℓ t) - 1`. -/
theorem mul_f (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) (t : ℕ) :
    (q : ℤ) * f q ℓ t = 2 ^ (ℓ * t) - 1 :=
  Int.mul_ediv_cancel' (hq1.trans (two_pow_sub_one_dvd ℓ t))

/-- The non-Wieferich hypothesis forces `ℓ ≠ 0`. -/
theorem ell_ne_zero (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) : ℓ ≠ 0 := by
  rintro rfl
  exact hW (by simp)

/-- A prime `q` with `q ∣ 2^ℓ - 1` and `q^2 ∤ 2^ℓ - 1` is odd. -/
theorem odd_of_nonWieferich (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) : Odd q := by
  refine hq.odd_of_ne_two ?_
  rintro rfl
  have h2 : (2 : ℤ) ∣ 2 ^ ℓ := dvd_pow_self 2 (ell_ne_zero hW)
  have h2' : (2 : ℤ) ∣ 2 ^ ℓ - 1 := by exact_mod_cast hq1
  have h : (2 : ℤ) ∣ 2 ^ ℓ - (2 ^ ℓ - 1) := dvd_sub h2 h2'
  rw [sub_sub_cancel] at h
  omega

/-- A prime dividing `2^ℓ - 1` does not divide `2^ℓ`. -/
theorem not_dvd_two_pow (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) :
    ¬ (q : ℤ) ∣ 2 ^ ℓ := by
  intro h
  have h' : (q : ℤ) ∣ 2 ^ ℓ - (2 ^ ℓ - 1) := dvd_sub h hq1
  rw [sub_sub_cancel] at h'
  exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_one]))

/-- Lifting the exponent: `v_q(2^(ℓ m) - 1) = 1 + v_q(m)`, stated as divisibility:
`q^(k+1) ∣ 2^(ℓ m) - 1 ↔ q^k ∣ m`.  The case `m = 0` is included. -/
theorem pow_succ_dvd_iff (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (m k : ℕ) :
    (q : ℤ) ^ (k + 1) ∣ 2 ^ (ℓ * m) - 1 ↔ (q : ℤ) ^ k ∣ (m : ℤ) := by
  have h1 : emultiplicity (q : ℤ) (2 ^ ℓ - 1) = ((1 : ℕ) : ℕ∞) :=
    emultiplicity_eq_coe.mpr ⟨by rwa [pow_one], hW⟩
  have hL := Int.emultiplicity_pow_sub_pow hq (odd_of_nonWieferich hq hq1 hW) hq1
    (not_dvd_two_pow hq hq1) m
  rw [one_pow, ← pow_mul, h1, Nat.cast_one] at hL
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, hL,
    Int.natCast_emultiplicity, Nat.cast_succ, add_comm (1 : ℕ∞)]
  exact ENat.add_le_add_iff_right ENat.one_ne_top

/-- `v_q(f m) = v_q(m)`, stated as divisibility: `q^k ∣ f m ↔ q^k ∣ m`. -/
theorem pow_dvd_f_iff (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (m k : ℕ) :
    (q : ℤ) ^ k ∣ f q ℓ m ↔ (q : ℤ) ^ k ∣ (m : ℤ) := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [← pow_succ_dvd_iff hq hq1 hW m k, ← mul_f hq1 m, pow_succ',
    mul_dvd_mul_iff_left hq0]

/-- The shift identity `f (s + m) - f s = 2^(ℓ s) * f m`. -/
theorem f_add_sub (hq0 : q ≠ 0) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) (s m : ℕ) :
    f q ℓ (s + m) - f q ℓ s = 2 ^ (ℓ * s) * f q ℓ m := by
  have hq0' : (q : ℤ) ≠ 0 := by exact_mod_cast hq0
  have e1 : (q : ℤ) * f q ℓ (s + m) = 2 ^ (ℓ * s) * 2 ^ (ℓ * m) - 1 := by
    rw [mul_f hq1, mul_add, pow_add]
  have e2 := mul_f hq1 s
  have e3 := mul_f hq1 m
  apply mul_left_cancel₀ hq0'
  linear_combination e1 - e2 - (2 : ℤ) ^ (ℓ * s) * e3

/-- **T1 (prime `q`), differences.**  For `s ≤ t`,
`q^k ∣ f t - f s ↔ q^k ∣ t - s`. -/
theorem f_sub_dvd_iff (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (k : ℕ) {s t : ℕ} (hst : s ≤ t) :
    (q : ℤ) ^ k ∣ f q ℓ t - f q ℓ s ↔ (q : ℤ) ^ k ∣ ((t - s : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [Nat.add_sub_cancel_left, f_add_sub hq.ne_zero hq1, ← pow_dvd_f_iff hq hq1 hW m k]
  have hcop0 : IsCoprime (q : ℤ) ((2 : ℤ) ^ (ℓ * s)) :=
    ⟨-f q ℓ s, 1, by linear_combination -(mul_f hq1 s)⟩
  have hcop : IsCoprime ((q : ℤ) ^ k) ((2 : ℤ) ^ (ℓ * s)) := hcop0.pow_left
  exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- **T1 (prime `q`), differences, any order.**
`q^k ∣ f t - f s ↔ q^k ∣ t - s` in `ℤ`, for all `s t`.  Equivalently,
`t ↦ f t mod q^k` is well defined on `ℤ/q^k` and injective there. -/
theorem f_sub_dvd_iff_int (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (k s t : ℕ) :
    (q : ℤ) ^ k ∣ f q ℓ t - f q ℓ s ↔ (q : ℤ) ^ k ∣ (t : ℤ) - (s : ℤ) := by
  rcases le_total s t with h | h
  · rw [f_sub_dvd_iff hq hq1 hW k h, Nat.cast_sub h]
  · rw [dvd_sub_comm, f_sub_dvd_iff hq hq1 hW k h, Nat.cast_sub h]
    exact dvd_sub_comm

/-- **T1 (prime `q`), block surjectivity.**  Every block of `q^k` consecutive
indices `t0, …, t0 + q^k - 1` meets every residue class modulo `q^k`: for every
`c : ℤ` some `t` in the block has `f t ≡ c (mod q^k)`.  Proof:
`Fin (q^k) → ZMod (q^k)`, `i ↦ f (t0 + i)`, is injective by
`f_sub_dvd_iff_int`, hence bijective. -/
theorem f_block_surj (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (t0 k : ℕ) (c : ℤ) :
    ∃ t : ℕ, t0 ≤ t ∧ t < t0 + q ^ k ∧ (q : ℤ) ^ k ∣ f q ℓ t - c := by
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hinj : Function.Injective
      (fun i : Fin (q ^ k) => ((f q ℓ (t0 + i.val) : ℤ) : ZMod (q ^ k))) := by
    intro i j hij
    have h : ((q ^ k : ℕ) : ℤ) ∣ f q ℓ (t0 + j.val) - f q ℓ (t0 + i.val) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hij
    rw [Nat.cast_pow, f_sub_dvd_iff_int hq hq1 hW] at h
    have hi : ((i.val : ℕ) : ℤ) < (q : ℤ) ^ k := by exact_mod_cast i.isLt
    have hj : ((j.val : ℕ) : ℤ) < (q : ℤ) ^ k := by exact_mod_cast j.isLt
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    apply Fin.ext
    omega
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩
  obtain ⟨i, hi⟩ := hbij.2 (c : ZMod (q ^ k))
  have hlt := i.isLt
  refine ⟨t0 + i.val, Nat.le_add_right t0 i.val, by omega, ?_⟩
  have h : ((q ^ k : ℕ) : ℤ) ∣ c - f q ℓ (t0 + i.val) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi
  rw [Nat.cast_pow, dvd_sub_comm] at h
  exact h

/-- **T1 (prime `q`), surjectivity.**  For every `k` and every `c : ℤ` there is
`t ≥ 1` with `f t ≡ c (mod q^k)`: the odd children `f t` of `1` meet every
residue class modulo `q^k` (the block `t0 = 1` of `f_block_surj`). -/
theorem f_surj_mod (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (k : ℕ) (c : ℤ) :
    ∃ t : ℕ, 1 ≤ t ∧ (q : ℤ) ^ k ∣ f q ℓ t - c := by
  obtain ⟨t, ht, -, hdvd⟩ := f_block_surj hq hq1 hW 1 k c
  exact ⟨t, ht, hdvd⟩

/-- **Wieferich contrast.**  If `q^2 ∣ 2^ℓ - 1` then `q ∣ f t` for every `t`:
all children of `1` lie in the single class `0 mod q`.  Only `q ≠ 0` is used. -/
theorem wieferich_stuck (hq0 : q ≠ 0) (hW : (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (t : ℕ) :
    (q : ℤ) ∣ f q ℓ t := by
  have hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1 := (dvd_pow_self (q : ℤ) two_ne_zero).trans hW
  have h : (q : ℤ) * q ∣ (q : ℤ) * f q ℓ t := by
    rw [mul_f hq1, ← sq]
    exact hW.trans (two_pow_sub_one_dvd ℓ t)
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hq0)).mp h

/-- **T1 (i) ⇔ (ii), prime `q`.**  For a prime `q ∣ 2^ℓ - 1`, the children
`f t` (`t ≥ 1`) meet every residue class modulo every `q^k` if and only if
`q^2 ∤ 2^ℓ - 1`. -/
theorem surj_iff_not_wieferich (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) :
    (∀ k : ℕ, ∀ c : ℤ, ∃ t : ℕ, 1 ≤ t ∧ (q : ℤ) ^ k ∣ f q ℓ t - c) ↔
      ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1 := by
  constructor
  · intro H hW
    obtain ⟨t, -, ht⟩ := H 1 1
    rw [pow_one] at ht
    have h : (q : ℤ) ∣ f q ℓ t - (f q ℓ t - 1) :=
      dvd_sub (wieferich_stuck hq.ne_zero hW t) ht
    rw [sub_sub_cancel] at h
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_one]))
  · intro hW k c
    exact f_surj_mod hq hq1 hW k c

end Collatz.CrandallTree

#print axioms Collatz.CrandallTree.pow_succ_dvd_iff
#print axioms Collatz.CrandallTree.pow_dvd_f_iff
#print axioms Collatz.CrandallTree.f_sub_dvd_iff
#print axioms Collatz.CrandallTree.f_sub_dvd_iff_int
#print axioms Collatz.CrandallTree.f_block_surj
#print axioms Collatz.CrandallTree.f_surj_mod
#print axioms Collatz.CrandallTree.wieferich_stuck
#print axioms Collatz.CrandallTree.surj_iff_not_wieferich
