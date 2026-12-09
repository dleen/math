import Collatz.FirstReturn
import Collatz.Run

/-!
# Paper 24: actual parity cylinders and inverse fibres

The paper's numerator is `FirstReturn.cocycle`, with chronological bits.
The quotient in a fibre is an integer quotient, not a modular inverse.
-/

namespace Collatz.FibreEquidistribution

open FirstReturn Function

abbrev J := FirstReturn.ones
abbrev C := FirstReturn.cocycle

def wordType (w : List Bool) : ℕ × ℕ := (J w, C w % 3 ^ J w)
def quotient (w : List Bool) : ℕ := C w / 3 ^ J w

def observable (k n : ℕ) : (ℕ × ℕ) × ℕ :=
  (wordType (parityWord n k), shortcutStep^[k] n)

@[simp] theorem parityWord_length (n k : ℕ) : (parityWord n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [parityWord_succ, ih]

theorem actual_affine (n k : ℕ) :
    2 ^ k * shortcutStep^[k] n = 3 ^ J (parityWord n k) * n + C (parityWord n k) := by
  have h := affine (parityWord n k) n (by simp [InCylinder])
  simpa [mul_comm] using h

/-- The numerator is smaller than its ternary scale times the binary period. -/
theorem numerator_lt (w : List Bool) : C w < 3 ^ J w * 2 ^ w.length := by
  induction w with
  | nil => norm_num [J, C]
  | cons b w ih =>
    have h3 : 0 < 3 ^ J w := by positivity
    have h2 : 0 < 2 ^ w.length := by positivity
    cases b
    · simp only [C, J, cocycle_cons_false, ones_cons_false, List.length_cons, pow_succ] at *
      nlinarith
    · simp only [C, J, cocycle_cons_true, ones_cons_true, List.length_cons, pow_add,
        pow_succ] at *
      nlinarith

theorem quotient_lt (w : List Bool) : quotient w < 2 ^ w.length := by
  unfold quotient
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ J w)).mpr
    (by simpa [mul_comm] using numerator_lt w)

theorem quotient_remainder (w : List Bool) :
    C w = 3 ^ J w * quotient w + (wordType w).2 := by
  exact (Nat.div_add_mod (C w) (3 ^ J w)).symm

/-- At a fixed length and odd count the integer numerator determines the word. -/
theorem numerator_injective {w v : List Bool} (hlen : w.length = v.length)
    (hj : J w = J v) (hc : C w = C v) : w = v := by
  change ones w = ones v at hj
  change cocycle w = cocycle v at hc
  induction w generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using hlen.symm)).symm
  | cons b w ih =>
    cases v with
    | nil => simp at hlen
    | cons d v =>
      have hl : w.length = v.length := by simpa using hlen
      have ho (j : ℕ) : Odd (3 ^ j) := Odd.pow (by decide)
      cases b <;> cases d
      · simp only [ones_cons_false] at hj
        simp only [cocycle_cons_false] at hc
        exact congrArg (List.cons false) (ih hl hj (by omega))
      · simp only [cocycle_cons_false, cocycle_cons_true] at hc
        obtain ⟨t, ht⟩ := ho (J v)
        change 3 ^ ones v = 2 * t + 1 at ht
        omega
      · simp only [cocycle_cons_false, cocycle_cons_true] at hc
        obtain ⟨t, ht⟩ := ho (J w)
        change 3 ^ ones w = 2 * t + 1 at ht
        omega
      · simp only [ones_cons_true] at hj
        have ht : ones w = ones v := by omega
        simp only [cocycle_cons_true] at hc
        rw [show ones w = ones v from ht] at hc
        exact congrArg (List.cons true) (ih hl ht (by omega))

/-- Distinct words in one type give distinct quotient values. -/
theorem quotient_injective_on_type {w v : List Bool} (hlen : w.length = v.length)
    (ht : wordType w = wordType v) (hq : quotient w = quotient v) : w = v := by
  have hj : J w = J v := congrArg Prod.fst ht
  have hr : (wordType w).2 = (wordType v).2 := congrArg Prod.snd ht
  apply numerator_injective hlen hj
  rw [quotient_remainder w, quotient_remainder v, hj, hq, hr]

/-- Full word plus landing recovers the start; arbitrary full-word tests
cannot enjoy the paper's source comparison. -/
theorem word_landing_injective {n m k : ℕ} (hw : parityWord n k = parityWord m k)
    (hy : shortcutStep^[k] n = shortcutStep^[k] m) : n = m := by
  have hn := actual_affine n k
  have hm := actual_affine m k
  rw [hw, hy] at hn
  have hp : 0 < 3 ^ J (parityWord m k) := by positivity
  nlinarith only [hn,hm,hp]

/-- Equation (inverse), including its sign, as an exact identity in integers. -/
theorem inverse_fibre {k j : ℕ} {n y y₀ z c q d : ℤ}
    (haff : (2 : ℤ) ^ k * y = 3 ^ j * n + (3 ^ j * q + c))
    (hy : y = y₀ + 3 ^ j * z)
    (hd : 2 ^ k * y₀ - c = 3 ^ j * d) : n = d + 2 ^ k * z - q := by
  have hp : (3 : ℤ) ^ j ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  rw [hy] at haff
  linear_combination -haff + hd

/-- Signed inverse: positive Collatz uses minus Q, negative Collatz plus Q. -/
theorem signed_inverse_fibre {k j : ℕ} {σ n y y₀ z c q d : ℤ}
    (haff : (2 : ℤ) ^ k * y = 3 ^ j * n + σ * (3 ^ j * q + c))
    (hy : y = y₀ + 3 ^ j * z)
    (hd : 2 ^ k * y₀ - σ * c = 3 ^ j * d) : n = d + 2 ^ k * z - σ * q := by
  apply mul_left_cancel₀ (show (3 : ℤ) ^ j ≠ 0 by positivity)
  rw [hy] at haff
  linear_combination -haff + hd

theorem prefix_height_lower (n k : ℕ) : n ≤ 2 ^ k * shortcutStep^[k] n := by
  rw [actual_affine]
  have h : 1 ≤ 3 ^ J (parityWord n k) := Nat.one_le_pow _ _ (by decide)
  nlinarith

def Visits (v n : ℕ) : Prop := ∃ l, shortcutStep^[l] n = v

def basin : Set ℕ := {n | 0 < n ∧ Visits 1 n}

/-- Visits are suffix events as soon as the discarded prefix avoids the node. -/
theorem visits_iff_landing {n v k : ℕ}
    (havoid : ∀ l < k, shortcutStep^[l] n ≠ v) :
    Visits v n ↔ Visits v (shortcutStep^[k] n) := by
  constructor
  · rintro ⟨l,hl⟩
    have hk : k ≤ l := by
      by_contra h
      exact havoid l (by omega) hl
    refine ⟨l-k, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    exact hl
  · rintro ⟨l,hl⟩
    exact ⟨l+k, by rwa [Function.iterate_add_apply]⟩

/-- The height separation used for root-1 node transfers, with no target
invariance assumed at the target itself. -/
theorem visits_iff_landing_of_height {n v k : ℕ}
    (hheight : v * 2 ^ k < n) : Visits v n ↔ Visits v (shortcutStep^[k] n) := by
  apply visits_iff_landing
  intro l hl heq
  have hh := prefix_height_lower n l
  have hp : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hl.le
  rw [heq] at hh
  nlinarith

/-- Every all-odd cylinder has the exact geometric endpoint formula. -/
theorem all_odd_endpoint (u t : ℕ) (ht : 0 < t) :
    2 ^ u * (shortcutStep^[u] (2 ^ u * t - 1) + 1) = 3 ^ u * (2 ^ u * t) := by
  rw [shortcutStep_iterate_two_pow_mul_sub_one u u t ht le_rfl]
  have hp : 0 < 3 ^ u * t := by positivity
  simp only [Nat.sub_self, pow_zero, mul_one]
  have hs : 3 ^ u * t - 1 + 1 = 3 ^ u * t := by omega
  rw [hs]
  ring

/-- A finite excursion lower bound, requiring no convergence conjecture. -/
theorem all_odd_growth (u t : ℕ) (ht : 0 < t) :
    (3 / 2 : ℝ) ^ u * (2 ^ u * t - 1 : ℕ) ≤
      (shortcutStep^[u] (2 ^ u * t - 1) : ℝ) := by
  have hn : 1 ≤ 2 ^ u * t := by
    have hp : 0 < 2 ^ u * t := by positivity
    omega
  have he := all_odd_endpoint u t ht
  have he' : (2 : ℝ) ^ u * ((shortcutStep^[u] (2 ^ u * t - 1) : ℝ) + 1) =
      (3 : ℝ) ^ u * ((2 : ℝ) ^ u * t) := by exact_mod_cast he
  rw [Nat.cast_sub hn]
  push_cast
  rw [div_pow, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ u)).mpr
  have hg : (2 : ℝ) ^ u ≤ 3 ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) u
  nlinarith only [he',hg]

end Collatz.FibreEquidistribution
