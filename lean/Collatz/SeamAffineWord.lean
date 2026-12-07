import Collatz.FirstReturn
import Collatz.DReflection
import Mathlib.Tactic

/-!
# Actual shortcut words and the independent staircase numerator

Words are chronological, `true` denoting the odd branch. `wordD` is signed.
The staircase is defined from the normal branches, not as `2*C+D`.
Integer orbit closure is proved with the actual shortcut and actual parity.
-/
namespace Collatz.SeamAffineWord

abbrev Word := List Bool

def oddCount (u : Word) : ℕ := FirstReturn.ones u

def wordP (u : Word) : ℤ := 2 ^ u.length

def wordQ (u : Word) : ℤ := 3 ^ oddCount u

def wordC : Word → ℤ
  | [] => 0
  | b :: v => (if b then wordQ v else 0) + 2 * wordC v

def wordS : Word → ℤ
  | [] => 0
  | _ :: v => wordQ v + 2 * wordS v

def wordD (u : Word) : ℤ := wordP u - wordQ u

def letterMultiplier (b : Bool) : ℤ := if b then 3 else 1

def letterOffset (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem wordP_nil : wordP [] = 1 := rfl
@[simp] theorem wordQ_nil : wordQ [] = 1 := rfl
@[simp] theorem wordC_nil : wordC [] = 0 := rfl
@[simp] theorem wordS_nil : wordS [] = 0 := rfl
@[simp] theorem wordD_nil : wordD [] = 0 := by simp [wordD]

theorem wordP_cons (b : Bool) (v : Word) : wordP (b :: v) = 2 * wordP v := by
  simp [wordP, pow_succ]; ring

theorem wordQ_cons (b : Bool) (v : Word) :
    wordQ (b :: v) = letterMultiplier b * wordQ v := by
  cases b <;> simp [wordQ, oddCount, FirstReturn.ones, letterMultiplier, pow_add]

theorem wordC_cons (b : Bool) (v : Word) :
    wordC (b :: v) = letterOffset b * wordQ v + 2 * wordC v := by
  cases b <;> simp [wordC, letterOffset]

theorem wordS_cons (b : Bool) (v : Word) : wordS (b :: v) = wordQ v + 2 * wordS v := rfl

theorem oddCount_append (u v : Word) : oddCount (u ++ v) = oddCount u + oddCount v :=
  FirstReturn.ones_append u v

theorem wordP_append (u v : Word) : wordP (u ++ v) = wordP u * wordP v := by
  simp [wordP, List.length_append, pow_add]

theorem wordQ_append (u v : Word) : wordQ (u ++ v) = wordQ u * wordQ v := by
  simp [wordQ, oddCount_append, pow_add]

theorem wordC_append (u v : Word) :
    wordC (u ++ v) = wordQ v * wordC u + wordP u * wordC v := by
  induction u with
  | nil => simp
  | cons b u ih =>
      rw [List.cons_append, wordC_cons, wordQ_append, ih, wordC_cons, wordP_cons]
      ring

theorem wordS_append (u v : Word) :
    wordS (u ++ v) = wordQ v * wordS u + wordP u * wordS v := by
  induction u with
  | nil => simp
  | cons b u ih =>
      rw [List.cons_append, wordS_cons, wordQ_append, ih, wordS_cons, wordP_cons]
      ring

theorem wordP_pos (u : Word) : 0 < wordP u := by unfold wordP; positivity

theorem wordQ_pos (u : Word) : 0 < wordQ u := by unfold wordQ; positivity

theorem wordQ_odd (u : Word) : Odd (wordQ u) :=
  Odd.pow (by norm_num : Odd (3 : ℤ))

theorem wordC_nonneg (u : Word) : 0 ≤ wordC u := by
  induction u with
  | nil => simp
  | cons b v ih =>
      cases b <;> simp only [wordC, Bool.false_eq_true, if_false, if_true]
      · omega
      · have := wordQ_pos v; omega

theorem wordS_nonneg (u : Word) : 0 ≤ wordS u := by
  induction u with
  | nil => simp
  | cons b v ih =>
      rw [wordS_cons]
      have := wordQ_pos v
      omega

theorem wordS_pos (u : Word) (hu : u ≠ []) : 0 < wordS u := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons b v =>
      rw [wordS_cons]
      have := wordQ_pos v
      have := wordS_nonneg v
      omega

theorem wordS_odd (u : Word) (hu : u ≠ []) : Odd (wordS u) := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons b v =>
      obtain ⟨k, hk⟩ := wordQ_odd v
      refine ⟨k + wordS v, ?_⟩
      rw [wordS_cons, hk]
      ring

/-- The staircase and original affine carry are independently defined. -/
theorem wordS_eq_two_C_add_D (u : Word) : wordS u = 2 * wordC u + wordD u := by
  induction u with
  | nil => simp
  | cons b v ih =>
      simp only [wordS_cons, ih, wordD, wordP_cons, wordQ_cons, wordC_cons]
      cases b <;> simp only [letterMultiplier, letterOffset, Bool.false_eq_true,
        if_false, if_true] <;> ring

theorem wordD_odd (u : Word) (hu : u ≠ []) : Odd (wordD u) := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons b v =>
      obtain ⟨k, hk⟩ := wordQ_odd (b :: v)
      refine ⟨wordP v - k - 1, ?_⟩
      rw [wordD, wordP_cons, hk]
      ring

theorem wordD_ne_zero (u : Word) (hu : u ≠ []) : wordD u ≠ 0 := by
  obtain ⟨k, hk⟩ := wordD_odd u hu
  omega

/-- Rational branch evaluation, independent of integer admissibility. -/
def branch (b : Bool) (x : ℚ) : ℚ :=
  ((letterMultiplier b : ℚ) * x + letterOffset b) / 2

def affineEval : Word → ℚ → ℚ
  | [], x => x
  | b :: v, x => affineEval v (branch b x)

def normalBranch (b : Bool) (z : ℚ) : ℚ := ((letterMultiplier b : ℚ) * z + 1) / 2

def normalEval : Word → ℚ → ℚ
  | [], z => z
  | b :: v, z => normalEval v (normalBranch b z)

theorem branch_conjugacy (b : Bool) (x : ℚ) :
    normalBranch b (2 * x + 1) = 2 * branch b x + 1 := by
  cases b <;> norm_num [normalBranch, branch, letterMultiplier, letterOffset] <;> ring

theorem word_conjugacy (u : Word) (x : ℚ) :
    normalEval u (2 * x + 1) = 2 * affineEval u x + 1 := by
  induction u generalizing x with
  | nil => rfl
  | cons b v ih =>
      change normalEval v (normalBranch b (2 * x + 1)) = _
      rw [branch_conjugacy, ih]
      rfl

theorem normalEval_scaled (u : Word) (z : ℚ) :
    (wordP u : ℚ) * normalEval u z = (wordQ u : ℚ) * z + wordS u := by
  induction u generalizing z with
  | nil => simp [normalEval]
  | cons b v ih =>
      have hv := ih (normalBranch b z)
      simp only [normalEval, wordP_cons, wordQ_cons, wordS_cons, Int.cast_mul,
        Int.cast_add, Int.cast_ofNat]
      dsimp [normalBranch] at hv ⊢
      linear_combination 2 * hv

theorem normalEval_eq (u : Word) (z : ℚ) :
    normalEval u z = ((wordQ u : ℚ) * z + wordS u) / wordP u := by
  apply (eq_div_iff (by exact_mod_cast (wordP_pos u).ne')).2
  simpa [mul_comm] using normalEval_scaled u z

theorem normal_fixed_iff (u : Word) (z : ℚ) :
    normalEval u z = z ↔ (wordD u : ℚ) * z = wordS u := by
  have hp : (wordP u : ℚ) ≠ 0 := by exact_mod_cast (wordP_pos u).ne'
  have hs := normalEval_scaled u z
  constructor
  · intro h
    rw [h] at hs
    push_cast [wordD]
    linear_combination hs
  · intro h
    have hz : (wordP u : ℚ) * (normalEval u z - z) = 0 := by
      push_cast [wordD] at h
      linear_combination hs - h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp)

/-- The actual integer shortcut; no rational branch label is selected for free. -/
def shortcut (n : ℤ) : ℤ := DReflection.U 3 1 n

def normalShortcut (z : ℤ) : ℤ := if z % 4 = 1 then (z + 1) / 2 else (3 * z + 1) / 2

theorem shortcut_conjugacy (n : ℤ) :
    normalShortcut (2 * n + 1) = 2 * shortcut n + 1 := by
  by_cases hn : Even n
  · have hm : (2 * n + 1) % 4 = 1 := by obtain ⟨k, hk⟩ := hn; omega
    have h := DReflection.two_mul_U_of_even (a := 3) (d := 1) hn
    rw [normalShortcut, if_pos hm]
    dsimp [shortcut]
    omega
  · have hm : (2 * n + 1) % 4 ≠ 1 := by
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hn
      omega
    have h := DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
      (by norm_num) (by norm_num) hn
    rw [normalShortcut, if_neg hm]
    dsimp [shortcut]
    omega

/-- Exact actual parity admissibility of a chronological word. -/
def Admissible : Word → ℤ → Prop
  | [], _ => True
  | b :: v, n => decide (Odd n) = b ∧ Admissible v (shortcut n)

/-- The recursive admissibility predicate is exactly the actual parity itinerary. -/
theorem admissible_iff_actualWord (u : Word) (n : ℤ) :
    Admissible u n ↔ DReflection.word 3 1 n u.length = u := by
  induction u generalizing n with
  | nil => simp [Admissible]
  | cons b v ih =>
      simp only [Admissible, List.length_cons, DReflection.word_succ, List.cons.injEq]
      rw [ih]
      rfl

private theorem shortcut_branch (b : Bool) (n : ℤ) (hb : decide (Odd n) = b) :
    2 * shortcut n = letterMultiplier b * n + letterOffset b := by
  cases b
  · have hn : Even n := by
      by_contra hn
      exact (of_decide_eq_false hb) (Int.not_even_iff_odd.mp hn)
    simpa [shortcut, letterMultiplier, letterOffset] using
      (DReflection.two_mul_U_of_even (a := 3) (d := 1) hn)
  · have hn : Odd n := of_decide_eq_true hb
    have hne : ¬ Even n := by simpa [Int.not_even_iff_odd] using hn
    simpa [shortcut, letterMultiplier, letterOffset] using
      (DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
        (by norm_num) (by norm_num) hne)

private theorem step_linear_form (b : Bool) (v : Word) (n : ℤ)
    (hb : decide (Odd n) = b) :
    wordQ (b :: v) * n + wordC (b :: v) =
      2 * (wordQ v * shortcut n + wordC v) := by
  have hs := shortcut_branch b n hb
  rw [wordQ_cons, wordC_cons]
  linear_combination -wordQ v * hs

theorem integer_affine (u : Word) (n : ℤ) (h : Admissible u n) :
    wordP u * (shortcut^[u.length]) n = wordQ u * n + wordC u := by
  induction u generalizing n with
  | nil => simp [wordP, wordQ, wordC, oddCount, FirstReturn.ones]
  | cons b v ih =>
      obtain ⟨hb, hv⟩ := h
      have hi := ih (shortcut n) hv
      rw [wordP_cons, List.length_cons, Function.iterate_succ_apply]
      rw [step_linear_form b v n hb]
      linear_combination 2 * hi

/-- Integer cylinder congruence, including negative seeds. -/
theorem admissible_iff_dvd (u : Word) (n : ℤ) :
    Admissible u n ↔ wordP u ∣ wordQ u * n + wordC u := by
  constructor
  · intro h
    exact ⟨(shortcut^[u.length]) n, (integer_affine u n h).symm⟩
  · intro h
    induction u generalizing n with
    | nil => trivial
    | cons b v ih =>
        have htwo : (2 : ℤ) ∣ wordQ (b :: v) * n + wordC (b :: v) :=
          dvd_trans ⟨wordP v, wordP_cons b v⟩ h
        have hm := Int.dvd_iff_emod_eq_zero.mp htwo
        have hq := Int.odd_iff.mp (wordQ_odd v)
        have hb : decide (Odd n) = b := by
          cases b
          · apply decide_eq_false
            rw [Int.odd_iff]
            simp [wordQ_cons, wordC_cons, letterMultiplier, letterOffset,
              Int.add_emod, Int.mul_emod, hq] at hm
            omega
          · apply decide_eq_true
            rw [Int.odd_iff]
            simp [wordQ_cons, wordC_cons, letterMultiplier, letterOffset,
              Int.add_emod, Int.mul_emod, hq] at hm
            omega
        refine ⟨hb, ih (shortcut n) ?_⟩
        obtain ⟨k, hk⟩ := h
        refine ⟨k, ?_⟩
        rw [step_linear_form b v n hb, wordP_cons] at hk
        apply mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num)
        simpa [mul_assoc] using hk

def ClosedWord (u : Word) (n : ℤ) : Prop :=
  Admissible u n ∧ (shortcut^[u.length]) n = n

/-- This is closure of the actual integer orbit with its actual parity word. -/
theorem closedWord_iff (u : Word) (n : ℤ) :
    ClosedWord u n ↔ wordD u * n = wordC u := by
  constructor
  · rintro ⟨ha, hc⟩
    have h := integer_affine u n ha
    rw [hc] at h
    dsimp [wordD]
    linear_combination h
  · intro h
    have ha : Admissible u n := by
      apply (admissible_iff_dvd u n).2
      refine ⟨n, ?_⟩
      dsimp [wordD] at h
      linear_combination -h
    refine ⟨ha, ?_⟩
    have hi := integer_affine u n ha
    have hp := (wordP_pos u).ne'
    apply mul_left_cancel₀ (a := wordP u) hp
    dsimp [wordD] at h
    linear_combination hi - h

theorem exists_closedWord_iff (u : Word) :
    (∃ n : ℤ, ClosedWord u n) ↔ wordD u ∣ wordC u := by
  simp only [closedWord_iff, dvd_def]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, hn.symm⟩

/-- The staircase divisibility criterion is derived, not used as a cycle definition. -/
theorem D_dvd_S_iff_C (u : Word) (hu : u ≠ []) :
    wordD u ∣ wordS u ↔ wordD u ∣ wordC u := by
  have ho := wordD_odd u hu
  obtain ⟨k, hk⟩ := ho
  rw [wordS_eq_two_C_add_D]
  constructor
  · intro h
    have htwo : wordD u ∣ 2 * wordC u := by
      obtain ⟨m, hm⟩ := h
      refine ⟨m - 1, ?_⟩
      linear_combination hm
    obtain ⟨m, hm⟩ := htwo
    refine ⟨m * (k + 1) - wordC u, ?_⟩
    have hk' : wordD u = 2 * k + 1 := by omega
    calc
      wordC u = (k + 1) * (2 * wordC u) - (2 * k + 1) * wordC u := by ring
      _ = wordD u * (m * (k + 1) - wordC u) := by rw [hm, ← hk']; ring
  · intro h
    exact dvd_add (dvd_mul_of_dvd_right h 2) (dvd_refl _)

/-- The integer zero fibre selects the actual shortcut; no branch is chosen over Q. -/
theorem integer_incidence_zero_iff (n m : ℤ) :
    (2 * m - n) * (2 * m - 3 * n - 1) = 0 ↔ m = shortcut n := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with he | ho
    · have hn : Even n := ⟨m, by omega⟩
      have hs := DReflection.two_mul_U_of_even (a := 3) (d := 1) hn
      dsimp [shortcut]
      omega
    · have hn : ¬ Even n := by
        intro hn
        obtain ⟨k, hk⟩ := hn
        omega
      have hs := DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
        (by norm_num) (by norm_num) hn
      dsimp [shortcut]
      omega
  · rintro rfl
    by_cases hn : Even n
    · have hs := DReflection.two_mul_U_of_even (a := 3) (d := 1) hn
      apply mul_eq_zero.mpr
      left
      dsimp [shortcut]
      omega
    · have hs := DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
        (by norm_num) (by norm_num) hn
      apply mul_eq_zero.mpr
      right
      dsimp [shortcut]
      omega

theorem C_zero_of_no_odd (u : Word) (h : oddCount u = 0) : wordC u = 0 := by
  induction u with
  | nil => rfl
  | cons b v ih =>
      cases b
      · have hv : oddCount v = 0 := by simpa [oddCount, FirstReturn.ones] using h
        simp [wordC, ih hv]
      · simp [oddCount, FirstReturn.ones] at h

/-- Positive closed nonempty words have positive signed denominator and an odd letter. -/
theorem positive_closed_conditions (u : Word) (hu : u ≠ []) (n : ℤ)
    (hn : 0 < n) (hc : ClosedWord u n) : 0 < wordD u ∧ 1 ≤ oddCount u := by
  have he := (closedWord_iff u n).mp hc
  have hd := wordD_ne_zero u hu
  have hC := wordC_nonneg u
  have hdpos : 0 < wordD u := by
    by_contra hpos
    have hdneg : wordD u < 0 := by omega
    have hprod : wordD u * n < 0 := mul_neg_of_neg_of_pos hdneg hn
    rw [he] at hprod
    omega
  refine ⟨hdpos, ?_⟩
  have hcpos : 0 < wordC u := by rw [← he]; exact mul_pos hdpos hn
  have hcount : oddCount u ≠ 0 := by
    intro hz
    rw [C_zero_of_no_odd u hz] at hcpos
    omega
  omega

theorem empty_closed (n : ℤ) : ClosedWord [] n := by simp [closedWord_iff]

theorem C_all_even (k : ℕ) : wordC (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wordC, ih]

theorem all_even_closed_zero (k : ℕ) : ClosedWord (List.replicate k false) 0 := by
  rw [closedWord_iff, C_all_even]
  ring

/-- Actual closed integer words can repeat a smaller period. -/
theorem repeated_trivial_controls :
    ClosedWord [true, false, true, false] 1 ∧
      ClosedWord [false, true, false, true] 2 ∧
      wordD [true, false, true, false] = 7 ∧
      wordS [true, false, true, false] = 21 ∧
      wordS [false, true, false, true] = 35 := by
  norm_num [closedWord_iff, wordD, wordP, wordQ, wordC, wordS,
    oddCount, FirstReturn.ones]

end Collatz.SeamAffineWord
