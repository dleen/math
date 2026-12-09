import Mathlib

/-!
# The d-reflection: the mirror on parity words and the exact popcount defect

Fix an odd multiplier `a` and an odd offset `d` and let
`U_{a,d}(x) = (a * x + d) / 2` on odd states and `x / 2` on even ones, as a map
on `ℤ`.  Both branches are exact divisions once `a` and `d` are odd, and
`mirror_needs_odd_multiplier` / `mirror_needs_odd_offset` kernel-check that both
oddness hypotheses are load-bearing.  `word a d x L` is the chronological parity
word of `x` for `L` steps, read left to right in time, in the cons order and
`0`-indexing of `Collatz.FirstReturn.parityWord`.

Two independent halves, composed at the end.

**The mirror (over `ℤ`).**

* `U_neg` : `U_{a,-d}(-x) = -U_{a,d}(x)` — negating the state negates the
  offset.  This is the state-level form of the symmetry that `aec9d116` states
  as prose and that `Collatz.CycleSign.mirror` proves on cycle *data*; here it
  is proved on the map itself, for arbitrary states, with no cycle in sight.
* `word_neg` : `x` and `-x` carry the *same* parity word, one under `d` and one
  under `-d`.
* `word_congr` : the length-`L` word depends only on the state modulo `2 ^ L`.
* `word_reflect` : combining the two, `word_{a,-d}(2 ^ L - x, L) = word_{a,d}(x, L)`
  for every `x : ℤ`, unconditionally.  This is the word-level content of
  `ρ_-(w) ≡ -ρ_+(w) (mod 2 ^ L)`; the passage to the realizer maps `ρ_±`
  themselves needs the Terras bijection, which is cited prior art and is **not**
  formalized here.

**The popcount identities (over `ℕ`).**  `s2 n = (Nat.digits 2 n).sum`, the same
digit-sum object as the sibling Kummer carry-doubling module of this wave.

* `s2_succ_add_padicValNat` : `s₂(y+1) + v₂(y+1) = s₂(y) + 1`, i.e.
  `popcount(x-1) = popcount(x) - 1 + v₂(x)`, by strong induction on the binary
  expansion.
* `s2_add_compl` : `x + y + 1 = 2 ^ L` implies `s₂(x) + s₂(y) = L`.
* `s2_reflect` : **the exact popcount reflection.**  For `0 < x` and
  `x + y = 2 ^ L`, `s₂(x) + s₂(y) + v₂(x) = L + 1`.
* `s2_reflect_odd` : the defect-free case `s₂(x) + s₂(y) = L + 1` for odd `x`.
* `s2_reflect_at_zero` / `s2_reflect_fails_at_zero` : `x = 0` is genuinely
  excluded, not a boundary convenience.

**Composed.**  `reflect_word_and_popcount` gives both halves at once, and
`dominant_reflect` gives the defect-free form on a ballot-dominant word, using
`odd_of_dominant_word` (dominance at the prefix `j = 1` forces an odd seed —
a deduction, not a census fact).

**Scope.**  Nothing here excludes any cycle, asserts anything about any orbit's
fate, or proves anything about the Collatz conjecture.  `word_reflect_five`
records that the identical statement holds at `a = 5`: the reflection has no
`3`-adic content and cannot separate `3x + 1` from `5x + 1`.  The popcount
identity is a statement about the **residue** `2 ^ L - x`, never about the
`2`-adic digit sum of a negative integer, which is infinite (`072f7021`).
-/

namespace Collatz

namespace DReflection

/-! ## The offset-parameterized shortcut map on the integers -/

/-- `U a d x` is the shortcut map `x ↦ (a * x + d) / 2` at an odd state and
`x ↦ x / 2` at an even one, on `ℤ`.  The multiplier `a` and the offset `d` are
parameters; `a = 3`, `d = 1` is the Collatz shortcut map. -/
def U (a d x : ℤ) : ℤ := if Even x then x / 2 else (a * x + d) / 2

theorem U_of_even {a d x : ℤ} (hx : Even x) : U a d x = x / 2 := ite_eq_left hx

theorem U_of_not_even {a d x : ℤ} (hx : ¬ Even x) : U a d x = (a * x + d) / 2 := ite_eq_right hx

theorem two_mul_U_of_even {a d x : ℤ} (hx : Even x) : 2 * U a d x = x := by
  rw [U_of_even hx]
  obtain ⟨k, hk⟩ := hx
  have hx2 : x = 2 * k := by omega
  rw [hx2, Int.mul_ediv_cancel_left k (by norm_num)]

theorem two_mul_U_of_not_even {a d x : ℤ} (ha : Odd a) (hd : Odd d) (hx : ¬ Even x) :
    2 * U a d x = a * x + d := by
  rw [U_of_not_even hx]
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hx
  have hsplit : a * x + d = 2 * (2 * i * k + i + k + j + 1) := by subst hi hj hk; ring
  rw [hsplit, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem even_zero_int : Even (0 : ℤ) := ⟨0, by norm_num⟩

theorem U_zero (a d : ℤ) : U a d 0 = 0 := by
  rw [U_of_even even_zero_int]; rfl

/-! ## The mirror `U_{a,-d}(-x) = -U_{a,d}(x)` -/

/-- **The state-level mirror.**  Negating the state negates the offset: the two
maps `U_{a,d}` and `U_{a,-d}` are conjugate by `x ↦ -x`.  This is the
`d`-parameterized sign symmetry, holding for every odd multiplier `a`. -/
theorem U_neg {a d : ℤ} (ha : Odd a) (hd : Odd d) (x : ℤ) :
    U a (-d) (-x) = - U a d x := by
  refine mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num) ?_
  rcases em (Even x) with hx | hx
  · have hnx : Even (-x) := hx.neg
    have h1 : 2 * U a (-d) (-x) = -x := two_mul_U_of_even hnx
    have h2 : 2 * U a d x = x := two_mul_U_of_even hx
    linarith
  · have hnx : ¬ Even (-x) := by simpa using hx
    have h1 : 2 * U a (-d) (-x) = a * (-x) + -d := two_mul_U_of_not_even ha hd.neg hnx
    have h2 : 2 * U a d x = a * x + d := two_mul_U_of_not_even ha hd hx
    linarith

/-! ## Chronological parity words -/

/-- `word a d x L` is the chronological parity word of `x` for `L` steps of
`U_{a,d}`, read left to right in time: entry `j` is `true` exactly when the
`j`-th state is odd.  The convention matches `Collatz.FirstReturn.parityWord`
(cons order, `0`-indexed, `w₀` is the parity of the seed). -/
def word (a d : ℤ) : ℤ → ℕ → List Bool
  | _, 0 => []
  | x, L + 1 => decide (Odd x) :: word a d (U a d x) L

@[simp] theorem word_zero_len (a d x : ℤ) : word a d x 0 = [] := rfl

theorem word_succ (a d x : ℤ) (L : ℕ) :
    word a d x (L + 1) = decide (Odd x) :: word a d (U a d x) L := rfl

@[simp] theorem word_length (a d x : ℤ) (L : ℕ) : (word a d x L).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => rw [word_succ, List.length_cons, ih]

theorem word_at_zero (a d : ℤ) (L : ℕ) : word a d 0 L = List.replicate L false := by
  induction L with
  | zero => rfl
  | succ L ih =>
      rw [word_succ, U_zero, ih, List.replicate_succ]
      simp

/-- **The word-level mirror.**  `x` and `-x` have the *same* parity word, one
under offset `d` and one under offset `-d`. -/
theorem word_neg {a d : ℤ} (ha : Odd a) (hd : Odd d) (x : ℤ) (L : ℕ) :
    word a (-d) (-x) L = word a d x L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih =>
      rw [word_succ, word_succ, U_neg ha hd x]
      congr 1
      · simp [odd_neg]
      · exact ih (U a d x)

/-- The length-`L` word depends only on the state modulo `2 ^ L`. -/
theorem word_congr {a d : ℤ} (ha : Odd a) (hd : Odd d) (L : ℕ) {x y : ℤ}
    (h : (2 : ℤ) ^ L ∣ x - y) : word a d x L = word a d y L := by
  induction L generalizing x y with
  | zero => rfl
  | succ L ih =>
      obtain ⟨k, hk⟩ := h
      have hev : Even (x - y) := ⟨2 ^ L * k, by rw [hk]; ring⟩
      have hpar : Even x ↔ Even y := by
        rcases Int.even_sub.mp hev with h'; exact h'
      rw [word_succ, word_succ]
      congr 1
      · by_cases hx : Even x
        · have hy : Even y := hpar.mp hx
          rw [decide_eq_decide]
          constructor
          · intro hox; exact absurd hx (Int.not_even_iff_odd.mpr hox)
          · intro hoy; exact absurd hy (Int.not_even_iff_odd.mpr hoy)
        · have hy : ¬ Even y := fun hy => hx (hpar.mpr hy)
          rw [decide_eq_decide]
          exact ⟨fun _ => Int.not_even_iff_odd.mp hy, fun _ => Int.not_even_iff_odd.mp hx⟩
      · refine ih ?_
        by_cases hx : Even x
        · have hy : Even y := hpar.mp hx
          refine ⟨k, ?_⟩
          have h1 : 2 * U a d x = x := two_mul_U_of_even hx
          have h2 : 2 * U a d y = y := two_mul_U_of_even hy
          have : (2 : ℤ) * (U a d x - U a d y) = 2 * (2 ^ L * k) := by
            rw [pow_succ] at hk; linarith [hk]
          linarith [this]
        · have hy : ¬ Even y := fun hy => hx (hpar.mpr hy)
          refine ⟨a * k, ?_⟩
          have h1 : 2 * U a d x = a * x + d := two_mul_U_of_not_even ha hd hx
          have h2 : 2 * U a d y = a * y + d := two_mul_U_of_not_even ha hd hy
          have : (2 : ℤ) * (U a d x - U a d y) = 2 * (2 ^ L * (a * k)) := by
            rw [pow_succ] at hk
            have : a * (x - y) = a * (2 ^ L * 2 * k) := by rw [hk]
            nlinarith [this]
          linarith [this]

/-- **The d-reflection at word level.**  The residue `2 ^ L - x` has, under
offset `-d`, exactly the word that `x` has under offset `d`.  Unconditional in
`x : ℤ`: no range restriction, no bijection, no cycle, no positivity. -/
theorem word_reflect {a d : ℤ} (ha : Odd a) (hd : Odd d) (L : ℕ) (x : ℤ) :
    word a (-d) (2 ^ L - x) L = word a d x L := by
  rw [← word_neg ha hd x L]
  exact word_congr ha hd.neg L ⟨1, by ring⟩

/-! ## The binary digit sum and the popcount reflection -/

/-- The base-2 digit sum `s₂`.  Definitionally the same object as the `s₂` of
the sibling Kummer carry-doubling module of this wave. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

@[simp] theorem s2_zero : s2 0 = 0 := rfl

@[simp] theorem s2_one : s2 1 = 1 := rfl

theorem s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [s2, hn]
  have h : Nat.digits 2 (2 * n) = 2 * n % 2 :: Nat.digits 2 (2 * n / 2) :=
    Nat.digits_def' (by norm_num) (by omega)
  have hmod : 2 * n % 2 = 0 := by omega
  have hdiv : 2 * n / 2 = n := by omega
  simp only [s2, h, hmod, hdiv, List.sum_cons]
  omega

theorem s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 := by
  have h : Nat.digits 2 (2 * n + 1) = (2 * n + 1) % 2 :: Nat.digits 2 ((2 * n + 1) / 2) :=
    Nat.digits_def' (by norm_num) (by omega)
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [s2, h, hmod, hdiv, List.sum_cons]
  omega

theorem s2_two_pow (L : ℕ) : s2 (2 ^ L) = 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [pow_succ, mul_comm, s2_two_mul, ih]

/-- **The predecessor identity** `s₂(y+1) + v₂(y+1) = s₂(y) + 1`, equivalently
`popcount(x-1) = popcount(x) - 1 + v₂(x)` for `x > 0`.  Stated additively so
that no truncated subtraction appears.  The same identity is proved from
Legendre's formula by the sibling carry-doubling unit of this wave; the proof
here is an independent strong induction on the binary expansion. -/
theorem s2_succ_add_padicValNat (y : ℕ) :
    s2 (y + 1) + padicValNat 2 (y + 1) = s2 y + 1 := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.even_or_odd y with hy | hy
    · obtain ⟨m, hm⟩ := hy
      have hy2 : y = 2 * m := by omega
      subst hy2
      have hodd : ¬ (2 ∣ 2 * m + 1) := by omega
      rw [s2_two_mul_add_one, s2_two_mul, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hodd]
    · obtain ⟨m, hm⟩ := hy
      subst hm
      have hstep : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      have hv : padicValNat 2 (2 * (m + 1)) = 1 + padicValNat 2 (m + 1) := by
        rw [Nat.padicValNat_def, Nat.padicValNat_def,
          Nat.multiplicity_mul (by norm_num) (by omega),
          Nat.multiplicity_self (by norm_num)]
      have hih := ih m (by omega)
      rw [hstep, s2_two_mul, hv, s2_two_mul_add_one]
      omega

/-- **The complement identity.**  If `x + y + 1 = 2 ^ L` then `y` is the
bitwise complement of `x` in `L` bits, so the two digit sums add to `L`. -/
theorem s2_add_compl (L x y : ℕ) (h : x + y + 1 = 2 ^ L) : s2 x + s2 y = L := by
  induction L generalizing x y with
  | zero =>
      simp only [pow_zero] at h
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; simp
  | succ L ih =>
      obtain ⟨a, p, hp, hx⟩ : ∃ a p, p < 2 ∧ x = 2 * a + p :=
        ⟨x / 2, x % 2, Nat.mod_lt _ (by norm_num), by omega⟩
      obtain ⟨b, q, hq, hy⟩ : ∃ b q, q < 2 ∧ y = 2 * b + q :=
        ⟨y / 2, y % 2, Nat.mod_lt _ (by norm_num), by omega⟩
      subst hx; subst hy
      have hpow : (2 : ℕ) ^ (L + 1) = 2 * 2 ^ L := by ring
      rw [hpow] at h
      have hab : a + b + 1 = 2 ^ L := by omega
      have hkey := ih a b hab
      rcases (by omega : p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0) with ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
      · subst hp0; subst hq1
        rw [show 2 * a + 0 = 2 * a from by omega, s2_two_mul, s2_two_mul_add_one]
        omega
      · subst hp1; subst hq0
        rw [show 2 * b + 0 = 2 * b from by omega, s2_two_mul, s2_two_mul_add_one]
        omega

/-- **The exact popcount reflection.**  For `0 < x` and `x + y = 2 ^ L`
(so `y = 2 ^ L - x`),
`popcount(2 ^ L - x) = L + 1 - popcount(x) - v₂(x)`,
stated additively.  Pure binary arithmetic: no map, no multiplier, no offset.
The hypothesis `0 < x` is necessary — see `s2_reflect_fails_at_zero`. -/
theorem s2_reflect {L x y : ℕ} (hx : 0 < x) (h : x + y = 2 ^ L) :
    s2 x + s2 y + padicValNat 2 x = L + 1 := by
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  have h1 : s2 x' + s2 y = L := s2_add_compl L x' y (by omega)
  have h2 := s2_succ_add_padicValNat x'
  omega

/-- **The odd case.**  When `x` is odd the `v₂` defect vanishes:
`popcount(2 ^ L - x) = L + 1 - popcount(x)`. -/
theorem s2_reflect_odd {L x y : ℕ} (hx : Odd x) (h : x + y = 2 ^ L) :
    s2 x + s2 y = L + 1 := by
  obtain ⟨m, hm⟩ := hx
  have hv : padicValNat 2 x = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd (by omega)
  have := s2_reflect (L := L) (x := x) (y := y) (by omega) h
  omega

/-- **The all-zero word is genuinely excluded.**  Its realizer is `0` under
both signs of the offset, and the reflection identity fails there: Mathlib's
junk convention gives `v₂(0) = 0`, so the left side is `1`, not `L + 1`. -/
theorem s2_reflect_at_zero (L : ℕ) :
    s2 0 + s2 (2 ^ L) + padicValNat 2 0 = 1 := by
  simp [s2_two_pow, Nat.padicValNat_def]

theorem s2_reflect_fails_at_zero {L : ℕ} (hL : 0 < L) :
    s2 0 + s2 (2 ^ L) + padicValNat 2 0 ≠ L + 1 := by
  rw [s2_reflect_at_zero]; omega

/-! ## Ballot dominance and the defect-free case -/

/-- `onesTake w j` counts the odd letters among the first `j` letters of `w`. -/
def onesTake (w : List Bool) (j : ℕ) : ℕ := (w.take j).count true

/-- Ballot dominance of a chronological word: every nonempty prefix satisfies
`2 ^ j < 3 ^ (odd letters in the prefix)`.  This is the `dominant_word`
predicate of the proof-basket script and the predicate of the corpus
`κ(L)`-census. -/
def Dominant (w : List Bool) : Prop :=
  ∀ j, 1 ≤ j → j ≤ w.length → 2 ^ j < 3 ^ onesTake w j

/-- **Dominance forces an odd seed.**  A ballot-dominant word begins with an odd
letter, because the prefix `j = 1` demands `2 < 3 ^ (onesTake w 1)`.  This is a
one-line deduction, not a census fact. -/
theorem odd_of_dominant_word {a d x : ℤ} {L : ℕ}
    (hw : Dominant (word a d x (L + 1))) : Odd x := by
  have h1 := hw 1 (by omega) (by rw [word_length]; omega)
  have hot : onesTake (word a d x (L + 1)) 1 = if Odd x then 1 else 0 := by
    rw [word_succ]
    by_cases hx : Odd x <;> simp [onesTake, hx]
  rw [hot] at h1
  by_contra hx
  norm_num [hx] at h1

/-! ## The two halves composed -/

/-- **The d-reflection with its exact popcount defect.**  Let `0 < x` and
`x + y = 2 ^ L`.  Then `y` carries, under the opposite offset, exactly the word
that `x` carries under `d`, and
`popcount(y) = L + 1 - popcount(x) - v₂(x)`.
The word half is `word_reflect`; the popcount half is `s2_reflect`.  Neither
half mentions cycles, and neither is a cycle premise. -/
theorem reflect_word_and_popcount {a d : ℤ} (ha : Odd a) (hd : Odd d) {L x y : ℕ}
    (hx : 0 < x) (h : x + y = 2 ^ L) :
    word a (-d) (y : ℤ) L = word a d (x : ℤ) L
      ∧ s2 x + s2 y + padicValNat 2 x = L + 1 := by
  refine ⟨?_, s2_reflect hx h⟩
  have hy : ((y : ℤ)) = 2 ^ L - (x : ℤ) := by
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at hc
    omega
  rw [hy]
  exact word_reflect ha hd L (x : ℤ)

/-- **The defect-free form on a dominant word** — RD-10 W5's popcount statement.
A ballot-dominant word has an odd realizer, so `v₂ = 0` and
`popcount(y) = L + 1 - popcount(x)` exactly. -/
theorem dominant_reflect {a d : ℤ} (ha : Odd a) (hd : Odd d) {L x y : ℕ}
    (hw : Dominant (word a d (x : ℤ) (L + 1))) (h : x + y = 2 ^ (L + 1)) :
    word a (-d) (y : ℤ) (L + 1) = word a d (x : ℤ) (L + 1)
      ∧ s2 x + s2 y = (L + 1) + 1 := by
  have hox : Odd ((x : ℤ)) := odd_of_dominant_word hw
  have hoxn : Odd x := by exact_mod_cast hox
  refine ⟨?_, s2_reflect_odd hoxn h⟩
  have hy : ((y : ℤ)) = 2 ^ (L + 1) - (x : ℤ) := by
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at hc
    omega
  rw [hy]
  exact word_reflect ha hd (L + 1) (x : ℤ)

/-! ## Controls -/

/-- The reflection at the multiplier `5`.  The statement is the same one: the
mirror is pure sign symmetry and the popcount identity is pure binary
arithmetic, so **the d-reflection cannot separate `3x + 1` from `5x + 1`**. -/
theorem word_reflect_five {d : ℤ} (hd : Odd d) (L : ℕ) (x : ℤ) :
    word 5 (-d) (2 ^ L - x) L = word 5 d x L :=
  word_reflect (by decide) hd L x

/-- `Odd a` is load-bearing: at the even multiplier `2` the halving is inexact
and the state-level mirror fails at `x = 1`. -/
theorem mirror_needs_odd_multiplier : U 2 (-1) (-1) ≠ - U 2 1 1 := by decide

/-- `Odd d` is load-bearing: at the even offset `2` the state-level mirror fails
at `x = 1`. -/
theorem mirror_needs_odd_offset : U 3 (-2) (-1) ≠ - U 3 2 1 := by decide

/-- Control, `3x - 1` cycle minimum `1`.  `1` is a fixed point of `U_{3,-1}`,
its mirror `-1` is a fixed point of `U_{3,1}`, and at `L = 6` the mirror
residue is `2 ^ 6 - 1 = 63`. -/
theorem control_one :
    U 3 (-1) 1 = 1 ∧ U 3 1 (-1) = -1
      ∧ word 3 (-1) 1 6 = word 3 1 63 6
      ∧ s2 1 = 1 ∧ s2 63 = 6 ∧ s2 1 + s2 63 = 6 + 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Control, `3x - 1` cycle minimum `5` (cycle `5 → 7 → 10 → 5`).  At `L = 6`
the mirror residue is `2 ^ 6 - 5 = 59`. -/
theorem control_five :
    word 3 (-1) 5 6 = word 3 1 59 6
      ∧ s2 5 = 2 ∧ s2 59 = 5 ∧ s2 5 + s2 59 = 6 + 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Control, `3x - 1` cycle minimum `17` (period `11`).  At `L = 6` the mirror
residue is `2 ^ 6 - 17 = 47`. -/
theorem control_seventeen :
    word 3 (-1) 17 6 = word 3 1 47 6
      ∧ s2 17 = 2 ∧ s2 47 = 5 ∧ s2 17 + s2 47 = 6 + 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Control, the `v₂` defect is real.  At `L = 6`, `x = 12` has `v₂(12) = 2`
and the defect-free form is false: `s₂(12) + s₂(52) = 5 ≠ 7`. -/
theorem control_v2_defect :
    s2 12 + s2 52 + padicValNat 2 12 = 6 + 1
      ∧ s2 12 + s2 52 ≠ 6 + 1
      ∧ padicValNat 2 12 = 2 := by
  have h := s2_reflect (L := 6) (x := 12) (y := 52) (by norm_num) (by norm_num)
  have h1 : s2 12 = 2 := by decide
  have h2 : s2 52 = 3 := by decide
  exact ⟨h, by omega, by omega⟩

end DReflection

end Collatz
