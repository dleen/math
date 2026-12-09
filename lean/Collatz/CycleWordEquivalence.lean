import Collatz.DReflection
import Collatz.FirstReturn
import Collatz.CycleSign

/-!
# Periodic points of `U_{a,d}` are exactly the integer solutions of the cycle equation

Fix an odd multiplier `a` and an odd offset `d`, and let
`U_{a,d}(x) = (a * x + d) / 2` on odd `x` and `x / 2` on even `x`, on `ℤ`
(`Collatz.DReflection.U`).  A chronological parity word is a `List Bool`, read
left to right in time, `true` at an odd step, in the cons order and
`0`-indexing of `Collatz.FirstReturn.parityWord` and `Collatz.DReflection.word`.
For a word `w` of length `K` with `R = ones w` odd letters put

* `cw a w = ∑_{i ≤ R} a ^ (R - i) * 2 ^ (d_i)` — the affine constant of `w`
  (`d_1 < … < d_R` the positions of its odd letters), defined by the prepend
  recursion `cw a (true :: v) = a ^ ones v + 2 * cw a v`,
  `cw a (false :: v) = 2 * cw a v`; and
* `Follows a d w x` — the first `K` parities of `x` under `U_{a,d}` are `w`.

The chain proved here (all for odd `a`, odd `d`, every `x : ℤ`, every word):

* `affine` : on the cylinder of `w`, `2 ^ K * U^K x = a ^ R * x + d * cw a w`.
* `follows_of_dvd` and `follows_iff_dvd` : the cylinder of `w` is
  *exactly* the residue class `2 ^ K ∣ a ^ R * x + d * cw a w`, both directions.
* `follows_and_periodic_of_hit` : **an exact hit is a cycle.**  If
  `m * (2 ^ K - a ^ R) = d * cw a w` then the orbit of `m` under `U_{a,d}`
  follows `w` and returns to `m` after `K` steps.  No anchoring, positivity, or
  sign hypothesis is needed.
* `hit_of_follows_periodic`, `hit_of_periodic` : the converse — a periodic
  point satisfies the cycle equation for its own parity word.
* `hit_iff` : the two-way statement, `m * (2 ^ K - a ^ R) = d * cw a w`
  *iff* `m` is `K`-periodic with parity word `w`.
* `pos_iff_of_hit` : with `cw a w > 0`, the solution is positive iff
  `2 ^ K - a ^ R` and `d` have the same sign.
* `isCycle_of_periodic` : the orbit of a periodic point is cycle data in the
  sense of `Collatz.CycleSign.IsCycle`, so `Collatz.CycleSign.cycle_equation`
  applies to it.
* `cw_three` : at `a = 3` the constant is `Collatz.FirstReturn.cocycle`;
  `cw_append` is the general cocycle law, `cw_append_singleton` is the Horner
  (positional) recursion, and
  `cw_eq_cycleSign` identifies `cw` with `Collatz.CycleSign.cocycle` on the
  function-word presentation of the same list.
* Controls: the trivial `3x + 1` cycle `{1, 2}`, the `3x - 1` cycles
  `{5, 7, 10}` and the period-`11` cycle of `17`, and the `5x + 1` cycles
  `{1, 3, 8, 4, 2}` and the period-`7` cycle of `13`, each as an explicit hit
  and an explicit return, by `decide`.

This is the "Lemma 1 (exact hits are cycles)" of the near-miss census
preregistration, at the generality the census uses (`a ∈ {3, 5}`, both signs
of `d`), proved on the map itself rather than on cycle data.  Nothing here
excludes any cycle or proves anything about the Collatz conjecture: it is the
dictionary between cycles and integer solutions of the cycle equation.

No `sorry`, no new axiom, no `native_decide`.
-/

namespace Collatz

namespace CycleWordEquivalence

open DReflection (U word word_succ word_length two_mul_U_of_even two_mul_U_of_not_even)
open FirstReturn (ones)

/-! ## The affine constant of a parity word with a general multiplier -/

/-- `cw a w` is the affine constant `C_w` of the chronological parity word `w`
with multiplier `a`: on the cylinder of `w`,
`U_{a,d}^K x = (a ^ R * x + d * cw a w) / 2 ^ K`.  Closed form
`∑_{i ≤ R} a ^ (R - i) * 2 ^ (d_i)` over the positions `d_1 < … < d_R` of the
odd letters.  At `a = 3` this is `Collatz.FirstReturn.cocycle` (`cw_three`). -/
def cw (a : ℤ) : List Bool → ℤ
  | [] => 0
  | b :: v => (if b then a ^ ones v else 0) + 2 * cw a v

@[simp] theorem cw_nil (a : ℤ) : cw a [] = 0 := rfl

@[simp] theorem cw_cons_true (a : ℤ) (v : List Bool) :
    cw a (true :: v) = a ^ ones v + 2 * cw a v := by
  simp [cw]

@[simp] theorem cw_cons_false (a : ℤ) (v : List Bool) :
    cw a (false :: v) = 2 * cw a v := by
  simp [cw]

/-- At multiplier `3` the constant is the `FirstReturn` cocycle. -/
theorem cw_three (w : List Bool) : cw 3 w = (FirstReturn.cocycle w : ℤ) := by
  induction w with
  | nil => simp
  | cons b v ih => cases b <;> simp [ih]

/-- The Horner (positional) recursion: appending an odd letter at position
`|w|` multiplies the earlier coefficients by `a` and contributes `2 ^ |w|`;
appending an even letter changes nothing. -/
theorem cw_append_singleton (a : ℤ) (w : List Bool) (b : Bool) :
    cw a (w ++ [b]) = if b then a * cw a w + 2 ^ w.length else cw a w := by
  induction w with
  | nil => cases b <;> simp
  | cons c v ih =>
      cases b with
      | true =>
          cases c <;>
            simp only [List.cons_append, cw_cons_true, cw_cons_false, ih,
              FirstReturn.ones_append, FirstReturn.ones_cons_true,
              FirstReturn.ones_nil, List.length_cons, ite_true, pow_succ] <;>
            ring
      | false =>
          cases c <;>
            simp only [List.cons_append, cw_cons_true, cw_cons_false, ih,
              FirstReturn.ones_append, FirstReturn.ones_cons_false,
              FirstReturn.ones_nil, Bool.false_eq_true, ite_false, Nat.add_zero]

/-- The general cocycle law.  Concatenating chronological words scales the
earlier affine constant by the odd-event multiplier of the suffix and the
suffix constant by the elapsed power of two. -/
theorem cw_append (a : ℤ) (u v : List Bool) :
    cw a (u ++ v) = a ^ ones v * cw a u + 2 ^ u.length * cw a v := by
  induction u with
  | nil => simp
  | cons b u ih =>
      cases b
      · simp only [List.cons_append, cw_cons_false, ih,
          List.length_cons, pow_succ]
        ring
      · simp only [List.cons_append, cw_cons_true, ih,
          FirstReturn.ones_append,
          List.length_cons, pow_add, pow_succ]
        ring

/-! ## Cylinders of `U_{a,d}` on `ℤ` -/

/-- `x` lies in the cylinder of `w`: its first `w.length` parities under
`U_{a,d}` are exactly `w`. -/
def Follows (a d : ℤ) (w : List Bool) (x : ℤ) : Prop :=
  word a d x w.length = w

theorem follows_nil (a d x : ℤ) : Follows a d [] x := rfl

theorem follows_cons_iff (a d : ℤ) (b : Bool) (v : List Bool) (x : ℤ) :
    Follows a d (b :: v) x ↔ decide (Odd x) = b ∧ Follows a d v (U a d x) := by
  simp only [Follows, List.length_cons, word_succ, List.cons.injEq]

/-- Every state lies in the cylinder of its own parity word. -/
theorem follows_word (a d x : ℤ) (K : ℕ) : Follows a d (word a d x K) x := by
  simp [Follows, word_length]

/-! ## Two parity helpers -/

theorem even_of_odd_mul_even {P x : ℤ} (hP : Odd P) (h : Even (P * x)) : Even x := by
  rcases Int.even_mul.mp h with hP' | hx
  · exact absurd hP' (Int.not_even_iff_odd.mpr hP)
  · exact hx

theorem odd_of_odd_mul_even_add {a d x P : ℤ} (hd : Odd d) (hP : Odd P)
    (h : Even (P * (a * x + d))) : Odd x := by
  have h1 : Even (a * x + d) := even_of_odd_mul_even hP h
  have h2 : Even (a * x) ↔ Even d := Int.even_add.mp h1
  have h3 : ¬ Even (a * x) := fun hax => (Int.not_even_iff_odd.mpr hd) (h2.mp hax)
  exact (Int.odd_mul.mp (Int.not_even_iff_odd.mp h3)).2

/-! ## The affine identity on a cylinder -/

/-- **The affine identity.**  On the cylinder of `w`,
`2 ^ K * U^K x = a ^ R * x + d * cw a w`. -/
theorem affine {a d : ℤ} (ha : Odd a) (hd : Odd d) (w : List Bool) (x : ℤ)
    (h : Follows a d w x) :
    2 ^ w.length * (U a d)^[w.length] x = a ^ ones w * x + d * cw a w := by
  induction w generalizing x with
  | nil => simp
  | cons b v ih =>
      rw [follows_cons_iff] at h
      obtain ⟨hb, hv⟩ := h
      have IH := ih (U a d x) hv
      rw [List.length_cons, Function.iterate_succ_apply, pow_succ]
      cases b with
      | true =>
          have hx : ¬ Even x := Int.not_even_iff_odd.mpr (of_decide_eq_true hb)
          have hs := two_mul_U_of_not_even ha hd hx
          rw [FirstReturn.ones_cons_true, cw_cons_true, pow_add, pow_one]
          linear_combination (2 : ℤ) * IH + a ^ ones v * hs
      | false =>
          have hx : Even x := Int.not_odd_iff_even.mp (of_decide_eq_false hb)
          have hs := two_mul_U_of_even (a := a) (d := d) hx
          rw [FirstReturn.ones_cons_false, cw_cons_false]
          linear_combination (2 : ℤ) * IH + a ^ ones v * hs

/-! ## The cylinder is the residue class of the cycle equation -/

/-- **Divisibility forces the parities.**  If `2 ^ K ∣ a ^ R * x + d * cw a w`
then the first `K` parities of `x` are `w`. -/
theorem follows_of_dvd {a d : ℤ} (ha : Odd a) (hd : Odd d) (w : List Bool) (x : ℤ)
    (h : (2 : ℤ) ^ w.length ∣ a ^ ones w * x + d * cw a w) : Follows a d w x := by
  induction w generalizing x with
  | nil => exact follows_nil a d x
  | cons b v ih =>
      rw [follows_cons_iff]
      have hP : Odd (a ^ ones v) := ha.pow
      have h2 : (2 : ℤ) ∣ a ^ ones (b :: v) * x + d * cw a (b :: v) :=
        dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero v.length)) h
      cases b with
      | true =>
          rw [FirstReturn.ones_cons_true, cw_cons_true] at h2 h
          have hE : Even (a ^ ones v * (a * x + d) + 2 * (d * cw a v)) := by
            have e : a ^ ones v * (a * x + d) + 2 * (d * cw a v)
                = a ^ (1 + ones v) * x + d * (a ^ ones v + 2 * cw a v) := by ring
            rw [e]
            exact even_iff_two_dvd.mpr h2
          have hE' : Even (a ^ ones v * (a * x + d)) :=
            (Int.even_add.mp hE).mpr (even_two_mul _)
          have hodd : Odd x := odd_of_odd_mul_even_add hd hP hE'
          have hs := two_mul_U_of_not_even ha hd (Int.not_even_iff_odd.mpr hodd)
          have hsplit : a ^ (1 + ones v) * x + d * (a ^ ones v + 2 * cw a v)
              = 2 * (a ^ ones v * U a d x + d * cw a v) := by
            linear_combination (-(a ^ ones v)) * hs
          have h' : (2 : ℤ) * 2 ^ v.length ∣ 2 * (a ^ ones v * U a d x + d * cw a v) := by
            rw [← hsplit, ← pow_succ']
            exact h
          exact ⟨decide_eq_true hodd, ih _ ((mul_dvd_mul_iff_left two_ne_zero).mp h')⟩
      | false =>
          rw [FirstReturn.ones_cons_false, cw_cons_false] at h2 h
          have hE : Even (a ^ ones v * x + 2 * (d * cw a v)) := by
            have e : a ^ ones v * x + 2 * (d * cw a v)
                = a ^ ones v * x + d * (2 * cw a v) := by ring
            rw [e]
            exact even_iff_two_dvd.mpr h2
          have hE' : Even (a ^ ones v * x) := (Int.even_add.mp hE).mpr (even_two_mul _)
          have hev : Even x := even_of_odd_mul_even hP hE'
          have hs := two_mul_U_of_even (a := a) (d := d) hev
          have hsplit : a ^ ones v * x + d * (2 * cw a v)
              = 2 * (a ^ ones v * U a d x + d * cw a v) := by
            linear_combination (-(a ^ ones v)) * hs
          have h' : (2 : ℤ) * 2 ^ v.length ∣ 2 * (a ^ ones v * U a d x + d * cw a v) := by
            rw [← hsplit, ← pow_succ']
            exact h
          exact ⟨decide_eq_false (Int.not_odd_iff_even.mpr hev),
            ih _ ((mul_dvd_mul_iff_left two_ne_zero).mp h')⟩

/-- **The cylinder congruence.**  `x` has first-`K` parities `w` iff
`2 ^ K ∣ a ^ R * x + d * cw a w`. -/
theorem follows_iff_dvd {a d : ℤ} (ha : Odd a) (hd : Odd d) (w : List Bool) (x : ℤ) :
    Follows a d w x ↔ (2 : ℤ) ^ w.length ∣ a ^ ones w * x + d * cw a w :=
  ⟨fun h => ⟨(U a d)^[w.length] x, (affine ha hd w x h).symm⟩, follows_of_dvd ha hd w x⟩

/-! ## Exact hits are cycles, and cycles are exact hits -/

/-- **An exact hit is a cycle.**  If `m * (2 ^ K - a ^ R) = d * cw a w` then the
orbit of `m` under `U_{a,d}` follows `w` and returns to `m` after `K` steps.
No anchoring, positivity, or sign hypothesis: the statement is on all of `ℤ`. -/
theorem follows_and_periodic_of_hit {a d : ℤ} (ha : Odd a) (hd : Odd d) (w : List Bool)
    (m : ℤ) (h : m * (2 ^ w.length - a ^ ones w) = d * cw a w) :
    Follows a d w m ∧ (U a d)^[w.length] m = m := by
  have hdvd : (2 : ℤ) ^ w.length ∣ a ^ ones w * m + d * cw a w :=
    ⟨m, by linear_combination -h⟩
  have hcyl := follows_of_dvd ha hd w m hdvd
  refine ⟨hcyl, ?_⟩
  have haff := affine ha hd w m hcyl
  have h2 : (2 : ℤ) ^ w.length * (U a d)^[w.length] m = 2 ^ w.length * m := by
    linear_combination haff - h
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h2

/-- **A cycle is an exact hit.**  A `K`-periodic point in the cylinder of `w`
satisfies the cycle equation `m * (2 ^ K - a ^ R) = d * cw a w`. -/
theorem hit_of_follows_periodic {a d : ℤ} (ha : Odd a) (hd : Odd d) (w : List Bool)
    (m : ℤ) (hw : Follows a d w m) (hm : (U a d)^[w.length] m = m) :
    m * (2 ^ w.length - a ^ ones w) = d * cw a w := by
  have haff := affine ha hd w m hw
  rw [hm] at haff
  linear_combination haff

/-- A `K`-periodic point satisfies the cycle equation for its own parity word. -/
theorem hit_of_periodic {a d : ℤ} (ha : Odd a) (hd : Odd d) (K : ℕ) (m : ℤ)
    (hm : (U a d)^[K] m = m) :
    m * (2 ^ K - a ^ ones (word a d m K)) = d * cw a (word a d m K) := by
  have h := hit_of_follows_periodic ha hd (word a d m K) m (follows_word a d m K)
    (by rw [word_length]; exact hm)
  rwa [word_length] at h

/-- **The dictionary.**  `m * (2 ^ K - a ^ R) = d * cw a w` iff `m` is
`K`-periodic under `U_{a,d}` with parity word `w`. -/
theorem hit_iff {a d : ℤ} (ha : Odd a) (hd : Odd d) (w : List Bool) (m : ℤ) :
    m * (2 ^ w.length - a ^ ones w) = d * cw a w ↔
      (Follows a d w m ∧ (U a d)^[w.length] m = m) :=
  ⟨follows_and_periodic_of_hit ha hd w m,
    fun h => hit_of_follows_periodic ha hd w m h.1 h.2⟩

/-- **The sign of a hit.**  With `cw a w > 0`, the solution `m` of the cycle
equation is positive iff `2 ^ K - a ^ R` and `d` have the same sign.  (Only
`d ≠ 0` is used; oddness is not needed here.) -/
theorem pos_iff_of_hit {a d : ℤ} {w : List Bool} {m : ℤ} (hd : d ≠ 0)
    (hC : 0 < cw a w) (h : m * (2 ^ w.length - a ^ ones w) = d * cw a w) :
    0 < m ↔ (0 < (2 : ℤ) ^ w.length - a ^ ones w ↔ 0 < d) := by
  have hkey : 0 < d ↔ 0 < m * (2 ^ w.length - a ^ ones w) := by
    rw [h, mul_pos_iff]
    constructor
    · intro hd'
      exact Or.inl ⟨hd', hC⟩
    · rintro (⟨hd', _⟩ | ⟨_, hC'⟩)
      · exact hd'
      · exact absurd hC' (not_lt.mpr hC.le)
  rw [mul_pos_iff] at hkey
  have hD0 : (2 : ℤ) ^ w.length - a ^ ones w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact mul_ne_zero hd hC.ne' h.symm
  rcases lt_trichotomy m 0 with hm | hm | hm
  · constructor
    · intro h'
      exact absurd h' (not_lt.mpr hm.le)
    · intro hiff
      exfalso
      rcases lt_or_gt_of_ne hD0 with hDn | hDp
      · have hdpos : 0 < d := hkey.mpr (Or.inr ⟨hm, hDn⟩)
        exact absurd (hiff.mpr hdpos) (not_lt.mpr hDn.le)
      · have hdpos : 0 < d := hiff.mp hDp
        rcases hkey.mp hdpos with ⟨hm', _⟩ | ⟨_, hDn⟩
        · exact absurd hm' (not_lt.mpr hm.le)
        · exact absurd hDn (not_lt.mpr hDp.le)
  · subst hm
    rw [zero_mul] at h
    exact absurd h.symm (mul_ne_zero hd hC.ne')
  · constructor
    · intro _
      constructor
      · intro hDp
        exact hkey.mpr (Or.inl ⟨hm, hDp⟩)
      · intro hdpos
        rcases hkey.mp hdpos with ⟨_, hDp⟩ | ⟨hm', _⟩
        · exact hDp
        · exact absurd hm' (not_lt.mpr hm.le)
    · intro _
      exact hm

/-! ## The orbit of a periodic point is `CycleSign` cycle data -/

/-- The orbit of a `K`-periodic point, with its parity word read off the orbit,
is cycle data in the sense of `Collatz.CycleSign.IsCycle`; hence
`Collatz.CycleSign.cycle_equation` applies to it. -/
theorem isCycle_of_periodic {a d : ℤ} (ha : Odd a) (hd : Odd d) (K : ℕ) (m : ℤ)
    (hm : (U a d)^[K] m = m) :
    CycleSign.IsCycle a d K (fun i => (U a d)^[i] m)
      (fun i => decide (Odd ((U a d)^[i] m))) where
  odd_step := by
    intro i _ hi
    have hx : ¬ Even ((U a d)^[i] m) := Int.not_even_iff_odd.mpr (of_decide_eq_true hi)
    simp only [Function.iterate_succ_apply']
    exact two_mul_U_of_not_even ha hd hx
  even_step := by
    intro i _ hi
    have hx : Even ((U a d)^[i] m) := Int.not_odd_iff_even.mp (of_decide_eq_false hi)
    simp only [Function.iterate_succ_apply']
    exact two_mul_U_of_even hx
  closes := by
    simp only [Function.iterate_zero_apply]
    exact hm

/-! ## `cw` against the function-word cocycle of `CycleSign` -/

theorem cycleSign_ones_congr {f g : ℕ → Bool} (n : ℕ) (h : ∀ i, i < n → f i = g i) :
    CycleSign.ones f n = CycleSign.ones g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [CycleSign.ones_succ, CycleSign.ones_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

theorem cycleSign_cocycle_congr (a : ℤ) {f g : ℕ → Bool} (n : ℕ)
    (h : ∀ i, i < n → f i = g i) :
    CycleSign.cocycle a f n = CycleSign.cocycle a g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [CycleSign.cocycle_succ, CycleSign.cocycle_succ,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem getD_append_singleton_lt (w : List Bool) (b : Bool) {i : ℕ} (hi : i < w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_singleton_length (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length]
  rfl

/-- The list count of odd letters agrees with the `CycleSign` prefix count of
the function-word presentation. -/
theorem ones_eq_cycleSign (w : List Bool) :
    ones w = CycleSign.ones (fun i => w.getD i false) w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
      rw [FirstReturn.ones_append, List.length_append, List.length_singleton,
        CycleSign.ones_succ, getD_append_singleton_length,
        cycleSign_ones_congr w.length (fun i hi => getD_append_singleton_lt w b hi), ← ih]
      cases b <;> simp

/-- **The two cocycles agree.**  The list constant `cw a w` is the `CycleSign`
prefix constant of the function-word presentation of `w` at its full length. -/
theorem cw_eq_cycleSign (a : ℤ) (w : List Bool) :
    cw a w = CycleSign.cocycle a (fun i => w.getD i false) w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
      rw [cw_append_singleton, List.length_append, List.length_singleton,
        CycleSign.cocycle_succ, getD_append_singleton_length,
        cycleSign_cocycle_congr a w.length (fun i hi => getD_append_singleton_lt w b hi), ← ih]

/-! ## Positivity of the affine constant -/

theorem cw_nonneg {a : ℤ} (ha : 0 ≤ a) (w : List Bool) : 0 ≤ cw a w := by
  induction w with
  | nil => simp
  | cons b v ih =>
      cases b with
      | true =>
          rw [cw_cons_true]
          have h1 : 0 ≤ a ^ ones v := pow_nonneg ha _
          linarith
      | false =>
          rw [cw_cons_false]
          linarith

theorem cw_pos_of_mem {a : ℤ} (ha : 0 < a) {w : List Bool} (hw : true ∈ w) : 0 < cw a w := by
  induction w with
  | nil => simp at hw
  | cons b v ih =>
      cases b with
      | true =>
          rw [cw_cons_true]
          have h1 : 0 < a ^ ones v := pow_pos ha _
          have h2 : 0 ≤ cw a v := cw_nonneg ha.le v
          linarith
      | false =>
          rw [cw_cons_false]
          have hv : true ∈ v := by simpa using hw
          linarith [ih hv]

/-! ## The forward direction a second way: through `CycleSign.cycle_equation` -/

theorem word_getD (a d m : ℤ) (K : ℕ) :
    ∀ i, i < K → (word a d m K).getD i false = decide (Odd ((U a d)^[i] m)) := by
  induction K generalizing m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ K ih =>
      intro i hi
      rw [word_succ]
      cases i with
      | zero => rfl
      | succ i =>
          rw [List.getD_cons_succ, ih (U a d m) i (Nat.lt_of_succ_lt_succ hi),
            Function.iterate_succ_apply]

/-- The cycle equation of a periodic point, derived a second way: through
`isCycle_of_periodic`, `Collatz.CycleSign.cycle_equation`, and the bridges
`ones_eq_cycleSign` / `cw_eq_cycleSign`.  Same statement as `hit_of_periodic`;
the map-level and the data-level presentations agree. -/
theorem hit_of_periodic_via_cycleSign {a d : ℤ} (ha : Odd a) (hd : Odd d) (K : ℕ) (m : ℤ)
    (hm : (U a d)^[K] m = m) :
    m * (2 ^ K - a ^ ones (word a d m K)) = d * cw a (word a d m K) := by
  have hc := CycleSign.cycle_equation (isCycle_of_periodic ha hd K m hm)
  simp only [Function.iterate_zero_apply] at hc
  have hw : ∀ i, i < K →
      (fun i => (word a d m K).getD i false) i = (fun i => decide (Odd ((U a d)^[i] m))) i :=
    fun i hi => word_getD a d m K i hi
  rw [ones_eq_cycleSign, cw_eq_cycleSign, word_length, cycleSign_ones_congr K hw,
    cycleSign_cocycle_congr a K hw]
  exact hc

/-! ## The `a = 3`, `d = 1` instance over `ℤ`, both signs of `D` -/

/-- Realization over `ℤ` for the Collatz shortcut map, both signs of
`D = 2 ^ K - 3 ^ R`: `n · D = C_w` iff `n` is `K`-periodic under `U_{3,1}`
with parity word `w`.  Stated with `Collatz.FirstReturn.denom` and
`Collatz.FirstReturn.cocycle`; the negative-`D` companion of
`Collatz.OrderedFullD.fullD_dvd_iff_positive_periodic_realization`. -/
theorem realization_three_iff (w : List Bool) (n : ℤ) :
    n * FirstReturn.denom w = (FirstReturn.cocycle w : ℤ) ↔
      (Follows 3 1 w n ∧ (U 3 1)^[w.length] n = n) := by
  have h := hit_iff (a := 3) (d := 1) (by decide) (by decide) w n
  rw [one_mul, cw_three] at h
  rw [FirstReturn.denom]
  exact h

/-- The realized point has the sign of `D`: for a word with an odd letter,
`n · D = C_w` gives `0 < n ↔ 0 < D`. -/
theorem realization_three_sign {w : List Bool} (hone : true ∈ w) {n : ℤ}
    (h : n * FirstReturn.denom w = (FirstReturn.cocycle w : ℤ)) :
    0 < n ↔ 0 < FirstReturn.denom w := by
  have hC : 0 < cw 3 w := cw_pos_of_mem (by norm_num) hone
  have h' : n * (2 ^ w.length - 3 ^ ones w) = 1 * cw 3 w := by
    rw [one_mul, cw_three]
    simpa [FirstReturn.denom] using h
  have hs := pos_iff_of_hit (a := 3) (d := 1) one_ne_zero hC h'
  simpa [FirstReturn.denom] using hs

/-! ## Controls: the known small cycles as explicit hits and returns -/

/-- The trivial `3x + 1` cycle `1 → 2 → 1`: word `10`, `K = 2`, `R = 1`,
`D = 1`, `cw = 1`, `m = 1`. -/
theorem control_three_plus_one :
    (U 3 1)^[2] 1 = 1 ∧ word 3 1 1 2 = [true, false]
      ∧ (1 : ℤ) * (2 ^ 2 - 3 ^ ones [true, false]) = 1 * cw 3 [true, false] := by
  refine ⟨by decide, by decide, by decide⟩

/-- The `3x - 1` cycle `5 → 7 → 10 → 5`: word `110`, `K = 3`, `R = 2`,
`D = -1`, `cw = 5`, `m = 5`. -/
theorem control_three_minus_one_five :
    (U 3 (-1))^[3] 5 = 5 ∧ word 3 (-1) 5 3 = [true, true, false]
      ∧ (5 : ℤ) * (2 ^ 3 - 3 ^ ones [true, true, false]) = (-1) * cw 3 [true, true, false] := by
  refine ⟨by decide, by decide, by decide⟩

/-- The period-`11` `3x - 1` cycle of `17`: `K = 11`, `R = 7`, `D = -139`,
`cw = 2363 = 17 * 139`. -/
theorem control_three_minus_one_seventeen :
    (U 3 (-1))^[11] 17 = 17
      ∧ word 3 (-1) 17 11 =
          [true, true, true, true, false, true, true, true, false, false, false]
      ∧ (17 : ℤ) * (2 ^ 11 - 3 ^ ones
          [true, true, true, true, false, true, true, true, false, false, false])
        = (-1) * cw 3
          [true, true, true, true, false, true, true, true, false, false, false] := by
  refine ⟨by decide, by decide, by decide⟩

/-- The `5x + 1` cycle `1 → 3 → 8 → 4 → 2 → 1`: word `11000`, `K = 5`,
`R = 2`, `D = 7`, `cw = 7`, `m = 1`. -/
theorem control_five_plus_one_one :
    (U 5 1)^[5] 1 = 1 ∧ word 5 1 1 5 = [true, true, false, false, false]
      ∧ (1 : ℤ) * (2 ^ 5 - 5 ^ ones [true, true, false, false, false])
        = 1 * cw 5 [true, true, false, false, false] := by
  refine ⟨by decide, by decide, by decide⟩

/-- The period-`7` `5x + 1` cycle of `13`: word `1110000`, `K = 7`, `R = 3`,
`D = 3`, `cw = 39`, `m = 13`. -/
theorem control_five_plus_one_thirteen :
    (U 5 1)^[7] 13 = 13 ∧ word 5 1 13 7 = [true, true, true, false, false, false, false]
      ∧ (13 : ℤ) * (2 ^ 7 - 5 ^ ones [true, true, true, false, false, false, false])
        = 1 * cw 5 [true, true, true, false, false, false, false] := by
  refine ⟨by decide, by decide, by decide⟩

/-- `Odd d` is load-bearing for the dictionary: at the even offset `d = 2` the
odd branch is inexact and the hit `m * (2 ^ 1 - 3 ^ 1) = 2 * cw 3 [true]`,
i.e. `m = -2`, is not a fixed point (`-2` is even, so `U 3 2 (-2) = -1`). -/
theorem control_needs_odd_offset :
    (-2 : ℤ) * (2 ^ 1 - 3 ^ ones [true]) = 2 * cw 3 [true]
      ∧ (U 3 2)^[1] (-2) ≠ -2 := by
  refine ⟨by decide, by decide⟩

/-- `Odd a` is load-bearing for the dictionary: at the even multiplier `a = 2`
the hit `1 * (2 ^ 2 - 2 ^ 1) = 1 * cw 2 [false, true]` holds, but `1` does not
lie in the cylinder of `[false, true]` (its word under `U_{2,1}` is `11`). -/
theorem control_needs_odd_multiplier :
    (1 : ℤ) * (2 ^ 2 - 2 ^ ones [false, true]) = 1 * cw 2 [false, true]
      ∧ word 2 1 1 2 ≠ [false, true] := by
  refine ⟨by decide, by decide⟩

end CycleWordEquivalence

end Collatz
