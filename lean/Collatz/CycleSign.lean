import Mathlib

/-!
# The global offset-sign lemma and its full-period rotation corollaries

Fix an integer multiplier `a` and an integer offset `d` and consider the
shortcut map `U_{a,d}(t) = (a * t + d) / 2` on odd `t` and `t / 2` on even `t`.
A cycle of `U_{a,d}` of period `K` is presented here as *data plus step
relations* rather than as an orbit of a defined map: a state function
`x : ℕ → ℤ`, a chronological parity word `w : ℕ → Bool` read left to right in
time, the two step relations, and the closing condition `x K = x 0`
(`IsCycle`).  Every genuine cycle supplies such data, and nothing in this
module needs `U_{a,d}` to be well defined as a function.

The chain proved here:

* `prefix_identity` : `2 ^ j * x j = a ^ A_j * x 0 + d * C_j` for `j ≤ K`,
  where `A_j = ones w j` counts the odd letters before position `j` and
  `C_j = cocycle a w j` is the affine constant accumulated by
  `C_{j+1} = a * C_j + 2 ^ j` at an odd letter and `C_{j+1} = C_j` at an even
  one.  This is the `d`-parameterized cocycle law.
* `cycle_equation` : `x 0 * (2 ^ K - a ^ R) = d * C` with `R = ones w K` and
  `C = cocycle a w K` — the *cycle equation* `m (2^K - a^R) = d C`.
* `sign_eq` : **the global offset-sign lemma.**  If the base state and the
  cocycle are positive then `sign (2 ^ K - a ^ R) = sign d`.  Both hypotheses
  are load-bearing: an all-even word has `C = 0` (`cocycle_eq_zero_of_no_odd`)
  and the conclusion fails.
* `word_head_true_of_min` : based at the *minimum* the word begins with an odd
  letter.  Note that `w` is a *branch* word in this generality — `IsCycle`
  constrains only which branch fires — so "begins with an odd letter" upgrades
  to "the minimum is odd" exactly when the offset is odd
  (`min_odd_of_odd_offset`); at `a = 2, d = 0` the constant data `x ≡ 4`,
  `w ≡ true` is a cycle with an even minimum.
* `dominant_of_min` : for `d < 0`, based at the minimum the word is
  ballot-dominant over the whole period, `2 ^ j < a ^ A_j` for `1 ≤ j ≤ K`.
* `antidominant_of_max` : for `d > 0`, based at the strict maximum the word is
  strictly anti-dominant, `a ^ A_j < 2 ^ j` for `1 ≤ j ≤ K`.
* `not_dominant_of_pos` : for `d > 0` *no* rotation is dominant over the full
  period, because the endpoint `j = K` of dominance is rotation-invariant and
  contradicts the sign lemma.
* `eternally_dominant_of_min` : the dominance of `dominant_of_min` extends from
  one period to every `j ≥ 1` when the data is periodic;
  `eternally_dominant_of_min_periodic` composes the two, and
  `one_eternally_dominant`, `five_eternally_dominant`,
  `seventeen_eternally_dominant` instantiate it on the three `3x-1` controls.
* `mirror` : negating every state negates the offset, the exact
  `U_d(-n) = -U_{-d}(n)` symmetry, so the `d < 0` results transfer to negative
  orbits of the `d > 0` map.

Nothing here excludes any cycle or proves anything about the Collatz
conjecture.  Note in particular that the multiplier `a` is a parameter: the
statements hold verbatim at `a = 5`, so they carry no `3`-versus-`2`
arithmetic content.

The final section kernel-checks the twin controls and one **counterexample**:
the `U_{3,-11}` cycle `19 → 23 → 29 → 38 → 19` has two ballot-dominant
rotations, based at `19` (its minimum) and at `23`.  So the converse of
`dominant_of_min` — "only the minimum-based rotation is dominant" — is false.
-/

namespace Collatz

namespace CycleSign

variable {a d : ℤ} {K : ℕ} {x : ℕ → ℤ} {w : ℕ → Bool}

/-! ## Prefix statistics of a chronological word -/

/-- `ones w j` is the number of odd letters among `w 0, …, w (j-1)`; the number
of odd steps of a full period is `R = ones w K`. -/
def ones (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ones w j + (if w j then 1 else 0)

/-- `cocycle a w j` is the partial affine constant `C_j` of the prefix
`w 0, …, w (j-1)`.  Closed form:
`C_j = ∑_{i < j, w i} a ^ (A_j - A_i - 1) * 2 ^ i`. -/
def cocycle (a : ℤ) (w : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | j + 1 => if w j then a * cocycle a w j + 2 ^ j else cocycle a w j

@[simp] theorem ones_zero (w : ℕ → Bool) : ones w 0 = 0 := rfl

theorem ones_succ (w : ℕ → Bool) (j : ℕ) :
    ones w (j + 1) = ones w j + (if w j then 1 else 0) := rfl

@[simp] theorem cocycle_zero (a : ℤ) (w : ℕ → Bool) : cocycle a w 0 = 0 := rfl

theorem cocycle_succ (a : ℤ) (w : ℕ → Bool) (j : ℕ) :
    cocycle a w (j + 1) =
      if w j then a * cocycle a w j + 2 ^ j else cocycle a w j := rfl

/-! ## Cycle data -/

/-- A period-`K` cycle of the shortcut map with multiplier `a` and offset `d`,
presented as states, a chronological parity word, and the step relations.  No
divisibility or well-definedness hypothesis is needed: the relations themselves
force the odd branch to be integral. -/
structure IsCycle (a d : ℤ) (K : ℕ) (x : ℕ → ℤ) (w : ℕ → Bool) : Prop where
  /-- At an odd letter the state obeys `2 * x_{i+1} = a * x_i + d`. -/
  odd_step : ∀ i, i < K → w i = true → 2 * x (i + 1) = a * x i + d
  /-- At an even letter the state obeys `2 * x_{i+1} = x_i`. -/
  even_step : ∀ i, i < K → w i = false → 2 * x (i + 1) = x i
  /-- The orbit closes after `K` steps. -/
  closes : x K = x 0

/-! ## The `d`-parameterized cocycle law -/

/-- **The prefix cocycle identity.**  `2 ^ j x_j = a ^ A_j x_0 + d C_j`. -/
theorem prefix_identity (h : IsCycle a d K x w) :
    ∀ j, j ≤ K → 2 ^ j * x j = a ^ ones w j * x 0 + d * cocycle a w j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
      intro hj
      have hjK : j < K := Nat.lt_of_succ_le hj
      have IH := ih hjK.le
      cases hw : w j with
      | true =>
          have hs := h.odd_step j hjK hw
          simp only [ones_succ, cocycle_succ, hw, ite_true]
          linear_combination (2 : ℤ) ^ j * hs + a * IH
      | false =>
          have hs := h.even_step j hjK hw
          simp only [ones_succ, cocycle_succ, hw, ite_false, Nat.add_zero,
            Bool.false_eq_true]
          linear_combination (2 : ℤ) ^ j * hs + IH

/-- **The cycle equation** `m (2 ^ K - a ^ R) = d C`, the `d`-parameterized
form of the endpoint identity. -/
theorem cycle_equation (h : IsCycle a d K x w) :
    x 0 * (2 ^ K - a ^ ones w K) = d * cocycle a w K := by
  have hp := prefix_identity h K le_rfl
  rw [h.closes] at hp
  linear_combination hp

/-! ## Positivity of the cocycle -/

theorem cocycle_nonneg (ha : 0 ≤ a) (w : ℕ → Bool) : ∀ j, 0 ≤ cocycle a w j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      rw [cocycle_succ]
      split
      · have h2 : (0 : ℤ) < 2 ^ j := pow_pos (by norm_num) j
        nlinarith [mul_nonneg ha ih]
      · exact ih

theorem cocycle_mono (ha : 1 ≤ a) (w : ℕ → Bool) {i j : ℕ} (hij : i ≤ j) :
    cocycle a w i ≤ cocycle a w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      refine ih.trans ?_
      rw [cocycle_succ]
      split
      · have h0 : 0 ≤ cocycle a w j := cocycle_nonneg (by linarith) w j
        have h2 : (0 : ℤ) < 2 ^ j := pow_pos (by norm_num) j
        nlinarith
      · exact le_rfl

/-- One odd letter anywhere in a prefix makes the whole cocycle positive. -/
theorem cocycle_pos_of_true (ha : 1 ≤ a) {i j : ℕ} (hi : w i = true) (hij : i < j) :
    0 < cocycle a w j := by
  have h1 : 0 < cocycle a w (i + 1) := by
    rw [cocycle_succ, ite_eq_left hi]
    have h0 : 0 ≤ cocycle a w i := cocycle_nonneg (by linarith) w i
    have h2 : (0 : ℤ) < 2 ^ i := pow_pos (by norm_num) i
    nlinarith
  exact h1.trans_le (cocycle_mono ha w (Nat.succ_le_of_lt hij))

/-- A word with no odd letter has zero cocycle: the powers-of-two countermodel,
which is exactly what the positivity hypothesis of `sign_eq` excludes. -/
theorem cocycle_eq_zero_of_no_odd (hw : ∀ i, w i = false) (j : ℕ) :
    cocycle a w j = 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [cocycle_succ, ite_eq_right (by simp [hw j]), ih]

/-! ## The global offset-sign lemma -/

theorem lt_of_offset_neg (h : IsCycle a d K x w) (hx : 0 < x 0)
    (hC : 0 < cocycle a w K) (hd : d < 0) : 2 ^ K < a ^ ones w K := by
  have he := cycle_equation h
  nlinarith [mul_neg_of_neg_of_pos hd hC]

theorem lt_of_offset_pos (h : IsCycle a d K x w) (hx : 0 < x 0)
    (hC : 0 < cocycle a w K) (hd : 0 < d) : a ^ ones w K < 2 ^ K := by
  have he := cycle_equation h
  nlinarith [mul_pos hd hC]

theorem eq_of_offset_zero (h : IsCycle a d K x w) (hx : 0 < x 0) (hd : d = 0) :
    (2 : ℤ) ^ K = a ^ ones w K := by
  have he := cycle_equation h
  rw [hd] at he
  simp only [zero_mul] at he
  rcases mul_eq_zero.mp he with h0 | h0
  · exact absurd h0 hx.ne'
  · linarith

/-- **The global offset-sign lemma.**  For a positive cycle whose word contains
at least one odd letter, the sign of the exponent gap `2 ^ K - a ^ R` is the
sign of the offset `d`.

The name distinguishes this *global, full-period* statement from the *local,
per-circuit* slope statement of record `c4e43440`. -/
theorem sign_eq (h : IsCycle a d K x w) (hx : 0 < x 0) (hC : 0 < cocycle a w K) :
    Int.sign (2 ^ K - a ^ ones w K) = Int.sign d := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [Int.sign_eq_neg_one_of_neg (by linarith [lt_of_offset_neg h hx hC hd]),
      Int.sign_eq_neg_one_of_neg hd]
  · rw [hd, Int.sign_zero, sub_eq_zero.mpr (eq_of_offset_zero h hx hd), Int.sign_zero]
  · rw [Int.sign_eq_one_of_pos (by linarith [lt_of_offset_pos h hx hC hd]),
      Int.sign_eq_one_of_pos hd]

/-! ## The minimum is odd -/

/-- The minimum of a positive cycle is odd, i.e. the minimum-based word starts
with an odd letter.  Only the even step and positivity are used. -/
theorem word_head_true_of_min (h : IsCycle a d K x w) (hK : 0 < K) (hx : 0 < x 0)
    (hmin : ∀ j, j ≤ K → x 0 ≤ x j) : w 0 = true := by
  rcases hw : w 0 with _ | _
  · exact absurd (h.even_step 0 hK hw) (by linarith [hmin 1 hK])
  · rfl

/-- **The minimum of a positive cycle is odd — once the offset is odd.**  In
general `w` records only *which branch fires*, not the parity of `x i`: the
data `a = 2`, `d = 0`, `x ≡ 4`, `w ≡ true` satisfies `IsCycle` and every
hypothesis of `word_head_true_of_min` with an even minimum.  An odd offset —
the regime of the `3x + d` family — is exactly what makes the branch word a
parity word at the minimum.  Oddness of the multiplier is not assumed: the
proof derives it. -/
theorem min_odd_of_odd_offset (h : IsCycle a d K x w) (hd : Odd d)
    (hK : 0 < K) (hx : 0 < x 0) (hmin : ∀ j, j ≤ K → x 0 ≤ x j) : Odd (x 0) := by
  have hw0 : w 0 = true := word_head_true_of_min h hK hx hmin
  have hs := h.odd_step 0 hK hw0
  have heven : Even (a * x 0 + d) := ⟨x 1, by linarith⟩
  have hnd : ¬ Even d := Int.not_even_iff_odd.mpr hd
  have hna : ¬ Even (a * x 0) := fun hcon => hnd ((Int.even_add.mp heven).mp hcon)
  exact (Int.odd_mul.mp (Int.not_even_iff_odd.mp hna)).2

/-! ## Full-period dominance from the minimum (`d < 0`) -/

/-- **The dominance corollary.**  For a negative offset, the word of a positive
cycle based at its minimum is ballot-dominant over the full period. -/
theorem dominant_of_min (h : IsCycle a d K x w) (ha : 1 ≤ a) (hd : d < 0)
    (hx : 0 < x 0) (hmin : ∀ j, j ≤ K → x 0 ≤ x j) {j : ℕ} (hj1 : 1 ≤ j)
    (hjK : j ≤ K) : (2 : ℤ) ^ j < a ^ ones w j := by
  have hK : 0 < K := lt_of_lt_of_le hj1 hjK
  have hw0 : w 0 = true := word_head_true_of_min h hK hx hmin
  have hC : 0 < cocycle a w j := cocycle_pos_of_true ha hw0 hj1
  have hp := prefix_identity h j hjK
  have h2 : (0 : ℤ) < 2 ^ j := pow_pos (by norm_num) j
  have hstep : 2 ^ j * x 0 ≤ 2 ^ j * x j :=
    mul_le_mul_of_nonneg_left (hmin j hjK) h2.le
  have hneg : d * cocycle a w j < 0 := mul_neg_of_neg_of_pos hd hC
  have hlt : 2 ^ j * x 0 < a ^ ones w j * x 0 := by linarith
  exact lt_of_mul_lt_mul_right (by linarith) hx.le

/-- The dominance of `dominant_of_min` extends from one period to every
horizon once the data is periodic. -/
theorem eternally_dominant_of_min (hper : ∀ i, w (i + K) = w i) (hK : 0 < K)
    (hone : ∀ j, 1 ≤ j → j ≤ K → (2 : ℤ) ^ j < a ^ ones w j) :
    ∀ j, 1 ≤ j → (2 : ℤ) ^ j < a ^ ones w j := by
  have hstat : ∀ j, ones w (j + K) = ones w j + ones w K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have : j + 1 + K = (j + K) + 1 := by omega
        rw [this, ones_succ, ih, ones_succ, hper j]
        omega
  -- Strong induction in blocks of one period.
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
      intro hj1
      rcases Nat.lt_or_ge K j with hjK | hjK
      · have hsub : j - K + K = j := by omega
        have hK' : (2 : ℤ) ^ K < a ^ ones w K := hone K hK le_rfl
        have hkey : (2 : ℤ) ^ j = 2 ^ (j - K) * 2 ^ K := by
          rw [← pow_add, hsub]
        have hkey2 : a ^ ones w j = a ^ ones w (j - K) * a ^ ones w K := by
          rw [← pow_add, ← hstat (j - K), hsub]
        have hprev : (2 : ℤ) ^ (j - K) < a ^ ones w (j - K) :=
          ih (j - K) (by omega) (by omega)
        rw [hkey, hkey2]
        exact mul_lt_mul'' hprev hK' (pow_pos (by norm_num) _).le
          (pow_pos (by norm_num) K).le
      · exact hone j hj1 hjK

/-- **Eternal dominance from the minimum.**  `dominant_of_min` composed with
`eternally_dominant_of_min`: a positive cycle with `d < 0` and a periodic word
is ballot-dominant at *every* horizon, not merely over one period. -/
theorem eternally_dominant_of_min_periodic (h : IsCycle a d K x w) (ha : 1 ≤ a)
    (hd : d < 0) (hx : 0 < x 0) (hmin : ∀ j, j ≤ K → x 0 ≤ x j) (hK : 0 < K)
    (hper : ∀ i, w (i + K) = w i) :
    ∀ j, 1 ≤ j → (2 : ℤ) ^ j < a ^ ones w j :=
  eternally_dominant_of_min hper hK fun _ hj1 hjK =>
    dominant_of_min h ha hd hx hmin hj1 hjK

/-! ## Full-period anti-dominance from the maximum (`d > 0`) -/

/-- **The anti-dominance corollary.**  For a positive offset, the word of a
positive cycle based at its strict maximum is strictly anti-dominant over the
full period.  `hstrict` says exactly that `x 0` is the strict maximum, which
holds for every cycle of primitive period `K`. -/
theorem antidominant_of_max (h : IsCycle a d K x w) (ha : 1 ≤ a) (hd : 0 < d)
    (hx : 0 < x 0) (hstrict : ∀ j, 0 < j → j < K → x j < x 0)
    (hC : 0 < cocycle a w K) {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    a ^ ones w j < 2 ^ j := by
  have h2 : (0 : ℤ) < 2 ^ j := pow_pos (by norm_num) j
  rcases eq_or_lt_of_le hjK with rfl | hlt
  · have hp := prefix_identity h j le_rfl
    rw [h.closes] at hp
    have := mul_pos hd hC
    exact lt_of_mul_lt_mul_right (by linarith) hx.le
  · have hp := prefix_identity h j hjK
    have hC' : 0 ≤ cocycle a w j := cocycle_nonneg (by linarith) w j
    have hdC : 0 ≤ d * cocycle a w j := mul_nonneg hd.le hC'
    have hxj : x j ≤ x 0 - 1 := by have := hstrict j hj1 hlt; linarith
    have : 2 ^ j * x j ≤ 2 ^ j * (x 0 - 1) := mul_le_mul_of_nonneg_left hxj h2.le
    exact lt_of_mul_lt_mul_right (by linarith) hx.le

/-- **No rotation of a positive-offset cycle is ballot-dominant.**  Dominance at
the endpoint `j = K` is rotation-invariant and contradicts the sign lemma. -/
theorem not_dominant_of_pos (h : IsCycle a d K x w) (hd : 0 < d) (hx : 0 < x 0)
    (hC : 0 < cocycle a w K) (hK : 0 < K) :
    ¬ ∀ j, 1 ≤ j → j ≤ K → (2 : ℤ) ^ j < a ^ ones w j := by
  intro hdom
  exact absurd (hdom K hK le_rfl) (not_lt.mpr (lt_of_offset_pos h hx hC hd).le)

/-! ## The mirror symmetry `U_d(-n) = -U_{-d}(n)` -/

/-- Negating every state negates the offset and keeps the word.  This is the
exact symmetry that carries the `d < 0` results to negative orbits of the
`d > 0` map. -/
theorem mirror (h : IsCycle a d K x w) : IsCycle a (-d) K (fun i => -x i) w where
  odd_step i hi hw := by
    have hs := h.odd_step i hi hw
    show 2 * -x (i + 1) = a * -x i + -d
    linarith
  even_step i hi hw := by
    have hs := h.even_step i hi hw
    show 2 * -x (i + 1) = -x i
    linarith
  closes := by
    show -x K = -x 0
    rw [h.closes]

/-! ## Twin controls and the dominance-uniqueness counterexample

Concrete cycles are given as `ℕ`-indexed data reduced modulo the period, so
`closes` is definitional and every step relation is a finite check.
-/

/-- The `3x-1` fixed point `1`, i.e. the `d = -1` cycle of period one. -/
def xOne : ℕ → ℤ := fun _ => 1
/-- Its word `(1)`. -/
def wOne : ℕ → Bool := fun _ => true

theorem isCycle_one : IsCycle 3 (-1) 1 xOne wOne where
  odd_step i _ _ := by norm_num [xOne]
  even_step i _ hw := by simp [wOne] at hw
  closes := rfl

/-- The `3x-1` cycle `5 → 7 → 10 → 5`, based at its minimum. -/
def xFive : ℕ → ℤ := fun i => match i % 3 with | 0 => 5 | 1 => 7 | _ => 10
/-- Its word `(110)`. -/
def wFive : ℕ → Bool := fun i => match i % 3 with | 2 => false | _ => true

theorem isCycle_five : IsCycle 3 (-1) 3 xFive wFive where
  odd_step i hi hw := by interval_cases i <;> simp_all [xFive, wFive]
  even_step i hi hw := by interval_cases i <;> simp_all [xFive, wFive]
  closes := rfl

/-- The `3x+1` cycle `1 → 2 → 1`, based at its minimum. -/
def xPlus : ℕ → ℤ := fun i => match i % 2 with | 0 => 1 | _ => 2
/-- Its word `(10)`. -/
def wPlus : ℕ → Bool := fun i => match i % 2 with | 0 => true | _ => false

theorem isCycle_plus : IsCycle 3 1 2 xPlus wPlus where
  odd_step i hi hw := by interval_cases i <;> simp_all [xPlus, wPlus]
  even_step i hi hw := by interval_cases i <;> simp_all [xPlus, wPlus]
  closes := rfl

/-- The twin controls satisfy the sign lemma: `sign (2^K - 3^R) = sign d`
is `-1, -1, +1` on the three controls. -/
theorem twin_control_signs :
    Int.sign (2 ^ 1 - 3 ^ ones wOne 1) = Int.sign (-1 : ℤ) ∧
      Int.sign (2 ^ 3 - 3 ^ ones wFive 3) = Int.sign (-1 : ℤ) ∧
      Int.sign (2 ^ 2 - 3 ^ ones wPlus 2) = Int.sign (1 : ℤ) := by
  refine ⟨sign_eq isCycle_one (by norm_num [xOne]) ?_,
    sign_eq isCycle_five (by norm_num [xFive]) ?_,
    sign_eq isCycle_plus (by norm_num [xPlus]) ?_⟩ <;>
    · norm_num [cocycle, ones, wOne, wFive, wPlus]

/-- The `d = -1` control `5 → 7 → 10` is ballot-dominant from its minimum over
the full period, via `dominant_of_min`. -/
theorem five_dominant_from_min :
    ∀ j, 1 ≤ j → j ≤ 3 → (2 : ℤ) ^ j < 3 ^ ones wFive j := by
  intro j hj1 hj3
  refine dominant_of_min isCycle_five (by norm_num) (by norm_num)
    (by norm_num [xFive]) ?_ hj1 hj3
  intro k hk
  interval_cases k <;> norm_num [xFive]

/-- The `3x-1` cycle `17 → 25 → 37 → 55 → 82 → 41 → 61 → 91 → 136 → 68 → 34`,
based at its minimum. -/
def xSeventeen : ℕ → ℤ := fun i => match i % 11 with
  | 0 => 17 | 1 => 25 | 2 => 37 | 3 => 55 | 4 => 82 | 5 => 41
  | 6 => 61 | 7 => 91 | 8 => 136 | 9 => 68 | _ => 34
/-- Its word `(11110111000)`. -/
def wSeventeen : ℕ → Bool := fun i => match i % 11 with
  | 4 => false | 8 => false | 9 => false | 10 => false | _ => true

theorem isCycle_seventeen : IsCycle 3 (-1) 11 xSeventeen wSeventeen where
  odd_step i hi hw := by interval_cases i <;> simp_all [xSeventeen, wSeventeen]
  even_step i hi hw := by interval_cases i <;> simp_all [xSeventeen, wSeventeen]
  closes := rfl

/-- The three `3x-1` controls are **eternally** ballot-dominant from their
minima, via `eternally_dominant_of_min_periodic`.  This is the general form of
`fe10e0ed` Certificate 6's finite check to `j = 4000`, instantiated. -/
theorem one_eternally_dominant : ∀ j, 1 ≤ j → (2 : ℤ) ^ j < 3 ^ ones wOne j :=
  eternally_dominant_of_min_periodic isCycle_one (by norm_num) (by norm_num)
    (by norm_num [xOne]) (fun j _ => by norm_num [xOne]) (by norm_num)
    (fun _ => rfl)

theorem five_eternally_dominant : ∀ j, 1 ≤ j → (2 : ℤ) ^ j < 3 ^ ones wFive j :=
  eternally_dominant_of_min_periodic isCycle_five (by norm_num) (by norm_num)
    (by norm_num [xFive]) (fun j hj => by interval_cases j <;> norm_num [xFive])
    (by norm_num) (fun i => by simp [wFive, Nat.add_mod_right])

theorem seventeen_eternally_dominant :
    ∀ j, 1 ≤ j → (2 : ℤ) ^ j < 3 ^ ones wSeventeen j :=
  eternally_dominant_of_min_periodic isCycle_seventeen (by norm_num) (by norm_num)
    (by norm_num [xSeventeen])
    (fun j hj => by interval_cases j <;> norm_num [xSeventeen])
    (by norm_num) (fun i => by simp [wSeventeen, Nat.add_mod_right])

/-- The `3x+1` cycle `1 → 2`, rotated to its maximum `2 → 1 → 2`. -/
def xTwo : ℕ → ℤ := fun i => match i % 2 with | 0 => 2 | _ => 1
/-- Its word `(01)`. -/
def wTwo : ℕ → Bool := fun i => match i % 2 with | 0 => false | _ => true

theorem isCycle_two : IsCycle 3 1 2 xTwo wTwo where
  odd_step i hi hw := by interval_cases i <;> simp_all [xTwo, wTwo]
  even_step i hi hw := by interval_cases i <;> simp_all [xTwo, wTwo]
  closes := rfl

/-- The `d = +1` control is strictly anti-dominant from its maximum `2`, via
`antidominant_of_max`. -/
theorem two_antidominant_from_max :
    ∀ j, 1 ≤ j → j ≤ 2 → (3 : ℤ) ^ ones wTwo j < 2 ^ j := by
  intro j hj1 hj2
  refine antidominant_of_max isCycle_two (by norm_num) (by norm_num)
    (by norm_num [xTwo]) ?_ (by norm_num [cocycle, wTwo]) hj1 hj2
  intro k hk0 hk2
  interval_cases k
  norm_num [xTwo]

/-- No rotation of the `3x+1` cycle is ballot-dominant over its full period,
via `not_dominant_of_pos`. -/
theorem plus_no_dominant_rotation :
    ¬ ∀ j, 1 ≤ j → j ≤ 2 → (2 : ℤ) ^ j < 3 ^ ones wPlus j :=
  not_dominant_of_pos isCycle_plus (by norm_num) (by norm_num [xPlus])
    (by norm_num [cocycle, wPlus]) (by norm_num)

/-! ### The counterexample: dominance does not force the minimum base -/

/-- The `U_{3,-11}` cycle `19 → 23 → 29 → 38 → 19`, based at its minimum. -/
def x19 : ℕ → ℤ := fun i => match i % 4 with | 0 => 19 | 1 => 23 | 2 => 29 | _ => 38
/-- Its minimum-based word `(1110)`. -/
def w19 : ℕ → Bool := fun i => match i % 4 with | 3 => false | _ => true

/-- The same cycle rotated to base `23`, which is not the minimum. -/
def x23 : ℕ → ℤ := fun i => match i % 4 with | 0 => 23 | 1 => 29 | 2 => 38 | _ => 19
/-- Its word `(1101)`. -/
def w23 : ℕ → Bool := fun i => match i % 4 with | 2 => false | _ => true

theorem isCycle_19 : IsCycle 3 (-11) 4 x19 w19 where
  odd_step i hi hw := by interval_cases i <;> simp_all [x19, w19]
  even_step i hi hw := by interval_cases i <;> simp_all [x19, w19]
  closes := rfl

theorem isCycle_23 : IsCycle 3 (-11) 4 x23 w23 where
  odd_step i hi hw := by interval_cases i <;> simp_all [x23, w23]
  even_step i hi hw := by interval_cases i <;> simp_all [x23, w23]
  closes := rfl

/-- **The converse of `dominant_of_min` is false.**  The positive `U_{3,-11}`
cycle `{19, 23, 29, 38}` has minimum `19`, and *both* the rotation based at
`19` and the rotation based at the non-minimal state `23` are ballot-dominant
over the full period.  Hence "only the minimum-based rotation is dominant" does
not hold for general negative offsets. -/
theorem dominant_base_not_unique :
    IsCycle 3 (-11) 4 x19 w19 ∧
      IsCycle 3 (-11) 4 x23 w23 ∧
      (∀ j, j ≤ 4 → x19 0 ≤ x19 j) ∧
      (∀ j, 1 ≤ j → j ≤ 4 → (2 : ℤ) ^ j < 3 ^ ones w19 j) ∧
      (∀ j, 1 ≤ j → j ≤ 4 → (2 : ℤ) ^ j < 3 ^ ones w23 j) ∧
      x23 0 ≠ x19 0 := by
  refine ⟨isCycle_19, isCycle_23, ?_, ?_, ?_, by norm_num [x19, x23]⟩
  · intro j hj; interval_cases j <;> norm_num [x19]
  · intro j hj1 hj4; interval_cases j <;> norm_num [ones, w19]
  · intro j hj1 hj4; interval_cases j <;> norm_num [ones, w23]

/-- The multiplier is a parameter, so the sign lemma holds verbatim for the
`5x+1` map: the cycle `1 → 3 → 8 → 4 → 2 → 1` has `2 ^ 5 - 5 ^ 2 = 7 > 0`
matching `d = 1 > 0`.  Consequently the lemma carries no `3`-versus-`2`
content and cannot separate `3x+1` from `5x+1`. -/
def xFiveMul : ℕ → ℤ := fun i => match i % 5 with
  | 0 => 1 | 1 => 3 | 2 => 8 | 3 => 4 | _ => 2
/-- Its word `(11000)`. -/
def wFiveMul : ℕ → Bool := fun i => match i % 5 with | 0 => true | 1 => true | _ => false

theorem isCycle_fiveMul : IsCycle 5 1 5 xFiveMul wFiveMul where
  odd_step i hi hw := by interval_cases i <;> simp_all [xFiveMul, wFiveMul]
  even_step i hi hw := by interval_cases i <;> simp_all [xFiveMul, wFiveMul]
  closes := rfl

theorem fiveMul_sign :
    Int.sign (2 ^ 5 - 5 ^ ones wFiveMul 5) = Int.sign (1 : ℤ) :=
  sign_eq isCycle_fiveMul (by norm_num [xFiveMul]) (by norm_num [cocycle, wFiveMul])

end CycleSign

end Collatz
