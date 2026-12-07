import Collatz.FirstReturn

/-!
# The forward direction of the `B_R` reduction

For a chronological parity word `w` of length `K` with `R = ones w` odd steps,
the repository's records define the failure bound `B_R = ⌊R·3^R / D⌋` with
`D = 2^K − 3^R`, and rest every `B_R` certificate on the *forward direction of
C2*: if the least lift `x_w` of the cylinder of `w` has endpoint shift
`δ_w ≥ 1` (a "failure"), then `x_w ≤ B_R`.  The adversarial audit
[010540fb-863c-4850-bca9-4657fe864fcc] calls this "the cheapest unclaimed
result … the sole logical dependency of every `B_R` certificate now in the
repo".  This module proves it, split into its three independent ingredients:

* `denom_mul_leastLift_add_le_cocycle` / `leastLift_le_cocycle_ediv`:
  `δ_w ≥ 1` gives `D·x_w + 2^K ≤ C_w`, hence `x_w ≤ ⌊C_w/D⌋`.  Only
  contraction (`3^R < 2^K`) is needed, no strictness.
* `cocycle_le_of_strictPrefixes`: for a *strict* word — every proper prefix
  expanding, `2^d < 3^{R_d}` for `0 < d < K`, the word-level first-return
  condition — the cocycle obeys `C_w ≤ R·3^{R−1}`.  (This is the recorded
  bound `C_w < R·3^R`, sharpened by the factor 3 the classical argument
  actually yields.)
* `leastLift_le_BR`: combining the two, `x_w ≤ B_R`.
* `leastLift_lt_iterate`: the companion orbit statement `σ(x_w) > K`: under
  strictness and `δ_w ≥ 1`, all of the first `K` iterates of the least lift
  stay strictly above it — steps `d < K` by prefix expansion, step `K` by the
  shift hypothesis.

Everything is stated over `FirstReturn`'s apparatus (`cocycle`, `InCylinder`,
`leastLift`, `denom`, `shift`, `endpoint_identity`).  No new axioms, no
`sorry`; `decide` appears only in the closing examples.
-/

namespace Collatz

namespace FirstReturn

/-! ## Positivity of the least lift under a positive shift -/

theorem shortcutStep_zero : shortcutStep 0 = 0 := by simp [shortcutStep]

/-- A positive endpoint shift forces a positive least lift: the zero lift is a
fixed point of the shortcut map, so it can never have `δ ≥ 1`. -/
theorem leastLift_pos_of_one_le_shift {w : List Bool}
    (h : 1 ≤ shift w (leastLift w)) : 0 < leastLift w := by
  rcases Nat.eq_zero_or_pos (leastLift w) with h0 | h0
  · exfalso
    have hfix : shortcutStep^[w.length] (leastLift w) = leastLift w := by
      rw [h0]; exact Function.iterate_fixed shortcutStep_zero _
    unfold shift at h
    rw [hfix] at h
    omega
  · exact h0

/-! ## The pre-`B_R` bound: `D·x + 2^K ≤ C` -/

/-- `δ_w ≥ 1` pushes the least lift a full `2^K` below the affine numerator:
`D·x_w + 2^K ≤ C_w`.  Pure algebra from the endpoint identity
`D·x = C − δ·2^K`. -/
theorem denom_mul_leastLift_add_le_cocycle {w : List Bool}
    (h : 1 ≤ shift w (leastLift w)) :
    denom w * leastLift w + 2 ^ w.length ≤ (cocycle w : ℤ) := by
  have hE := endpoint_identity (leastLift_mem w)
  have h2K : (0 : ℤ) < 2 ^ w.length := by positivity
  have hd : 0 ≤ (shift w (leastLift w) - 1) * 2 ^ w.length :=
    mul_nonneg (by linarith) h2K.le
  have hd' : (shift w (leastLift w) - 1) * 2 ^ w.length
      = shift w (leastLift w) * 2 ^ w.length - 2 ^ w.length := by ring
  rw [hd'] at hd
  linarith

/-- **Failure bounds the least lift by the affine fixed point**, floor form:
if `w` contracts (`3^R < 2^K`, so `D > 0`) and `δ_w ≥ 1`, then
`x_w ≤ ⌊C_w / D⌋`.  No strictness hypothesis is needed for this half. -/
theorem leastLift_le_cocycle_ediv {w : List Bool}
    (hcon : 3 ^ ones w < 2 ^ w.length) (h : 1 ≤ shift w (leastLift w)) :
    (leastLift w : ℤ) ≤ (cocycle w : ℤ) / denom w := by
  have hD : (0 : ℤ) < denom w := by
    have hc : (3 : ℤ) ^ ones w < 2 ^ w.length := by exact_mod_cast hcon
    unfold denom
    linarith
  rw [Int.le_ediv_iff_mul_le hD, mul_comm]
  have hle := denom_mul_leastLift_add_le_cocycle h
  have h2K : (0 : ℤ) < 2 ^ w.length := by positivity
  linarith

/-! ## The strict-word cocycle bound `C_w ≤ R·3^{R−1}`

The classical term-by-term argument: position `i` (0-indexed) carrying an odd
step contributes `2^i·3^{R_{>i}}` to `C_w`; strictness at the prefix of length
`i` gives `2^i < 3^{R_{<i}}`, so the contribution is below
`3^{R_{<i}+R_{>i}} = 3^{R−1}`, while position `0` contributes exactly
`3^{R−1}`.  We run it as a reverse (last-letter) induction. -/

/-- One concatenation step of the cocycle bound.  The hypothesis `hb` is the
boundary strictness `2^{|u|} < 3^{R_u}`, needed only when the appended letter
is odd and `u` is nonempty. -/
private theorem concat_step {u : List Bool} {b : Bool}
    (hu : cocycle u ≤ ones u * 3 ^ (ones u - 1))
    (hb : b = true → 0 < u.length → 2 ^ u.length < 3 ^ ones u) :
    cocycle (u ++ [b]) ≤ ones (u ++ [b]) * 3 ^ (ones (u ++ [b]) - 1) := by
  cases b with
  | false =>
      have h1 : cocycle (u ++ [false]) = cocycle u := by
        rw [cocycle_append]; simp
      have h2 : ones (u ++ [false]) = ones u := by
        rw [ones_append]; simp
      rw [h1, h2]; exact hu
  | true =>
      have h1 : cocycle (u ++ [true]) = 3 * cocycle u + 2 ^ u.length := by
        rw [cocycle_append]; simp
      have h2 : ones (u ++ [true]) = ones u + 1 := by
        rw [ones_append]; simp
      rw [h1, h2, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos u.length with hlen | hlen
      · have hnil : u = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil; simp
      · have hb' := hb rfl hlen
        rcases Nat.eq_zero_or_pos (ones u) with hR | hR
        · rw [hR, pow_zero] at hb'
          have : (0 : ℕ) < 2 ^ u.length := Nat.two_pow_pos _
          omega
        · have h3 : (3 : ℕ) * 3 ^ (ones u - 1) = 3 ^ ones u := by
            conv_rhs => rw [← Nat.sub_add_cancel hR]
            rw [pow_succ]
            ring
          have h4 : 3 * cocycle u ≤ ones u * 3 ^ ones u := by
            calc 3 * cocycle u ≤ 3 * (ones u * 3 ^ (ones u - 1)) :=
                  Nat.mul_le_mul_left 3 hu
              _ = ones u * (3 * 3 ^ (ones u - 1)) := by ring
              _ = ones u * 3 ^ ones u := by rw [h3]
          have h5 : (ones u + 1) * 3 ^ ones u = ones u * 3 ^ ones u + 3 ^ ones u := by
            ring
          omega

private theorem cocycle_le_aux (w : List Bool)
    (h : ∀ d, 0 < d → d ≤ w.length → 2 ^ d < 3 ^ ones (w.take d)) :
    cocycle w ≤ ones w * 3 ^ (ones w - 1) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
      refine concat_step (ih ?_) ?_
      · intro d hd hdu
        have hlen : d ≤ (u ++ [b]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have := h d hd hlen
        rwa [List.take_append_of_le_length hdu] at this
      · intro _ hlen
        have hlen' : u.length ≤ (u ++ [b]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have := h u.length hlen hlen'
        rwa [List.take_append_of_le_length le_rfl, List.take_length] at this

/-- **The strict-word cocycle bound.**  If every proper prefix of `w` expands
(`2^d < 3^{R_d}` for `0 < d < K`, the word-level first-return strictness), then
`C_w ≤ R·3^{R−1}`.  In particular `C_w < R·3^R`, the bound the records quote. -/
theorem cocycle_le_of_strictPrefixes {w : List Bool}
    (h : ∀ d, 0 < d → d < w.length → 2 ^ d < 3 ^ ones (w.take d)) :
    cocycle w ≤ ones w * 3 ^ (ones w - 1) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, b, rfl⟩
  · simp
  · simp only [List.concat_eq_append] at h ⊢
    refine concat_step (cocycle_le_aux u ?_) ?_
    · intro d hd hdu
      have hlen : d < (u ++ [b]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have := h d hd hlen
      rwa [List.take_append_of_le_length hdu] at this
    · intro _ hlen
      have hlen' : u.length < (u ++ [b]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have := h u.length hlen hlen'
      rwa [List.take_append_of_le_length le_rfl, List.take_length] at this

/-! ## The `B_R` bound -/

/-- `B_R` of the records: `BR R K = ⌊R·3^R / (2^K − 3^R)⌋`.  When `3^R < 2^K`
the denominator is positive and `Int` division `=` `Int.ediv` is the
mathematical floor. -/
def BR (R K : ℕ) : ℤ := (R * 3 ^ R : ℤ) / (2 ^ K - 3 ^ R)

/-- **The forward direction of the `B_R` reduction.**  A contracting strict
word whose least lift expands (`δ_w ≥ 1`) pins that lift under
`B_R = ⌊R·3^R/D⌋`, `D = 2^K − 3^R`: the sole logical dependency of every
`B_R` certificate in the repository's records.  Hypotheses: contraction
`3^R < 2^K`, proper-prefix strictness, `δ_w ≥ 1`; nothing else. -/
theorem leastLift_le_BR {w : List Bool}
    (hcon : 3 ^ ones w < 2 ^ w.length)
    (hstrict : ∀ d, 0 < d → d < w.length → 2 ^ d < 3 ^ ones (w.take d))
    (hshift : 1 ≤ shift w (leastLift w)) :
    (leastLift w : ℤ) ≤ BR (ones w) w.length := by
  have hD : (0 : ℤ) < denom w := by
    have hc : (3 : ℤ) ^ ones w < 2 ^ w.length := by exact_mod_cast hcon
    unfold denom
    linarith
  have h1 := leastLift_le_cocycle_ediv hcon hshift
  have h2 : (cocycle w : ℤ) ≤ (ones w : ℤ) * 3 ^ ones w := by
    have hc := cocycle_le_of_strictPrefixes hstrict
    have h3 : ones w * 3 ^ (ones w - 1) ≤ ones w * 3 ^ ones w :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    exact_mod_cast le_trans hc h3
  refine le_trans h1 ?_
  have hmono := Int.ediv_le_ediv hD h2
  unfold BR
  unfold denom at hmono
  exact hmono

/-! ## The orbit stays above the least lift: `σ(x_w) > K` -/

/-- The parity word of a truncated horizon is the truncation of the parity
word: `take d (parityWord n k) = parityWord n (min d k)`. -/
theorem parityWord_take (n k d : ℕ) :
    (parityWord n k).take d = parityWord n (min d k) := by
  induction k generalizing n d with
  | zero => simp
  | succ k ih =>
      cases d with
      | zero => simp
      | succ d =>
          rw [parityWord_succ, List.take_succ_cons, ih, Nat.succ_min_succ,
            parityWord_succ]

/-- Membership in a cylinder restricts to every prefix of the word. -/
theorem inCylinder_take {w : List Bool} {n : ℕ} (h : InCylinder w n)
    {d : ℕ} (hd : d ≤ w.length) : InCylinder (w.take d) n := by
  unfold InCylinder at h ⊢
  rw [List.length_take, Nat.min_eq_left hd]
  conv_rhs => rw [← h]
  rw [parityWord_take, Nat.min_eq_left hd]

/-- **No descent through the first `K` steps** ([010540fb] §B:
`σ(x_w) > K = τ(x_w)`).  Under proper-prefix strictness and `δ_w ≥ 1`, every
iterate `U^d(x_w)` for `0 < d ≤ K` lies strictly above `x_w`: steps `d < K`
by prefix expansion (`2^d < 3^{R_d}`), step `d = K` by the shift hypothesis.
The hypothesis pair `hstrict`/`hcon` of `leastLift_le_BR` is exactly
`τ(x_w) = K` in the records' word-level sense, so together with
`leastLift_le_BR` this is the audited forward direction of C2 in full. -/
theorem leastLift_lt_iterate {w : List Bool}
    (hstrict : ∀ d, 0 < d → d < w.length → 2 ^ d < 3 ^ ones (w.take d))
    (hshift : 1 ≤ shift w (leastLift w)) :
    ∀ d, 0 < d → d ≤ w.length → leastLift w < shortcutStep^[d] (leastLift w) := by
  intro d hd hdK
  rcases eq_or_lt_of_le hdK with heq | hdlt
  · subst heq
    unfold shift at hshift
    omega
  · have hpos := leastLift_pos_of_one_le_shift hshift
    have hmem : InCylinder (w.take d) (leastLift w) :=
      inCylinder_take (leastLift_mem w) hdlt.le
    have haff := affine (w.take d) (leastLift w) hmem
    have hlen : (w.take d).length = d := by
      rw [List.length_take]; omega
    rw [hlen] at haff
    have hstr := hstrict d hd hdlt
    have h1 : 2 ^ d * leastLift w < 2 ^ d * shortcutStep^[d] (leastLift w) := by
      calc 2 ^ d * leastLift w
          < 2 ^ d * leastLift w + leastLift w := Nat.lt_add_of_pos_right hpos
        _ = (2 ^ d + 1) * leastLift w := by ring
        _ ≤ 3 ^ ones (w.take d) * leastLift w :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 3 ^ ones (w.take d) * leastLift w + cocycle (w.take d) :=
            Nat.le_add_right _ _
        _ = shortcutStep^[d] (leastLift w) * 2 ^ d := haff.symm
        _ = 2 ^ d * shortcutStep^[d] (leastLift w) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h1

/-! ## Worked examples

There is no Collatz witness for the hypotheses of `leastLift_le_BR` at small
`K` — the repository's `K ≤ 50` enumeration found zero `δ ≥ 1` words, which is
exactly why the theorem carries the certificates rather than the scans.  The
examples therefore pin the *components* and the audited `B_R` table. -/

-- `B_R` values pinned against the audited table ([010540fb] §A):
-- `R = 1, K = 2` gives `3`; `R = 5, K = 8` gives `93`; `R = 17, K = 27` gives `432`.
example : BR 1 2 = 3 := by decide
example : BR 5 8 = 93 := by decide
example : BR 17 27 = 432 := by decide

-- `w = 1100` is a strict word: `C_w = 5 ≤ 2·3^1 = R·3^{R−1}`.
example :
    cocycle [true, true, false, false]
      ≤ ones [true, true, false, false] * 3 ^ (ones [true, true, false, false] - 1) := by
  refine cocycle_le_of_strictPrefixes ?_
  intro d hd hdw
  have hd4 : d < 4 := by simpa using hdw
  interval_cases d <;> decide

-- The control word `10` ([010540fb] §B): least lift `1`, shift `0` — the
-- unique `δ = 0` word up to `K = 50`.  The failure hypothesis `δ ≥ 1` fails
-- here, and indeed its conclusion `1 ≤ B_1 = 3` still holds.
example : leastLift [true, false] = 1 :=
  (eq_leastLift (by decide) (by norm_num)).symm

example : shift [true, false] 1 = 0 := by decide

end FirstReturn

end Collatz
