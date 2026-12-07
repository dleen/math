import Collatz.Corridor

/-!
# First-return cylinders: cocycle, congruence, endpoint identity, reduction

This module formalises the affine apparatus that every fixed-run first-return
argument in this repository rests on.

A chronological parity word is a `List Bool`, read left to right in time, with
`true` meaning "this shortcut step was an odd step".  For a word `w` of length
`K` containing `R = ones w` letters `true` we build the affine cocycle
`C = cocycle w` and prove:

* `cocycle_append` : `C_{uv} = 3 ^ R_v * C_u + 2 ^ K_u * C_v`;
* `affine` : `U^K n * 2 ^ K = 3 ^ R * n + C` for every `n` in the cylinder of
  `w`, where `U = shortcutStep`;
* `inCylinder_iff` : the cylinder of `w` is *exactly* the residue class
  `3 ^ R * n + C ≡ 0 (mod 2 ^ K)`, bidirectionally, and (`lift_unique`,
  `exists_lift_lt`) that class is a single residue class modulo `2 ^ K`;
* `endpoint_identity` : `D * n = C - δ * 2 ^ K` with `D = 2 ^ K - 3 ^ R` and
  `δ = U^K n - n`;
* `lt_of_leastLift_lt` : if `3 ^ R < 2 ^ K` and the least lift does not expand,
  then every larger lift strictly contracts;
* `reduction` / `reduction_converse` : for a word beginning with `r ≥ 1` odd
  steps, writing the least lift as `x = 2 ^ r * t - 1`, the exact bidirectional
  identity `D * t = L - (δ - 1) * M` with `M = 2 ^ (K - r)` and
  `L = cocycle v - 3 ^ (ones v)`, where `v` is the word after the first run;
* `single_run_no_expansion` : the completely closed one-run case `w = 1^a 0^b`,
  where `L = -1` forces `δ ≤ 0` with no transcendence input at all.  No lower
  bound on `a` is needed: the degenerate word `0^b` is covered too.

Nothing here is specific to a bound on the number of one-runs; the reduction is
stated for an arbitrary word beginning with at least one odd step.
-/

namespace Collatz

namespace FirstReturn

/-! ## Parity words, the number of odd steps, and the affine cocycle -/

/-- `ones w` is the number of odd letters in the chronological parity word `w`. -/
def ones : List Bool → ℕ
  | [] => 0
  | b :: v => (if b then 1 else 0) + ones v

/-- `cocycle w` is the affine constant `C_w` of the parity word `w`:
`U^K n = (3 ^ R * n + C_w) / 2 ^ K` on the cylinder of `w`. -/
def cocycle : List Bool → ℕ
  | [] => 0
  | b :: v => (if b then 3 ^ ones v else 0) + 2 * cocycle v

@[simp] theorem ones_nil : ones [] = 0 := rfl

@[simp] theorem ones_cons_true (v : List Bool) : ones (true :: v) = 1 + ones v := rfl

@[simp] theorem ones_cons_false (v : List Bool) : ones (false :: v) = ones v := by
  simp [ones]

@[simp] theorem cocycle_nil : cocycle [] = 0 := rfl

@[simp] theorem cocycle_cons_true (v : List Bool) :
    cocycle (true :: v) = 3 ^ ones v + 2 * cocycle v := rfl

@[simp] theorem cocycle_cons_false (v : List Bool) :
    cocycle (false :: v) = 2 * cocycle v := by
  simp [cocycle]

theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp
  | cons b u ih => cases b <;> simp [ih, Nat.add_assoc]

/-- **The affine cocycle law.**  Concatenating parity words composes their
affine maps: `C_{uv} = 3 ^ R_v * C_u + 2 ^ K_u * C_v`. -/
theorem cocycle_append (u v : List Bool) :
    cocycle (u ++ v) = 3 ^ ones v * cocycle u + 2 ^ u.length * cocycle v := by
  induction u with
  | nil => simp
  | cons b u ih =>
      cases b <;>
        simp only [List.cons_append, cocycle_cons_true, cocycle_cons_false,
          ones_append, List.length_cons, ih, pow_add, pow_succ] <;>
        ring

/-! ## Cylinders -/

/-- `parityWord n k` is the chronological parity word of the first `k` shortcut
steps starting at `n`. -/
def parityWord : ℕ → ℕ → List Bool
  | _, 0 => []
  | n, k + 1 => decide (Odd n) :: parityWord (shortcutStep n) k

@[simp] theorem parityWord_zero (n : ℕ) : parityWord n 0 = [] := rfl

theorem parityWord_succ (n k : ℕ) :
    parityWord n (k + 1) = decide (Odd n) :: parityWord (shortcutStep n) k := rfl

/-- `n` lies in the cylinder of `w`: its first `w.length` shortcut parities are
exactly `w`. -/
def InCylinder (w : List Bool) (n : ℕ) : Prop := parityWord n w.length = w

instance decidableInCylinder (w : List Bool) : DecidablePred (InCylinder w) :=
  fun n => decidable_of_iff (parityWord n w.length = w) Iff.rfl

@[simp] theorem inCylinder_nil (n : ℕ) : InCylinder [] n := rfl

theorem inCylinder_cons_iff (b : Bool) (v : List Bool) (n : ℕ) :
    InCylinder (b :: v) n ↔ decide (Odd n) = b ∧ InCylinder v (shortcutStep n) := by
  unfold InCylinder
  rw [List.length_cons, parityWord_succ]
  constructor
  · intro h
    exact ⟨(List.cons.injEq _ _ _ _ ▸ h).1, (List.cons.injEq _ _ _ _ ▸ h).2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-! ## The affine action on a cylinder -/

private theorem two_mul_shortcutStep_of_odd {n : ℕ} (h : Odd n) :
    2 * shortcutStep n = 3 * n + 1 := by
  rw [shortcutStep_of_odd h]
  obtain ⟨k, hk⟩ := h
  omega

private theorem two_mul_shortcutStep_of_even {n : ℕ} (h : Even n) :
    2 * shortcutStep n = n := by
  rw [shortcutStep_of_even h]
  obtain ⟨k, hk⟩ := h
  omega

/-- One-step form of the affine action: the linear form of `b :: v` at `n`
is twice the linear form of `v` at `shortcutStep n`. -/
private theorem step_cocycle (b : Bool) (v : List Bool) (n : ℕ)
    (hb : decide (Odd n) = b) :
    3 ^ ones (b :: v) * n + cocycle (b :: v)
      = 2 * (3 ^ ones v * shortcutStep n + cocycle v) := by
  cases b
  · have hev : Even n := Nat.not_odd_iff_even.mp (of_decide_eq_false hb)
    have h2 : 2 * shortcutStep n = n := two_mul_shortcutStep_of_even hev
    simp only [ones_cons_false, cocycle_cons_false]
    conv_lhs => rw [← h2]
    ring
  · have hod : Odd n := of_decide_eq_true hb
    have h2 : 2 * shortcutStep n = 3 * n + 1 := two_mul_shortcutStep_of_odd hod
    simp only [ones_cons_true, cocycle_cons_true]
    conv_rhs =>
      rw [show 2 * (3 ^ ones v * shortcutStep n + cocycle v)
            = 3 ^ ones v * (2 * shortcutStep n) + 2 * cocycle v from by ring, h2]
    ring

/-- **The affine action.**  On the cylinder of `w` the `K`-fold shortcut map is
the affine map `n ↦ (3 ^ R * n + C) / 2 ^ K`. -/
theorem affine (w : List Bool) (n : ℕ) (h : InCylinder w n) :
    (shortcutStep^[w.length] n) * 2 ^ w.length = 3 ^ ones w * n + cocycle w := by
  induction w generalizing n with
  | nil => simp
  | cons b v ih =>
      obtain ⟨hb, hv⟩ := (inCylinder_cons_iff b v n).mp h
      rw [List.length_cons, Function.iterate_succ_apply, step_cocycle b v n hb,
        ← ih (shortcutStep n) hv]
      ring

/-! ## The cylinder congruence, bidirectionally -/

private theorem odd_pow_three (m : ℕ) : Odd ((3 : ℕ) ^ m) := Odd.pow (by decide)

private theorem parity_of_dvd {b : Bool} {v : List Bool} {n : ℕ}
    (h : 2 ∣ 3 ^ ones (b :: v) * n + cocycle (b :: v)) : decide (Odd n) = b := by
  obtain ⟨p, hp⟩ := odd_pow_three (ones (b :: v))
  rw [hp, show (2 * p + 1) * n = 2 * (p * n) + n from by ring] at h
  cases b
  · rw [cocycle_cons_false] at h
    exact decide_eq_false (by rw [Nat.not_odd_iff_even, Nat.even_iff]; omega)
  · obtain ⟨q, hq⟩ := odd_pow_three (ones v)
    rw [cocycle_cons_true, hq] at h
    exact decide_eq_true (by rw [Nat.odd_iff]; omega)

/-- **The cylinder congruence.**  An integer has first-`K` shortcut parities
equal to `w` if and only if `3 ^ R * n + C ≡ 0 (mod 2 ^ K)`.  Both directions. -/
theorem inCylinder_iff (w : List Bool) (n : ℕ) :
    InCylinder w n ↔ 2 ^ w.length ∣ 3 ^ ones w * n + cocycle w := by
  constructor
  · intro h
    exact ⟨shortcutStep^[w.length] n, by rw [← affine w n h]; ring⟩
  · intro h
    induction w generalizing n with
    | nil => exact inCylinder_nil n
    | cons b v ih =>
        have hdvd2 : 2 ∣ 3 ^ ones (b :: v) * n + cocycle (b :: v) :=
          dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero v.length))
            (by simpa using h)
        have hb : decide (Odd n) = b := parity_of_dvd hdvd2
        rw [List.length_cons, step_cocycle b v n hb,
          show (2 : ℕ) ^ (v.length + 1) = 2 * 2 ^ v.length from by ring] at h
        exact (inCylinder_cons_iff b v n).mpr
          ⟨hb, ih (shortcutStep n) ((Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h)⟩

/-- Two lifts of the same cylinder are congruent modulo `2 ^ K`. -/
theorem modEq_of_inCylinder {w : List Bool} {m n : ℕ}
    (hm : InCylinder w m) (hn : InCylinder w n) : m ≡ n [MOD 2 ^ w.length] := by
  have hm' : 3 ^ ones w * m + cocycle w ≡ 0 [MOD 2 ^ w.length] :=
    (Nat.modEq_zero_iff_dvd).mpr ((inCylinder_iff w m).mp hm)
  have hn' : 3 ^ ones w * n + cocycle w ≡ 0 [MOD 2 ^ w.length] :=
    (Nat.modEq_zero_iff_dvd).mpr ((inCylinder_iff w n).mp hn)
  have hmul : 3 ^ ones w * m ≡ 3 ^ ones w * n [MOD 2 ^ w.length] :=
    Nat.ModEq.add_right_cancel' (cocycle w) (hm'.trans hn'.symm)
  refine Nat.ModEq.cancel_left_of_coprime ?_ hmul
  have : Nat.Coprime (2 ^ w.length) (3 ^ ones w) :=
    Nat.Coprime.pow _ _ (by decide)
  exact this

/-- A cylinder meets `[0, 2 ^ K)` in at most one point. -/
theorem lift_unique {w : List Bool} {m n : ℕ} (hm : InCylinder w m)
    (hn : InCylinder w n) (hm2 : m < 2 ^ w.length) (hn2 : n < 2 ^ w.length) :
    m = n := by
  have h := modEq_of_inCylinder hm hn
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hn2] at h

/-- A cylinder meets `[0, 2 ^ K)`: since `3 ^ R` is a unit modulo `2 ^ K`, the
congruence `3 ^ R * n + C ≡ 0` is solvable. -/
theorem exists_lift_lt (w : List Bool) : ∃ n, n < 2 ^ w.length ∧ InCylinder w n := by
  have : NeZero (2 ^ w.length) := ⟨by positivity⟩
  have hco : Nat.Coprime (3 ^ ones w) (2 ^ w.length) := Nat.Coprime.pow _ _ (by decide)
  refine ⟨(-(cocycle w : ZMod (2 ^ w.length)) *
      ((3 ^ ones w : ℕ) : ZMod (2 ^ w.length))⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [inCylinder_iff]
  refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hA : ((3 ^ ones w : ℕ) : ZMod (2 ^ w.length)) *
      ((3 ^ ones w : ℕ) : ZMod (2 ^ w.length))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hco
  linear_combination (-(cocycle w : ZMod (2 ^ w.length))) * hA

theorem exists_lift (w : List Bool) : ∃ n, InCylinder w n :=
  let ⟨n, _, hn⟩ := exists_lift_lt w; ⟨n, hn⟩

/-- The least nonnegative lift of the cylinder of `w`. -/
def leastLift (w : List Bool) : ℕ := Nat.find (exists_lift w)

theorem leastLift_mem (w : List Bool) : InCylinder w (leastLift w) :=
  Nat.find_spec (exists_lift w)

theorem leastLift_le {w : List Bool} {n : ℕ} (h : InCylinder w n) : leastLift w ≤ n :=
  Nat.find_min' (exists_lift w) h

theorem leastLift_lt (w : List Bool) : leastLift w < 2 ^ w.length := by
  obtain ⟨n, hn, hmem⟩ := exists_lift_lt w
  exact lt_of_le_of_lt (leastLift_le hmem) hn

/-- Every lift of the cylinder below `2 ^ K` is *the* least lift. -/
theorem eq_leastLift {w : List Bool} {n : ℕ} (h : InCylinder w n)
    (hlt : n < 2 ^ w.length) : n = leastLift w :=
  lift_unique h (leastLift_mem w) hlt (leastLift_lt w)

theorem parityWord_of_zero (k : ℕ) : parityWord 0 k = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [parityWord_succ, show shortcutStep 0 = 0 from by simp [shortcutStep],
        ih, List.replicate_succ]
      simp

/-- If `w` contains an odd step then its least lift is positive, hence it is the
least *positive* representative of the residue class. -/
theorem leastLift_pos {w : List Bool} (h : true ∈ w) : 0 < leastLift w := by
  rcases Nat.eq_zero_or_pos (leastLift w) with h0 | h0
  · exfalso
    have hmem := leastLift_mem w
    rw [h0, InCylinder, parityWord_of_zero] at hmem
    rw [← hmem] at h
    simpa using List.eq_of_mem_replicate h
  · exact h0

/-! ## The endpoint identity -/

/-- The contraction denominator `D = 2 ^ K - 3 ^ R`, as an integer. -/
def denom (w : List Bool) : ℤ := 2 ^ w.length - 3 ^ ones w

/-- The endpoint shift `δ = U^K n - n`, as an integer. -/
def shift (w : List Bool) (n : ℕ) : ℤ := (shortcutStep^[w.length] n : ℤ) - n

/-- **The endpoint identity** `D * n = C - δ * 2 ^ K`.  Specialised to the least
positive lift `x` it says `D * x = C - δ * 2 ^ K`; in particular `δ ≤ 0` is
exactly `x ≥ C / D`, the real fixed point of the affine map. -/
theorem endpoint_identity {w : List Bool} {n : ℕ} (h : InCylinder w n) :
    denom w * n = (cocycle w : ℤ) - shift w n * 2 ^ w.length := by
  have hz : ((shortcutStep^[w.length] n : ℕ) : ℤ) * 2 ^ w.length
      = 3 ^ ones w * n + cocycle w := by
    exact_mod_cast congrArg (fun m : ℕ => (m : ℤ)) (affine w n h)
  simp only [denom, shift]
  linear_combination hz

/-! ## Lift monotonicity -/

/-- **Lift monotonicity.**  If the word contracts (`3 ^ R < 2 ^ K`) and its least
lift does not expand, then every strictly larger lift of the same cylinder
strictly contracts.  Hence non-expansion at the least lift implies
non-expansion at every lift. -/
theorem lt_of_leastLift_lt {w : List Bool} (hcon : 3 ^ ones w < 2 ^ w.length)
    (hx : shortcutStep^[w.length] (leastLift w) ≤ leastLift w)
    {n : ℕ} (hn : InCylinder w n) (hlt : leastLift w < n) :
    shortcutStep^[w.length] n < n := by
  obtain ⟨j, hj⟩ : 2 ^ w.length ∣ n - leastLift w :=
    (Nat.modEq_iff_dvd' hlt.le).mp (modEq_of_inCylinder (leastLift_mem w) hn)
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · omega
    · exact h
  have hn' : n = leastLift w + 2 ^ w.length * j := by omega
  have hax := affine w (leastLift w) (leastLift_mem w)
  have han := affine w n hn
  rw [hn'] at han
  have hkey : shortcutStep^[w.length] n * 2 ^ w.length
      = (shortcutStep^[w.length] (leastLift w) + 3 ^ ones w * j) * 2 ^ w.length := by
    rw [hn', han]
    have : 3 ^ ones w * (leastLift w + 2 ^ w.length * j) + cocycle w
        = (3 ^ ones w * leastLift w + cocycle w) + 3 ^ ones w * j * 2 ^ w.length := by
      ring
    rw [this, ← hax]
    ring
  have hcancel : shortcutStep^[w.length] n
      = shortcutStep^[w.length] (leastLift w) + 3 ^ ones w * j :=
    Nat.eq_of_mul_eq_mul_right (by positivity) hkey
  have hmul : 3 ^ ones w * j < 2 ^ w.length * j := by
    exact Nat.mul_lt_mul_of_lt_of_le hcon (le_refl j) hjpos
  omega

/-! ## The run reduction -/

theorem ones_replicate_true (r : ℕ) : ones (List.replicate r true) = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, ones_cons_true, ih]; omega

theorem cocycle_replicate_true (r : ℕ) :
    cocycle (List.replicate r true) + 2 ^ r = 3 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [List.replicate_succ, cocycle_cons_true, ones_replicate_true, pow_succ,
        pow_succ]
      omega

theorem ones_replicate_false (r : ℕ) : ones (List.replicate r false) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, ones_cons_false, ih]

theorem cocycle_replicate_false (r : ℕ) : cocycle (List.replicate r false) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, cocycle_cons_false, ih]

section Run

variable {r : ℕ} {v w : List Bool}

theorem length_run (hw : w = List.replicate r true ++ v) : w.length = r + v.length := by
  rw [hw, List.length_append, List.length_replicate]

theorem ones_run (hw : w = List.replicate r true ++ v) : ones w = r + ones v := by
  rw [hw, ones_append, ones_replicate_true]

/-- The linear form `L = C_v - 3 ^ (R_v)` of the reduction: for a word beginning
with `r` odd steps, `C_w - 3 ^ R = 2 ^ r * L`. -/
theorem cocycle_sub_run (hw : w = List.replicate r true ++ v) :
    (cocycle w : ℤ) - 3 ^ ones w = 2 ^ r * ((cocycle v : ℤ) - 3 ^ ones v) := by
  have hrep : ((cocycle (List.replicate r true) : ℕ) : ℤ) = 3 ^ r - 2 ^ r := by
    have := cocycle_replicate_true r
    have : ((cocycle (List.replicate r true) : ℕ) : ℤ) + 2 ^ r = 3 ^ r := by
      exact_mod_cast congrArg (fun m : ℕ => (m : ℤ)) this
    linarith
  rw [hw, cocycle_append, ones_append, ones_replicate_true, List.length_replicate]
  push_cast [hrep]
  ring

/-- Every lift of a word beginning with `r` odd steps is `≡ -1 (mod 2 ^ r)`. -/
theorem two_pow_dvd_succ (hw : w = List.replicate r true ++ v) {n : ℕ}
    (hn : InCylinder w n) : 2 ^ r ∣ n + 1 := by
  have hcw : cocycle w
      = 3 ^ ones v * cocycle (List.replicate r true) + 2 ^ r * cocycle v := by
    rw [hw, cocycle_append, List.length_replicate]
  have hkey : 3 ^ ones w * (n + 1) + 2 ^ r * cocycle v
      = (3 ^ ones w * n + cocycle w) + 2 ^ r * 3 ^ ones v := by
    rw [hcw, ones_run hw, pow_add, ← cocycle_replicate_true r]
    ring
  have hdvdK : 2 ^ w.length ∣ 3 ^ ones w * n + cocycle w := (inCylinder_iff w n).mp hn
  have hrK : 2 ^ r ∣ 2 ^ w.length := pow_dvd_pow 2 (by rw [length_run hw]; omega)
  have hdvd : 2 ^ r ∣ 3 ^ ones w * (n + 1) := by
    have h1 : 2 ^ r ∣ (3 ^ ones w * n + cocycle w) + 2 ^ r * 3 ^ ones v :=
      Dvd.dvd.add (hrK.trans hdvdK) ⟨3 ^ ones v, rfl⟩
    rw [← hkey] at h1
    exact (Nat.dvd_add_right ⟨cocycle v, rfl⟩).mp (by rwa [Nat.add_comm] at h1)
  exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow _ _ (by decide)) hdvd)

/-- The cofactor `t` with `x = 2 ^ r * t - 1`, and its exact range `1 ≤ t ≤ M`. -/
theorem exists_cofactor (hw : w = List.replicate r true ++ v) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ 2 ^ v.length ∧ (leastLift w : ℤ) + 1 = 2 ^ r * t := by
  obtain ⟨s, hs⟩ := two_pow_dvd_succ hw (leastLift_mem w)
  refine ⟨(s : ℤ), ?_, ?_, ?_⟩
  · have : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · omega
      · exact h
    exact_mod_cast this
  · have hlt := leastLift_lt w
    rw [length_run hw, pow_add] at hlt
    have hs' : 2 ^ r * s ≤ 2 ^ r * 2 ^ v.length := by omega
    have hr : 0 < 2 ^ r := Nat.two_pow_pos r
    have : s ≤ 2 ^ v.length := Nat.le_of_mul_le_mul_left hs' hr
    exact_mod_cast this
  · exact_mod_cast congrArg (fun m : ℕ => (m : ℤ)) hs

private theorem reduction_algebra (K r : ℕ) (X t L M C P delta : ℤ)
    (hK : (2 : ℤ) ^ K = 2 ^ r * M)
    (hE : (2 ^ K - P) * X = C - delta * 2 ^ K)
    (hT : X + 1 = 2 ^ r * t)
    (hL : C - P = 2 ^ r * L) :
    (2 ^ K - P) * t = L - (delta - 1) * M := by
  have h2 : (2 : ℤ) ^ r * ((2 ^ K - P) * t) = 2 ^ r * (L - (delta - 1) * M) := by
    linear_combination hE + hL + (1 - delta) * hK - (2 ^ K - P) * hT
  exact mul_left_cancel₀ (by positivity) h2

/-- **The exact reduction.**  For a word `w = 1^r v` beginning with `r ≥ 1` odd
steps, writing the least lift as `x = 2 ^ r * t - 1`, the endpoint shift `δ`
satisfies the exact linear identity `D * t = L - (δ - 1) * M`, with
`L = C_v - 3 ^ (R_v)` and `M = 2 ^ (K - r)`. -/
theorem reduction (hw : w = List.replicate r true ++ v) {t : ℤ}
    (ht : (leastLift w : ℤ) + 1 = 2 ^ r * t) :
    denom w * t
      = ((cocycle v : ℤ) - 3 ^ ones v) - (shift w (leastLift w) - 1) * 2 ^ v.length := by
  have hK : (2 : ℤ) ^ w.length = 2 ^ r * 2 ^ v.length := by
    rw [length_run hw, pow_add]
  have hE := endpoint_identity (leastLift_mem w)
  simp only [denom] at hE ⊢
  exact reduction_algebra w.length r (leastLift w) t
    ((cocycle v : ℤ) - 3 ^ ones v) (2 ^ v.length) (cocycle w) (3 ^ ones w)
    (shift w (leastLift w)) hK hE ht (cocycle_sub_run hw)

/-- **The converse reduction.**  Any integer solution of the reduction identity
inside the cofactor range `1 ≤ t ≤ M` really is realised: it produces the least
lift of the cylinder, whose endpoint shift is exactly `δ`. -/
theorem reduction_converse (hw : w = List.replicate r true ++ v) {t delta : ℤ}
    (ht1 : 1 ≤ t) (htM : t ≤ 2 ^ v.length)
    (heq : denom w * t
      = ((cocycle v : ℤ) - 3 ^ ones v) - (delta - 1) * 2 ^ v.length) :
    ((leastLift w : ℤ) + 1 = 2 ^ r * t) ∧ shift w (leastLift w) = delta := by
  have hK : (2 : ℤ) ^ w.length = 2 ^ r * 2 ^ v.length := by
    rw [length_run hw, pow_add]
  have hrpos : (0 : ℤ) < 2 ^ r := by positivity
  -- the candidate lift
  set X : ℤ := 2 ^ r * t - 1 with hX
  have h2r : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hX0 : 0 ≤ X := by
    have h1 : (1 : ℤ) ≤ 2 ^ r * t := by nlinarith
    simp only [hX]
    linarith
  have hXlt : X < 2 ^ w.length := by
    have : 2 ^ r * t ≤ 2 ^ r * 2 ^ v.length := by
      exact mul_le_mul_of_nonneg_left htM (le_of_lt hrpos)
    simp only [hX]
    rw [hK]
    linarith
  set x : ℕ := X.toNat with hx
  have hxX : (x : ℤ) = X := Int.toNat_of_nonneg hX0
  have haff : (3 : ℤ) ^ ones w * x + cocycle w = 2 ^ w.length * (x + delta) := by
    have hL := cocycle_sub_run hw
    simp only [denom] at heq
    rw [hxX, hX]
    linear_combination hL - 2 ^ r * heq + (1 - delta) * hK
  have hdvd : 2 ^ w.length ∣ 3 ^ ones w * x + cocycle w := by
    have : ((2 : ℤ) ^ w.length) ∣ ((3 ^ ones w * x + cocycle w : ℕ) : ℤ) := by
      push_cast
      exact ⟨(x : ℤ) + delta, haff⟩
    exact_mod_cast this
  have hmem : InCylinder w x := (inCylinder_iff w x).mpr hdvd
  have hxlt : x < 2 ^ w.length := by
    have hcast : (x : ℤ) < ((2 ^ w.length : ℕ) : ℤ) := by
      push_cast
      rw [hxX]
      exact hXlt
    exact_mod_cast hcast
  have hxleast : x = leastLift w := eq_leastLift hmem hxlt
  refine ⟨?_, ?_⟩
  · rw [← hxleast, hxX, hX]; ring
  · -- endpoint shift
    have hy := affine w x hmem
    have hy' : ((shortcutStep^[w.length] x : ℕ) : ℤ) * 2 ^ w.length
        = 3 ^ ones w * x + cocycle w := by
      exact_mod_cast congrArg (fun m : ℕ => (m : ℤ)) hy
    have hyy : ((shortcutStep^[w.length] x : ℕ) : ℤ) = x + delta := by
      have h2 : ((shortcutStep^[w.length] x : ℕ) : ℤ) * 2 ^ w.length
          = (x + delta) * 2 ^ w.length := by rw [hy', haff]; ring
      exact mul_right_cancel₀ (by positivity) h2
    simp only [shift, ← hxleast, hyy]
    ring

end Run

/-! ## The closed one-run case

For a word with a single one-run, `w = 1^a 0^b`, the linear form is `L = -1`
and the reduction closes with no transcendence input: a positive endpoint shift
would force `D * t = -1 - (δ - 1) * 2 ^ b < 0` with `D ≥ 1` and `t ≥ 1`.
The argument never uses `a ≥ 1`, so `a = 0` (the all-even word) is included. -/

theorem single_run_no_expansion {a b : ℕ} {w : List Bool}
    (hw : w = List.replicate a true ++ List.replicate b false)
    (hcon : 3 ^ ones w < 2 ^ w.length) :
    shortcutStep^[w.length] (leastLift w) ≤ leastLift w := by
  obtain ⟨t, ht1, htM, ht⟩ := exists_cofactor hw
  have hred := reduction hw ht
  rw [cocycle_replicate_false, ones_replicate_false] at hred
  set delta : ℤ := shift w (leastLift w) with hdelta
  by_contra hcontra
  have hpos : 1 ≤ delta := by
    have : leastLift w < shortcutStep^[w.length] (leastLift w) := by omega
    simp only [hdelta, shift]
    have : (leastLift w : ℤ) < (shortcutStep^[w.length] (leastLift w) : ℤ) := by
      exact_mod_cast this
    linarith
  have hD : 1 ≤ denom w := by
    simp only [denom]
    have : (3 : ℤ) ^ ones w < 2 ^ w.length := by exact_mod_cast hcon
    linarith
  have hDt : 1 ≤ denom w * t := by nlinarith
  have hMnn : (0 : ℤ) ≤ (delta - 1) * 2 ^ (List.replicate b false).length :=
    mul_nonneg (by linarith) (by positivity)
  rw [Nat.cast_zero, pow_zero] at hred
  linarith

/-- **The one-run first-return theorem.**  A word with a single one-run that
contracts overall never expands any positive lift of its cylinder: the least
lift is non-expanding, and every larger lift strictly contracts. -/
theorem single_run_nonexpanding {a b : ℕ} {w : List Bool}
    (hw : w = List.replicate a true ++ List.replicate b false)
    (hcon : 3 ^ ones w < 2 ^ w.length) {n : ℕ} (hn : InCylinder w n) :
    shortcutStep^[w.length] n ≤ n := by
  have hx := single_run_no_expansion hw hcon
  rcases eq_or_lt_of_le (leastLift_le hn) with heq | hlt
  · rw [← heq]; exact hx
  · exact le_of_lt (lt_of_leastLift_lt hcon hx hn hlt)

/-! ## Small sanity checks -/

example : cocycle [true, true, false, false] = 5 := rfl

example : ones [true, true, false, false] = 2 := rfl

example : InCylinder [true, true, false, false] 3 := by decide

/-- The worked example `w = 1100`: `K = 4`, `R = 2`, `C_w = 5`, `D = 7`,
`x_w = 3`, `U^4 3 = 2`, `δ = -1`, and `D * x_w = 7 * 3 = 21 = 5 + 16`. -/
example : leastLift [true, true, false, false] = 3 :=
  (eq_leastLift (by decide) (by norm_num)).symm

example : denom [true, true, false, false] = 7 := by decide

example : shift [true, true, false, false] 3 = -1 := by decide

end FirstReturn

end Collatz
