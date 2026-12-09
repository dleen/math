import Collatz.CycleWordEquivalence

/-!
# N04 finite word signatures and the signed slope cocycle

The chronological signature `(length, ones, cocycle)` determines a Boolean
word.  The proof reuses the exact positive-shortcut cylinder congruence and
one legal cylinder lift from `FirstReturn`.

The same natural cocycle is the constant in the signed minus-map formula
`2^K B_K = 3^R B_0 - C_w`.  We give both an arbitrary characteristic-zero-field affine-word
evaluation and the existing legal integer minus-map interpretation.  No raw
compact-kernel, stationary-measure or infinite-tree theorem is asserted here.
-/

namespace Collatz.N04WordSignature

open FirstReturn (ones cocycle InCylinder parityWord)

/-- Equal length, odd count and affine cocycle determine the entire word. -/
theorem word_eq_of_signature {u v : List Bool}
    (hlen : u.length = v.length) (hones : ones u = ones v)
    (hcocycle : cocycle u = cocycle v) : u = v := by
  let n := FirstReturn.leastLift u
  have hu : InCylinder u n := FirstReturn.leastLift_mem u
  have hdiv : 2 ^ u.length ∣ 3 ^ ones u * n + cocycle u :=
    (FirstReturn.inCylinder_iff u n).mp hu
  have hv : InCylinder v n := (FirstReturn.inCylinder_iff v n).mpr (by
    simpa only [← hlen, ← hones, ← hcocycle] using hdiv)
  change parityWord n u.length = u at hu
  change parityWord n v.length = v at hv
  calc
    u = parityWord n u.length := hu.symm
    _ = parityWord n v.length := by rw [hlen]
    _ = v := hv

/-- The unrestricted finite signature includes its chronological length. -/
def signature (w : List Bool) : ℕ × ℕ × ℕ :=
  (w.length, ones w, cocycle w)

/-- The finite signature map is injective, including the empty word. -/
theorem signature_injective : Function.Injective signature := by
  intro u v h
  have hlen := congrArg (fun z : ℕ × ℕ × ℕ => z.1) h
  have hones := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h
  have hcocycle := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
  exact word_eq_of_signature hlen hones hcocycle

/-- On a fixed-length class, the pair `(ones, cocycle)` determines the word. -/
theorem signature_pair_eq_iff {u v : List Bool} (hlen : u.length = v.length) :
    (ones u, cocycle u) = (ones v, cocycle v) ↔ u = v := by
  constructor
  · intro h
    exact word_eq_of_signature hlen (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro h
    rw [h]

/-- Appending one bit gives exactly the accumulator used for `C_w` in N04. -/
theorem cocycle_append_bit (w : List Bool) (b : Bool) :
    cocycle (w ++ [b]) =
      if b then 3 * cocycle w + 2 ^ w.length else cocycle w := by
  rw [FirstReturn.cocycle_append]
  cases b <;> simp [FirstReturn.ones, FirstReturn.cocycle]

/-- The odd count follows the same chronological append convention. -/
theorem ones_append_bit (w : List Bool) (b : Bool) :
    ones (w ++ [b]) = ones w + if b then 1 else 0 := by
  rw [FirstReturn.ones_append]
  cases b <;> simp [FirstReturn.ones]

/-- A literal signed-slope branch. This does not assert its parity legality. -/
def affineMinusStep {𝕂 : Type*} [Field 𝕂] (b : Bool) (x : 𝕂) : 𝕂 :=
  if b then (3 * x - 1) / 2 else x / 2

/-- Apply a chronological word of literal field-valued signed-slope branches. -/
def affineMinusWord {𝕂 : Type*} [Field 𝕂] : List Bool → 𝕂 → 𝕂
  | [], x => x
  | b :: v, x => affineMinusWord v (affineMinusStep b x)

/-- The cleared-denominator signed branch identity in characteristic zero. -/
theorem two_mul_affineMinusStep {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (b : Bool) (x : 𝕂) :
    2 * affineMinusStep b x = if b then 3 * x - 1 else x := by
  have htwo : (2 : 𝕂) ≠ 0 := by norm_num
  cases b <;>
    simp only [affineMinusStep, Bool.false_eq_true, ite_false, ite_true] <;>
    field_simp [htwo]

/-- Exact signed-slope identity for every word over any characteristic-zero field. -/
theorem affineMinusWord_identity {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (w : List Bool) (x : 𝕂) :
    (2 : 𝕂) ^ w.length * affineMinusWord w x =
      (3 : 𝕂) ^ ones w * x - (cocycle w : 𝕂) := by
  induction w generalizing x with
  | nil => simp [affineMinusWord]
  | cons b v ih =>
      have hi := ih (affineMinusStep b x)
      have hs := two_mul_affineMinusStep b x
      rw [affineMinusWord, List.length_cons]
      cases b
      · simp only [Bool.false_eq_true, ite_false] at hs
        simp only [FirstReturn.ones_cons_false, FirstReturn.cocycle_cons_false,
          Nat.cast_mul, Nat.cast_ofNat, pow_succ]
        linear_combination (2 : 𝕂) * hi + (3 : 𝕂) ^ ones v * hs
      · simp only [ite_true] at hs
        simp only [FirstReturn.ones_cons_true, FirstReturn.cocycle_cons_true,
          Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          pow_add, pow_succ]
        linear_combination (2 : 𝕂) * hi + (3 : 𝕂) ^ ones v * hs

/-- Explicit closed formula with the same `C_w`, including illegal words. -/
theorem affineMinusWord_eq {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (w : List Bool) (x : 𝕂) :
    affineMinusWord w x =
      ((3 : 𝕂) ^ ones w * x - (cocycle w : 𝕂)) / (2 : 𝕂) ^ w.length := by
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : 𝕂) ≠ 0))).mpr
  simpa only [mul_comm] using affineMinusWord_identity w x

/-- Literal word evaluation composes in chronological append order. -/
theorem affineMinusWord_append {𝕂 : Type*} [Field 𝕂]
    (u v : List Bool) (x : 𝕂) :
    affineMinusWord (u ++ v) x = affineMinusWord v (affineMinusWord u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, affineMinusWord, ih]

/-- A same-length endpoint collision gives its exact signed affine equation. -/
theorem affineMinusWord_collision_identity {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    {u v : List Bool} (hlen : u.length = v.length) (x : 𝕂)
    (hend : affineMinusWord u x = affineMinusWord v x) :
    ((3 : 𝕂) ^ ones u - (3 : 𝕂) ^ ones v) * x =
      (cocycle u : 𝕂) - (cocycle v : 𝕂) := by
  have hu := affineMinusWord_identity u x
  have hv := affineMinusWord_identity v x
  rw [hlen, hend] at hu
  linear_combination hv - hu

/-- At fixed length and odd count, distinct signed affine words never merge. -/
theorem word_eq_of_equal_count_endpoint {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    {u v : List Bool} (hlen : u.length = v.length) (hones : ones u = ones v)
    (x : 𝕂) (hend : affineMinusWord u x = affineMinusWord v x) : u = v := by
  have hcol := affineMinusWord_collision_identity hlen x hend
  rw [hones, sub_self, zero_mul] at hcol
  have hc : (cocycle u : 𝕂) = (cocycle v : 𝕂) := sub_eq_zero.mp hcol.symm
  have hnat : cocycle u = cocycle v := by exact_mod_cast hc
  exact word_eq_of_signature hlen hones hnat

/-- The signed integer cylinder is exactly the minus-cocycle congruence. -/
theorem signed_follows_iff_dvd (w : List Bool) (x : ℤ) :
    CycleWordEquivalence.Follows 3 (-1) w x ↔
      (2 : ℤ) ^ w.length ∣ (3 : ℤ) ^ ones w * x - (cocycle w : ℤ) := by
  simpa [CycleWordEquivalence.cw_three, sub_eq_add_neg] using
    (CycleWordEquivalence.follows_iff_dvd
      (by norm_num : Odd (3 : ℤ)) (by norm_num : Odd (-1 : ℤ)) w x)

/-- Legal signed integer trajectories use exactly the same word cocycle. -/
theorem signed_affine (w : List Bool) (x : ℤ)
    (hw : CycleWordEquivalence.Follows 3 (-1) w x) :
    (2 : ℤ) ^ w.length * (DReflection.U 3 (-1))^[w.length] x =
      (3 : ℤ) ^ ones w * x - (cocycle w : ℤ) := by
  simpa [CycleWordEquivalence.cw_three, sub_eq_add_neg] using
    (CycleWordEquivalence.affine
      (by norm_num : Odd (3 : ℤ)) (by norm_num : Odd (-1 : ℤ)) w x hw)

/-- Sign reflection preserves every chronological parity letter. -/
theorem signed_reflection_word (x : ℤ) (k : ℕ) :
    DReflection.word 3 (-1) (-x) k = DReflection.word 3 1 x k := by
  simpa using DReflection.word_neg
    (by norm_num : Odd (3 : ℤ)) (by norm_num : Odd (1 : ℤ)) x k

/-- Legal plus-map words at `x` are legal minus-map words at `-x`. -/
theorem signed_follows_reflection (w : List Bool) (x : ℤ) :
    CycleWordEquivalence.Follows 3 (-1) w (-x) ↔
      CycleWordEquivalence.Follows 3 1 w x := by
  unfold CycleWordEquivalence.Follows
  rw [signed_reflection_word]

/-! Boundary and chronological-coefficient controls. -/

example : signature [] = (0, 0, 0) := rfl

example : signature [true, true, false, false] = (4, 2, 5) := rfl

example : affineMinusWord [true, false] (-1 : ℚ) = -1 := by
  norm_num [affineMinusWord, affineMinusStep]

end Collatz.N04WordSignature
