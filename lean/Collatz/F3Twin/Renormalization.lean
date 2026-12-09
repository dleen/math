import Mathlib

/-!
# The F₃[T] twin: the exact 6-step renormalization

Source: `artifacts/race-ck-1021/invent-r3/twin-proof/ARGUMENT.md`, Theorem 1 and its
proof in §1.

Over `F₃[T]` (here `(ZMod 3)[X]`, `T = X`) the twin map is
`S(x) = (x − a₀)/T + [a₀ = 1]·T·x`, `a₀ = x(0)`.  With `y = T⁶`,
`D = T(1 − T²)(1 − T³)` and `ι(a) = 1 + a(T⁶)·D(T)`, Theorem 1 states
`S⁶ ∘ ι = ι ∘ R` on `F₃[y]`, where `R` is the twin-type map

| `a(0)` | `R(a)`                    | 6-letter `S`-word |
|--------|---------------------------|-------------------|
| 0      | `(1+y)a/y`                | 101010            |
| 1      | `((1+y)²a + 2 + y)/y`     | 111111            |
| 2      | `((1+y)a + 1)/y`          | 121021            |

The polynomial `a ∈ F₃[y]` is represented by a polynomial in `X`, and `a(T⁶)` is
`expand (ZMod 3) 6 a`.  Exact division by `y` (resp. `T`) is `divX`; the lemmas
`X_mul_R_of_coeff_zero_eq_*` and `X_mul_S_of_coeff_zero_eq_*` check that each
branch is the stated exact quotient.

**Proof structure.**  `S_add_X_mul` is the affinity of one step:
`S(P + T·Q) = S(P) + m·Q` with `m = 1 + T²` on class 1 and `m = 1` otherwise.
Iterating it (`S_iterate_ofList_add`) splits `S⁶(b + T⁶·Q)` into the orbit of the
bottom block `b` plus `(1 + T²)^k·Q`, with `k` the number of class-1 letters.
The three bottom blocks `1`, `1 + D`, `1 + 2D` are concrete coefficient lists, and
their six-step orbits and words are evaluated by `decide` on a list model of `S`
(`stepL`), proved equal to `S` by `S_ofList`.  The Frobenius identity
`(1 + T²)³ = 1 + T⁶` closes each case.

Main results: `S_iterate_six_iota` (Theorem 1) and `S_iterate_six_mul_seed`
(`x_{6m} = ι(R^m(1))` for the seed `1102201`).

Kernel-checked proofs using the standard logical foundations.
-/

namespace Collatz.F3Twin

open Polynomial

/-! ## Definitions -/

/-- The twin map `S(x) = (x − a₀)/T + [a₀ = 1]·T·x` on `F₃[T]`. -/
noncomputable def S (x : (ZMod 3)[X]) : (ZMod 3)[X] :=
  divX x + if x.coeff 0 = 1 then X * x else 0

/-- `D = T + 2T³ + 2T⁴ + T⁶ = T(1 − T²)(1 − T³)`. -/
noncomputable def D : (ZMod 3)[X] := X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6

/-- `ι(a) = 1 + a(T⁶)·D(T)`. -/
noncomputable def iota (a : (ZMod 3)[X]) : (ZMod 3)[X] :=
  1 + expand (ZMod 3) 6 a * D

/-- The induced map `R` on `F₃[y]` of ARGUMENT.md Theorem 1, branched on `a(0)`;
each branch is an exact division by `y`. -/
noncomputable def R (a : (ZMod 3)[X]) : (ZMod 3)[X] :=
  if a.coeff 0 = 0 then divX ((1 + X) * a)
  else if a.coeff 0 = 1 then divX ((1 + X) ^ 2 * a + 2 + X)
  else divX ((1 + X) * a + 1)

/-! ## Characteristic-3 and `divX` helpers -/

theorem three_eq_zero : (3 : (ZMod 3)[X]) = 0 := by
  have h := CharP.cast_eq_zero (ZMod 3)[X] 3
  rwa [Nat.cast_ofNat] at h

theorem zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c
  decide

@[simp] theorem coeff_zero_C_add_X_mul (c : ZMod 3) (f : (ZMod 3)[X]) :
    (C c + X * f).coeff 0 = c := by
  rw [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]

theorem divX_C_add_X_mul (c : ZMod 3) (f : (ZMod 3)[X]) : divX (C c + X * f) = f := by
  ext n
  rw [coeff_divX, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]

theorem divX_X_mul (f : (ZMod 3)[X]) : divX (X * f) = f := by
  have h := divX_C_add_X_mul 0 f
  rwa [C_0, zero_add] at h

theorem coeff_zero_X_mul_add_C (b : (ZMod 3)[X]) (c : ZMod 3) :
    (X * b + C c).coeff 0 = c := by
  rw [coeff_add, coeff_X_mul_zero, coeff_C_zero, zero_add]

/-- `D = T(1 − T²)(1 − T³)` in `F₃[T]`. -/
theorem D_eq_factored : D = X * (1 - X ^ 2) * (1 - X ^ 3) := by
  unfold D
  linear_combination (X ^ 3 + X ^ 4) * three_eq_zero

/-! ## The three branches of `S` and `R` are the stated exact quotients -/

theorem X_mul_S_of_coeff_zero_eq_zero {x : (ZMod 3)[X]} (h : x.coeff 0 = 0) :
    X * S x = x := by
  have hx := X_mul_divX_add x
  rw [h, C_0, add_zero] at hx
  rw [S, h, ite_eq_right (show ¬ ((0 : ZMod 3) = 1) by decide), add_zero, hx]

theorem X_mul_S_of_coeff_zero_eq_one {x : (ZMod 3)[X]} (h : x.coeff 0 = 1) :
    X * S x = (1 + X ^ 2) * x + 2 := by
  have hx := X_mul_divX_add x
  rw [h, C_1] at hx
  rw [S, h, ite_eq_left rfl]
  linear_combination hx - three_eq_zero

theorem X_mul_S_of_coeff_zero_eq_two {x : (ZMod 3)[X]} (h : x.coeff 0 = 2) :
    X * S x = x + 1 := by
  have hx := X_mul_divX_add x
  rw [h, C_ofNat] at hx
  rw [S, h, ite_eq_right (show ¬ ((2 : ZMod 3) = 1) by decide), add_zero]
  linear_combination hx - three_eq_zero

theorem R_X_mul_add_C_zero (b : (ZMod 3)[X]) : R (X * b + C 0) = (1 + X) * b := by
  have hnum : (1 + X) * (X * b + C 0) = C 0 + X * ((1 + X) * b) := by
    rw [C_0]
    ring
  rw [R, coeff_zero_X_mul_add_C, ite_eq_left rfl, hnum, divX_C_add_X_mul]

theorem R_X_mul_add_C_one (b : (ZMod 3)[X]) : R (X * b + C 1) = (1 + X) ^ 2 * b + X := by
  have hnum : (1 + X) ^ 2 * (X * b + C 1) + 2 + X = C 0 + X * ((1 + X) ^ 2 * b + X) := by
    rw [C_0, C_1]
    linear_combination (1 + X) * three_eq_zero
  rw [R, coeff_zero_X_mul_add_C, ite_eq_right (show ¬ ((1 : ZMod 3) = 0) by decide),
    ite_eq_left rfl, hnum, divX_C_add_X_mul]

theorem R_X_mul_add_C_two (b : (ZMod 3)[X]) : R (X * b + C 2) = (1 + X) * b + 2 := by
  have hnum : (1 + X) * (X * b + C 2) + 1 = C 0 + X * ((1 + X) * b + 2) := by
    rw [C_0, C_ofNat]
    linear_combination three_eq_zero
  rw [R, coeff_zero_X_mul_add_C, ite_eq_right (show ¬ ((2 : ZMod 3) = 0) by decide),
    ite_eq_right (show ¬ ((2 : ZMod 3) = 1) by decide), hnum, divX_C_add_X_mul]

theorem X_mul_R_of_coeff_zero_eq_zero {a : (ZMod 3)[X]} (h : a.coeff 0 = 0) :
    X * R a = (1 + X) * a := by
  have ha := X_mul_divX_add a
  rw [h] at ha
  rw [← ha, R_X_mul_add_C_zero, C_0]
  ring

theorem X_mul_R_of_coeff_zero_eq_one {a : (ZMod 3)[X]} (h : a.coeff 0 = 1) :
    X * R a = (1 + X) ^ 2 * a + 2 + X := by
  have ha := X_mul_divX_add a
  rw [h] at ha
  rw [← ha, R_X_mul_add_C_one, C_1]
  linear_combination (-(1 + X)) * three_eq_zero

theorem X_mul_R_of_coeff_zero_eq_two {a : (ZMod 3)[X]} (h : a.coeff 0 = 2) :
    X * R a = (1 + X) * a + 1 := by
  have ha := X_mul_divX_add a
  rw [h] at ha
  rw [← ha, R_X_mul_add_C_two, C_ofNat]
  linear_combination -three_eq_zero

/-! ## Affinity of `S` (ARGUMENT.md §1 (ii)) -/

/-- One step of `S` is affine in the part divisible by `T`, with multiplier `1 + T²` on
class 1 and `1` otherwise. -/
theorem S_add_X_mul (P Q : (ZMod 3)[X]) :
    S (P + X * Q) = S P + (if P.coeff 0 = 1 then (1 + X ^ 2) * Q else Q) := by
  have h0 : (P + X * Q).coeff 0 = P.coeff 0 := by
    rw [coeff_add, coeff_X_mul_zero, add_zero]
  have h1 : divX (P + X * Q) = divX P + Q := by
    rw [divX_add, divX_X_mul]
  simp only [S, h0, h1]
  split_ifs <;> ring

/-! ## A list model of `S` for concrete bottom blocks -/

/-- The polynomial with coefficient list `l`, lowest degree first. -/
noncomputable def ofList : List (ZMod 3) → (ZMod 3)[X]
  | [] => 0
  | c :: l => C c + X * ofList l

/-- Coefficientwise sum of coefficient lists. -/
def addL : List (ZMod 3) → List (ZMod 3) → List (ZMod 3)
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

/-- `S` on coefficient lists: drop the constant term, and on class 1 add `T·x`. -/
def stepL : List (ZMod 3) → List (ZMod 3)
  | [] => []
  | c :: l => if c = 1 then addL l (0 :: c :: l) else l

/-- The number of class-1 letters among the first `n` letters of the list orbit. -/
def onesL : ℕ → List (ZMod 3) → ℕ
  | 0, _ => 0
  | n + 1, l => (if l.headD 0 = 1 then 1 else 0) + onesL n (stepL l)

theorem ofList_addL : ∀ l m : List (ZMod 3), ofList (addL l m) = ofList l + ofList m
  | [], _ => by simp only [addL, ofList, zero_add]
  | _ :: _, [] => by simp only [addL, ofList, add_zero]
  | _ :: l, _ :: m => by
      simp only [addL, ofList, ofList_addL l m, C_add]
      ring

theorem coeff_zero_ofList : ∀ l : List (ZMod 3), (ofList l).coeff 0 = l.headD 0
  | [] => by simp [ofList]
  | _ :: _ => by simp [ofList]

theorem S_ofList : ∀ l : List (ZMod 3), S (ofList l) = ofList (stepL l)
  | [] => by simp [S, ofList, stepL]
  | _ :: _ => by
      simp only [S, ofList, coeff_zero_C_add_X_mul, divX_C_add_X_mul, stepL]
      split_ifs
      · simp only [ofList_addL, ofList, C_0]
        ring
      · rw [add_zero]

/-- `n` steps of `S` on `b + Tⁿ·Q`: the bottom block `b` runs its own orbit and `Q` picks up
`(1 + T²)^k`, `k` the number of class-1 letters of the orbit of `b`. -/
theorem S_iterate_ofList_add (n : ℕ) : ∀ (l : List (ZMod 3)) (Q : (ZMod 3)[X]),
    S^[n] (ofList l + X ^ n * Q) = ofList (stepL^[n] l) + (1 + X ^ 2) ^ onesL n l * Q := by
  induction n with
  | zero =>
      intro l Q
      simp [onesL]
  | succ n ih =>
      intro l Q
      have hx : X ^ (n + 1) * Q = X * (X ^ n * Q) := by ring
      change S^[n] (S (ofList l + X ^ (n + 1) * Q)) =
        ofList (stepL^[n] (stepL l)) + (1 + X ^ 2) ^ onesL (n + 1) l * Q
      rw [hx, S_add_X_mul, S_ofList, coeff_zero_ofList]
      by_cases h : l.headD 0 = 1
      · rw [ite_eq_left h, show (1 + X ^ 2) * (X ^ n * Q) = X ^ n * ((1 + X ^ 2) * Q) by ring, ih]
        simp only [onesL, ite_eq_left h]
        ring
      · rw [ite_eq_right h, ih]
        simp only [onesL, ite_eq_right h]
        ring

/-! ## The three bottom blocks (ARGUMENT.md §1 (iv)), evaluated by `decide` -/

/-- Block `E = 1` (`a(0) = 0`): word `101010`, returns to `1`. -/
theorem classes_E : (List.range 6).map (fun j => (stepL^[j] [1]).headD 0) = [1, 0, 1, 0, 1, 0] := by
  decide

theorem stepL_six_E : stepL^[6] [1] = [1] := by decide

theorem onesL_six_E : onesL 6 [1] = 3 := by decide

/-- Block `1 + D = 1102201` (`a(0) = 1`): word `111111`, ends at `1 + T⁶·D`. -/
theorem classes_A :
    (List.range 6).map (fun j => (stepL^[j] [1, 1, 0, 2, 2, 0, 1]).headD 0) =
      [1, 1, 1, 1, 1, 1] := by
  decide

theorem stepL_six_A :
    stepL^[6] [1, 1, 0, 2, 2, 0, 1] = [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 1] := by
  decide

theorem onesL_six_A : onesL 6 [1, 1, 0, 2, 2, 0, 1] = 6 := by decide

/-- Block `1 + 2D ≡ 1201102` (`a(0) = 2`): word `121021`, a fixed point of `S⁶`. -/
theorem classes_G :
    (List.range 6).map (fun j => (stepL^[j] [1, 2, 0, 1, 1, 0, 2]).headD 0) =
      [1, 2, 1, 0, 2, 1] := by
  decide

theorem stepL_six_G : stepL^[6] [1, 2, 0, 1, 1, 0, 2] = [1, 2, 0, 1, 1, 0, 2] := by decide

theorem onesL_six_G : onesL 6 [1, 2, 0, 1, 1, 0, 2] = 3 := by decide

/-! ## Theorem 1 -/

/-- Frobenius on the block multiplier: `(1 + T²)³ = 1 + T⁶` in characteristic 3. -/
theorem one_add_X_sq_pow_three : (1 + X ^ 2 : (ZMod 3)[X]) ^ 3 = 1 + X ^ 6 := by
  linear_combination (X ^ 2 + X ^ 4) * three_eq_zero

theorem iota_X_mul_add_C (b : (ZMod 3)[X]) (c : ZMod 3) :
    iota (X * b + C c) = (1 + C c * D) + X ^ 6 * (D * expand (ZMod 3) 6 b) := by
  simp only [iota, map_add, map_mul, expand_X, expand_C]
  ring

theorem S_iterate_six_iota_X_mul_add_C (b : (ZMod 3)[X]) (c : ZMod 3) :
    S^[6] (iota (X * b + C c)) = iota (R (X * b + C c)) := by
  have h3 := three_eq_zero
  rw [iota_X_mul_add_C]
  rcases zmod3_cases c with rfl | rfl | rfl
  · -- `a(0) = 0`: bottom block `1`, word `101010`, three climbs
    have hP : (1 + C 0 * D : (ZMod 3)[X]) = ofList [1] := by
      simp only [ofList, C_0, C_1, zero_mul, add_zero, mul_zero]
    rw [hP, S_iterate_ofList_add, stepL_six_E, onesL_six_E, one_add_X_sq_pow_three,
      R_X_mul_add_C_zero]
    simp only [iota, ofList, map_mul, map_add, map_one, expand_X, mul_zero, add_zero]
    ring
  · -- `a(0) = 1`: bottom block `1 + D`, word `111111`, six climbs
    have hP : (1 + C 1 * D : (ZMod 3)[X]) = ofList [1, 1, 0, 2, 2, 0, 1] := by
      simp only [ofList, C_0, C_1, C_ofNat, D, mul_zero, add_zero]
      ring
    rw [hP, S_iterate_ofList_add, stepL_six_A, onesL_six_A,
      show (1 + X ^ 2 : (ZMod 3)[X]) ^ 6 = ((1 + X ^ 2) ^ 3) ^ 2 by ring,
      one_add_X_sq_pow_three, R_X_mul_add_C_one]
    simp only [iota, ofList, map_mul, map_add, map_pow, map_one, expand_X, C_0, C_ofNat, D,
      mul_zero, add_zero]
    ring
  · -- `a(0) = 2`: bottom block `1 + 2D`, word `121021`, three climbs
    have hP : (1 + C 2 * D : (ZMod 3)[X]) = ofList [1, 2, 0, 1, 1, 0, 2] := by
      simp only [ofList, C_0, C_1, C_ofNat, D, mul_zero, add_zero]
      linear_combination (X ^ 3 + X ^ 4) * h3
    rw [hP, S_iterate_ofList_add, stepL_six_G, onesL_six_G, one_add_X_sq_pow_three,
      R_X_mul_add_C_two]
    simp only [iota, ofList, map_mul, map_add, map_one, map_ofNat, expand_X, C_0, D, mul_zero,
      add_zero]
    linear_combination (-(X ^ 3 + X ^ 4)) * h3

/-- **Theorem 1** (ARGUMENT.md): `S⁶ ∘ ι = ι ∘ R` on `F₃[y]`. -/
theorem S_iterate_six_iota (a : (ZMod 3)[X]) : S^[6] (iota a) = iota (R a) := by
  have h := S_iterate_six_iota_X_mul_add_C (divX a) (a.coeff 0)
  rwa [X_mul_divX_add] at h

/-- Iterated form: `S^{6m}(ι a) = ι(R^m a)`. -/
theorem S_iterate_six_mul_iota (a : (ZMod 3)[X]) (m : ℕ) :
    S^[6 * m] (iota a) = iota (R^[m] a) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
      rw [show 6 * (m + 1) = 6 * m + 6 by ring, Function.iterate_add_apply, S_iterate_six_iota]
      exact ih (R a)

/-- The seed `1102201 = 1 + T + 2T³ + 2T⁴ + T⁶` is `ι(1)`. -/
theorem iota_one : iota 1 = 1 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6 := by
  simp only [iota, map_one, one_mul, D]
  ring

/-- The seed orbit: `x_{6m} = ι(R^m(1))`. -/
theorem S_iterate_six_mul_seed (m : ℕ) :
    S^[6 * m] (1 + X + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6) = iota (R^[m] 1) := by
  rw [← iota_one, S_iterate_six_mul_iota]


end Collatz.F3Twin
