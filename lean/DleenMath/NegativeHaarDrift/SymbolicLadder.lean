import DleenMath.NegativeHaarDrift.BinaryReplay
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.ReduceModChar

/-! # The cubic binary return ladder

We work in the paper's coordinate `Q * f + 1`. The decreasing scales
and the three bottom words use polynomial identities with denominators
cleared, so each identity controls the actual polynomial orbit.
-/

namespace DleenMath.NegativeHaarDrift.SymbolicLadder

open Polynomial
open Binary (Q V start returnState)
open BinaryReplay (oddCount)

local notation "P" => (ZMod 2)[X]
local notation "x" => (X : P)
local notation "u" => (1 + x)

private theorem add_self (p : P) : p + p = 0 := by
  rw [← two_mul]
  have h : (2 : P) = 0 := CharP.cast_eq_zero P 2
  rw [h, zero_mul]

private theorem xor_cancel (a b : P) : a + (a + b) = b := by
  rw [← add_assoc, add_self, zero_add]

private theorem coeff_one_one : (1 : P).coeff 1 = 0 := by
  rw [← C_1, coeff_C]
  simp

private theorem u_degree : (u : P).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree
  · simp only [coeff_add, coeff_one_one, coeff_X_one, zero_add]
    exact one_ne_zero
private theorem u_ne : u ≠ 0 := by
  intro h
  simpa [h] using u_degree

private theorem u_pow_degree (b : ℕ) : (u ^ b).natDegree = b := by
  rw [natDegree_pow, u_degree, mul_one]

private theorem u_coeff (b : ℕ) : (u ^ b).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero]

private theorem frob {s : ℕ} (hs : ∃ j : ℕ, s = 2 ^ j) : u ^ s = 1 + x ^ s := by
  obtain ⟨j, rfl⟩ := hs
  simpa using add_pow_char_pow (1 : P) x 2 j

private theorem isPow_mul_two {s : ℕ} (hs : ∃ j : ℕ, s = 2 ^ j) :
    ∃ j : ℕ, 2 * s = 2 ^ j := by
  obtain ⟨j, rfl⟩ := hs
  exact ⟨j + 1, by rw [pow_succ']⟩

/-- The affine polynomial coordinate of the paper. -/
noncomputable def coord (f : P) : P := Q * f + 1

theorem coord_start (M : ℕ) : coord (start M) = returnState M := by
  rw [coord, Binary.Q_mul_start, add_assoc, add_self, add_zero]

private theorem coord_inj : Function.Injective coord := by
  intro f g h
  exact mul_left_cancel₀ Binary.Q_monic.ne_zero (add_right_cancel h)

private theorem coord_degree (f : P) (hf : f ≠ 0) : (coord f).natDegree = f.natDegree + 3 := by
  have h := natDegree_mul Binary.Q_monic.ne_zero hf
  rw [Binary.Q_natDegree] at h
  rw [coord, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, h]; omega), h]
  omega

private theorem degree_of_scaled {b d : ℕ} {f : P}
    (h : b + d + 3 ≤ (u ^ b * coord f).natDegree) (_hd : 0 < d) : d ≤ f.natDegree := by
  by_cases hf : f = 0
  · subst f
    simp [coord] at h
    omega
  · have hc : coord f ≠ 0 := by
      intro hz
      have := coord_degree f hf
      simp [hz] at this
    rw [natDegree_mul (pow_ne_zero _ u_ne) hc, u_pow_degree, coord_degree f hf] at h
    omega

private inductive Letter
  | A | a | E | e
  deriving DecidableEq

private noncomputable def multiplier : Letter → P
  | .A | .a => u ^ 3
  | .E | .e => 1

private noncomputable def correction : Letter → P
  | .A => 0
  | .a => x * Q
  | .E => 1 + x ^ 2
  | .e => 1 + x + x ^ 4

private theorem cubic_coeffs : (u ^ 3 : P) = 1 + x + x ^ 2 + x ^ 3 := by
  ring_nf
  reduce_mod_char

private theorem coeff_one_mul (p q : P) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

private theorem bit (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h c

private theorem low_decomposition (p : P) :
    p = x ^ 2 * divX (divX p) + (C (p.coeff 0) + x * C (p.coeff 1)) := by
  calc
    p = x * divX p + C (p.coeff 0) := (X_mul_divX_add p).symm
    _ = _ := by
      conv_lhs => rw [← X_mul_divX_add (divX p)]
      simp only [coeff_divX, zero_add]
      ring

/-- A cleared affine identity determines the branch as well as its output.
The denominator has constant coefficient one. -/
private theorem scaled_step (l : Letter) {D B : P} {f : P} (hD : D.coeff 0 = 1)
    (h : D * (multiplier l * coord f + correction l) = x ^ 2 * B) :
    D * coord (V f) = B ∧
      (f.coeff 0 = 1 ↔ l = .A ∨ l = .a) := by
  let S := multiplier l * coord f + correction l
  have h0 : S.coeff 0 = 0 := by
    have hh := congrArg (fun p : P => p.coeff 0) h
    simpa [S, mul_coeff_zero, hD] using hh
  have h1 : S.coeff 1 = 0 := by
    have hh := congrArg (fun p : P => p.coeff 1) h
    change (D * S).coeff 1 = _ at hh
    rw [coeff_one_mul, hD, h0, mul_zero, add_zero, one_mul] at hh
    simpa [coeff_X_pow_mul'] using hh
  have hr : f.coeff 0 = 1 ↔ l = .A ∨ l = .a := by
    cases l <;> rcases bit (f.coeff 0) with hc | hc <;>
      simp [S, multiplier, correction, coord, Q, cubic_coeffs, hc, mul_coeff_zero] at h0 ⊢ <;>
      reduce_mod_char at h0 ⊢ <;> contradiction
  refine ⟨?_, hr⟩
  have hm :
      (if f.coeff 0 = 1 then Binary.cubic else 1) = multiplier l := by
    cases l <;> simp_all [multiplier, Binary.cubic]
  let g := multiplier l * f
  have hv : V f = divX (divX g) := by simp [V, hm, g]
  have hg0 : g.coeff 0 = f.coeff 0 := by
    cases l <;> simp [g, multiplier, u_coeff, mul_coeff_zero]
  have hg1 : g.coeff 1 = f.coeff 1 + (if l = .A ∨ l = .a then f.coeff 0 else 0) := by
    cases l <;> simp [g, multiplier, cubic_coeffs, coeff_one_mul, coeff_one_one]
  have hfc1 : f.coeff 1 = (if l = .A ∨ l = .e then 1 else 0) := by
    cases l <;> rcases bit (f.coeff 0) with hc0 | hc0 <;>
      rcases bit (f.coeff 1) with hc1 | hc1 <;>
      simp [S, multiplier, correction, coord, Q, cubic_coeffs, coeff_one_mul,
        mul_coeff_zero, coeff_one_one, hc0, hc1] at h0 h1 ⊢ <;>
      reduce_mod_char at h0 h1 ⊢ <;> contradiction
  have hn : x ^ 2 * coord (V f) = multiplier l * coord f + correction l := by
    rw [coord, hv, show x ^ 2 * (Q * divX (divX g) + 1) =
        Q * (x ^ 2 * divX (divX g)) + x ^ 2 by ring]
    conv_rhs => rw [coord, mul_add, mul_one, show multiplier l * (Q * f) = Q * g by dsimp [g]; ring]
    conv_rhs => rw [low_decomposition g]
    rw [hg0, hg1, hfc1]
    cases l <;>
      simp only [multiplier, correction, reduceCtorEq, true_or, or_true, or_self,
        ite_true, ite_false, iff_true, iff_false] at hr ⊢
    · rw [hr, show (1 + 1 : ZMod 2) = 0 by decide, Q]
      simp only [C_0, C_1]
      ring_nf
      reduce_mod_char
    · rw [hr, zero_add, Q]
      simp only [C_1]
      ring_nf
      reduce_mod_char
    · have hzero : f.coeff 0 = 0 := by rcases bit (f.coeff 0) with hh | hh <;> simp_all
      rw [hzero, add_zero, Q]
      simp only [C_0]
      ring_nf
      reduce_mod_char
    · have hzero : f.coeff 0 = 0 := by rcases bit (f.coeff 0) with hh | hh <;> simp_all
      rw [hzero, add_zero, Q]
      simp only [C_0, C_1]
      ring_nf
      reduce_mod_char
  apply mul_left_cancel₀ (a := x ^ 2) (by simp)
  rw [mul_left_comm, hn, h]

private theorem V_degree_odd {f : P} (hf : f.coeff 0 = 1) :
    (V f).natDegree = f.natDegree + 1 := by
  have hn : f ≠ 0 := by intro h; simp [h] at hf
  rw [V, ite_eq_left hf, Binary.cubic, natDegree_divX_eq_natDegree_tsub_one, natDegree_divX_eq_natDegree_tsub_one,
    natDegree_mul (pow_ne_zero _ u_ne) hn]
  change (u ^ 3).natDegree + f.natDegree - 1 - 1 = _
  rw [u_pow_degree]
  omega

private theorem V_degree_even {f : P} (hf : f.coeff 0 ≠ 1) :
    (V f).natDegree = f.natDegree - 2 := by
  rw [V, ite_eq_right hf, one_mul, natDegree_divX_eq_natDegree_tsub_one,
    natDegree_divX_eq_natDegree_tsub_one]
  omega

private theorem V_degree_drop (f : P) : f.natDegree ≤ (V f).natDegree + 2 := by
  by_cases hf : f.coeff 0 = 1
  · rw [V_degree_odd hf]; omega
  · rw [V_degree_even hf]; omega

private theorem iterate_degree_drop (f : P) (n : ℕ) :
    f.natDegree ≤ (V^[n] f).natDegree + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := V_degree_drop (V^[n] f)
    rw [Function.iterate_succ_apply']
    omega

private theorem runA {D B : P} {f : P} (hD : D.coeff 0 = 1) (n : ℕ)
    (h : D * coord f = x ^ (2 * n) * B) :
    D * coord (V^[n] f) = u ^ (3 * n) * B ∧
      ∀ i ≤ n, f.natDegree ≤ (V^[i] f).natDegree := by
  induction n generalizing f B with
  | zero => simpa using h
  | succ n ih =>
    have hs : D * (multiplier .A * coord f + correction .A) =
        x ^ 2 * (x ^ (2 * n) * (u ^ 3 * B)) := by
      simp only [multiplier, correction, add_zero]
      rw [mul_left_comm, h, show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
      ring
    obtain ⟨hstep, hodd⟩ := scaled_step .A hD hs
    obtain ⟨hout, hfloor⟩ := ih hstep
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, hout, show 3 * (n + 1) = 3 * n + 3 by omega, pow_add, mul_assoc]
    · intro i hi
      cases i with
      | zero => exact le_rfl
      | succ i =>
        rw [Function.iterate_succ_apply]
        have hd := V_degree_odd (hodd.mpr (Or.inl rfl))
        exact (by omega : f.natDegree ≤ (V f).natDegree).trans (hfloor i (by omega))

private theorem runE {D B : P} {f : P} (hD : D.coeff 0 = 1) (n : ℕ)
    (h : D * coord f = D + x ^ (2 * n) * B) :
    D * coord (V^[n] f) = D + B ∧
      ∀ i ≤ n, (V^[n] f).natDegree ≤ (V^[i] f).natDegree := by
  induction n generalizing f with
  | zero => simpa using h
  | succ n ih =>
    have hs : D * (multiplier .E * coord f + correction .E) =
        x ^ 2 * (D + x ^ (2 * n) * B) := by
      simp only [multiplier, correction, one_mul, mul_add, h, mul_one]
      rw [add_comm (2 * n) 2, pow_add]
      calc
        D + x ^ 2 * x ^ (2 * n) * B + (D + D * x ^ 2) =
            (D + D) + x ^ 2 * (D + x ^ (2 * n) * B) := by ring
        _ = _ := by rw [add_self, zero_add, mul_add]
    obtain ⟨hstep, heven⟩ := scaled_step .E hD hs
    obtain ⟨hout, hfloor⟩ := ih hstep
    rw [Function.iterate_succ_apply, hout]
    refine ⟨rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have hd := V_degree_even (by simpa using heven)
      exact (hfloor 0 (Nat.zero_le _)).trans (by simpa using (show (V f).natDegree ≤ f.natDegree by omega))
    | succ i => rw [Function.iterate_succ_apply]; exact hfloor i (by omega)

/-- An excursion segment records its endpoint and its degree bound at every time. -/
private def Floor (d n : ℕ) (f : P) : Prop :=
  ∀ i ≤ n, d ≤ (V^[i] f).natDegree

private theorem Floor.append {d n m : ℕ} {f : P}
    (h : Floor d n f) (h' : Floor d m (V^[n] f)) : Floor d (n + m) f := by
  intro i hi
  by_cases hh : i ≤ n
  · exact h i hh
  · rw [show i = (i - n) + n by omega, Function.iterate_add_apply]
    exact h' _ (by omega)

/-- One A/E pair, in cleared coordinates. -/
private theorem pair {a e b d : ℕ} {f T : P} (hd : 0 < d)
    (hstart : d ≤ f.natDegree) (hend : b + d + 3 ≤ T.natDegree)
    (h : u ^ (3 * a + b) * coord f =
      x ^ (2 * a) * (u ^ b + x ^ (2 * e) * (u ^ b + T))) :
    u ^ b * coord (V^[a + e] f) = T ∧ Floor d (a + e) f := by
  obtain ⟨ha, hfa⟩ := runA (u_coeff (3 * a + b)) a h
  rw [pow_add, mul_assoc] at ha
  have hb := mul_left_cancel₀ (pow_ne_zero (3 * a) u_ne) ha
  obtain ⟨he, hfe⟩ := runE (u_coeff b) e hb
  rw [xor_cancel] at he
  refine ⟨?_, Floor.append (fun i hi => hstart.trans (hfa i hi))
    (fun i hi => (degree_of_scaled (he ▸ hend) hd).trans (hfe i hi))⟩
  simpa only [add_comm a e, Function.iterate_add_apply] using he

private def Letter.weight : Letter → ℕ
  | .A | .a => 1
  | .E | .e => 0

private theorem multiplier_pow (l : Letter) : multiplier l = u ^ (3 * l.weight) := by
  cases l <;> simp [multiplier, Letter.weight]

/-- The fixed-word certificates track numerator polynomials over a shared unit denominator. -/
private inductive Anchor (b : ℕ) : ℕ → ℕ → P → P → Prop
  | nil (B : P) : Anchor b 0 0 B B
  | cons {n r : ℕ} {B B' F : P} (l : Letter)
      (h : multiplier l * B + u ^ b * correction l = x ^ 2 * B')
      (rest : Anchor b n r B' F) : Anchor b (n + 1) (r + l.weight) B F

private theorem Anchor.apply {b n r : ℕ} {B F R f : P}
    (word : Anchor b n r B F) (h : u ^ b * coord f = B + x ^ (2 * n) * R) :
    u ^ b * coord (V^[n] f) = F + u ^ (3 * r) * R := by
  induction word generalizing f R with
  | nil => simpa using h
  | @cons n r B B' F l hc _ ih =>
    have hs : u ^ b * (multiplier l * coord f + correction l) =
        x ^ 2 * (B' + x ^ (2 * n) * (multiplier l * R)) := by
      rw [mul_add, mul_left_comm, h, mul_add, add_right_comm, hc,
        show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
      ring
    rw [Function.iterate_succ_apply, ih (scaled_step l (u_coeff b) hs).1,
      multiplier_pow, Nat.mul_add, pow_add, mul_assoc]

/-- The bottom word for even exponents of M. -/
private theorem evenAnchor : Anchor 14 14 6 (x ^ 6) (0) := by
  refine
    .cons (B' := x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7) .A ?_ <|
    .cons (B' := x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8) .A ?_ <|
    .cons (B' := 1 + x + x ^ 8 + x ^ 9) .A ?_ <|
    .cons (B' := 1 + x + x ^ 3 + x ^ 5 + x ^ 6 + x ^ 9 + x ^ 11 + x ^ 13 + x ^ 14 + x ^ 16) .e ?_ <|
    .cons (B' := 1 + x ^ 4 + x ^ 5 + x ^ 12 + x ^ 13 + x ^ 16) .e ?_ <|
    .cons (B' := x ^ 2 + x ^ 3 + x ^ 10 + x ^ 11) .E ?_ <|
    .cons (B' := 1 + x ^ 4 + x ^ 8 + x ^ 12) .A ?_ <|
    .cons (B' := x ^ 2 + x ^ 6 + x ^ 10 + x ^ 14) .E ?_ <|
    .cons (B' := 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 11 + x ^ 12 + x ^ 13 + x ^ 14 + x ^ 15) .A ?_ <|
    .cons (B' := x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8 + x ^ 10 + x ^ 12 + x ^ 14 + x ^ 16) .e ?_ <|
    .cons (B' := 1 + x + x ^ 16 + x ^ 17) .A ?_ <|
    .cons (B' := 1 + x + x ^ 3 + x ^ 5 + x ^ 7 + x ^ 9 + x ^ 11 + x ^ 13 + x ^ 15 + x ^ 16) .e ?_ <|
    .cons (B' := 1 + x ^ 16) .e ?_ <|
    .cons (B' := 0) .E ?_ <|
    .nil _
  all_goals
    simp only [multiplier, correction]
    ring_nf
    reduce_mod_char

/-- The bottom word for odd exponents of M. -/
private theorem oddAnchor : Anchor 10 14 6 (x ^ 2 * (1 + x ^ 4 + x ^ 8)) (0) := by
  refine
    .cons (B' := 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 11) .A ?_ <|
    .cons (B' := x ^ 3 + x ^ 5 + x ^ 10 + x ^ 12) .e ?_ <|
    .cons (B' := x + x ^ 2 + x ^ 5 + x ^ 6 + x ^ 8 + x ^ 9 + x ^ 12 + x ^ 13) .A ?_ <|
    .cons (B' := 1 + x + x ^ 4 + x ^ 6 + x ^ 8 + x ^ 9 + x ^ 12 + x ^ 14) .a ?_ <|
    .cons (B' := 1 + x + x ^ 8 + x ^ 9) .e ?_ <|
    .cons (B' := 1 + x + x ^ 2 + x ^ 4 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 12) .e ?_ <|
    .cons (B' := x + x ^ 4 + x ^ 9 + x ^ 12) .e ?_ <|
    .cons (B' := x ^ 3 + x ^ 5 + x ^ 11 + x ^ 13) .a ?_ <|
    .cons (B' := x + x ^ 2 + x ^ 5 + x ^ 6 + x ^ 9 + x ^ 10 + x ^ 13 + x ^ 14) .A ?_ <|
    .cons (B' := 1 + x + x ^ 4 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 12 + x ^ 15) .a ?_ <|
    .cons (B' := 1 + x + x ^ 4 + x ^ 5 + x ^ 8 + x ^ 9 + x ^ 12 + x ^ 13) .e ?_ <|
    .cons (B' := 1 + x + x ^ 3 + x ^ 4 + x ^ 8 + x ^ 9 + x ^ 11 + x ^ 12) .e ?_ <|
    .cons (B' := 1 + x ^ 4 + x ^ 8 + x ^ 12) .e ?_ <|
    .cons (B' := 0) .E ?_ <|
    .nil _
  all_goals
    simp only [multiplier, correction, Q]
    ring_nf
    reduce_mod_char

/-- The word from the common final anchor. -/
private theorem lastAnchor : Anchor 21 16 7 (1) (u ^ 21) := by
  refine
    .cons (B' := 1 + x ^ 3 + x ^ 4 + x ^ 6 + x ^ 7 + x ^ 14 + x ^ 16 + x ^ 19 + x ^ 20 + x ^ 22 + x ^ 23) .e ?_ <|
    .cons (B' := 1 + x + x ^ 2 + x ^ 3 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 12 + x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19 + x ^ 21 + x ^ 22 + x ^ 23) .e ?_ <|
    .cons (B' := x ^ 2 + x ^ 10 + x ^ 18) .E ?_ <|
    .cons (B' := 1 + x + x ^ 2 + x ^ 3 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 11 + x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19) .A ?_ <|
    .cons (B' := x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 18 + x ^ 19 + x ^ 20 + x ^ 21) .E ?_ <|
    .cons (B' := 1 + x ^ 2 + x ^ 8 + x ^ 10 + x ^ 16 + x ^ 18 + x ^ 20 + x ^ 22) .A ?_ <|
    .cons (B' := x ^ 3 + x ^ 4 + x ^ 7 + x ^ 8 + x ^ 18 + x ^ 19 + x ^ 22 + x ^ 23) .e ?_ <|
    .cons (B' := x + x ^ 9 + x ^ 16 + x ^ 24) .A ?_ <|
    .cons (B' := 1 + x ^ 5 + x ^ 6 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 14 + x ^ 16 + x ^ 18 + x ^ 21 + x ^ 24 + x ^ 25) .a ?_ <|
    .cons (B' := 1 + x ^ 8 + x ^ 12 + x ^ 20) .e ?_ <|
    .cons (B' := 1 + x ^ 3 + x ^ 4 + x ^ 7 + x ^ 10 + x ^ 14 + x ^ 16 + x ^ 18 + x ^ 19 + x ^ 20 + x ^ 22 + x ^ 23) .e ?_ <|
    .cons (B' := 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 12 + x ^ 17 + x ^ 18 + x ^ 19 + x ^ 21 + x ^ 22 + x ^ 23) .e ?_ <|
    .cons (B' := x ^ 6 + x ^ 10 + x ^ 14 + x ^ 18) .E ?_ <|
    .cons (B' := x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 11 + x ^ 12 + x ^ 13 + x ^ 14 + x ^ 15 + x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19) .A ?_ <|
    .cons (B' := x ^ 2 + x ^ 4 + x ^ 18 + x ^ 20) .A ?_ <|
    .cons (B' := u ^ 21) .A ?_ <|
    .nil _
  all_goals
    simp only [multiplier, correction, Q]
    ring_nf
    reduce_mod_char

private theorem shift_degree (n : ℕ) {W : P} (hW : W ≠ 0) :
    (x ^ n * W).natDegree = n + W.natDegree := by
  rw [natDegree_mul (by simp) hW, natDegree_X_pow]

private theorem sparse_degree {n : ℕ} {W : P} (hW : W ≠ 0) (hpos : 0 < n + W.natDegree) :
    (1 + x ^ n * W).natDegree = n + W.natDegree := by
  rw [natDegree_add_eq_right_of_natDegree_lt, shift_degree n hW]
  rw [natDegree_one, shift_degree n hW]
  exact hpos

private theorem degree_ne_zero {W : P} (h : 0 < W.natDegree) : W ≠ 0 := by
  intro h0
  simp [h0] at h

private theorem fixed_floor {d n : ℕ} {f : P} (h : d + 2 * n ≤ f.natDegree) :
    Floor d n f := fun i hi => by
  have := iterate_degree_drop f i
  omega

/-- After the first fixed word, the remaining A-run, third word, and E-run. -/
private theorem finalRuns {a c L H d : ℕ} {W Ω f : P}
    (hd : 0 < d) (hw : d + 35 ≤ W.natDegree) (hΩ : d + 3 ≤ (1 + Ω).natDegree)
    (hL : 32 ≤ L) (hL2 : 2 * ((L - 32) / 2) = L - 32)
    (hH : H = 3 * a + c + 21) (hW : u ^ H * W = 1 + x ^ L * Ω)
    (h : coord f = x ^ (2 * a) * (u ^ c * W)) :
    coord (V^[a + 16 + (L - 32) / 2] f) = 1 + Ω ∧
      Floor d (a + 16 + (L - 32) / 2) f := by
  have wn : W ≠ 0 := degree_ne_zero (by omega)
  have hc : u ^ c * W ≠ 0 := mul_ne_zero (pow_ne_zero _ u_ne) wn
  have hs : d ≤ f.natDegree := by
    apply degree_of_scaled (b := 0) _ hd
    rw [pow_zero, one_mul, h, shift_degree _ hc, natDegree_mul (pow_ne_zero _ u_ne) wn, u_pow_degree]
    omega
  obtain ⟨ha, hfa⟩ := runA (D := 1) (by simp) a (by simpa using h)
  rw [one_mul, ← mul_assoc, ← pow_add] at ha
  have hb : u ^ 21 * coord (V^[a] f) = 1 + x ^ (2 * 16) * (x ^ (L - 32) * Ω) := by
    rw [ha, ← mul_assoc, ← pow_add, show 21 + (3 * a + c) = H by omega, hW,
      ← mul_assoc (x ^ _) (x ^ _), ← pow_add, show 2 * 16 + (L - 32) = L by omega]
  have hfb : Floor d 16 (V^[a] f) := by
    apply fixed_floor
    apply degree_of_scaled (b := 0) _ (by omega)
    rw [pow_zero, one_mul, ha, natDegree_mul (pow_ne_zero _ u_ne) wn, u_pow_degree]
    omega
  have he1 := lastAnchor.apply hb
  rw [show 3 * 7 = 21 by decide, ← mul_one_add] at he1
  have he2 := mul_left_cancel₀ (pow_ne_zero 21 u_ne) he1
  obtain ⟨he, hfe⟩ := runE (D := 1) (by simp) ((L - 32) / 2)
    (B := Ω) (f := V^[16] (V^[a] f)) (by simpa [hL2] using he2)
  rw [one_mul] at he
  have hfend : d ≤ (V^[(L - 32) / 2] (V^[16] (V^[a] f))).natDegree :=
    degree_of_scaled (b := 0) (by simpa only [pow_zero, one_mul, zero_add, he] using hΩ) hd
  have hfloor := (Floor.append (fun i hi => hs.trans (hfa i hi)) hfb).append
    (by simpa only [add_comm a 16, Function.iterate_add_apply] using
      (show Floor d ((L - 32) / 2) (V^[16] (V^[a] f)) from
        fun i hi => hfend.trans (hfe i hi)))
  refine ⟨?_, hfloor⟩
  rw [add_comm (a + 16), Function.iterate_add_apply, add_comm a 16, Function.iterate_add_apply, he]

/-- Apply either of the two 14-step words, then finish the half-return. -/
private theorem bottom {b a c L H d : ℕ} {B W Ω f : P}
    (word : Anchor b 14 6 B 0) (hbc : b + c = 18)
    (hd : 0 < d) (hw : d + 35 ≤ W.natDegree) (hΩ : d + 3 ≤ (1 + Ω).natDegree)
    (hL : 32 ≤ L) (hL2 : 2 * ((L - 32) / 2) = L - 32)
    (hH : H = 3 * a + c + 21) (hW : u ^ H * W = 1 + x ^ L * Ω)
    (hstart : d + 28 ≤ f.natDegree)
    (h : u ^ b * coord f = B + x ^ (28 + 2 * a) * W) :
    coord (V^[14 + (a + 16 + (L - 32) / 2)] f) = 1 + Ω ∧
      Floor d (14 + (a + 16 + (L - 32) / 2)) f := by
  have hh := word.apply (R := x ^ (2 * a) * W)
    (by simpa only [← mul_assoc, ← pow_add] using h)
  rw [zero_add, show 3 * 6 = b + c by omega, pow_add] at hh
  have hcoord : coord (V^[14] f) = x ^ (2 * a) * (u ^ c * W) := by
    apply mul_left_cancel₀ (pow_ne_zero b u_ne)
    rw [hh]
    ring
  obtain ⟨hout, hf⟩ := finalRuns hd hw hΩ hL hL2 hH hW hcoord
  refine ⟨?_, (fixed_floor hstart).append hf⟩
  simpa only [Nat.add_comm 14, Function.iterate_add_apply] using hout

private theorem degreeII {t v d : ℕ} {W f : P}
    (hw : d + 35 ≤ W.natDegree) (hv : 10 * t + 12 ≤ v)
    (h : u ^ (14 * t) * coord f = x ^ (6 * t) * (1 + x ^ v * W)) :
    d + 28 ≤ f.natDegree := by
  have wn : W ≠ 0 := degree_ne_zero (by omega)
  have hn : (1 + x ^ v * W).natDegree = v + W.natDegree := sparse_degree wn (by omega)
  apply degree_of_scaled (b := 14 * t) _ (by omega)
  rw [h, shift_degree _ (degree_ne_zero (by rw [hn]; omega)), hn]
  omega

private theorem degreeI {q v d : ℕ} {W : P}
    (hw : d + 35 ≤ W.natDegree) (hv : 12 * q ≤ v) :
    (x ^ (2 * q) * (1 + x ^ (4 * q) + x ^ (8 * q)) + x ^ (v - 2 * q) * W).natDegree =
      v - 2 * q + W.natDegree := by
  have wn : W ≠ 0 := degree_ne_zero (by omega)
  have hle : (x ^ (2 * q) * (1 + x ^ (4 * q) + x ^ (8 * q)) : P).natDegree ≤ 10 * q := by
    calc
      _ ≤ (x ^ (2 * q) : P).natDegree + (1 + x ^ (4 * q) + x ^ (8 * q) : P).natDegree :=
        natDegree_mul_le
      _ ≤ _ := by
        rw [natDegree_X_pow]
        have h₁ := natDegree_add_le (1 + x ^ (4 * q) : P) (x ^ (8 * q))
        have h₂ := natDegree_add_le (1 : P) (x ^ (4 * q))
        simp only [natDegree_one, natDegree_X_pow] at h₁ h₂
        omega
  rw [natDegree_add_eq_right_of_natDegree_lt, shift_degree _ wn]
  rw [shift_degree _ wn]
  -- In the application the perturbation exponent dominates the anchor degree.
  omega

private theorem u_six {q : ℕ} (hq : ∃ j : ℕ, q = 2 ^ j) :
    u ^ (10 * q) * (1 + x ^ (2 * q)) = 1 + x ^ (4 * q) + x ^ (8 * q) + x ^ (12 * q) := by
  rw [show 10 * q = (2 * q) * 5 by omega, pow_mul, frob (isPow_mul_two hq),
    show 4 * q = (2 * q) * 2 by omega, pow_mul,
    show 8 * q = (2 * q) * 4 by omega, pow_mul,
    show 12 * q = (2 * q) * 6 by omega, pow_mul]
  ring_nf
  reduce_mod_char

private theorem u_eight {q : ℕ} (hq : ∃ j : ℕ, q = 2 ^ j) :
    u ^ (14 * q) * (1 + x ^ (2 * q)) = 1 + x ^ (16 * q) := by
  rw [show 14 * q = (2 * q) * 7 by omega, pow_mul, frob (isPow_mul_two hq),
    show 16 * q = (2 * q) * 8 by omega, pow_mul]
  ring_nf
  reduce_mod_char

/-- Type II at scale 4q to type I at scale 2q. -/
private theorem descendI {q v d : ℕ} {W f : P} (hq : ∃ j : ℕ, q = 2 ^ j)
    (hd : 0 < d) (hw : d + 35 ≤ W.natDegree) (hv : 20 * q + 12 ≤ v)
    (hf : u ^ (28 * q) * coord f = x ^ (12 * q) * (1 + x ^ v * W)) :
    u ^ (10 * q) * coord (V^[7 * q] f) =
      x ^ (2 * q) * (1 + x ^ (4 * q) + x ^ (8 * q)) + x ^ (v - 2 * q) * W ∧
      Floor d (7 * q) f := by
  have hs := degreeII (t := 2 * q) (v := v) hw (by omega) (by
    simpa only [show 14 * (2 * q) = 28 * q by omega,
      show 6 * (2 * q) = 12 * q by omega] using hf)
  have hh := degreeI (q := q) hw (show 12 * q ≤ v by omega)
  have hpair : u ^ (3 * (6 * q) + 10 * q) * coord f =
      x ^ (2 * (6 * q)) * (u ^ (10 * q) + x ^ (2 * q) *
        (u ^ (10 * q) + (x ^ (2 * q) * (1 + x ^ (4 * q) + x ^ (8 * q)) +
          x ^ (v - 2 * q) * W))) := by
    rw [show 3 * (6 * q) + 10 * q = 28 * q by omega, hf,
      show 2 * (6 * q) = 12 * q by omega]
    congr 1
    -- Factor the common powers before cancelling in characteristic two.
    have hbase :
        u ^ (10 * q) + x ^ (2 * q) * u ^ (10 * q) =
          1 + x ^ (2 * q) * (x ^ (2 * q) * (1 + x ^ (4 * q) + x ^ (8 * q))) := by
      calc
        _ = u ^ (10 * q) * (1 + x ^ (2 * q)) := by ring
        _ = 1 + x ^ (4 * q) + x ^ (8 * q) + x ^ (12 * q) := u_six hq
        _ = _ := by
          rw [show 4 * q = (2 * q) * 2 by omega, pow_mul,
            show 8 * q = (2 * q) * 4 by omega, pow_mul,
            show 12 * q = (2 * q) * 6 by omega, pow_mul]
          ring
    have hv' : x ^ (2 * q) * (x ^ (v - 2 * q) * W) = x ^ v * W := by
      rw [← mul_assoc, ← pow_add, show 2 * q + (v - 2 * q) = v by omega]
    calc
      _ = 1 + x ^ v * W + (x ^ (2 * q) *
          (x ^ (2 * q) * (1 + x ^ (4 * q) + x ^ (8 * q))) +
          x ^ (2 * q) * (x ^ (2 * q) * (1 + x ^ (4 * q) + x ^ (8 * q)))) := by
        rw [add_self, add_zero]
      _ = _ := by rw [← hv']; linear_combination -hbase
  simpa only [show 6 * q + q = 7 * q by omega] using
    pair (a := 6 * q) (e := q) hd (by omega : d ≤ f.natDegree)
      (show 10 * q + d + 3 ≤ _ by rw [hh]; omega) hpair

/-- Two transitions, from scale 8q to scale 2q. -/
private theorem descendII {q v d : ℕ} {W f : P} (hq : ∃ j : ℕ, q = 2 ^ j)
    (hd : 0 < d) (hw : d + 35 ≤ W.natDegree) (hv : 40 * q + 12 ≤ v)
    (hf : u ^ (56 * q) * coord f = x ^ (24 * q) * (1 + x ^ v * W)) :
    u ^ (14 * q) * coord (V^[17 * q] f) =
      x ^ (6 * q) * (1 + x ^ (v - 16 * q) * W) ∧ Floor d (17 * q) f := by
  have hpow (a : ℕ) : a * (2 * q) = (a * 2) * q := (Nat.mul_assoc a 2 q).symm
  obtain ⟨hi, hfi⟩ := descendI (q := 2 * q) (isPow_mul_two hq) hd hw
    (by omega : 20 * (2 * q) + 12 ≤ v) (by simpa only [hpow] using hf)
  simp only [hpow] at hi hfi
  let T : P := x ^ (6 * q) * (1 + x ^ (v - 16 * q) * W)
  have wn : W ≠ 0 := degree_ne_zero (by omega)
  have hn := sparse_degree (n := v - 16 * q) wn (by omega)
  have hT : T.natDegree = 6 * q + (v - 16 * q + W.natDegree) := by
    rw [shift_degree _ (degree_ne_zero (by rw [hn]; omega)), hn]
  have hpair : u ^ (3 * (2 * q) + 14 * q) * coord (V^[14 * q] f) =
      x ^ (2 * (2 * q)) * (u ^ (14 * q) + x ^ (2 * q) * (u ^ (14 * q) + T)) := by
    rw [show 3 * (2 * q) + 14 * q = 20 * q by omega, hi,
      show 2 * (2 * q) = 4 * q by omega]
    have hb : u ^ (14 * q) + x ^ (2 * q) * u ^ (14 * q) = 1 + x ^ (16 * q) := by
      rw [← mul_comm (u ^ _) (x ^ _), ← mul_one_add, u_eight hq]
    have hp : x ^ (4 * q) * (x ^ (2 * q) * (x ^ (6 * q) * (x ^ (v - 16 * q) * W))) =
        x ^ (v - 4 * q) * W := by
      simp only [← mul_assoc, ← pow_add]
      congr 2
      omega
    have hz : x ^ (2 * q) * x ^ (6 * q) = x ^ (8 * q) := by rw [← pow_add]; congr 1; omega
    unfold T
    rw [← hp, ← hz]
    linear_combination -x ^ (4 * q) * hb
  obtain ⟨hout, hfloor⟩ := pair (a := 2 * q) (e := q) hd (hfi _ le_rfl)
    (show 14 * q + d + 3 ≤ T.natDegree by rw [hT]; omega) hpair
  have htime : 14 * q + (2 * q + q) = 17 * q := by omega
  refine ⟨?_, htime ▸ hfi.append hfloor⟩
  rw [← htime, Nat.add_comm (14 * q), Function.iterate_add_apply, hout]

set_option maxHeartbeats 600000 in
/-- From a type II state at scale 2t, the time left is (v + L + 6t)/2.
The relation 2H + 16t = 3v is preserved when t decreases by a factor of four. -/
private theorem finish (j : ℕ) {d L H : ℕ} {W Ω : P}
    (hd : 0 < d) (hw : d + 35 ≤ W.natDegree) (hΩ : d + 3 ≤ (1 + Ω).natDegree)
    (hL : 32 ≤ L) (hL2 : L % 2 = 0) (hW : u ^ H * W = 1 + x ^ L * Ω)
    {v : ℕ} {f : P} (hv : 10 * 2 ^ j + 12 ≤ v) (hv2 : v % 2 = 0)
    (hH : 2 * H + 16 * 2 ^ j = 3 * v)
    (hf : u ^ (14 * 2 ^ j) * coord f = x ^ (6 * 2 ^ j) * (1 + x ^ v * W)) :
    coord (V^[(v + L + 6 * 2 ^ j) / 2] f) = 1 + Ω ∧
      Floor d ((v + L + 6 * 2 ^ j) / 2) f := by
  induction j using Nat.strong_induction_on generalizing v f with
  | ind j ih =>
    obtain _ | _ | j := j
    · simp only [pow_zero, mul_one] at hv hH hf ⊢
      let a := (v - 22) / 2
      have ha : 6 + v = 28 + 2 * a := by dsimp [a]; omega
      have hcoord : u ^ 14 * coord f = x ^ 6 + x ^ (28 + 2 * a) * W := by
        rw [hf, mul_add, mul_one, ← mul_assoc, ← pow_add, ha]
      have htime : 14 + (a + 16 + (L - 32) / 2) = (v + L + 6) / 2 := by
        dsimp [a]
        omega
      rw [← htime]
      exact bottom evenAnchor (a := a) (c := 4) (by decide) hd hw hΩ hL (by omega)
        (by dsimp [a]; omega) hW
        (degreeII (t := 1) (v := v) hw (by simpa using hv) (by simpa using hf)) hcoord
    · norm_num only [pow_one] at hv hH hf ⊢
      obtain ⟨hi, hfi⟩ := descendI (q := 1) ⟨0, rfl⟩ hd hw (by omega) (by simpa using hf)
      norm_num only [mul_one] at hi hfi
      let a := (v - 30) / 2
      have ha : v - 2 = 28 + 2 * a := by dsimp [a]; omega
      have hstart : d + 28 ≤ (V^[7] f).natDegree := by
        apply degree_of_scaled (b := 10) _ (by omega)
        have hdegree := degreeI (q := 1) hw (show 12 * 1 ≤ v by omega)
        rw [hi]
        norm_num only [mul_one] at hdegree
        rw [hdegree]
        omega
      obtain ⟨hout, hfloor⟩ := bottom oddAnchor (a := a) (c := 8) (by decide) hd hw hΩ hL
        (by omega) (by dsimp [a]; omega) hW hstart (by rw [ha] at hi; exact hi)
      have htime : 7 + (14 + (a + 16 + (L - 32) / 2)) = (v + L + 6 * 2) / 2 := by
        dsimp [a]
        omega
      refine ⟨?_, htime ▸ hfi.append hfloor⟩
      rw [← htime, Nat.add_comm 7, Function.iterate_add_apply, hout]
    · let q := 2 ^ j
      have hj : 2 ^ (j + 2) = 4 * q := by rw [pow_add]; dsimp [q]; omega
      change 10 * 2 ^ (j + 2) + 12 ≤ v at hv
      change 2 * H + 16 * 2 ^ (j + 2) = 3 * v at hH
      change u ^ (14 * 2 ^ (j + 2)) * coord f =
        x ^ (6 * 2 ^ (j + 2)) * (1 + x ^ v * W) at hf
      rw [hj] at hv hH hf ⊢
      obtain ⟨hout, hfloor⟩ := descendII (q := q) (v := v) ⟨j, rfl⟩ hd hw (by omega)
        (by simpa only [show 14 * (4 * q) = 56 * q by omega,
          show 6 * (4 * q) = 24 * q by omega] using hf)
      obtain ⟨ho, hfo⟩ := ih j (by omega) (v := v - 16 * q) (f := V^[17 * q] f)
        (show 10 * q + 12 ≤ v - 16 * q by omega) (by omega)
        (show 2 * H + 16 * q = 3 * (v - 16 * q) by omega) hout
      have htime : 17 * q + ((v - 16 * q + L + 6 * q) / 2) =
          (v + L + 6 * (4 * q)) / 2 := by omega
      refine ⟨?_, htime ▸ hfloor.append hfo⟩
      rw [← htime, Nat.add_comm (17 * q), Function.iterate_add_apply, ho]

private noncomputable abbrev expandAt (t : ℕ) := expand (ZMod 2) t

private theorem expand_u {t : ℕ} (ht : ∃ j : ℕ, t = 2 ^ j) :
    expandAt t u = u ^ t := by
  rw [map_add, map_one, expand_X, frob ht]

/-- Prefix certificates are seven fixed polynomial identities. Expanding x to x^t
and using Frobenius stretches each A/E run by t. -/
private inductive Prefix : ℕ → P → P → Prop
  | nil (B : P) : Prefix 0 B B
  | cons (a e : ℕ) {B C F : P} {n : ℕ}
      (h : u ^ (3 * a) * B = x ^ (2 * a) * (1 + x ^ (2 * e) * (1 + C)))
      (hdeg : 80 ≤ C.natDegree) (rest : Prefix n C F) :
      Prefix (a + e + n) B F

private theorem Prefix.apply {t n : ℕ} {B F f : P} (ht : 0 < t)
    (hpow : ∃ j : ℕ, t = 2 ^ j) (pref : Prefix n B F)
    (hstart : 80 * t - 3 ≤ f.natDegree) (hf : coord f = expandAt t B) :
    coord (V^[n * t] f) = expandAt t F ∧ Floor (80 * t - 3) (n * t) f := by
  induction pref generalizing f with
  | nil => simpa [Floor] using And.intro hf hstart
  | @cons a e B C F n he hdeg _ ih =>
    have hh := congrArg (expandAt t) he
    simp only [map_mul, map_add, map_one, map_pow, expand_u hpow, expand_X,
      ← pow_mul, Nat.mul_left_comm t] at hh
    have hpair : u ^ (3 * (a * t) + 0) * coord f =
        x ^ (2 * (a * t)) * (u ^ 0 + x ^ (2 * (e * t)) * (u ^ 0 + expandAt t C)) := by
      rw [hf, add_zero, pow_zero]
      simpa only [← Nat.mul_assoc, Nat.mul_comm t] using hh
    have hd : 0 < 80 * t - 3 := by omega
    have hC : 80 * t ≤ (expandAt t C).natDegree := by
      rw [natDegree_expand]
      exact Nat.mul_le_mul_right t hdeg
    obtain ⟨ho, hfo⟩ := pair hd hstart (by omega : 0 + (80 * t - 3) + 3 ≤ _) hpair
    rw [pow_zero, one_mul] at ho
    obtain ⟨hfin, hff⟩ := ih (hfo _ le_rfl) ho
    have heq : a * t + e * t + n * t = (a + e + n) * t := by ring
    refine ⟨?_, heq ▸ hfo.append hff⟩
    rw [← heq, add_comm (a * t + e * t), Function.iterate_add_apply, hfin]

private noncomputable def w1 : P := 1 + x ^ 96 + x ^ 128
private noncomputable def omega1 : P := 1 + x ^ 80 + x ^ 96 + x ^ 112 + x ^ 128
private theorem w1_degree : w1.natDegree = 128 := by
  unfold w1
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree
  · norm_num [coeff_add, coeff_X_pow, coeff_one]

private theorem omega1_degree : 80 ≤ (1 + omega1).natDegree := by
  apply le_trans (show 80 ≤ 128 by decide)
  apply le_natDegree_of_ne_zero
  unfold omega1
  norm_num [coeff_add, coeff_X_pow, coeff_one]

private theorem finishIdentity1 : u ^ 16 * w1 = 1 + x ^ 16 * omega1 := by
  rw [frob (s := 16) ⟨4, rfl⟩]
  unfold w1 omega1
  ring

private noncomputable def prefixEnd1 : P := x ^ 6 + x ^ 8 + x ^ 118 + x ^ 120 + x ^ 134 + x ^ 136

private theorem prefixEndIdentity1 : u ^ 14 * prefixEnd1 = x ^ 6 * (1 + x ^ 16 * w1) := by
  unfold prefixEnd1 w1
  ring_nf
  reduce_mod_char

private theorem prefix1 : Prefix 101 (x ^ 64 + x ^ 80) prefixEnd1 := by
  refine .cons 32 8 (n := 61) (C := (x ^ 16 + x ^ 32 + x ^ 48 + x ^ 64 + x ^ 80 + x ^ 96)) ?_ ?_ ?_
  · rw [show (u : P) ^ (3 * 32) = u ^ 32 * u ^ 64 from pow_add (u : P) 32 64,
      frob (s := 64) ⟨6, rfl⟩, frob (s := 32) ⟨5, rfl⟩]
    ring_nf
  · apply le_trans (show 80 ≤ 96 by decide)
    apply le_natDegree_of_ne_zero
    norm_num [coeff_add, coeff_X_pow, coeff_one]
  refine .cons 8 4 (n := 49) (C := (x ^ 88 + x ^ 96)) ?_ ?_ ?_
  · rw [show (u : P) ^ (3 * 8) = u ^ 8 * u ^ 16 from pow_add (u : P) 8 16,
      frob (s := 16) ⟨4, rfl⟩,
      frob (s := 8) ⟨3, rfl⟩]
    ring_nf
    reduce_mod_char
  · apply le_trans (show 80 ≤ 96 by decide)
    apply le_natDegree_of_ne_zero
    norm_num [coeff_add, coeff_X_pow, coeff_one]
  refine .cons 44 2 (n := 3) (C := (x ^ 4 + x ^ 8 + x ^ 124 + x ^ 128 + x ^ 132 + x ^ 136)) ?_ ?_ ?_
  · rw [show (u : P) ^ (3 * 44) = u ^ 4 * u ^ 128 from pow_add (u : P) 4 128,
      frob (s := 128) ⟨7, rfl⟩,
      frob (s := 4) ⟨2, rfl⟩]
    ring_nf
  · apply le_trans (show 80 ≤ 136 by decide)
    apply le_natDegree_of_ne_zero
    norm_num [coeff_add, coeff_X_pow, coeff_one]
  refine .cons 2 1 (n := 0) (C := prefixEnd1) ?_ ?_ ?_
  · rw [show (u : P) ^ (3 * 2) = u ^ 2 * u ^ 4 from pow_add (u : P) 2 4,
      frob (s := 4) ⟨2, rfl⟩,
      frob (s := 2) ⟨1, rfl⟩]
    unfold prefixEnd1
    ring_nf
    reduce_mod_char
  · apply le_trans (show 80 ≤ 136 by decide)
    apply le_natDegree_of_ne_zero
    unfold prefixEnd1
    norm_num [coeff_add, coeff_X_pow, coeff_one]
  exact .nil _

private noncomputable def w2 : P := 1 + x ^ 32 + x ^ 64 + x ^ 96 + x ^ 128
private noncomputable def omega2 : P := 1 + x ^ 128 + x ^ 160
private theorem w2_degree : w2.natDegree = 128 := by
  unfold w2
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree
  · norm_num [coeff_add, coeff_X_pow, coeff_one]

private theorem omega2_degree : 80 ≤ (1 + omega2).natDegree := by
  apply le_trans (show 80 ≤ 160 by decide)
  apply le_natDegree_of_ne_zero
  unfold omega2
  norm_num [coeff_add, coeff_X_pow, coeff_one]

private theorem finishIdentity2 : u ^ 64 * w2 = 1 + x ^ 32 * omega2 := by
  rw [frob (s := 64) ⟨6, rfl⟩]
  unfold w2 omega2
  ring_nf
  reduce_mod_char

private noncomputable def prefixEnd2 : P := x ^ 6 + x ^ 8 + x ^ 22 + x ^ 24 + x ^ 38 + x ^ 40 + x ^ 86 + x ^ 88 + x ^ 102 + x ^ 104 + x ^ 150 + x ^ 152 + x ^ 166 + x ^ 168

private theorem prefixEndIdentity2 : u ^ 14 * prefixEnd2 = x ^ 6 * (1 + x ^ 48 * w2) := by
  unfold prefixEnd2 w2
  ring_nf
  reduce_mod_char

private theorem prefix2 : Prefix 61 (x ^ 80 + x ^ 96 + x ^ 112 + x ^ 128) prefixEnd2 := by
  refine .cons 40 4 (n := 17) (C := (x ^ 24 + x ^ 32 + x ^ 120 + x ^ 128 + x ^ 152 + x ^ 160)) ?_ ?_ ?_
  · rw [show (u : P) ^ (3 * 40) = u ^ 56 * u ^ 64 from pow_add (u : P) 56 64,
      frob (s := 64) ⟨6, rfl⟩,
      show (u : P) ^ 56 = u ^ 24 * u ^ 32 from pow_add (u : P) 24 32,
      frob (s := 32) ⟨5, rfl⟩,
      show (u : P) ^ 24 = u ^ 8 * u ^ 16 from pow_add (u : P) 8 16,
      frob (s := 16) ⟨4, rfl⟩,
      frob (s := 8) ⟨3, rfl⟩]
    ring_nf
    reduce_mod_char
  · apply le_trans (show 80 ≤ 160 by decide)
    apply le_natDegree_of_ne_zero
    norm_num [coeff_add, coeff_X_pow, coeff_one]
  refine .cons 12 2 (n := 3) (C := (x ^ 4 + x ^ 8 + x ^ 28 + x ^ 32 + x ^ 36 + x ^ 40 + x ^ 92 + x ^ 96 + x ^ 100 + x ^ 104 + x ^ 156 + x ^ 160 + x ^ 164 + x ^ 168)) ?_ ?_ ?_
  · rw [show (u : P) ^ (3 * 12) = u ^ 4 * u ^ 32 from pow_add (u : P) 4 32,
      frob (s := 32) ⟨5, rfl⟩,
      frob (s := 4) ⟨2, rfl⟩]
    ring_nf
    reduce_mod_char
  · apply le_trans (show 80 ≤ 168 by decide)
    apply le_natDegree_of_ne_zero
    norm_num [coeff_add, coeff_X_pow, coeff_one]
  refine .cons 2 1 (n := 0) (C := prefixEnd2) ?_ ?_ ?_
  · rw [show (u : P) ^ (3 * 2) = u ^ 2 * u ^ 4 from pow_add (u : P) 2 4,
      frob (s := 4) ⟨2, rfl⟩,
      frob (s := 2) ⟨1, rfl⟩]
    unfold prefixEnd2
    ring_nf
    reduce_mod_char
  · apply le_trans (show 80 ≤ 168 by decide)
    apply le_natDegree_of_ne_zero
    unfold prefixEnd2
    norm_num [coeff_add, coeff_X_pow, coeff_one]
  exact .nil _

private theorem half {n ell L H : ℕ} {B F W Ω f : P} (j : ℕ)
    (ht : 2 ≤ 2 ^ j) (hPrefix : Prefix n B F)
    (hin : coord f = expandAt (2 ^ j) B) (hstart : 80 * 2 ^ j - 3 ≤ f.natDegree)
    (hscale : u ^ 14 * F = x ^ 6 * (1 + x ^ ell * W))
    (hW : 128 ≤ W.natDegree) (hΩ : 80 ≤ (1 + Ω).natDegree)
    (htail : u ^ H * W = 1 + x ^ L * Ω)
    (hH : 2 * H + 16 = 3 * ell) (hell : 16 ≤ ell) (hell2 : ell % 2 = 0)
    (hL : 16 ≤ L) (hL2 : L % 2 = 0) :
    coord (V^[n * 2 ^ j + ((ell + L + 6) * 2 ^ j) / 2] f) =
      expandAt (2 ^ j) (1 + Ω) ∧
      Floor (80 * 2 ^ j - 3) (n * 2 ^ j + ((ell + L + 6) * 2 ^ j) / 2) f := by
  let t := 2 ^ j
  have hp : ∃ m : ℕ, t = 2 ^ m := ⟨j, rfl⟩
  obtain ⟨hpref, hfp⟩ := hPrefix.apply (show 0 < t by omega) hp hstart hin
  have hscaled := congrArg (expandAt t) hscale
  simp only [map_mul, map_add, map_one, map_pow, expand_X, expand_u hp,
    ← pow_mul, Nat.mul_comm t 14, Nat.mul_comm t 6, Nat.mul_comm t ell] at hscaled
  rw [← hpref] at hscaled
  have htail' := congrArg (expandAt t) htail
  simp only [map_mul, map_add, map_one, map_pow, expand_X, expand_u hp,
    ← pow_mul, Nat.mul_comm t H, Nat.mul_comm t L] at htail'
  have hw' : 80 * t - 3 + 35 ≤ (expandAt t W).natDegree := by
    rw [natDegree_expand]
    have := Nat.mul_le_mul_right t hW
    omega
  have hΩ' : 80 * t - 3 + 3 ≤ (1 + expandAt t Ω).natDegree := by
    rw [← map_one (expandAt t), ← map_add, natDegree_expand]
    have := Nat.mul_le_mul_right t hΩ
    omega
  have hv : 10 * t + 12 ≤ ell * t := by
    have := Nat.mul_le_mul_right t hell
    omega
  have hL' : 32 ≤ L * t := by
    have := Nat.mul_le_mul_right t hL
    omega
  have hHeq : 2 * (H * t) + 16 * t = 3 * (ell * t) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using congrArg (· * t) hH
  obtain ⟨hend, hfe⟩ := finish j (H := H * t) (L := L * t) (v := ell * t)
    (d := 80 * t - 3) (by omega) hw' hΩ' hL'
    (by simp [Nat.mul_mod, hL2]) htail' hv (by simp [Nat.mul_mod, hell2]) hHeq hscaled
  have htime : ell * t + L * t + 6 * t = (ell + L + 6) * t := by ring
  change coord (V^[n * t + ((ell + L + 6) * t) / 2] f) = expandAt t (1 + Ω) ∧
    Floor (80 * t - 3) (n * t + ((ell + L + 6) * t) / 2) f
  rw [← htime]
  refine ⟨?_, hfp.append hfe⟩
  rw [add_comm (n * t), Function.iterate_add_apply, hend, map_add, map_one]

private theorem returnState_expand {t : ℕ} (ht : ∃ j : ℕ, t = 2 ^ j) (M : ℕ) :
    returnState (M * t) = expandAt t (returnState M) := by
  simp only [returnState, map_mul, map_pow, expand_X, expand_u ht, ← pow_mul]
  congr 2 <;> ring

private theorem returnState16 : returnState 16 = x ^ 64 + x ^ 80 := by
  rw [returnState, frob (s := 16) ⟨4, rfl⟩]
  ring

private theorem returnState32 : returnState 32 = 1 + omega2 := by
  rw [returnState, frob (s := 32) ⟨5, rfl⟩, omega2]
  ring_nf
  reduce_mod_char

private theorem midState : 1 + omega1 = x ^ 80 + x ^ 96 + x ^ 112 + x ^ 128 := by
  unfold omega1
  ring_nf
  reduce_mod_char

private theorem symbolic_return (j : ℕ) (ht : 2 ≤ 2 ^ j) :
    V^[14 * (16 * 2 ^ j)] (start (16 * 2 ^ j)) = start (2 * (16 * 2 ^ j)) ∧
      Floor (5 * (16 * 2 ^ j) - 3) (14 * (16 * 2 ^ j)) (start (16 * 2 ^ j)) := by
  let t := 2 ^ j
  have hp : ∃ m : ℕ, t = 2 ^ m := ⟨j, rfl⟩
  let f := start (16 * t)
  have hin : coord f = expandAt t (x ^ 64 + x ^ 80) := by
    rw [coord_start, returnState_expand hp, returnState16]
  have hstart : 80 * t - 3 ≤ f.natDegree := by
    rw [Binary.start_natDegree (by omega)]
    omega
  obtain ⟨h1, hf1⟩ := half j ht prefix1 hin hstart prefixEndIdentity1
    (by rw [w1_degree]) omega1_degree finishIdentity1 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hn1 : 101 * t + ((16 + 16 + 6) * t) / 2 = 120 * t := by omega
  rw [hn1] at h1 hf1
  rw [midState] at h1
  obtain ⟨h2, hf2⟩ := half j ht prefix2 h1 (hf1 _ le_rfl) prefixEndIdentity2
    (by rw [w2_degree]) omega2_degree finishIdentity2 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hn2 : 61 * t + ((48 + 32 + 6) * t) / 2 = 104 * t := by omega
  rw [hn2] at h2 hf2
  have hn : 120 * t + 104 * t = 14 * (16 * t) := by omega
  change V^[14 * (16 * t)] f = start (2 * (16 * t)) ∧ Floor _ (14 * (16 * t)) f
  refine ⟨coord_inj ?_, ?_⟩
  · rw [← hn, add_comm (120 * t), Function.iterate_add_apply, h2, coord_start,
      show 2 * (16 * t) = 32 * t by omega, returnState_expand hp, returnState32]
  · rw [← hn, show 5 * (16 * t) = 80 * t by omega]
    exact hf1.append hf2

/-- Degree accounting on a segment with degree at least two throughout.
Its endpoints and elapsed time determine the exact number of odd steps. -/
private theorem degree_account (n : ℕ) (f : P) (hf : Floor 2 n f) :
    (V^[n] f).natDegree + 2 * n = f.natDegree + 3 * oddCount n f := by
  induction n generalizing f with
  | zero => simp [oddCount]
  | succ n ih =>
    have hh := ih (V f) (fun i hi => by
      rw [← Function.iterate_succ_apply]
      exact hf _ (by omega))
    rw [Function.iterate_succ_apply, oddCount]
    by_cases h : f.coeff 0 = 1
    · rw [ite_eq_left h]
      rw [V_degree_odd h] at hh
      omega
    · have hd : 2 ≤ f.natDegree := hf 0 (Nat.zero_le _)
      rw [ite_eq_right h]
      rw [V_degree_even h] at hh
      omega

/-- Paper 22, Theorem 10. This gives the exact return and odd-step count,
and the degree bound at every time including both endpoints. -/
theorem ladder (k : ℕ) (hk : 4 ≤ k) :
    let M := 2 ^ k
    V^[14 * M] (start M) = start (2 * M) ∧
      oddCount (14 * M) (start M) = 11 * M ∧
      ∀ i ≤ 14 * M, 5 * M - 3 ≤ (V^[i] (start M)).natDegree := by
  dsimp only
  by_cases h : k = 4
  · subst k
    exact ⟨BinaryReplay.V_start_sixteen_return, BinaryReplay.V_start_sixteen_odd_count,
      BinaryReplay.V_start_sixteen_floor⟩
  let j := k - 4
  have hM : 2 ^ k = 16 * 2 ^ j := by
    calc
      2 ^ k = 2 ^ (4 + j) := by congr 1; dsimp [j]; omega
      _ = _ := by rw [pow_add]; rfl
  have hj : 1 ≤ j := by dsimp [j]; omega
  have ht : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  obtain ⟨hr, hf⟩ := symbolic_return j ht
  rw [← hM] at hr hf
  refine ⟨hr, ?_, hf⟩
  have hpos : 0 < 2 ^ k := by positivity
  have hmin : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have ha := degree_account (14 * 2 ^ k) (start (2 ^ k))
    (fun i hi => (show 2 ≤ 5 * 2 ^ k - 3 by omega).trans (hf i hi))
  rw [hr, Binary.start_natDegree (show 0 < 2 * 2 ^ k by omega),
    Binary.start_natDegree hpos] at ha
  omega

/-- Every subsequent state lies above the degree floor of the starting rung. -/
theorem ladder_floor_forever (n k : ℕ) (hk : 4 ≤ k) :
    5 * 2 ^ k - 3 ≤ (V^[n] (start (2 ^ k))).natDegree := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    obtain ⟨hr, _, hf⟩ := ladder k hk
    by_cases hn : n ≤ 14 * 2 ^ k
    · exact hf n hn
    · have ht : n = (n - 14 * 2 ^ k) + 14 * 2 ^ k := by omega
      rw [ht, Function.iterate_add_apply, hr, ← pow_succ']
      have hpos : 0 < 2 ^ k := by positivity
      have hnext := ih (n - 14 * 2 ^ k) (by omega) (k + 1) (by omega)
      rw [pow_succ'] at hnext
      rw [pow_succ']
      omega

private theorem reaches_rung (j k : ℕ) (hk : 4 ≤ k) :
    ∃ n : ℕ, V^[n] (start (2 ^ k)) = start (2 ^ (k + j)) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨hr, _, _⟩ := ladder (k + j) (by omega)
    refine ⟨14 * 2 ^ (k + j) + n, ?_⟩
    rw [Function.iterate_add_apply, hn, hr, ← pow_succ', Nat.add_assoc]

open Filter in
/-- Every ladder start has degrees tending to infinity along its full orbit. -/
theorem ladder_divergence (k : ℕ) (hk : 4 ≤ k) :
    Tendsto (fun n : ℕ => (V^[n] (start (2 ^ k))).natDegree) atTop atTop := by
  refine tendsto_atTop.2 fun d => ?_
  obtain ⟨N, hN⟩ := reaches_rung d k hk
  apply eventually_atTop.2
  refine ⟨N, fun n hn => ?_⟩
  rw [show n = (n - N) + N by omega, Function.iterate_add_apply, hN]
  have h := ladder_floor_forever (n - N) (k + d) (by omega)
  have hpow : d < 2 ^ (k + d) :=
    (show d ≤ k + d by omega).trans_lt Nat.lt_two_pow_self
  omega

/-- The degree-77 start of the paper diverges. -/
theorem start_sixteen_diverges :
    Filter.Tendsto (fun n : ℕ => (V^[n] (start 16)).natDegree) Filter.atTop Filter.atTop :=
  ladder_divergence 4 (by decide)

/-- A ladder orbit never reaches a constant. -/
theorem ladder_positive_degree (k : ℕ) (hk : 4 ≤ k) (n : ℕ) :
    0 < (V^[n] (start (2 ^ k))).natDegree := by
  have h := ladder_floor_forever n k hk
  have hm : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  omega

/-- A ladder orbit cannot repeat a state, so it never enters a cycle. -/
theorem ladder_orbit_injective (k : ℕ) (hk : 4 ≤ k) :
    Function.Injective (fun n : ℕ => V^[n] (start (2 ^ k))) := by
  change ∀ ⦃i j : ℕ⦄, V^[i] (start (2 ^ k)) = V^[j] (start (2 ^ k)) → i = j
  suffices h : ∀ i j : ℕ, i < j → V^[i] (start (2 ^ k)) ≠ V^[j] (start (2 ^ k)) by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim (h i j hlt hij)
    · exact heq
    · exact False.elim (h j i hgt hij.symm)
  intro i j hj heq
  let f := start (2 ^ k)
  let state := V^[i] f
  have hperiod : V^[j - i] state = state := by
    dsimp [state, f]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, ← heq]
  have hrep (m : ℕ) : V^[(j - i) * m] state = state := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hperiod, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.tendsto_atTop.1 (ladder_divergence k hk) (state.natDegree + 1))
  have hle : N ≤ (j - i) * N + i := by
    have := Nat.mul_le_mul_right N (show 1 ≤ j - i by omega)
    omega
  have hbad := hN _ hle
  change state.natDegree + 1 ≤ (V^[(j - i) * N + i] f).natDegree at hbad
  rw [Function.iterate_add_apply, hrep] at hbad
  omega

end DleenMath.NegativeHaarDrift.SymbolicLadder
