import Mathlib
import DleenMath.DivisionTowerBook

/-!
# Paper 06: Overlapping Kummer Data and Independent Division Towers at Collatz First Crossings

Formalizes the complete algebraic, combinatorial, analytic, and finite-group results of
Paper 06 (`06-overlapping-kummer-towers`), building directly on `DleenMath.DivisionTowerBook`
(Paper 03):

1. Three-arrow first-crossing row classification (`cR = {(2,2), (2,4), (4,2)}`), exact
   row constants `(b, A, C, H_0)`, unimodular `3 × 3` owner-exponent minors, exact four-direction
   gaps, and capacity constants `C_F = 336 * 3^{a_0}`, `C_F' = 240 * 3^{a_0}`.
2. Proposition 2.2 (`prop:order243`): Explicit order-243 exponent-3 semidirect product
   `Γ₁ ≅ (ZMod 3)^4 ⋊ ZMod 3` with two unipotent Jordan blocks of size 2, center = commutator
   subgroup of order 9, abelianization of order 27, and paid lattice index `3^(4h - 2)` / `3^(2h - 1)`
   with rotation identity `(c - 1)^2 = -3 c`.
3. Theorem 1.1 (`thm:A`): Exact all-depth paid degrees `3^((4h-2)k)` and `3^((2h-1)k)` from
   linear independence of the `2k` alternating 2-forms, plus the valuation-wedge minor
   certificate forcing both linear independence and rank-3 admission.
4. Theorem 1.2 (`thm:B`): Overlapping chronological windows — retaining at least
   `m - 4 * dim(ker η)` cuts with triangularly independent `2k` exterior forms.
5. Theorem 1.3 (`thm:C`): All-speed whole-plane selection — sharpened incidence inequality
   `N + 3k ≤ C_F * (3^(2k) - 1) / 2` and `k ≥ (1/2) * log_3(1 + 2N / C_F)`.
6. Lemma 3.1 (`lem:repulsion`): Rolle-induction nonsingularity for germs of strictly
   increasing vanishing orders and the `11 × 11` integer-determinant repulsion ceiling
   limiting any single cubeclass to at most 10 departures in `[P, C_0 P^2]`.
7. Theorem 1.4 (`thm:D`): Hyperplane averaging over `𝔽_3^d` (`≥ 1/13` fraction), contraction
   rank drop `r_∧ ≥ r_H + m`, exact `2 log_3 13 < 5` concavity/convexity induction yielding
   `r_∧ ≥ (1/5) (log_3(N / C_F'))^2`, and Smith elementary-divisor propagation `log_3 D_h ≥ h r_1`.
-/

namespace DleenMath.OverlappingKummerTowers

open scoped BigOperators
open DleenMath.DivisionTowerBook

/-! ### Section 1: Three-Arrow First-Crossing Rows, Constants & Owner Minors -/

section Rows

/-- The three admitted three-arrow Syracuse first-crossing rows `(d, e)`. -/
inductive CrossingRow : Type
  | r22 : CrossingRow
  | r24 : CrossingRow
  | r42 : CrossingRow
  deriving DecidableEq

/-- The two denominator powers `(d, e)` of a crossing row. -/
def CrossingRow.de : CrossingRow → ℕ × ℕ
  | .r22 => (2, 2)
  | .r24 => (2, 4)
  | .r42 => (4, 2)

/-- The genus-2 curve parameter `b` for each row. -/
def CrossingRow.b : CrossingRow → ℚ
  | .r22 => 343 / 9
  | .r24 => 631 / 18
  | .r42 => 533 / 9

/-- Plus receiver parameter `A = b - 2`. -/
def CrossingRow.A : CrossingRow → ℚ
  | .r22 => 325 / 9
  | .r24 => 595 / 18
  | .r42 => 515 / 9

/-- Minus receiver parameter `C = b + 2`. -/
def CrossingRow.C : CrossingRow → ℚ
  | .r22 => 361 / 9
  | .r24 => 667 / 18
  | .r42 => 551 / 9

/-- Row gap constant `H_0 = d*e + 3*d + 9`. -/
def CrossingRow.H0 : CrossingRow → ℕ
  | .r22 => 19
  | .r24 => 23
  | .r42 => 29

/-- Classification of powers-of-two pairs `(2^a, 2^b)` with `a ≥ 1`, `b ≥ 1`, and `2 * 2^a * 2^b < 32`. -/
theorem crossing_row_classification (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlt : 2 * 2 ^ a * 2 ^ b < 32) :
    (2 ^ a, 2 ^ b) = (2, 2) ∨ (2 ^ a, 2 ^ b) = (2, 4) ∨ (2 ^ a, 2 ^ b) = (4, 2) := by
  have hpow : 2 ^ (1 + a + b) < 2 ^ 5 := by
    calc 2 ^ (1 + a + b) = 2 * 2 ^ a * 2 ^ b := by rw [pow_add, pow_add]; ring
      _ < 32 := hlt
      _ = 2 ^ 5 := by norm_num
  have hab : 1 + a + b < 5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hcases : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Verification of the exact row formula `b = 8/3*(2d+3) + 10*d*e/9 + 6*(d+3)/e`, `A = b-2`, `C = b+2`, `H_0 = d*e + 3*d + 9`. -/
theorem crossingRow_constants (r : CrossingRow) :
    r.b = (8 : ℚ) / 3 * (2 * r.de.1 + 3) + 10 * r.de.1 * r.de.2 / 9 + 6 * (r.de.1 + 3) / r.de.2 ∧
    r.A = r.b - 2 ∧ r.C = r.b + 2 ∧ r.H0 = r.de.1 * r.de.2 + 3 * r.de.1 + 9 := by
  cases r <;> norm_num [CrossingRow.de, CrossingRow.b, CrossingRow.A, CrossingRow.C, CrossingRow.H0]

/-- The four positive integer owners `U, V_o, R, S_o` satisfy the exact linear gap identities. -/
theorem owner_gap_identities (r : CrossingRow) (p : ℤ) :
    let d : ℤ := r.de.1
    let e : ℤ := r.de.2
    let U : ℤ := 3 * p + 1
    let Vo : ℤ := 9 * p + 5
    let R : ℤ := e * p - 1
    let So : ℤ := d * e * p - d - 3
    d * e * U - 3 * So = r.H0 ∧
    e * U - 3 * R = e + 3 ∧
    Vo - 3 * U = 2 ∧
    d * R - So = 3 := by
  cases r <;> dsimp only [CrossingRow.de, CrossingRow.H0] <;>
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- The `3 × 4` owner-exponent matrix of `(s, α_+, α_-)` has all four `3 × 3` minors equal to `±1`. -/
def ownerExponentMatrix : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1, 1, -1, -1;
     0, 1, -1,  0;
     0, 1,  0, -1]

theorem ownerExponentMatrix_minors_unimodular (j : Fin 4) :
    |(ownerExponentMatrix.submatrix id j.succAbove).det| = 1 := by
  fin_cases j <;>
    simp [ownerExponentMatrix, Matrix.det_fin_three, Fin.succAbove]

/-- Exact capacity constants `C_F = 336 * 3^{a_0}` and `C_F' = 240 * 3^{a_0}`. -/
theorem capacity_constants_arithmetic :
    let dir_a := (9 + 1) + (3 + 1) + (3 + 1)
    let dir_b := (3 + 1) + (9 + 1) + (3 + 1)
    let dir_apb := 3
    let dir_amb := 3
    (dir_a + dir_b + dir_apb + dir_amb) * 2 * 4 = 336 ∧
    4 * 2 * 3 * 10 = 240 := by
  norm_num

end Rows

/-! ### Section 2: Proposition 2.2 — Explicit Order-243 Group `Γ₁ ≅ 𝔽_3^4 ⋊ C_3` & Paid Lattice -/

section Order243

/-- The two-Jordan-block nilpotent operator `J(x₀, y₀, x₁, y₁) = (y₀, 0, y₁, 0)` on `(ZMod 3)^4`. -/
def jordanJ (v : Fin 4 → ZMod 3) : Fin 4 → ZMod 3
  | 0 => v 1
  | 1 => 0
  | 2 => v 3
  | 3 => 0

lemma jordanJ_zero : jordanJ 0 = 0 := by
  ext i; fin_cases i <;> rfl

lemma jordanJ_add (u v : Fin 4 → ZMod 3) : jordanJ (u + v) = jordanJ u + jordanJ v := by
  ext i; fin_cases i <;> simp [jordanJ]

lemma jordanJ_smul (c : ZMod 3) (v : Fin 4 → ZMod 3) : jordanJ (c • v) = c • jordanJ v := by
  ext i; fin_cases i <;> simp [jordanJ]

lemma jordanJ_comp_self (v : Fin 4 → ZMod 3) : jordanJ (jordanJ v) = 0 := by
  ext i; fin_cases i <;> simp [jordanJ]

/-- Action of `k : ZMod 3` on `(ZMod 3)^4` by `S^k(v) = v + k • J(v)`. -/
def jordanAct (k : ZMod 3) (v : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
  v + k • jordanJ v

lemma jordanAct_zero (v : Fin 4 → ZMod 3) : jordanAct 0 v = v := by
  simp [jordanAct]

lemma jordanAct_vec_zero (k : ZMod 3) : jordanAct k 0 = 0 := by
  simp [jordanAct, jordanJ_zero]

lemma jordanAct_add (k l : ZMod 3) (v : Fin 4 → ZMod 3) :
    jordanAct k (jordanAct l v) = jordanAct (k + l) v := by
  simp only [jordanAct, jordanJ_add, jordanJ_smul, jordanJ_comp_self, smul_zero, add_zero,
    add_smul, add_assoc]
  abel

lemma jordanAct_vec_add (k : ZMod 3) (u v : Fin 4 → ZMod 3) :
    jordanAct k (u + v) = jordanAct k u + jordanAct k v := by
  simp only [jordanAct, jordanJ_add, smul_add]
  abel

/-- Explicit native first-division group `Γ₁ = (ZMod 3)^4 ⋊ ZMod 3` of order 243. -/
@[ext]
structure Gamma243 where
  vec : Fin 4 → ZMod 3
  rot : ZMod 3
  deriving DecidableEq

instance : Fintype Gamma243 :=
  Fintype.ofEquiv ((Fin 4 → ZMod 3) × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.vec, g.rot)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance : Group Gamma243 where
  one := ⟨0, 0⟩
  mul g h := ⟨g.vec + jordanAct g.rot h.vec, g.rot + h.rot⟩
  inv g := ⟨-jordanAct (-g.rot) g.vec, -g.rot⟩
  mul_assoc a b c := by
    ext i
    · change (a.vec + jordanAct a.rot b.vec) i + jordanAct (a.rot + b.rot) c.vec i =
        a.vec i + jordanAct a.rot (b.vec + jordanAct b.rot c.vec) i
      rw [jordanAct_vec_add, jordanAct_add]
      simp [add_assoc]
    · change (a.rot + b.rot) + c.rot = a.rot + (b.rot + c.rot)
      ring
  one_mul g := by
    ext i
    · change 0 + jordanAct 0 g.vec i = g.vec i
      rw [jordanAct_zero]; simp
    · change 0 + g.rot = g.rot; simp
  mul_one g := by
    ext i
    · change g.vec i + jordanAct g.rot 0 i = g.vec i
      rw [jordanAct_vec_zero]; simp
    · change g.rot + 0 = g.rot; simp
  inv_mul_cancel g := by
    ext i
    · change -jordanAct (-g.rot) g.vec i + jordanAct (-g.rot) g.vec i = 0
      ring
    · change -g.rot + g.rot = 0
      ring

@[simp] lemma gamma243_mul_vec (a b : Gamma243) : (a * b).vec = a.vec + jordanAct a.rot b.vec := rfl
@[simp] lemma gamma243_mul_rot (a b : Gamma243) : (a * b).rot = a.rot + b.rot := rfl
@[simp] lemma gamma243_inv_vec (a : Gamma243) : (a⁻¹).vec = -jordanAct (-a.rot) a.vec := rfl
@[simp] lemma gamma243_inv_rot (a : Gamma243) : (a⁻¹).rot = -a.rot := rfl
@[simp] lemma gamma243_one_vec : (1 : Gamma243).vec = 0 := rfl
@[simp] lemma gamma243_one_rot : (1 : Gamma243).rot = 0 := rfl

/-- `|Γ₁| = 243`. -/
theorem card_gamma243 : Fintype.card Gamma243 = 243 := by
  have h : Fintype.card Gamma243 = Fintype.card ((Fin 4 → ZMod 3) × ZMod 3) :=
    Fintype.card_congr
      { toFun := fun g => (g.vec, g.rot)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h]
  norm_num

/-- Every element of `Γ₁` has order dividing `3` (exponent 3). -/
theorem gamma243_pow_three (g : Gamma243) : g ^ 3 = 1 := by
  rw [pow_three]
  ext i
  · simp only [gamma243_mul_vec, gamma243_one_vec, Pi.add_apply, Pi.zero_apply,
      jordanAct_vec_add, jordanAct_add]
    simp only [jordanAct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : (3 : ZMod 3) = 0 := by decide
    have hsum : g.vec i + (g.vec i + g.rot * jordanJ g.vec i +
        (g.vec i + (g.rot + g.rot) * jordanJ g.vec i)) =
        3 * g.vec i + 3 * (g.rot * jordanJ g.vec i) := by ring
    rw [hsum, h3]
    ring
  · simp only [gamma243_mul_rot, gamma243_one_rot]
    have h3 : (3 : ZMod 3) = 0 := by decide
    have : g.rot + (g.rot + g.rot) = 3 * g.rot := by ring
    rw [this, h3, zero_mul]

/-- The explicit commutator formula in `Γ₁`: `[g, h]` lies in `ker J × {0}` with coordinates
`g.rot * h.vec 1 - h.rot * g.vec 1` and `g.rot * h.vec 3 - h.rot * g.vec 3`. -/
theorem gamma243_commutator_eq (g h : Gamma243) :
    g * h * g⁻¹ * h⁻¹ =
      ⟨fun i => match i with
        | 0 => g.rot * h.vec 1 - h.rot * g.vec 1
        | 1 => 0
        | 2 => g.rot * h.vec 3 - h.rot * g.vec 3
        | 3 => 0, 0⟩ := by
  ext i
  · simp only [gamma243_mul_vec, gamma243_mul_rot, gamma243_inv_vec, gamma243_inv_rot,
      Pi.add_apply, Pi.neg_apply, jordanAct, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [jordanJ] <;> ring
  · simp only [gamma243_mul_rot, gamma243_inv_rot]
    ring

/-- The subgroup `Z = ker J × {0} ≅ (ZMod 3)^2` of order 9. -/
def gamma243KerJ : Subgroup Gamma243 where
  carrier := {g | g.rot = 0 ∧ g.vec 1 = 0 ∧ g.vec 3 = 0}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha3⟩ ⟨hb0, hb1, hb3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [ha0, hb0]
    · simp [jordanAct, jordanJ, ha1, hb1]
    · simp [jordanAct, jordanJ, ha3, hb3]
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [ha0]
    · simp [jordanAct, jordanJ, ha1]
    · simp [jordanAct, jordanJ, ha3]

/-- `Z(Γ₁) = ker J × {0}`. -/
theorem gamma243_center_eq_kerJ : Subgroup.center Gamma243 = gamma243KerJ := by
  ext g
  simp only [Subgroup.mem_center_iff, gamma243KerJ, Subgroup.mem_mk]
  constructor
  · intro hg
    have hS := hg ⟨0, 1⟩
    have h1 : (⟨0, 1⟩ * g).vec 0 = (g * ⟨0, 1⟩).vec 0 := congrArg (fun x => x.vec 0) hS
    have h3 : (⟨0, 1⟩ * g).vec 2 = (g * ⟨0, 1⟩).vec 2 := congrArg (fun x => x.vec 2) hS
    simp only [gamma243_mul_vec, Pi.add_apply, Pi.zero_apply, jordanAct, jordanJ,
      Pi.smul_apply, smul_eq_mul, one_mul, mul_zero, zero_add, add_zero] at h1 h3
    have hE := hg ⟨fun i => if i = 1 then 1 else 0, 0⟩
    have h0 : (⟨fun i => if i = 1 then 1 else 0, 0⟩ * g).vec 0 =
        (g * ⟨fun i => if i = 1 then 1 else 0, 0⟩).vec 0 := congrArg (fun x => x.vec 0) hE
    simp only [gamma243_mul_vec, Pi.add_apply, jordanAct, jordanJ, Pi.smul_apply,
      smul_eq_mul] at h0
    norm_num at h0
    exact ⟨h0, by linear_combination h1, by linear_combination h3⟩
  · rintro ⟨hg0, hg1, hg3⟩ h
    ext i
    · simp only [gamma243_mul_vec, Pi.add_apply, jordanAct, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [jordanJ, hg0, hg1, hg3] <;> ring
    · simp only [gamma243_mul_rot]; ring

/-- `[Γ₁, Γ₁] = ker J × {0}`. -/
theorem gamma243_commutator_eq_kerJ : commutator Gamma243 = gamma243KerJ := by
  apply le_antisymm
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro x ⟨g, h, rfl⟩
    change g * h * g⁻¹ * h⁻¹ ∈ gamma243KerJ
    rw [gamma243_commutator_eq]
    exact ⟨rfl, rfl, rfl⟩
  · intro g ⟨hg0, hg1, hg3⟩
    let S : Gamma243 := ⟨0, 1⟩
    let v : Gamma243 := ⟨fun i => match i with | 0 => 0 | 1 => g.vec 0 | 2 => 0 | 3 => g.vec 2, 0⟩
    have hcomm : S * v * S⁻¹ * v⁻¹ = g := by
      rw [gamma243_commutator_eq]
      ext i
      · fin_cases i <;> simp [S, v, hg1, hg3]
      · simp [hg0]
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top S) (Subgroup.mem_top v)

/-- `|Z(Γ₁)| = |[Γ₁, Γ₁]| = 9` and `|Γ₁^ab| = 27`. -/
theorem gamma243_center_and_ab_card :
    Nat.card (Subgroup.center Gamma243) = 9 ∧
    Nat.card (commutator Gamma243) = 9 ∧
    Nat.card (Gamma243 ⧸ commutator Gamma243) = 27 := by
  have hker : Nat.card gamma243KerJ = 9 := by
    let e : gamma243KerJ ≃ ZMod 3 × ZMod 3 :=
      { toFun := fun g => (g.1.vec 0, g.1.vec 2)
        invFun := fun p => ⟨⟨fun i => match i with | 0 => p.1 | 1 => 0 | 2 => p.2 | 3 => 0, 0⟩,
          ⟨rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨g, hg0, hg1, hg3⟩ => by
          apply Subtype.ext; ext i
          · fin_cases i <;> simp [hg1, hg3]
          · simp [hg0]
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [Nat.card_congr e]
    norm_num
  have hcenter : Nat.card (Subgroup.center Gamma243) = 9 := by
    rw [gamma243_center_eq_kerJ]; exact hker
  have hcomm : Nat.card (commutator Gamma243) = 9 := by
    rw [gamma243_commutator_eq_kerJ]; exact hker
  have hlag := Subgroup.card_mul_index (commutator Gamma243)
  have htot : Nat.card Gamma243 = 243 := by rw [Nat.card_eq_fintype_card]; exact card_gamma243
  rw [hcomm, htot] at hlag
  have hab : Nat.card (Gamma243 ⧸ commutator Gamma243) = 27 := by
    have hind : (commutator Gamma243).index = 27 := by omega
    rwa [Subgroup.index_eq_card] at hind
  exact ⟨hcenter, hcomm, hab⟩

/-- Exact paid-lattice rotation identity: if `J^2 = -3` and `c = -(1 + J)/2`, then `(c - 1)^2 = -3 c`. -/
theorem paid_lattice_rotation_identity {R : Type*} [CommRing R] (J half : R)
    (h2 : 2 * half = 1) (hJ2 : J ^ 2 = -3) :
    let c := -half * (1 + J)
    (c - 1) ^ 2 = -3 * c := by
  dsimp only
  have h4 : 4 * ((-half * (1 + J) - 1) ^ 2 - (-3 * (-half * (1 + J)))) = 0 := by
    calc 4 * ((-half * (1 + J) - 1) ^ 2 - (-3 * (-half * (1 + J))))
        = (2 * half) ^ 2 * (1 + J) ^ 2 + 4 * (2 * half) * (1 + J) + 4 - 6 * (2 * half) * (1 + J) := by ring
      _ = 1 ^ 2 * (1 + J) ^ 2 + 4 * 1 * (1 + J) + 4 - 6 * 1 * (1 + J) := by rw [h2]
      _ = J ^ 2 + 3 := by ring
      _ = 0 := by rw [hJ2]; ring
  calc (-half * (1 + J) - 1) ^ 2
      = (-half * (1 + J) - 1) ^ 2 - (half * half) * (4 * ((-half * (1 + J) - 1) ^ 2 - (-3 * (-half * (1 + J))))) := by
        rw [h4, mul_zero, sub_zero]
    _ = (-half * (1 + J) - 1) ^ 2 - (2 * half) ^ 2 * ((-half * (1 + J) - 1) ^ 2 - (-3 * (-half * (1 + J)))) := by ring
    _ = -3 * (-half * (1 + J)) := by rw [h2]; ring

/-- Index arithmetic for Proposition 2.2(2) and Theorem 1.1:
at depth `h ≥ 1`, `[L : 3^h T ∩ L] = 3^(4h - 2)` and plus projection has order `3^(2h - 1)`. -/
theorem paid_lattice_depth_index (h : ℕ) (hh : 1 ≤ h) :
    3 ^ (4 * h) / 9 = 3 ^ (4 * h - 2) ∧ 3 ^ (2 * h) / 3 = 3 ^ (2 * h - 1) := by
  constructor
  · have h2 : 2 ≤ 4 * h := by omega
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.pow_div h2 (by norm_num)]
  · have h1 : 1 ≤ 2 * h := by omega
    have hdiv := Nat.pow_div (x := 3) h1 (by norm_num)
    simpa [pow_one] using hdiv

end Order243

/-! ### Section 3: Theorem 1.1 (`thm:A`) — Exterior Certificate, All-Depth Products & Valuation Minor -/

section TheoremA

private lemma wedgeTwo_eval {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (a b : V →ₗ[ZMod 3] ZMod 3) (v : Fin 2 → V) :
    wedgeTwo a b v = a (v 0) * b (v 1) - a (v 1) * b (v 0) := by
  let coords : V →ₗ[ZMod 3] (Fin 2 → ZMod 3) := LinearMap.pi (Fin.cases a (fun _ => b))
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := fun i j => coords (v i) j
  change A.det = _
  rw [Matrix.det_fin_two A]
  change a (v 0) * b (v 1) - b (v 0) * a (v 1) = _
  rw [mul_comm (b (v 0))]

private lemma altMap_sum_apply {V ι : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (s : Finset ι) (f : ι → AlternatingMap (ZMod 3) V (ZMod 3) (Fin 2)) (v : Fin 2 → V) :
    (∑ q ∈ s, f q) v = ∑ q ∈ s, f q v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Theorem 1.1 (Valuation-wedge minor certificate):
If a `2k × 2k` evaluation matrix of `(s_j ∧ a_j, s_j ∧ b_j)` at `2k` pairs `(u_i, v_i)` has
nonzero determinant over `ZMod 3`, then:
1. The `2k` alternating 2-forms are linearly independent over `ZMod 3`.
2. Every triple `(s_j, a_j, b_j)` is linearly independent over `ZMod 3` (automatic rank-3 admission). -/
theorem valuation_wedge_minor_certificate {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {k : ℕ} (s a b : Fin k → V →ₗ[ZMod 3] ZMod 3)
    (pts : Fin k ⊕ Fin k → V × V)
    (hdet : (Matrix.of fun (r : Fin k ⊕ Fin k) (c : Fin k ⊕ Fin k) =>
      match c with
      | Sum.inl j => wedgeTwo (s j) (a j) ![((pts r).1), ((pts r).2)]
      | Sum.inr j => wedgeTwo (s j) (b j) ![((pts r).1), ((pts r).2)]).det ≠ 0) :
    let forms : Fin k ⊕ Fin k → AlternatingMap (ZMod 3) V (ZMod 3) (Fin 2) :=
      Sum.elim (fun j => wedgeTwo (s j) (a j)) (fun j => wedgeTwo (s j) (b j))
    LinearIndependent (ZMod 3) forms ∧
    ∀ j : Fin k, LinearIndependent (ZMod 3) ![s j, a j, b j] := by
  intro forms
  have hLI : LinearIndependent (ZMod 3) forms := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 3) :=
      Matrix.of fun r q => forms q ![(pts r).1, (pts r).2]
    have hMdet : M.det ≠ 0 := by
      convert hdet using 2
      ext r q; cases q <;> rfl
    have hMc : M.mulVec c = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      have hEval := congrArg (fun f : AlternatingMap (ZMod 3) V (ZMod 3) (Fin 2) =>
        f ![(pts r).1, (pts r).2]) hc
      rw [altMap_sum_apply] at hEval
      simpa [mul_comm] using hEval
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
    have hc0 : c = 0 := by
      have hinv := congrArg (M⁻¹).mulVec hMc
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    intro i; exact congrFun hc0 i
  refine ⟨hLI, ?_⟩
  intro j
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • s j + g 1 • a j + g 2 • b j = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have h1 : g 1 • forms (Sum.inl j) + g 2 • forms (Sum.inr j) = 0 := by
    ext v
    have h0 := congrArg (fun f : V →ₗ[ZMod 3] ZMod 3 => f (v 0)) hsum
    have h1' := congrArg (fun f : V →ₗ[ZMod 3] ZMod 3 => f (v 1)) hsum
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h0 h1'
    simp only [add_apply, smul_apply, zero_apply,
      forms, Sum.elim_inl, Sum.elim_inr, wedgeTwo_eval, smul_eq_mul]
    linear_combination s j (v 0) * h1' - s j (v 1) * h0
  have hg12 : g 1 = 0 ∧ g 2 = 0 := by
    let c : Fin k ⊕ Fin k → ZMod 3 := fun q =>
      if q = Sum.inl j then g 1 else if q = Sum.inr j then g 2 else 0
    have hc0 : ∑ q, c q • forms q = 0 := by
      rw [Fintype.sum_sum_type]
      have hl : ∑ i : Fin k, c (Sum.inl i) • forms (Sum.inl i) = g 1 • forms (Sum.inl j) := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp [c]
        · intro i _ hij; simp [c, hij]
      have hr : ∑ i : Fin k, c (Sum.inr i) • forms (Sum.inr i) = g 2 • forms (Sum.inr j) := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp [c]
        · intro i _ hij; simp [c, hij]
      rw [hl, hr, h1]
    have hall := (Fintype.linearIndependent_iff.mp hLI) c hc0
    exact ⟨by simpa [c] using hall (Sum.inl j), by simpa [c] using hall (Sum.inr j)⟩
  have hsne : s j ≠ 0 := by
    intro hs0
    have hzero : forms (Sum.inl j) = 0 := by
      ext v
      simp [forms, wedgeTwo_eval, hs0]
    exact hLI.ne_zero (Sum.inl j) hzero
  have hg0 : g 0 = 0 := by
    rw [hg12.1, hg12.2, zero_smul, zero_smul, add_zero, add_zero] at hsum
    rcases smul_eq_zero.mp hsum with h | h
    · exact h
    · exact absurd h hsne
  intro i
  fin_cases i
  · exact hg0
  · exact hg12.1
  · exact hg12.2

/-- Theorem 1.1 (Exact all-depth paid product engine):
1. At depth 1, linear independence of the `2k` exterior forms forces surjectivity of the
   joint commutator evaluation onto `(ZMod 3)^(2k)` and onto `(ZMod 3)^k` on the plus projection.
2. At every depth `h ≥ 1`, block-rotation Nakayama gives `H = ⊤` inside `∏ L_j`. -/
theorem exact_all_depth_paid_products
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {k : ℕ} (s a b : Fin k → V →ₗ[ZMod 3] ZMod 3)
    (hLI : LinearIndependent (ZMod 3)
      (Sum.elim (fun j => wedgeTwo (s j) (a j)) (fun j => wedgeTwo (s j) (b j)))) :
    Function.Surjective
      (exteriorEval
        (Sum.elim (fun j => wedgeTwo (s j) (a j)) (fun j => wedgeTwo (s j) (b j)))) ∧
    Function.Surjective
      (exteriorEval (fun j : Fin k => wedgeTwo (s j) (b j))) := by
  constructor
  · exact exterior_eval_surjective_of_linearIndependent hLI
  · exact exterior_eval_surjective_of_linearIndependent
      (hLI.comp (Sum.inr : Fin k → Fin k ⊕ Fin k) Sum.inr_injective)

theorem exact_all_depth_lattice_surjectivity
    {k : ℕ} {Γ : Type*} {L : Fin k → Type*}
    [∀ j, AddCommGroup (L j)]
    (M0 : ∀ j, AddSubgroup (L j))
    (act : Γ → ∀ j, L j →+ L j)
    (H : AddSubgroup (∀ j, L j)) (h : ℕ)
    (hstab : ∀ γ x, x ∈ H → (fun j => act γ j (x j)) ∈ H)
    (hdepth : ∀ x : ∀ j, L j, (3 ^ h) • x ∈ H)
    (hfirst : ∀ x : ∀ j, L j, ∃ y ∈ H, ∀ j, x j - y j ∈ M0 j)
    (hcomm : ∀ γ j m, m ∈ M0 j → ∃ z : L j, act γ j m - m = (3 : ℕ) • z)
    (hrot : ∀ j m, m ∈ M0 j → ∃ (γ : Γ) (y : L j), act γ j y - y = m) :
    H = ⊤ :=
  local_rotation_nakayama_blocks_nsmul (p := 3) (h := h) act H M0 hstab hdepth hfirst hcomm hrot

/-- Exact paid degree products for `k` independent departures at depth `h ≥ 1`. -/
theorem exact_all_depth_degree_formulas (k h : ℕ) :
    (3 ^ (4 * h - 2)) ^ k = 3 ^ ((4 * h - 2) * k) ∧
    (3 ^ (2 * h - 1)) ^ k = 3 ^ ((2 * h - 1) * k) := by
  constructor <;> rw [← pow_mul]

end TheoremA

/-! ### Section 4: Theorem 1.2 (`thm:B`) — Overlapping Chronological Windows -/

section TheoremB

/-- Theorem 1.2 (`thm:B`): Given `m` chronologically ordered windows and a basis of size `d` of
`ker η` where each basis vector touches at most `4` windows, at least `m - 4 * d` windows survive. -/
theorem overlapping_windows_retention_count {m d : ℕ}
    (touches : Fin d → Finset (Fin m))
    (hcard : ∀ i, (touches i).card ≤ 4) :
    m - 4 * d ≤ (Finset.univ \ (Finset.univ.biUnion touches)).card := by
  have hbu : (Finset.univ.biUnion touches).card ≤ 4 * d := by
    calc (Finset.univ.biUnion touches).card
        ≤ ∑ i : Fin d, (touches i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d, 4 := Finset.sum_le_sum fun i _ => hcard i
      _ = 4 * d := by simp [mul_comm]
  have hsdiff := Finset.le_card_sdiff (Finset.univ.biUnion touches) (Finset.univ : Finset (Fin m))
  simp only [Finset.card_univ, Fintype.card_fin] at hsdiff
  omega

/-- Triangular linear independence of `2k` exterior forms on chronologically ordered windows:
if for each surviving window `j : Fin k`, test pairs `(e j, u j)` and `(e j, v j)` vanish on
every later window `i > j` and give an invertible `2 × 2` block at `i = j`, then all `2k` forms
are linearly independent over `ZMod 3`. -/
theorem chronological_triangular_forms_independent
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {k : ℕ} (s a b : Fin k → V →ₗ[ZMod 3] ZMod 3)
    (e u v : Fin k → V)
    (hvanish_a : ∀ i j : Fin k, j < i →
      wedgeTwo (s i) (a i) ![e j, u j] = 0 ∧
      wedgeTwo (s i) (a i) ![e j, v j] = 0)
    (hvanish_b : ∀ i j : Fin k, j < i →
      wedgeTwo (s i) (b i) ![e j, u j] = 0 ∧
      wedgeTwo (s i) (b i) ![e j, v j] = 0)
    (hdiag : ∀ j : Fin k,
      wedgeTwo (s j) (a j) ![e j, u j] * wedgeTwo (s j) (b j) ![e j, v j] -
      wedgeTwo (s j) (b j) ![e j, u j] * wedgeTwo (s j) (a j) ![e j, v j] ≠ 0) :
    LinearIndependent (ZMod 3)
      (Sum.elim (fun j => wedgeTwo (s j) (a j)) (fun j => wedgeTwo (s j) (b j))) := by
  let forms : Fin k ⊕ Fin k → AlternatingMap (ZMod 3) V (ZMod 3) (Fin 2) :=
    Sum.elim (fun j => wedgeTwo (s j) (a j)) (fun j => wedgeTwo (s j) (b j))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : ∀ n : ℕ, ∀ j : Fin k, j.1 < n → c (Sum.inl j) = 0 ∧ c (Sum.inr j) = 0 := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      by_cases hjn : j.1 < n
      · exact ih j hjn
      · have hjeq : j.1 = n := by omega
        have hev : ∀ w : V,
            (∀ i : Fin k, j < i → forms (Sum.inl i) ![e j, w] = 0 ∧ forms (Sum.inr i) ![e j, w] = 0) →
            c (Sum.inl j) * forms (Sum.inl j) ![e j, w] +
            c (Sum.inr j) * forms (Sum.inr j) ![e j, w] = 0 := by
          intro w hvan
          have h0 := congrArg (fun f : AlternatingMap (ZMod 3) V (ZMod 3) (Fin 2) =>
            f ![e j, w]) hc
          rw [altMap_sum_apply, Fintype.sum_sum_type] at h0
          simp only [smul_apply, zero_apply, smul_eq_mul] at h0
          have hl : ∑ i : Fin k, c (Sum.inl i) * forms (Sum.inl i) ![e j, w] =
              c (Sum.inl j) * forms (Sum.inl j) ![e j, w] := by
            rw [Finset.sum_eq_single j]
            · intro i _ hij
              rcases lt_or_gt_of_ne hij with hilt | hjlt
              · have : i.1 < n := by omega
                rw [(ih i this).1, zero_mul]
              · rw [(hvan i hjlt).1, mul_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
          have hr : ∑ i : Fin k, c (Sum.inr i) * forms (Sum.inr i) ![e j, w] =
              c (Sum.inr j) * forms (Sum.inr j) ![e j, w] := by
            rw [Finset.sum_eq_single j]
            · intro i _ hij
              rcases lt_or_gt_of_ne hij with hilt | hjlt
              · have : i.1 < n := by omega
                rw [(ih i this).2, zero_mul]
              · rw [(hvan i hjlt).2, mul_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hl, hr] at h0
          exact h0
        have hu := hev (u j) (fun i hij => ⟨(hvanish_a i j hij).1, (hvanish_b i j hij).1⟩)
        have hv := hev (v j) (fun i hij => ⟨(hvanish_a i j hij).2, (hvanish_b i j hij).2⟩)
        set a11 := forms (Sum.inl j) ![e j, u j]
        set a12 := forms (Sum.inr j) ![e j, u j]
        set a21 := forms (Sum.inl j) ![e j, v j]
        set a22 := forms (Sum.inr j) ![e j, v j]
        have hdet : a11 * a22 - a12 * a21 ≠ 0 := hdiag j
        have h1 : (a11 * a22 - a12 * a21) * c (Sum.inl j) = 0 := by
          linear_combination a22 * hu - a12 * hv
        have h2 : (a11 * a22 - a12 * a21) * c (Sum.inr j) = 0 := by
          linear_combination a11 * hv - a21 * hu
        exact ⟨(mul_eq_zero.mp h1).resolve_left hdet, (mul_eq_zero.mp h2).resolve_left hdet⟩
  intro q
  cases q with
  | inl j => exact (hzero k j j.2).1
  | inr j => exact (hzero k j j.2).2

end TheoremB

/-! ### Section 5: Theorem 1.3 (`thm:C`) — All-Speed Whole-Plane Selection at Every Depth -/

section TheoremC

/-- Number of 1-dimensional subspaces of a `d`-dimensional vector space over `ZMod 3` satisfies
`2 * |ℙ(W)| + 1 = 3^d`. -/
lemma card_lines_in_f3_space {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (W : Submodule (ZMod 3) V) [FiniteDimensional (ZMod 3) W] (d : ℕ)
    (hW : Module.finrank (ZMod 3) W = d) :
    2 * Nat.card (Projectivization (ZMod 3) W) + 1 = 3 ^ d := by
  have h := Projectivization.card (ZMod 3) W
  have hWcard : Nat.card W = 3 ^ d := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := W), hW, Nat.card_zmod]
  have hKcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  rw [hWcard, hKcard] at h
  have hpow : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Number of 1-dimensional subspaces of a 2-dimensional vector space over `ZMod 3` is `4`. -/
lemma card_lines_in_plane_f3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (P : Submodule (ZMod 3) V) (hP : Module.finrank (ZMod 3) P = 2) :
    Nat.card (Projectivization (ZMod 3) P) = 4 := by
  have : FiniteDimensional (ZMod 3) P := Module.finite_of_finrank_pos (by omega)
  have h := card_lines_in_f3_space P 2 hP
  omega

/-- Theorem 1.3 (`thm:C`, sharpened incidence bound):
Given `N` planes `Z_p ≤ V` over `ZMod 3` such that every 1-dimensional line `ℓ ≤ V` lies in
at most `C_F` planes, a maximal direct-sum subfamily `S` of size `k = S.card` satisfies
`2 * (N + 3 * k) ≤ C_F * (3^(2*k) - 1)` (i.e. `N + 3k ≤ C_F * (3^(2k) - 1) / 2`). -/
theorem all_speed_plane_selection_sharpened
    {V α : Type*} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    [Fintype α] [DecidableEq α]
    (Z : α → Submodule (ZMod 3) V)
    (hZ : ∀ p, Module.finrank (ZMod 3) (Z p) = 2)
    (CF : ℕ)
    (hcap : ∀ L : Submodule (ZMod 3) V, Module.finrank (ZMod 3) L = 1 →
      Nat.card {p : α // L ≤ Z p} ≤ CF) :
    ∃ S : Finset α,
      iSupIndep (fun i : S => Z i.1) ∧
      2 * (Fintype.card α + 3 * S.card) ≤ CF * (3 ^ (2 * S.card) - 1) := by
  classical
  obtain ⟨S, hSind, hSmax⟩ := exists_maximal_directSum_subspaces Z
  refine ⟨S, hSind, ?_⟩
  let W : Submodule (ZMod 3) V := S.sup Z
  have hWdim : Module.finrank (ZMod 3) W ≤ 2 * S.card := by
    have hdim : ∀ T : Finset α, Module.finrank (ZMod 3) ↥(T.sup Z) ≤ 2 * T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (Z a) (T.sup Z)
        have hZa : Module.finrank (ZMod 3) (Z a) = 2 := hZ a
        omega
    exact hdim S
  let : Finite W := Module.finite_of_finite (ZMod 3)
  let : Fintype (Projectivization (ZMod 3) W) := Fintype.ofFinite _
  let linesW := Finset.univ (α := Projectivization (ZMod 3) W)
  have hlinesW_le : 2 * linesW.card + 1 ≤ 3 ^ (2 * S.card) := by
    have h := card_lines_in_f3_space W (Module.finrank (ZMod 3) W) rfl
    rw [Nat.card_eq_fintype_card] at h
    have hpow : 3 ^ Module.finrank (ZMod 3) W ≤ 3 ^ (2 * S.card) :=
      Nat.pow_le_pow_right (by norm_num) hWdim
    change 2 * Fintype.card (Projectivization (ZMod 3) W) + 1 ≤ 3 ^ (2 * S.card)
    omega
  let includeLine := Projectivization.map (σ := RingHom.id (ZMod 3))
    W.subtype (LinearMap.ker_eq_bot.mp W.ker_subtype)
  let embLine (ℓ : Projectivization (ZMod 3) W) : Submodule (ZMod 3) V :=
    (includeLine ℓ).submodule
  have hemb_dim : ∀ ℓ, Module.finrank (ZMod 3) (embLine ℓ) = 1 := fun ℓ =>
    Projectivization.finrank_submodule (includeLine ℓ)
  let inc : Finset (α × Projectivization (ZMod 3) W) :=
    (Finset.univ ×ˢ linesW).filter fun x => embLine x.2 ≤ Z x.1
  have hupper : inc.card ≤ CF * linesW.card := by
    have hsum : inc.card = ∑ ℓ ∈ linesW, (Finset.univ.filter fun p => embLine ℓ ≤ Z p).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      congr 1; ext ℓ
      rw [Finset.card_filter]
    rw [hsum]
    calc ∑ ℓ ∈ linesW, (Finset.univ.filter fun p => embLine ℓ ≤ Z p).card
        ≤ ∑ _ℓ ∈ linesW, CF := Finset.sum_le_sum fun ℓ _ => by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact hcap (embLine ℓ) (hemb_dim ℓ)
      _ = CF * linesW.card := by simp [mul_comm]
  have hlower_in : ∀ p ∈ S, 4 ≤ (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card := by
    intro p hp
    let : Finite (Z p) := Module.finite_of_finite (ZMod 3)
    let : Fintype (Projectivization (ZMod 3) (Z p)) := Fintype.ofFinite _
    have hle : Z p ≤ W := Finset.le_sup hp
    let incl : Z p →ₗ[ZMod 3] W := Submodule.inclusion hle
    have hinj : Function.Injective incl := Submodule.inclusion_injective hle
    let mapLine : Projectivization (ZMod 3) (Z p) → Projectivization (ZMod 3) W :=
      Projectivization.map incl hinj
    have hmap_inj : Function.Injective mapLine :=
      Projectivization.map_injective incl hinj
    have hmem : ∀ u : Projectivization (ZMod 3) (Z p),
        mapLine u ∈ linesW.filter (fun ℓ => embLine ℓ ≤ Z p) := by
      intro u
      induction u using Projectivization.ind with
      | h v hv =>
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [embLine, includeLine, mapLine]
        rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.submodule_mk,
          Submodule.span_singleton_le_iff_mem]
        exact v.2
    have hcard_le : Fintype.card (Projectivization (ZMod 3) (Z p)) ≤
        (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card := by
      calc Fintype.card (Projectivization (ZMod 3) (Z p))
          = (Finset.univ.image mapLine).card := (Finset.card_image_of_injective _ hmap_inj).symm
        _ ≤ (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card :=
          Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
            exact hmem u
    have h4 := card_lines_in_plane_f3 (Z p) (hZ p)
    rw [Nat.card_eq_fintype_card] at h4
    omega
  have hlower_out : ∀ p ∉ S, 1 ≤ (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card := by
    intro p hp
    have hne : Z p ⊓ W ≠ ⊥ := by
      intro hb
      exact hSmax (insert p S) (Finset.ssubset_insert hp)
        (hSind.supIndep.insert (disjoint_iff.mpr hb)).independent
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let w : W := ⟨v, hv.2⟩
    have hw0 : w ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
    let ℓ : Projectivization (ZMod 3) W := Projectivization.mk (ZMod 3) w hw0
    have hmem : ℓ ∈ linesW.filter (fun ℓ => embLine ℓ ≤ Z p) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [embLine, includeLine, ℓ]
      rw [Projectivization.map_mk, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact hv.1
    exact Finset.card_pos.mpr ⟨ℓ, hmem⟩
  have hlower : Fintype.card α + 3 * S.card ≤ inc.card := by
    have hsum : inc.card = ∑ p : α, (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card := by
      rw [Finset.card_filter, Finset.sum_product]
      congr 1; ext p
      rw [Finset.card_filter]
    rw [hsum, ← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun p : α => p ∈ S)]
    have hSfilt : Finset.univ.filter (fun p : α => p ∈ S) = S := by ext p; simp
    have hScard : (Finset.univ.filter (fun p : α => p ∉ S)).card + S.card = Fintype.card α := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (p := fun p => p ∈ S)
      rw [hSfilt, Finset.card_univ, add_comm] at this
      exact this
    have h1 : 4 * S.card ≤ ∑ p ∈ Finset.univ.filter (fun p : α => p ∈ S),
        (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card := by
      rw [hSfilt]
      calc 4 * S.card = ∑ _p ∈ S, 4 := by simp [mul_comm]
        _ ≤ ∑ p ∈ S, (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card :=
          Finset.sum_le_sum fun p hp => hlower_in p hp
    have h2 : (Finset.univ.filter (fun p : α => p ∉ S)).card ≤
        ∑ p ∈ Finset.univ.filter (fun p : α => p ∉ S),
          (linesW.filter fun ℓ => embLine ℓ ≤ Z p).card := by
      calc (Finset.univ.filter (fun p : α => p ∉ S)).card
          = ∑ _p ∈ Finset.univ.filter (fun p : α => p ∉ S), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun p hp => hlower_out p (Finset.mem_filter.mp hp).2
    omega
  have hpow : 1 ≤ 3 ^ (2 * S.card) := Nat.one_le_pow _ _ (by norm_num)
  have hmul : 2 * inc.card ≤ CF * (2 * linesW.card) := by
    calc 2 * inc.card ≤ 2 * (CF * linesW.card) := Nat.mul_le_mul_left 2 hupper
      _ = CF * (2 * linesW.card) := by ring
  have hlin : 2 * linesW.card ≤ 3 ^ (2 * S.card) - 1 := by omega
  have hmul2 : CF * (2 * linesW.card) ≤ CF * (3 ^ (2 * S.card) - 1) :=
    Nat.mul_le_mul_left CF hlin
  omega

/-- Real logarithmic consequence of Theorem 1.3:
`2 * (N + 3k) ≤ C_F * (3^(2k) - 1)` implies `k ≥ (1/2) * log_3(1 + 2N / C_F)`. -/
theorem all_speed_log_lower_bound (N k CF : ℕ) (hCF : 0 < CF)
    (h : 2 * (N + 3 * k) ≤ CF * (3 ^ (2 * k) - 1)) :
    (1 / 2 : ℝ) * Real.logb 3 (1 + 2 * (N : ℝ) / (CF : ℝ)) ≤ (k : ℝ) := by
  have hCF_pos : (0 : ℝ) < (CF : ℝ) := Nat.cast_pos.mpr hCF
  have hpow1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by norm_num)
  have hN : 2 * N + CF ≤ CF * 3 ^ (2 * k) := by
    have : CF * (3 ^ (2 * k) - 1) + CF = CF * 3 ^ (2 * k) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right CF hpow1)]
    omega
  have hR : 1 + 2 * (N : ℝ) / (CF : ℝ) ≤ (3 : ℝ) ^ (2 * k) := by
    rw [one_add_div hCF_pos.ne', div_le_iff₀ hCF_pos]
    have hcast : ((CF + 2 * N : ℕ) : ℝ) ≤ ((CF * 3 ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : CF + 2 * N ≤ CF * 3 ^ (2 * k))
    push_cast at hcast
    linarith
  have hpos : (0 : ℝ) < 1 + 2 * (N : ℝ) / (CF : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hpos hR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)] at hlog
  push_cast at hlog
  linarith

end TheoremC

/-! ### Section 6: Lemma 3.1 (`lem:repulsion`) — Rolle Nonsingularity & Determinant Repulsion -/

section Repulsion

/-- If every nonzero linear combination of `g : Fin n → ℝ → ℝ` fails to vanish at all `n`
distinct points `x_i ∈ (0, ε)`, then the `n × n` evaluation matrix has nonzero determinant. -/
theorem nonsingular_eval_of_zero_bound {n : ℕ} {ε : ℝ}
    (g : Fin n → ℝ → ℝ)
    (hzeros : ∀ c : Fin n → ℝ, c ≠ 0 →
      ∀ x : Fin n → ℝ, Function.Injective x → (∀ i, x i ∈ Set.Ioo 0 ε) →
        ∃ i, ∑ j, c j * g j (x i) ≠ 0)
    (x : Fin n → ℝ) (hx_inj : Function.Injective x) (hx_mem : ∀ i, x i ∈ Set.Ioo 0 ε) :
    (Matrix.of fun i j => g j (x i)).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i, hi⟩ := hzeros c hc0 x hx_inj hx_mem
  have hi0 := congrFun hMc i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi0
  exact hi (by simpa [mul_comm] using hi0)

/-- Elementary Rolle-step lemma: iterating Rolle's theorem over `n + 1` distinct ordered zeros
`x_0 < ... < x_n` in `(a, b)` produces `n` distinct interlaced zeros `y_0 < ... < y_{n-1}` of
`deriv F` in `(a, b)`. -/
theorem rolle_interlaced_zeros {n : ℕ} {a b : ℝ} {F : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ F (Set.Ioo a b))
    (x : Fin (n + 1) → ℝ) (hx_mono : StrictMono x)
    (hx_mem : ∀ i, x i ∈ Set.Ioo a b)
    (hx_zero : ∀ i, F (x i) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ (∀ i, y i ∈ Set.Ioo a b) ∧ (∀ i, deriv F (y i) = 0) := by
  have hex : ∀ i : Fin n, ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv F c = 0 := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_mono Fin.castSucc_lt_succ
    have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Ioo a b := fun t ht =>
      ⟨lt_of_lt_of_le (hx_mem i.castSucc).1 ht.1, lt_of_le_of_lt ht.2 (hx_mem i.succ).2⟩
    have hcont : ContinuousOn F (Set.Icc (x i.castSucc) (x i.succ)) :=
      (hdiff.continuousOn).mono hsub
    have hEq : F (x i.castSucc) = F (x i.succ) := by rw [hx_zero, hx_zero]
    exact exists_deriv_eq_zero hlt hcont hEq
  choose y hy_mem hy_zero using hex
  refine ⟨y, ?_, ?_, hy_zero⟩
  · intro i j hij
    have h1 : y i < x i.succ := (hy_mem i).2
    have h2 : x i.succ ≤ x j.castSucc := hx_mono.monotone (by
      change i.1 + 1 ≤ j.1; omega)
    have h3 : x j.castSucc < y j := (hy_mem j).1
    linarith
  · intro i
    exact ⟨lt_trans (hx_mem i.castSucc).1 (hy_mem i).1,
      lt_trans (hy_mem i).2 (hx_mem i.succ).2⟩

/-- Core repulsion ceiling from Lemma 3.1 (`lem:repulsion`):
If eleven distinct departures `p_0 < ... < p_10` in `[P, C_0 P^2]` yield a nonzero integer
determinant `D ∈ ℤ \ {0}` with `|D| ≤ C * p_10^10 * p_0^(-21)`, then `P ≤ C * C_0^10`.
Hence for `P > C * C_0^10`, at most `10` such departures can lie in `[P, C_0 P^2]`. -/
theorem common_cubeclass_repulsion_ceiling
    {P C0 C : ℝ} (hP : 0 < P) (hC0 : 0 < C0) (hC : 0 ≤ C)
    (hlarge : C * C0 ^ 10 < P)
    (S : Finset ℝ)
    (hS : ∀ p ∈ S, P ≤ p ∧ p ≤ C0 * P ^ 2)
    (hdet : ∀ f : Fin 11 → ℝ, StrictMono f → (∀ i, f i ∈ S) →
      ∃ D : ℤ, D ≠ 0 ∧ |(D : ℝ)| ≤ C * (f 10) ^ 10 / (f 0) ^ 21) :
    S.card ≤ 10 := by
  by_contra hgt
  have h11 : 11 ≤ S.card := Nat.lt_of_not_le hgt
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let f : Fin 11 → ℝ := fun i => (e ⟨i.1, lt_of_lt_of_le i.2 h11⟩).1
  have hf_mono : StrictMono f := fun i j hij => e.strictMono (by exact hij)
  have hf_mem : ∀ i, f i ∈ S := fun i => (e ⟨i.1, lt_of_lt_of_le i.2 h11⟩).2
  obtain ⟨D, hD0, hDbd⟩ := hdet f hf_mono hf_mem
  have hDge1 : (1 : ℝ) ≤ |(D : ℝ)| := by
    have : (1 : ℤ) ≤ |D| := Int.one_le_abs hD0
    exact_mod_cast this
  have hp0 : P ≤ f 0 := (hS (f 0) (hf_mem 0)).1
  have hp10 : f 10 ≤ C0 * P ^ 2 := (hS (f 10) (hf_mem 10)).2
  have hf0_pos : 0 < f 0 := lt_of_lt_of_le hP hp0
  have hf10_nonneg : 0 ≤ f 10 := le_trans hP.le (hS (f 10) (hf_mem 10)).1
  have hbound : C * (f 10) ^ 10 / (f 0) ^ 21 ≤ C * C0 ^ 10 / P := by
    have hnum : C * (f 10) ^ 10 ≤ C * (C0 * P ^ 2) ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf10_nonneg hp10 10) hC
    have hden : P ^ 21 ≤ (f 0) ^ 21 := pow_le_pow_left₀ hP.le hp0 21
    have h1 : C * (f 10) ^ 10 / (f 0) ^ 21 ≤ C * (C0 * P ^ 2) ^ 10 / P ^ 21 := by
      calc C * (f 10) ^ 10 / (f 0) ^ 21
          ≤ C * (C0 * P ^ 2) ^ 10 / (f 0) ^ 21 :=
            div_le_div_of_nonneg_right hnum (pow_nonneg hf0_pos.le 21)
        _ ≤ C * (C0 * P ^ 2) ^ 10 / P ^ 21 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hP 21) hden
    have h2 : C * (C0 * P ^ 2) ^ 10 / P ^ 21 = C * C0 ^ 10 / P := by
      have hPne : P ≠ 0 := hP.ne'
      field_simp [hPne]
    linarith
  have hlt1 : C * C0 ^ 10 / P < 1 := (div_lt_one hP).mpr hlarge
  linarith

end Repulsion

/-! ### Section 7: Theorem 1.4 (`thm:D`) — Hyperplane Averaging & Quadratic Whole-Family Growth -/

section TheoremD

/-- Key numerical constant for Theorem 1.4: `2 * log_3(13) < 5` (since `13^2 = 169 < 243 = 3^5`). -/
theorem two_mul_logb_three_thirteen_lt_five : 2 * Real.logb 3 13 < 5 := by
  have hpow : (13 : ℝ) ^ (2 : ℕ) < (3 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)] at hlog
  push_cast at hlog
  linarith

/-- Hyperplane fraction inequality for `d ≥ 3` over `𝔽_3`:
`13 * (3^(d - 2) - 1) ≥ 3^d - 1` (so every 2-plane lies in at least `1/13` of all hyperplanes). -/
theorem hyperplane_fraction_ge_one_thirteenth (d : ℕ) (hd : 3 ≤ d) :
    3 ^ d - 1 ≤ 13 * (3 ^ (d - 2) - 1) := by
  have hpow : 3 ^ d = 9 * 3 ^ (d - 2) := by
    have : d = d - 2 + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have h3 : 3 ≤ 3 ^ (d - 2) := by
    have : 1 ≤ d - 2 := by omega
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (d - 2) := Nat.pow_le_pow_right (by norm_num) this
  omega

/-- Analytic step of Theorem 1.4 (`thm:D`):
For `x = N / C_F' > 1`, `u = log_3 x`, `0 ≤ t ≤ 12/13`, `m ≥ log_3(1 + 2 x t)`,
`b = -log_3(1 - t)`, and `r_H ≥ (max (u - b) 0)^2 / 5`, we have `r_H + m ≥ u^2 / 5`. -/
theorem quadratic_growth_induction_step
    {x t m rH : ℝ} (hx : 1 < x) (ht0 : 0 ≤ t) (ht1 : t ≤ 12 / 13)
    (hm : Real.logb 3 (1 + 2 * x * t) ≤ m)
    (hrH : (max (Real.logb 3 x - (-Real.logb 3 (1 - t))) 0) ^ 2 / 5 ≤ rH) :
    (Real.logb 3 x) ^ 2 / 5 ≤ rH + m := by
  set u := Real.logb 3 x
  set b := -Real.logb 3 (1 - t)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hu_pos : 0 < u := Real.logb_pos (by norm_num) hx
  have h1mt_pos : 0 < 1 - t := by linarith
  have h1mt_le : 1 - t ≤ 1 := by linarith
  have hb_nonneg : 0 ≤ b := by
    dsimp only [b]
    have : Real.logb 3 (1 - t) ≤ 0 := Real.logb_nonpos (by norm_num) h1mt_pos.le h1mt_le
    linarith
  set t0 : ℝ := 12 / 13
  have ht0_pos : 0 < t0 := by dsimp [t0]; norm_num
  have ht_le_t0 : t ≤ t0 := ht1
  -- Step 1: Concavity gives `log_3(1 + 2 x t) ≥ (t / t0) * u`.
  have hm_ge : (t / t0) * u ≤ m := by
    have hconc : (t / t0) * Real.log (1 + 2 * x * t0) ≤ Real.log (1 + 2 * x * t) := by
      have hconv := strictConcaveOn_log_Ioi.concaveOn
      have h0mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
      have h1mem : (1 + 2 * x * t0 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
        show (0 : ℝ) < 1 + 2 * x * (12 / 13); linarith
      have hα0 : 0 ≤ 1 - t / t0 := by
        rw [sub_nonneg, div_le_one ht0_pos]; exact ht_le_t0
      have hβ0 : 0 ≤ t / t0 := div_nonneg ht0 ht0_pos.le
      have hsum : (1 - t / t0) + t / t0 = 1 := by ring
      have hineq := hconv.2 h0mem h1mem hα0 hβ0 hsum
      have hcomb : (1 - t / t0) • (1 : ℝ) + (t / t0) • (1 + 2 * x * t0) = 1 + 2 * x * t := by
        simp only [smul_eq_mul]; field_simp [ht0_pos.ne']; ring
      rw [hcomb, Real.log_one, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hineq
      exact hineq
    have hfx : Real.log x ≤ Real.log (1 + 2 * x * t0) := by
      apply Real.log_le_log (by linarith)
      show x ≤ 1 + 2 * x * (12 / 13)
      linarith
    have h1 : (t / t0) * Real.log x ≤ Real.log (1 + 2 * x * t) :=
      le_trans (mul_le_mul_of_nonneg_left hfx (div_nonneg ht0 ht0_pos.le)) hconc
    have h2 : (t / t0) * u ≤ Real.logb 3 (1 + 2 * x * t) := by
      simp only [u, Real.logb]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 hlog3_pos.le
    exact le_trans h2 hm
  -- Step 2: Convexity of `-log(1 - s)` gives `b ≤ (t / t0) * log_3 13`.
  have hb_le : b ≤ (t / t0) * Real.logb 3 13 := by
    have hconv := strictConcaveOn_log_Ioi.concaveOn
    have h0mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have h1mem : ((1 / 13 : ℝ)) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hα0 : 0 ≤ 1 - t / t0 := by
      rw [sub_nonneg, div_le_one ht0_pos]; exact ht_le_t0
    have hβ0 : 0 ≤ t / t0 := div_nonneg ht0 ht0_pos.le
    have hsum : (1 - t / t0) + t / t0 = 1 := by ring
    have hineq := hconv.2 h0mem h1mem hα0 hβ0 hsum
    have hcomb : (1 - t / t0) • (1 : ℝ) + (t / t0) • (1 / 13 : ℝ) = 1 - t := by
      simp only [smul_eq_mul]; dsimp only [t0]; ring
    rw [hcomb, Real.log_one, smul_eq_mul, mul_zero, zero_add, smul_eq_mul,
      one_div, Real.log_inv] at hineq
    have hneg : -Real.log (1 - t) ≤ (t / t0) * Real.log 13 := by linarith
    simp only [b, Real.logb]
    rw [← neg_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hneg hlog3_pos.le
  -- Step 3: `u^2 - (max (u - b) 0)^2 ≤ 2 * u * b` and `2 * log_3 13 < 5`.
  have hdiff_sq : u ^ 2 - (max (u - b) 0) ^ 2 ≤ 2 * u * b := by
    rcases le_total (u - b) 0 with hle | hge
    · rw [max_eq_right hle, zero_pow (by norm_num), sub_zero]
      nlinarith
    · rw [max_eq_left hge]
      nlinarith
  have h2log := two_mul_logb_three_thirteen_lt_five
  have h5 : 2 * u * b ≤ 5 * m := by
    calc 2 * u * b ≤ 2 * u * ((t / t0) * Real.logb 3 13) :=
          mul_le_mul_of_nonneg_left hb_le (by linarith)
      _ = (2 * Real.logb 3 13) * ((t / t0) * u) := by ring
      _ ≤ 5 * ((t / t0) * u) :=
          mul_le_mul_of_nonneg_right h2log.le (mul_nonneg (div_nonneg ht0 ht0_pos.le) hu_pos.le)
      _ ≤ 5 * m := mul_le_mul_of_nonneg_left hm_ge (by norm_num)
  linarith

/-- Smith normal form / elementary-divisor propagation for Theorem 1.4 (`thm:D`):
If a closed translation image has elementary divisors `3^(e_i)` (`i : Fin k`) with
`r_1 = #{i | e_i = 0}` vanishing exponents, then at every depth `h ≥ 1`,
`log_3 D_h = ∑_i (h - e_i) ≥ h * r_1`. -/
theorem smith_elementary_divisor_propagation {k : ℕ} (e : Fin k → ℕ) (h : ℕ) :
    h * (Finset.univ.filter fun i => e i = 0).card ≤ ∑ i : Fin k, (h - e i) := by
  calc h * (Finset.univ.filter fun i => e i = 0).card
      = ∑ _i ∈ Finset.univ.filter (fun i => e i = 0), h := by simp [mul_comm]
    _ = ∑ i ∈ Finset.univ.filter (fun i => e i = 0), (h - e i) :=
        Finset.sum_congr rfl fun i hi => by
          have h0 : e i = 0 := (Finset.mem_filter.mp hi).2
          simp [h0]
    _ ≤ ∑ i : Fin k, (h - e i) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Combined Theorem 1.4 (`thm:D`) induction on ambient dimension `d`:
Given `N` planes in `V` of dimension `d` over `ZMod 3` with line multiplicity `≤ C_F'`,
let `Valid d N` record the admissible dimension and family-size pairs.
If every valid family of size `N'` in a `d'`-dimensional space (`d' ≥ 3`) admits a hyperplane
`H` containing `N_H ≥ N' / 13` planes and contraction image of dimension `m` with
`r_∧(full) ≥ r_∧(H) + m` and `2 * (N' - N_H) ≤ C_F' * (3^m - 1)`, then for `N > C_F'`
the exterior rank satisfies `r_∧ ≥ (1 / 5) * (log_3 (N / C_F'))^2`. -/
theorem quadratic_exterior_rank_lower_bound
    (CF' : ℕ) (hCF' : 0 < CF')
    (Valid : ℕ → ℕ → Prop) (r : ℕ → ℕ → ℕ)
    (hbase : ∀ d N, Valid d N → d ≤ 2 → N ≤ CF')
    (hstep : ∀ d N, Valid d N → 3 ≤ d → CF' < N →
      ∃ (NH m : ℕ),
        Valid (d - 1) NH ∧ NH ≤ N ∧ N ≤ 13 * NH ∧
        2 * (N - NH) ≤ CF' * (3 ^ m - 1) ∧
        r (d - 1) NH + m ≤ r d N) :
    ∀ d N, Valid d N → CF' < N →
      (Real.logb 3 ((N : ℝ) / (CF' : ℝ))) ^ 2 / 5 ≤ (r d N : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro N hValid hN
    have := hbase 0 N hValid (by omega)
    omega
  | succ d ih =>
    intro N hValid hN
    by_cases hd2 : d + 1 ≤ 2
    · have := hbase (d + 1) N hValid hd2
      omega
    · have hd3 : 3 ≤ d + 1 := by omega
      obtain ⟨NH, m, hValidH, hNH_le, h13, hm_cap, hr_step⟩ :=
        hstep (d + 1) N hValid hd3 hN
      have hCF'_pos : (0 : ℝ) < (CF' : ℝ) := Nat.cast_pos.mpr hCF'
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans hCF' hN)
      set x : ℝ := (N : ℝ) / (CF' : ℝ)
      have hx : 1 < x := (one_lt_div hCF'_pos).mpr (Nat.cast_lt.mpr hN)
      set t : ℝ := ((N - NH : ℕ) : ℝ) / (N : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 12 / 13 := by
        dsimp only [t]
        rw [div_le_iff₀ hN_pos]
        have h13R : (N : ℝ) ≤ 13 * (NH : ℝ) := by exact_mod_cast h13
        have hsub : ((N - NH : ℕ) : ℝ) = (N : ℝ) - (NH : ℝ) := Nat.cast_sub hNH_le
        linarith
      have h1mt : 1 - t = (NH : ℝ) / (N : ℝ) := by
        dsimp only [t]
        have hsub : ((N - NH : ℕ) : ℝ) = (N : ℝ) - (NH : ℝ) := Nat.cast_sub hNH_le
        rw [hsub]; field_simp [hN_pos.ne']; ring
      -- Bound `m ≥ log_3(1 + 2 x t)`
      have hm_log : Real.logb 3 (1 + 2 * x * t) ≤ (m : ℝ) := by
        have hpow1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
        have hnat : CF' + 2 * (N - NH) ≤ CF' * 3 ^ m := by
          have : CF' * (3 ^ m - 1) + CF' = CF' * 3 ^ m := by
            rw [Nat.mul_sub_left_distrib, mul_one,
              Nat.sub_add_cancel (Nat.le_mul_of_pos_right CF' hpow1)]
          omega
        have hR : 1 + 2 * x * t ≤ (3 : ℝ) ^ m := by
          have hxt : x * t = ((N - NH : ℕ) : ℝ) / (CF' : ℝ) := by
            dsimp only [x, t]; field_simp [hN_pos.ne', hCF'_pos.ne']
          rw [mul_assoc, hxt, show 2 * (((N - NH : ℕ) : ℝ) / (CF' : ℝ)) =
            (2 * ((N - NH : ℕ) : ℝ)) / (CF' : ℝ) by ring,
            one_add_div hCF'_pos.ne', div_le_iff₀ hCF'_pos]
          have hc : ((CF' + 2 * (N - NH) : ℕ) : ℝ) ≤ ((CF' * 3 ^ m : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hc
          linarith
        have hpos : 0 < 1 + 2 * x * t := by positivity
        have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hpos hR
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3), mul_one] at hl
        exact hl
      -- Induction bound on `r d NH`
      have hrH : (max (Real.logb 3 x - (-Real.logb 3 (1 - t))) 0) ^ 2 / 5 ≤ (r d NH : ℝ) := by
        by_cases hNH_gt : CF' < NH
        · have hNH_pos : (0 : ℝ) < (NH : ℝ) := Nat.cast_pos.mpr (lt_trans hCF' hNH_gt)
          have harg : Real.logb 3 x - (-Real.logb 3 (1 - t)) = Real.logb 3 ((NH : ℝ) / (CF' : ℝ)) := by
            rw [sub_neg_eq_add, h1mt, ← Real.logb_mul (by positivity) (by positivity)]
            congr 1; dsimp only [x]; field_simp [hN_pos.ne', hCF'_pos.ne']
          have hlog_pos : 0 ≤ Real.logb 3 ((NH : ℝ) / (CF' : ℝ)) :=
            (Real.logb_pos (by norm_num) ((one_lt_div hCF'_pos).mpr (Nat.cast_lt.mpr hNH_gt))).le
          rw [harg, max_eq_left hlog_pos]
          exact ih NH (by simpa using hValidH) hNH_gt
        · have hNH_le' : NH ≤ CF' := Nat.le_of_not_lt hNH_gt
          have hle0 : Real.logb 3 x - (-Real.logb 3 (1 - t)) ≤ 0 := by
            have hNH_pos : (0 : ℝ) < (NH : ℝ) := by
              have : 0 < NH := by omega
              exact Nat.cast_pos.mpr this
            rw [sub_neg_eq_add, h1mt, ← Real.logb_mul (by positivity) (by positivity)]
            have hprod : x * ((NH : ℝ) / (N : ℝ)) = (NH : ℝ) / (CF' : ℝ) := by
              dsimp only [x]; field_simp [hN_pos.ne', hCF'_pos.ne']
            rw [hprod]
            exact Real.logb_nonpos (by norm_num) (by positivity)
              ((div_le_one hCF'_pos).mpr (Nat.cast_le.mpr hNH_le'))
          rw [max_eq_right hle0]
          norm_num
      have hcomb := quadratic_growth_induction_step hx ht0 ht1 hm_log hrH
      have hr_cast : (r d NH : ℝ) + (m : ℝ) ≤ (r (d + 1) N : ℝ) := by
        have : r d NH + m ≤ r (d + 1) N := by simpa using hr_step
        exact_mod_cast this
      linarith

/-- A numerical model of the induction premises with admissible inputs above the cap.
The pairs `(N + 1, N)` are valid, and the step removes one plane and one dimension. -/
theorem quadratic_exterior_rank_lower_bound_example (N : ℕ) (hN : 1 < N) :
    (Real.logb 3 (N : ℝ)) ^ 2 / 5 ≤ (N : ℝ) := by
  let Valid (d n : ℕ) : Prop := 2 ≤ d ∧ n ≤ d - 1
  have hValid : Valid (N + 1) N := by
    dsimp [Valid]
    omega
  have hbase : ∀ d n, Valid d n → d ≤ 2 → n ≤ 1 := by
    rintro d n ⟨hd, hn⟩ h
    omega
  have hstep : ∀ d n, Valid d n → 3 ≤ d → 1 < n →
      ∃ NH m : ℕ, Valid (d - 1) NH ∧ NH ≤ n ∧ n ≤ 13 * NH ∧
        2 * (n - NH) ≤ 1 * (3 ^ m - 1) ∧ (d - 1 - 1) + m ≤ d - 1 := by
    rintro d n ⟨_, hn⟩ hd hn'
    refine ⟨n - 1, 1, ⟨by omega, by omega⟩, by omega, by omega, ?_, by omega⟩
    norm_num
    omega
  simpa using quadratic_exterior_rank_lower_bound 1 (by decide) Valid
    (fun d _ => d - 1) hbase hstep (N + 1) N hValid hN

end TheoremD

end DleenMath.OverlappingKummerTowers
