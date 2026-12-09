import Mathlib

/-!
# Paper 28, Section 5: two quartics and the projective Hessian group `H_36 = C_3² ⋊ C_4`

Formalization of the finite-group part of Theorem B(2).

* `involution_has_fixed_line` and `sq_neg_one_conj_quarter`: on `𝔽₃²` every non-scalar
  involution fixes a line, and every `T` with `T² = -I` is conjugate to the quarter turn
  `J = [[0,-1],[1,0]]` (`X² + 1` is irreducible over `𝔽₃`).  This is the step
  "`T² = ±I`; an involution has a fixed line, so `T² = -I`; all such are conjugate to a
  quarter turn" of Section 5.
* `H36` is the group `𝔽₃² ⋊ C₄` with the generator acting by the quarter turn, realized as
  a concrete multiplication on pairs; `h36_group_laws` checks associativity, identity and
  inverses, `h36_card` its order `36`, and `quarter_free` that `C₄` acts freely on the eight
  nonzero characters with exactly two orbits (the two quartic constituents).
* `chiH36`: the character of `A ⊕ B` (sum of the eight nontrivial characters of `N`,
  induced): `⟨χ,χ⟩ = 2` (two irreducible constituents), Frobenius–Schur average `2` (both
  orthogonal), `dim (Sym²)^G = 2` (the two symmetric-square poles) and
  `dim (∧³)^G = 2` (exterior-cube pole order `2`, equality in Theorem A on `4+4`).
* Projective realization over `ℤ[ζ₃]` (the ring `ZetaThree` of Eisenstein integers): clock `Z`,
  shift `X` and the discrete Fourier matrix `F` satisfy `ZX = ζ XZ`, `X³ = Z³ = 1`,
  `F X = Z F`, `F Z = X⁻¹ F`, and `F² = 3 · P` with `P` the inversion permutation
  `e_j ↦ e_{-j}`; so `F` normalizes `⟨X, Z⟩` projectively and acts on it by the quarter turn.
-/

namespace Langlands.ExteriorCubeConverse.Hessian

/-! ## Two-by-two matrices over `𝔽₃` -/

/-- `[[a, b], [c, d]]` over `𝔽₃` as a quadruple. -/
abbrev Q := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

def qmul (x y : Q) : Q :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

def qdet (x : Q) : ZMod 3 := x.1 * x.2.2.2 - x.2.1 * x.2.2.1

def qapp (T : Q) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (T.1 * v.1 + T.2.1 * v.2, T.2.2.1 * v.1 + T.2.2.2 * v.2)

def qI : Q := (1, 0, 0, 1)
def qmI : Q := (2, 0, 0, 2)
/-- The quarter turn `J = [[0,-1],[1,0]]`. -/
def qJ : Q := (0, 2, 1, 0)

/-- `X² + 1` has no root in `𝔽₃`. -/
theorem x2_add_one_irreducible : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide

/-- A non-scalar involution of `𝔽₃²` has a fixed line. -/
theorem involution_has_fixed_line : ∀ T : Q, (qmul T T = qI ∧ T ≠ qI ∧ T ≠ qmI) →
    ∃ v : ZMod 3 × ZMod 3, v ≠ (0, 0) ∧ qapp T v = v := by decide

/-- Every `T` with `T² = -I` is `GL₂(𝔽₃)`-conjugate to the quarter turn. -/
theorem sq_neg_one_conj_quarter : ∀ T : Q, qmul T T = qmI →
    ∃ P : Q, qdet P ≠ 0 ∧ qmul P T = qmul qJ P := by decide

/-- The quarter turn has order four and squares to inversion. -/
theorem qJ_sq : qmul qJ qJ = qmI ∧ qmul qmI qmI = qI := by decide

/-! ## The group `H_36 = 𝔽₃² ⋊ C₄` -/

/-- Elements `(v, k)`, `v ∈ 𝔽₃²`, `k ∈ ℤ/4`. -/
abbrev H36 := (ZMod 3 × ZMod 3) × ZMod 4

/-- The quarter turn `(x, y) ↦ (-y, x)`. -/
def rot (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (-v.2, v.1)

def rotPow : ℕ → (ZMod 3 × ZMod 3) → (ZMod 3 × ZMod 3)
  | 0, v => v
  | n + 1, v => rot (rotPow n v)

def rotk (k : ZMod 4) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := rotPow k.val v

def hmul (g h : H36) : H36 := (g.1 + rotk g.2 h.1, g.2 + h.2)

def hinv (g : H36) : H36 := (-(rotk (-g.2) g.1), -g.2)

theorem rot_four : ∀ v, rotk 0 v = v ∧ rot (rot (rot (rot v))) = v := by decide

theorem h36_card : Fintype.card H36 = 36 := by decide

/-- ¤rotk k¤ is additive. -/
theorem rotk_add_vec : ∀ (k : ZMod 4) (v w : ZMod 3 × ZMod 3),
    rotk k (v + w) = rotk k v + rotk k w := by decide

/-- ¤rotk¤ is an action of ¤ℤ/4¤. -/
theorem rotk_comp : ∀ (k l : ZMod 4) (v : ZMod 3 × ZMod 3),
    rotk k (rotk l v) = rotk (k + l) v := by decide

/-- Group laws of the semidirect product. -/
theorem h36_group_laws :
    (∀ g h k : H36, hmul (hmul g h) k = hmul g (hmul h k)) ∧
    (∀ g : H36, hmul ((0, 0), 0) g = g ∧ hmul g ((0, 0), 0) = g) ∧
    (∀ g : H36, hmul (hinv g) g = ((0, 0), 0) ∧ hmul g (hinv g) = ((0, 0), 0)) := by
  refine ⟨fun g h k => ?_, by decide, by decide⟩
  simp only [hmul, rotk_add_vec, rotk_comp, add_assoc]

/-- The normal subgroup `N = 𝔽₃²` is normal: conjugates of translations are translations. -/
theorem N_normal : ∀ g : H36, ∀ v : ZMod 3 × ZMod 3,
    (hmul (hmul g (v, 0)) (hinv g)).2 = 0 := by decide

/-- `H_36 / N ≅ C₄` and the action on `N` is faithful of order four. -/
theorem quotient_C4 : (∀ g h : H36, (hmul g h).2 = g.2 + h.2) ∧
    (∀ k : ZMod 4, (∀ v, rotk k v = v) ↔ k = 0) := by decide

/-- `C₄` acts freely on the eight nonzero characters of `N` (identified with `𝔽₃²` by the
standard pairing, on which `J` again acts by a quarter turn). -/
theorem quarter_free : ∀ k : ZMod 4, ∀ v : ZMod 3 × ZMod 3, v ≠ 0 → rotk k v = v → k = 0 := by
  decide

/-- The two free orbits: `{(1,0),(0,1),(2,0),(0,2)}` and `{(1,1),(2,1),(2,2),(1,2)}`. -/
theorem two_orbits :
    (Finset.univ.image fun k : ZMod 4 => rotk k ((1, 0) : ZMod 3 × ZMod 3)) =
      {(1, 0), (0, 1), (2, 0), (0, 2)} ∧
    (Finset.univ.image fun k : ZMod 4 => rotk k ((1, 1) : ZMod 3 × ZMod 3)) =
      {(1, 1), (2, 1), (2, 2), (1, 2)} := by decide

/-! ## Characters -/

/-- Character of `A ⊕ B`: `9[v = 0] - 1` on `N`, zero off `N` (the quartics are induced). -/
def chiH36 (g : H36) : ℤ := if g.2 = 0 then (if g.1 = 0 then 8 else -1) else 0

def hpow2 (g : H36) : H36 := hmul g g
def hpow3 (g : H36) : H36 := hmul g (hmul g g)

/-- **Character computation for `4+4`.**  `⟨χ,χ⟩ = 2` (two irreducible quartics),
FS-average `2` (both orthogonal), `|G| · dim(Sym²)^G = 2 · 36` and
`6 |G| · dim(∧³)^G = 6 · 36 · 2`. -/
theorem h36_characters :
    (∑ g : H36, chiH36 g * chiH36 g) = 36 * 2 ∧
    (∑ g : H36, chiH36 (hpow2 g)) = 36 * 2 ∧
    (∑ g : H36, (chiH36 g ^ 2 + chiH36 (hpow2 g))) = 2 * 36 * 2 ∧
    (∑ g : H36, (chiH36 g ^ 3 - 3 * chiH36 g * chiH36 (hpow2 g) + 2 * chiH36 (hpow3 g))) =
      6 * 36 * 2 := by
  decide

/-! ## Projective realization: clock, shift and Fourier matrix over `ℤ[ζ₃]` -/

/-- Eisenstein integers `a + b ζ` with `ζ² = -1 - ζ`. -/
@[ext] structure ZetaThree where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace ZetaThree

instance : Zero ZetaThree := ⟨⟨0, 0⟩⟩
instance : One ZetaThree := ⟨⟨1, 0⟩⟩
instance : Add ZetaThree := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg ZetaThree := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul ZetaThree := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

def ζ : ZetaThree := ⟨0, 1⟩

theorem zeta_cube : ζ * ζ * ζ = 1 ∧ ζ ≠ 1 ∧ 1 + ζ + ζ * ζ = 0 := by decide

end ZetaThree

open ZetaThree

/-- `3 × 3` matrices over `ℤ[ζ₃]` with rows and columns indexed by `ZMod 3`. -/
abbrev M3 := ZMod 3 → ZMod 3 → ZetaThree

def mmul (A B : M3) : M3 := fun i k => A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k

def zpow : ZMod 3 → ZetaThree
  | 0 => 1
  | 1 => ζ
  | 2 => ζ * ζ

def ofBool (p : Prop) [Decidable p] : ZetaThree := if p then 1 else 0

/-- Shift `X e_j = e_{j+1}`. -/
def shiftX : M3 := fun i j => ofBool (i = j + 1)
/-- Clock `Z e_j = ζ^j e_j`. -/
def clockZ : M3 := fun i j => if i = j then zpow j else 0
/-- Inversion `J e_j = e_{-j}`. -/
def invJ : M3 := fun i j => ofBool (i = -j)
/-- Discrete Fourier matrix `F_{ij} = ζ^{ij}`. -/
def fourier : M3 := fun i j => zpow (i * j)
def idM : M3 := fun i j => ofBool (i = j)
def smulM (c : ZetaThree) (A : M3) : M3 := fun i j => c * A i j

/-- Heisenberg relations: `X³ = Z³ = 1` and `Z X = ζ X Z` (so `X, Z` generate `C₃²` in `PGL₃`). -/
theorem heisenberg :
    mmul shiftX (mmul shiftX shiftX) = idM ∧ mmul clockZ (mmul clockZ clockZ) = idM ∧
    mmul clockZ shiftX = smulM ζ (mmul shiftX clockZ) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i j <;> revert i j <;> decide

/-- `J` inverts `X` and `Z` (`J X = X⁻¹ J = X² J`, `J Z = Z² J`): the clock–shift model of
Section 4.1 over `C₃² ⋊ C₂`. -/
theorem inversion_inverts :
    mmul invJ shiftX = mmul (mmul shiftX shiftX) invJ ∧
    mmul invJ clockZ = mmul (mmul clockZ clockZ) invJ ∧ mmul invJ invJ = idM := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i j <;> revert i j <;> decide

/-- **The Fourier matrix realizes the quarter turn.** `F X = Z F` and `F Z = X² F`
(`= X⁻¹ F`): `F` exchanges clock and shift, inverting one; and `F² = 3 J` is projectively
the inversion. -/
theorem fourier_quarter_turn :
    mmul fourier shiftX = mmul clockZ fourier ∧
    mmul fourier clockZ = mmul (mmul shiftX shiftX) fourier ∧
    mmul fourier fourier = smulM ⟨3, 0⟩ invJ := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i j <;> revert i j <;> decide

end Langlands.ExteriorCubeConverse.Hessian


