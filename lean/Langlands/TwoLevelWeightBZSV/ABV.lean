import Mathlib

/-!
# Orbit-dimension stability for Vogan varieties (Paper 29, Theorem C)

## Part 1: the orbit-dimension formula and its invariance

For a Langlands parameter `φ` with infinitesimal parameter `λ`, Paper 29 §4
uses `dim C_φ = rank (ad x_φ |_{𝔥_λ})` where `𝔥_λ = 𝔧^{Ad λ(W_F)}` is the
Weil-fixed subspace of the adjoint representation (this is the tangent map of
the orbit map at the identity; it uses only the Lie algebra `𝔥_λ = Lie H_λ`,
so it applies verbatim to disconnected centralizers and to the full
orthogonal `O_{2n}` setting of CHLLRXS).  We model an *adjoint parameter* as a
finite-dimensional space `J` with a family of operators `ρ g` (the Weil
action through `Ad ∘ λ`) and the nilpositive operator `N = ad x_φ`, and define
`orbitDim := rank (N|_{J^ρ})`.

**Theorem (Working Hypothesis 13.4(a2)).**  If `T` is a linear isomorphism
intertwining the Weil actions and the nilpositive operators (as given by an
isomorphism `Ad ∘ φ₁ ≅ Ad ∘ φ₂` of `W_F × SL₂`-representations, differentiated on
the upper unipotent), then the orbit dimensions agree.  The step
"weak equivalence (CHLLRXS Def. 13.2) ⇒ isomorphic adjoint representations"
and the identification of `orbitDim` with the geometric dimension of `C_φ`
(smoothness of orbit maps in characteristic zero) are the paper's
standard inputs and are *not* formalized; the theorem here is the linear
algebra content.

## Part 2: strict Pyasetskii inequalities in split `SO_6` and `SO_5`

All data are the explicit integer matrices of Paper 29 §4.2 and
`verify/check_abv.py`; every identity is checked by kernel evaluation
(`decide +kernel`).  We prove: `x, f, D ∈ 𝔰𝔬(Q)`; the `𝔰𝔩₂`-triple and grading
relations; that `D - h` centralizes the triple; that the integer matrix `X0`
represents `ad x` on the basis `B_{ij} = E_{ij} - E_{j* i*}` (lexicographic
order) and that each `B_k` is homogeneous of the listed degree; that
`rank(ad x : 𝔧(0) → 𝔧(2)) = dim 𝔧(2)` (3, resp. 2) — so `x` is in the open orbit —
and the full rank of `ad x|_{𝔧(0)}` (the table column); that the conormal fibre
`F_x = {y ∈ 𝔧(-2) : [x,y] = 0}` is `0` (so `x_{Ad∘φ̂} = ad 0 = 0`); and that the
explicit elements `-M_{8,9}+M_{14,10}` (`SO_6`) and `-M_{1,7}-M_{3,4}+M_{8,5}`
(`SO_5`) of `End(𝔧)(-2)` are nonzero and commute with `X0 = ad x`, so the target
dual fibre is nonzero; together these give the strict inequality.
-/

namespace Langlands.TwoLevelWeightBZSV

open Module Submodule

/-! ### Part 1 -/

/-- An adjoint parameter: Weil action and nilpositive operator on `J = 𝔧`. -/
structure AdjParam (K J G : Type*) [Field K] [AddCommGroup J] [Module K J] where
  ρ : G → J →ₗ[K] J
  N : J →ₗ[K] J

namespace AdjParam

variable {K G : Type*} [Field K]
variable {J₁ J₂ : Type*} [AddCommGroup J₁] [Module K J₁] [AddCommGroup J₂] [Module K J₂]

/-- The Weil-fixed subspace `𝔥_λ`. -/
def fixed {J : Type*} [AddCommGroup J] [Module K J] (P : AdjParam K J G) : Submodule K J where
  carrier := {v | ∀ g, P.ρ g v = v}
  add_mem' := by intro a b ha hb g; simp [ha g, hb g]
  zero_mem' := by intro g; simp
  smul_mem' := by intro c v hv g; simp [hv g]

/-- The `χ`-eigenspace of the Weil action (the Vogan variety for
`χ = |·|`). -/
def eigen {J : Type*} [AddCommGroup J] [Module K J] (P : AdjParam K J G) (χ : G → K) :
    Submodule K J where
  carrier := {v | ∀ g, P.ρ g v = χ g • v}
  add_mem' := by intro a b ha hb g; simp [ha g, hb g, smul_add]
  zero_mem' := by intro g; simp
  smul_mem' := by intro c v hv g; simp [hv g, smul_comm c]

/-- **Orbit dimension** `dim C_φ = rank (ad x_φ|_{𝔥_λ})`. -/
noncomputable def orbitDim {J : Type*} [AddCommGroup J] [Module K J] (P : AdjParam K J G) : ℕ :=
  finrank K ((P.fixed).map P.N)

/-- Orbit dimension as the difference of the Lie algebra dimensions of
`H_λ` and of the stabilizer of `x_φ`. -/
theorem orbitDim_add_stab {J : Type*} [AddCommGroup J] [Module K J] [FiniteDimensional K J]
    (P : AdjParam K J G) :
    P.orbitDim + finrank K (LinearMap.ker (P.N.domRestrict P.fixed)) = finrank K P.fixed := by
  rw [orbitDim, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- An intertwiner of adjoint parameters. -/
structure Iso (P₁ : AdjParam K J₁ G) (P₂ : AdjParam K J₂ G) where
  T : J₁ ≃ₗ[K] J₂
  ρ_comm : ∀ g v, T (P₁.ρ g v) = P₂.ρ g (T v)
  N_comm : ∀ v, T (P₁.N v) = P₂.N (T v)

variable {P₁ : AdjParam K J₁ G} {P₂ : AdjParam K J₂ G}

theorem Iso.symm_ρ (I : Iso P₁ P₂) (g : G) (w : J₂) : I.T.symm (P₂.ρ g w) = P₁.ρ g (I.T.symm w) := by
  apply I.T.injective; rw [I.ρ_comm]; simp

theorem Iso.map_fixed (I : Iso P₁ P₂) : P₁.fixed.map (I.T : J₁ →ₗ[K] J₂) = P₂.fixed := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩ g
    show P₂.ρ g (I.T v) = I.T v
    rw [← I.ρ_comm, hv g]
  · intro w hw
    refine ⟨I.T.symm w, fun g => ?_, by simp⟩
    rw [← I.symm_ρ, hw g]

/-- The intertwiner carries the Vogan variety `V_λ` onto `V_λ`. -/
theorem Iso.map_eigen (I : Iso P₁ P₂) (χ : G → K) :
    (P₁.eigen χ).map (I.T : J₁ →ₗ[K] J₂) = P₂.eigen χ := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩ g
    show P₂.ρ g (I.T v) = χ g • I.T v
    rw [← I.ρ_comm, hv g, map_smul]
  · intro w hw
    refine ⟨I.T.symm w, fun g => ?_, by simp⟩
    show P₁.ρ g (I.T.symm w) = χ g • I.T.symm w
    rw [← I.symm_ρ, hw g, map_smul]

/-- **Working Hypothesis 13.4(a2) (linear-algebra core).**  Isomorphic adjoint
parameters have equal orbit dimensions. -/
theorem Iso.orbitDim_eq (I : Iso P₁ P₂) : P₁.orbitDim = P₂.orbitDim := by
  unfold orbitDim
  rw [← I.map_fixed, ← Submodule.map_comp]
  have : P₂.N ∘ₗ (I.T : J₁ →ₗ[K] J₂) = (I.T : J₁ →ₗ[K] J₂) ∘ₗ P₁.N := by
    ext v; exact (I.N_comm v).symm
  rw [this, Submodule.map_comp, LinearEquiv.finrank_map_eq]

end AdjParam

/-! ### Part 2: explicit certificates -/

namespace PyasetskiiSO

/-- Matrix unit difference `B = E_{ij} - E_{j* i*}`. -/
def Bmat {n : ℕ} (dual : Fin n → Fin n) (i j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r s => (if r = i ∧ s = j then 1 else 0) - (if r = dual j ∧ s = dual i then 1 else 0)

/-- The Gram matrix `Q_{ij} = δ_{i, j*}`. -/
def gram {n : ℕ} (dual : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r s => if dual r = s then 1 else 0

/-- `A ∈ 𝔰𝔬(Q)`. -/
abbrev InSO {n : ℕ} (dual : Fin n → Fin n) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  A.transpose * gram dual + gram dual * A = 0

def br {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ := A * B - B * A

/-! #### Split `SO_6` -/

def dual6 : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
def x6 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, 0, 1, 0; 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
def f6 : Matrix (Fin 6) (Fin 6) ℤ := x6.transpose
def D6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.diagonal ![1, 1, 1, -1, -1, -1]
def h6 : Matrix (Fin 6) (Fin 6) ℤ := br x6 f6

/-- Lexicographic basis indices `(i,j)` with `(i,j) < (j*, i*)`. -/
def idx6 : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,0), (0,1), (0,2), (0,4), (0,5), (1,0), (1,1), (1,2), (1,5), (2,0), (2,1), (2,2),
    (3,1), (3,2), (4,2)]
def basis6 (k : Fin 15) : Matrix (Fin 6) (Fin 6) ℤ := Bmat dual6 (idx6 k).1 (idx6 k).2
def grade6 : Fin 15 → ℤ := ![0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, -2, -2, -2]

/-- `ad x` in the basis `basis6` (column `k` = coordinates of `[x, B_k]`). -/
def X6 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun l k =>
  if (l, k) = (0, 12) then -1 else if (l, k) = (2, 14) then 1 else
  if (l, k) = (3, 0) then -1 else if (l, k) = (3, 6) then -1 else
  if (l, k) = (4, 10) then -1 else if (l, k) = (6, 12) then -1 else
  if (l, k) = (7, 13) then -1 else if (l, k) = (8, 9) then 1 else 0

/-- The degree-`(-2)` target witness `-M_{8,9} + M_{14,10}` (1-indexed). -/
def Y6 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun l k =>
  if (l, k) = (7, 8) then -1 else if (l, k) = (13, 9) then 1 else 0

def G6 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.diagonal grade6

/-- Coordinates: inclusion of `𝔧(0)`, projection to `𝔧(2)`, inclusion of `𝔧(-2)`. -/
def S0_6 : Matrix (Fin 15) (Fin 9) ℤ := Matrix.of fun l c => if l = ![0, 1, 2, 5, 6, 7, 9, 10, 11] c then 1 else 0
def P2_6 : Matrix (Fin 3) (Fin 15) ℤ := Matrix.of fun r l => if l = ![3, 4, 8] r then 1 else 0
def Sm_6 : Matrix (Fin 15) (Fin 3) ℤ := Matrix.of fun l c => if l = ![12, 13, 14] c then 1 else 0
def N6 : Matrix (Fin 9) (Fin 3) ℤ := !![-1, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0; 0, 0, 0;
  0, 0, 1; 0, -1, 0; 0, 0, 0]
def L6 : Matrix (Fin 3) (Fin 15) ℤ := Matrix.of fun r l =>
  if (r, l) = (0, 0) then -1 else if (r, l) = (1, 7) then -1 else if (r, l) = (2, 2) then 1 else 0

theorem so6_x : InSO dual6 x6 := by decide +kernel
theorem so6_f : InSO dual6 f6 := by decide +kernel
theorem so6_D : InSO dual6 D6 := by decide +kernel
theorem so6_basis : ∀ k, InSO dual6 (basis6 k) := by decide +kernel
theorem so6_triple :
    br D6 x6 = 2 • x6 ∧ br D6 f6 = (-2) • f6 ∧ br h6 x6 = 2 • x6 ∧ br h6 f6 = (-2) • f6 ∧
      br (D6 - h6) x6 = 0 ∧ br (D6 - h6) f6 = 0 := by decide +kernel
theorem so6_grade : ∀ k, br D6 (basis6 k) = grade6 k • basis6 k := by decide +kernel
/-- `X6` represents `ad x`: `[x, B_k] = Σ_l X6_{lk} B_l`. -/
theorem so6_adx : ∀ k, br x6 (basis6 k) = ∑ l, X6 l k • basis6 l := by decide +kernel
theorem so6_X_deg : br G6 X6 = 2 • X6 := by decide +kernel
theorem so6_sourceRank_cert : P2_6 * X6 * S0_6 * N6 = 1 := by decide +kernel
theorem so6_image_in_deg2 : X6 * S0_6 = P2_6.transpose * (P2_6 * X6 * S0_6) := by decide +kernel
theorem so6_fibre_cert : L6 * (X6 * Sm_6) = 1 := by decide +kernel
theorem so6_witness : br X6 Y6 = 0 ∧ br G6 Y6 = (-2) • Y6 ∧ Y6 ≠ 0 := by decide +kernel
theorem so6_dims : (Finset.univ.filter fun k => grade6 k = 0).card = 9 ∧
    (Finset.univ.filter fun k => grade6 k = 2).card = 3 ∧
    (Finset.univ.filter fun k => grade6 k = -2).card = 3 := by decide

/-! #### Split `SO_5` -/

def dual5 : Fin 5 → Fin 5 := ![3, 4, 2, 0, 1]
def x5 : Matrix (Fin 5) (Fin 5) ℤ := !![0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, -1, 0;
  0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
def f5 : Matrix (Fin 5) (Fin 5) ℤ := 2 • x5.transpose
def D5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.diagonal ![2, 2, 0, -2, -2]
def h5 : Matrix (Fin 5) (Fin 5) ℤ := br x5 f5

def idx5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,0), (0,1), (0,2), (0,4), (1,0), (1,1), (1,2), (2,0), (2,1), (3,1)]
def basis5 (k : Fin 10) : Matrix (Fin 5) (Fin 5) ℤ := Bmat dual5 (idx5 k).1 (idx5 k).2
def grade5 : Fin 10 → ℤ := ![0, 0, 2, 4, 0, 0, 2, -2, -2, -4]

def X5 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun l k =>
  if (l, k) = (0, 7) then 1 else if (l, k) = (1, 8) then 1 else
  if (l, k) = (2, 0) then -1 else if (l, k) = (3, 6) then -1 else
  if (l, k) = (6, 4) then -1 else if (l, k) = (8, 9) then -1 else 0

/-- The degree-`(-2)` target witness `-M_{1,7} - M_{3,4} + M_{8,5}` (1-indexed). -/
def Y5 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun l k =>
  if (l, k) = (0, 6) then -1 else if (l, k) = (2, 3) then -1 else
  if (l, k) = (7, 4) then 1 else 0

def G5 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal grade5
def S0_5 : Matrix (Fin 10) (Fin 4) ℤ := Matrix.of fun l c => if l = ![0, 1, 4, 5] c then 1 else 0
def P2_5 : Matrix (Fin 2) (Fin 10) ℤ := Matrix.of fun r l => if l = ![2, 6] r then 1 else 0
def Sm_5 : Matrix (Fin 10) (Fin 2) ℤ := Matrix.of fun l c => if l = ![7, 8] c then 1 else 0
def N5 : Matrix (Fin 4) (Fin 2) ℤ := !![-1, 0; 0, 0; 0, -1; 0, 0]
def L5 : Matrix (Fin 2) (Fin 10) ℤ := Matrix.of fun r l =>
  if (r, l) = (0, 0) then 1 else if (r, l) = (1, 1) then 1 else 0

theorem so5_x : InSO dual5 x5 := by decide +kernel
theorem so5_f : InSO dual5 f5 := by decide +kernel
theorem so5_D : InSO dual5 D5 := by decide +kernel
theorem so5_basis : ∀ k, InSO dual5 (basis5 k) := by decide +kernel
theorem so5_triple :
    br D5 x5 = 2 • x5 ∧ br D5 f5 = (-2) • f5 ∧ br h5 x5 = 2 • x5 ∧ br h5 f5 = (-2) • f5 ∧
      br (D5 - h5) x5 = 0 ∧ br (D5 - h5) f5 = 0 := by decide +kernel
theorem so5_grade : ∀ k, br D5 (basis5 k) = grade5 k • basis5 k := by decide +kernel
theorem so5_adx : ∀ k, br x5 (basis5 k) = ∑ l, X5 l k • basis5 l := by decide +kernel
theorem so5_X_deg : br G5 X5 = 2 • X5 := by decide +kernel
theorem so5_sourceRank_cert : P2_5 * X5 * S0_5 * N5 = 1 := by decide +kernel
theorem so5_image_in_deg2 : X5 * S0_5 = P2_5.transpose * (P2_5 * X5 * S0_5) := by decide +kernel
theorem so5_fibre_cert : L5 * (X5 * Sm_5) = 1 := by decide +kernel
theorem so5_witness : br X5 Y5 = 0 ∧ br G5 Y5 = (-2) • Y5 ∧ Y5 ≠ 0 := by decide +kernel
theorem so5_dims : (Finset.univ.filter fun k => grade5 k = 0).card = 4 ∧
    (Finset.univ.filter fun k => grade5 k = 2).card = 2 ∧
    (Finset.univ.filter fun k => grade5 k = -2).card = 2 := by decide

/-! #### Rational consequences -/

/-- Cast to `ℚ`. -/
abbrev q {m n : Type*} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map (Int.castRingHom ℚ)

theorem q_mul {m n o : Type*} [Fintype n] (A : Matrix m n ℤ) (B : Matrix n o ℤ) :
    q (A * B) = q A * q B := Matrix.map_mul

theorem q_sub {m n : Type*} (A B : Matrix m n ℤ) : q (A - B) = q A - q B := by
  ext i j; simp

theorem q_zsmul {m n : Type*} (c : ℤ) (A : Matrix m n ℤ) : q (c • A) = (c : ℚ) • q A := by
  ext i j; simp

theorem q_zero {m n : Type*} : q (0 : Matrix m n ℤ) = 0 := by
  ext i j; simp

theorem rank_eq_of_rightInv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℤ) (Nr : Matrix n m ℤ) (h : A * Nr = 1) : (q A).rank = Fintype.card m := by
  apply le_antisymm (Matrix.rank_le_card_height _)
  have h1 : q A * q Nr = 1 := by rw [← q_mul, h]; simp
  calc Fintype.card m = (1 : Matrix m m ℚ).rank := (Matrix.rank_one).symm
    _ = (q A * q Nr).rank := by rw [h1]
    _ ≤ (q A).rank := Matrix.rank_mul_le_left _ _

theorem mulVec_inj_of_leftInv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (Lf : Matrix n m ℤ) (h : Lf * A = 1) (v : n → ℚ)
    (hv : (q A).mulVec v = 0) : v = 0 := by
  have h1 : q Lf * q A = 1 := by rw [← q_mul, h]; simp
  calc v = (q Lf * q A).mulVec v := by rw [h1, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- **SO_6, source orbit.**  `rank(ad x : 𝔧(0) → 𝔧(2)) = 3 = dim 𝔧(2)`: `x` lies in the
open `H_λ`-orbit of `𝔧(2)`; and `rank(ad x|_{𝔧(0)}) = 3`. -/
theorem so6_source_rank : (q (P2_6 * X6 * S0_6)).rank = 3 ∧ (q (X6 * S0_6)).rank = 3 := by
  have h1 := rank_eq_of_rightInv _ _ so6_sourceRank_cert
  simp only [Fintype.card_fin] at h1
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · rw [so6_image_in_deg2, q_mul]
    exact (Matrix.rank_mul_le_right _ _).trans h1.le
  · calc 3 = (q (P2_6 * X6 * S0_6)).rank := h1.symm
      _ = (q P2_6 * q (X6 * S0_6)).rank := by rw [← q_mul, Matrix.mul_assoc]
      _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- **SO_5, source orbit.** -/
theorem so5_source_rank : (q (P2_5 * X5 * S0_5)).rank = 2 ∧ (q (X5 * S0_5)).rank = 2 := by
  have h1 := rank_eq_of_rightInv _ _ so5_sourceRank_cert
  simp only [Fintype.card_fin] at h1
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · rw [so5_image_in_deg2, q_mul]
    exact (Matrix.rank_mul_le_right _ _).trans h1.le
  · calc 2 = (q (P2_5 * X5 * S0_5)).rank := h1.symm
      _ = (q P2_5 * q (X5 * S0_5)).rank := by rw [← q_mul, Matrix.mul_assoc]
      _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- **SO_6, conormal fibre `F_x = 0`.** -/
theorem so6_conormal_trivial (v : Fin 3 → ℚ) (hv : (q (X6 * Sm_6)).mulVec v = 0) : v = 0 :=
  mulVec_inj_of_leftInv _ _ so6_fibre_cert v hv

/-- **SO_5, conormal fibre `F_x = 0`.** -/
theorem so5_conormal_trivial (v : Fin 2 → ℚ) (hv : (q (X5 * Sm_5)).mulVec v = 0) : v = 0 :=
  mulVec_inj_of_leftInv _ _ so5_fibre_cert v hv

/-- **Strict Pyasetskii inequality, SO_6** (linear-algebra content of Theorem C):
the source dual fibre is trivial, so `x_{Ad∘φ̂} = ad 0 = 0`, while the target
commuting fibre of `X0 = ad x` in `End(𝔧)(-2)` contains a nonzero element, every
rational multiple of which also lies in it (so the zero orbit is in its closure). -/
theorem so6_strict :
    (∀ v : Fin 3 → ℚ, (q (X6 * Sm_6)).mulVec v = 0 → v = 0) ∧
      ∃ Y : Matrix (Fin 15) (Fin 15) ℚ, Y ≠ 0 ∧ q G6 * Y - Y * q G6 = (-2 : ℚ) • Y ∧
        ∀ c : ℚ, q X6 * (c • Y) - (c • Y) * q X6 = 0 := by
  refine ⟨so6_conormal_trivial, q Y6, ?_, ?_, fun c => ?_⟩
  · intro h
    apply so6_witness.2.2
    ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  · have := congrArg q so6_witness.2.1
    unfold br at this
    rw [q_sub, q_mul, q_mul, q_zsmul] at this
    rw [this]; norm_num
  · have := congrArg q so6_witness.1
    unfold br at this
    rw [q_sub, q_mul, q_mul, q_zero] at this
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, this, smul_zero]

/-- **Strict Pyasetskii inequality, SO_5.** -/
theorem so5_strict :
    (∀ v : Fin 2 → ℚ, (q (X5 * Sm_5)).mulVec v = 0 → v = 0) ∧
      ∃ Y : Matrix (Fin 10) (Fin 10) ℚ, Y ≠ 0 ∧ q G5 * Y - Y * q G5 = (-2 : ℚ) • Y ∧
        ∀ c : ℚ, q X5 * (c • Y) - (c • Y) * q X5 = 0 := by
  refine ⟨so5_conormal_trivial, q Y5, ?_, ?_, fun c => ?_⟩
  · intro h
    apply so5_witness.2.2
    ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  · have := congrArg q so5_witness.2.1
    unfold br at this
    rw [q_sub, q_mul, q_mul, q_zsmul] at this
    rw [this]; norm_num
  · have := congrArg q so5_witness.1
    unfold br at this
    rw [q_sub, q_mul, q_mul, q_zero] at this
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, this, smul_zero]

end PyasetskiiSO

end Langlands.TwoLevelWeightBZSV
