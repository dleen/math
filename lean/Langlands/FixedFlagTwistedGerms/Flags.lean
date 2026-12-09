import Mathlib

/-!
# Isotropic flags, the outer inverse-adjoint involution and fixed flags (Theorem A)

Let `B` be a nondegenerate reflexive (symmetric or alternating) bilinear form on a
finite-dimensional vector space `V`.  The outer automorphism `θ_B(g) = (g^*)^{-1}` of
`GL(V)` acts on two-step flags by `(U, W) ↦ (W^⊥, U^⊥)` (`perpFlag`).  This file proves,
over an arbitrary field:

* `perpFlag` is an order-reversing involution (`perpFlag_perpFlag`);
* its fixed flags are exactly the pairs `(U, U^⊥)`, and `U ≤ U^⊥` iff `U` is totally
  isotropic (`perpFlag_fixed_iff`, `le_orthogonal_iff_isotropic`);
* isometries commute with orthogonal complements (`isometry_smul_orthogonal`), so the
  twisted element `hθ_B` acts on flags with square acting by `h^2`
  (`twistedFlag_twistedFlag`);
* if every flag fixed by `h^2` is fixed by `h` (true for the pro-`p` elements of the
  paper, and proved here for every isometry of odd order, `odd_order_root`), then the
  flags fixed by `hθ_B` are exactly the flags fixed by `h` and by `θ_B` separately, i.e.
  the pairs `(U, U^⊥)` with `U` totally isotropic and `h`-stable
  (`twistedFlag_fixed_iff`, `twistedFlag_fixed_iff_isotropic`);
* (`m = 0`) every isometry of the split form on `K^r ⊕ K^r` stabilizing the Lagrangian
  first summand has determinant `1` (`det_eq_one_of_stabilizes_lagrangian`).
-/

namespace FixedFlagTwistedGerms

open LinearMap (BilinForm)
open Module Pointwise Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two-step flags `U ≤ W` are recorded as pairs of subspaces. -/
abbrev Flag (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Submodule K V × Submodule K V

/-- The outer involution on flags: `(U, W) ↦ (W^⊥, U^⊥)`. -/
def perpFlag (B : BilinForm K V) (F : Flag K V) : Flag K V :=
  (B.orthogonal F.2, B.orthogonal F.1)

section Involution

variable [FiniteDimensional K V] {B : BilinForm K V}

theorem perpFlag_perpFlag (hB : B.Nondegenerate) (hR : B.IsRefl) (F : Flag K V) :
    perpFlag B (perpFlag B F) = F := by
  obtain ⟨U, W⟩ := F
  simp [perpFlag, LinearMap.BilinForm.orthogonal_orthogonal hB hR]

omit [FiniteDimensional K V] in
/-- `perpFlag` preserves the flag condition `U ≤ W`. -/
theorem perpFlag_le {F : Flag K V} (h : F.1 ≤ F.2) : (perpFlag B F).1 ≤ (perpFlag B F).2 :=
  LinearMap.BilinForm.orthogonal_le h

/-- The fixed flags of `θ_B` are the pairs `(U, U^⊥)`. -/
theorem perpFlag_fixed_iff (hB : B.Nondegenerate) (hR : B.IsRefl) (F : Flag K V) :
    perpFlag B F = F ↔ F.2 = B.orthogonal F.1 := by
  obtain ⟨U, W⟩ := F
  simp only [perpFlag, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · rintro rfl
    exact ⟨LinearMap.BilinForm.orthogonal_orthogonal hB hR U, rfl⟩

end Involution

/-- A subspace is contained in its orthogonal iff it is totally isotropic. -/
theorem le_orthogonal_iff_isotropic (B : BilinForm K V) (U : Submodule K V) :
    U ≤ B.orthogonal U ↔ ∀ x ∈ U, ∀ y ∈ U, B x y = 0 := by
  constructor
  · intro h x hx y hy
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (h hy)) x hx
  · intro h y hy
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => h x hx y hy

/-! ## Isometries and the twisted action -/

/-- `g` is an isometry of `B`. -/
def IsIsometry (B : BilinForm K V) (g : V ≃ₗ[K] V) : Prop := ∀ x y, B (g x) (g y) = B x y

theorem IsIsometry.symm {B : BilinForm K V} {g : V ≃ₗ[K] V} (hg : IsIsometry B g) :
    IsIsometry B g.symm := by
  intro x y
  rw [← hg (g.symm x) (g.symm y)]
  simp

theorem IsIsometry.mul {B : BilinForm K V} {g g' : V ≃ₗ[K] V} (hg : IsIsometry B g)
    (hg' : IsIsometry B g') : IsIsometry B (g * g') := by
  intro x y
  change B (g (g' x)) (g (g' y)) = B x y
  rw [hg, hg']

theorem mem_isometry_smul {g : V ≃ₗ[K] V} {U : Submodule K V} {x : V} :
    x ∈ g • U ↔ g.symm x ∈ U := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change g.symm (g y) ∈ U
    simpa using hy
  · intro h
    exact ⟨g.symm x, h, by change g (g.symm x) = x; simp⟩

/-- Isometries commute with orthogonal complements. -/
theorem isometry_smul_orthogonal {B : BilinForm K V} {g : V ≃ₗ[K] V} (hg : IsIsometry B g)
    (U : Submodule K V) : g • B.orthogonal U = B.orthogonal (g • U) := by
  ext x
  rw [mem_isometry_smul, LinearMap.BilinForm.mem_orthogonal_iff,
    LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h n hn
    rw [mem_isometry_smul] at hn
    have := h _ hn
    rwa [← hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  · intro h u hu
    have := h (g u) (by rw [mem_isometry_smul]; simpa using hu)
    rwa [← hg.symm, LinearEquiv.symm_apply_apply] at this

theorem perpFlag_smul {B : BilinForm K V} {g : V ≃ₗ[K] V} (hg : IsIsometry B g) (F : Flag K V) :
    perpFlag B (g • F) = g • perpFlag B F := by
  obtain ⟨U, W⟩ := F
  simp only [perpFlag, Prod.smul_mk, isometry_smul_orthogonal hg]

/-- The action of the twisted element `hθ_B` on flags. -/
def twistedFlag (B : BilinForm K V) (h : V ≃ₗ[K] V) (F : Flag K V) : Flag K V :=
  h • perpFlag B F

/-- The square of `hθ_B` acts on flags by `h^2`. -/
theorem twistedFlag_twistedFlag [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.Nondegenerate) (hR : B.IsRefl) {h : V ≃ₗ[K] V} (hh : IsIsometry B h) (F : Flag K V) :
    twistedFlag B h (twistedFlag B h F) = (h ^ 2) • F := by
  simp only [twistedFlag, perpFlag_smul hh, perpFlag_perpFlag hB hR, smul_smul, sq]

/-- Every element of odd order fixing a point after squaring fixes it. -/
theorem odd_order_root {G X : Type*} [Group G] [MulAction G X] {g : G} {k : ℕ}
    (hk : g ^ (2 * k + 1) = 1) {x : X} (hx : (g ^ 2) • x = x) : g • x = x := by
  have hpow : ∀ n : ℕ, (g ^ 2) ^ n • x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hx, ih]
  have : (g ^ 2) ^ (k + 1) = g := by
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, hk, one_mul]
  rw [← this]
  exact hpow (k + 1)

/-- **Fixed flags of the twisted element.**  If every flag fixed by `h^2` is fixed by
`h`, then a flag is fixed by `hθ_B` iff it is fixed by `h` and by `θ_B`. -/
theorem twistedFlag_fixed_iff [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.Nondegenerate) (hR : B.IsRefl) {h : V ≃ₗ[K] V} (hh : IsIsometry B h)
    (hroot : ∀ F : Flag K V, (h ^ 2) • F = F → h • F = F) (F : Flag K V) :
    twistedFlag B h F = F ↔ h • F = F ∧ perpFlag B F = F := by
  constructor
  · intro hF
    have h2 : (h ^ 2) • F = F := by
      rw [← twistedFlag_twistedFlag hB hR hh, hF, hF]
    have h1 := hroot F h2
    refine ⟨h1, ?_⟩
    have hinv : h⁻¹ • F = F := by
      calc h⁻¹ • F = h⁻¹ • (h • F) := by rw [h1]
        _ = F := by rw [inv_smul_smul]
    calc perpFlag B F = h⁻¹ • twistedFlag B h F := by
          simp only [twistedFlag, inv_smul_smul]
      _ = F := by rw [hF, hinv]
  · rintro ⟨h1, h2⟩
    simp only [twistedFlag, h2, h1]

/-- **The rational fixed-flag set.**  Under the same hypothesis, the flags fixed by
`hθ_B` are exactly the pairs `(U, U^⊥)` with `U` totally isotropic and `h U = U`. -/
theorem twistedFlag_fixed_iff_isotropic [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.Nondegenerate) (hR : B.IsRefl) {h : V ≃ₗ[K] V} (hh : IsIsometry B h)
    (hroot : ∀ F : Flag K V, (h ^ 2) • F = F → h • F = F) (U W : Submodule K V) (hUW : U ≤ W) :
    twistedFlag B h (U, W) = (U, W) ↔
      W = B.orthogonal U ∧ (∀ x ∈ U, ∀ y ∈ U, B x y = 0) ∧ h • U = U := by
  rw [twistedFlag_fixed_iff hB hR hh hroot, perpFlag_fixed_iff hB hR]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at h1
    refine ⟨h2, ?_, h1.1⟩
    rw [← le_orthogonal_iff_isotropic, ← h2]
    exact hUW
  · rintro ⟨h2, -, h1⟩
    refine ⟨?_, h2⟩
    simp only [Prod.smul_mk, Prod.mk.injEq]
    refine ⟨h1, ?_⟩
    rw [h2, isometry_smul_orthogonal hh, h1]

/-- For an isometry of odd order (for instance a unipotent isometry in odd
characteristic) the hypothesis of `twistedFlag_fixed_iff` holds. -/
theorem twistedFlag_fixed_iff_of_odd_order [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.Nondegenerate) (hR : B.IsRefl) {h : V ≃ₗ[K] V} (hh : IsIsometry B h) {k : ℕ}
    (hk : h ^ (2 * k + 1) = 1) (F : Flag K V) :
    twistedFlag B h F = F ↔ h • F = F ∧ perpFlag B F = F :=
  twistedFlag_fixed_iff hB hR hh (fun _ hF => odd_order_root hk hF) F

/-! ## Determinant of a Lagrangian stabilizer (`m = 0`) -/

section Lagrangian

variable {r : Type*} [Fintype r] [DecidableEq r] {R : Type*} [CommRing R]

/-- The Gram matrix `[[0, 1], [1, 0]]` of the split symmetric form on `R^r ⊕ R^r`. -/
def splitGram (r R : Type*) [Fintype r] [DecidableEq r] [CommRing R] : Matrix (r ⊕ r) (r ⊕ r) R :=
  Matrix.fromBlocks 0 1 1 0

/-- **Full stabilizers of a maximal isotropic plane have determinant one.**  An isometry
of the split form stabilizing the Lagrangian first summand has block form
`[[a, b], [0, d]]`, the diagonal blocks act dually (`aᵀ d = 1`), and hence
`det g = 1`. -/
theorem det_eq_one_of_stabilizes_lagrangian (a b d : Matrix r r R)
    (hiso : (Matrix.fromBlocks a b 0 d).transpose * splitGram r R * Matrix.fromBlocks a b 0 d =
      splitGram r R) :
    (Matrix.fromBlocks a b 0 d).det = 1 := by
  rw [splitGram, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at hiso
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one] at hiso
  have h12 := congrArg Matrix.toBlocks₁₂ hiso
  simp only [Matrix.toBlocks_fromBlocks₁₂] at h12
  rw [Matrix.det_fromBlocks_zero₂₁, ← Matrix.det_transpose a, ← Matrix.det_mul, h12,
    Matrix.det_one]

end Lagrangian

end FixedFlagTwistedGerms

