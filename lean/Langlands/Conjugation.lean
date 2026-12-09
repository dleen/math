import Langlands.Cell
import Langlands.Window
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Integral conjugation return

Source: `results/conjugation-return.md`, R1–R6. The sign/kernel argument and
integral torsion correction are proved below. Field descent uses Mathlib's
infinite Galois fixed-field theorem. A real cubic presentation records the
nontrivial field inputs: real cubic generators, a primitive cubic phase in
the base field, base-field stability under conjugation, and generation.
It does not assert these inputs for an unnamed extension.
-/

noncomputable section

namespace Langlands.Conjugation

open scoped BigOperators Classical

section GroupReturn

variable {M : Type*} [AddCommGroup M]

theorem eq_zero_of_two_three_nsmul {x : M} (h₂ : 2 • x = 0) (h₃ : 3 • x = 0) :
    x = 0 := by
  calc
    x = 3 • x - 2 • x := by abel
    _ = 0 := by rw [h₂, h₃, sub_self]

theorem three_nsmul_kernel (A : Window.NormThreeAction M) {x : M}
    (hx : A.J x = 0) : 3 • x = 0 := by
  have h := A.square x
  rw [hx, map_zero] at h
  exact neg_eq_zero.mp h.symm

/-- R3's first sign: every J-preimage of an anti-real point is real.
The real order-three kernel is essential. -/
theorem preimage_real (A : Window.NormThreeAction M) (c : M →+ M)
    (hc : ∀ x, c (c x) = x) (hanti : ∀ x, c (A.J x) = -A.J (c x))
    (hkernel : ∀ x, A.J x = 0 → c x = x) (Q Z : M)
    (hQ : c Q = -Q) (hZ : A.J Z = Q) : c Z = Z := by
  have hJc : A.J (c Z) = Q := by
    have h := hanti Z
    rw [hZ, hQ] at h
    exact neg_injective h.symm
  let T := c Z - Z
  have hJT : A.J T = 0 := by simp only [T, map_sub, hJc, hZ, sub_self]
  have hreal : c T = T := hkernel T hJT
  have hneg : c T = -T := by
    simp only [T, map_sub, hc]
    abel
  have htwo : 2 • T = 0 := by
    have ht : T = -T := hreal.symm.trans hneg
    simpa only [two_nsmul] using (eq_neg_iff_add_eq_zero.mp ht)
  have hT : T = 0 := eq_zero_of_two_three_nsmul htwo (three_nsmul_kernel A hJT)
  exact sub_eq_zero.mp hT

/-- R3's second sign: a Galois action fixing Q fixes its J-preimage.
This is proved from inversion and the rational real kernel, rather than assumed as descent. -/
theorem preimage_fixed (A : Window.NormThreeAction M) (c : M →+ M)
    (hc : ∀ x, c (c x) = x) (hanti : ∀ x, c (A.J x) = -A.J (c x))
    (hkernel : ∀ x, A.J x = 0 → c x = x) (g : M ≃+ M)
    (hgJ : ∀ x, g (A.J x) = A.J (g x))
    (hgkernel : ∀ x, A.J x = 0 → g x = x)
    (hinversion : ∀ x, c (g (c x)) = g.symm x)
    (Q Z : M) (hQanti : c Q = -Q) (hgQ : g Q = Q) (hZ : A.J Z = Q) :
    g Z = Z := by
  have hreal := preimage_real A c hc hanti hkernel Q Z hQanti hZ
  let T := g Z - Z
  have hJT : A.J T = 0 := by
    dsimp only [T]
    rw [map_sub, ← hgJ, hZ, hgQ, sub_self]
  have hTc : c T = T := hkernel T hJT
  have hTg : g T = T := hgkernel T hJT
  have hrealg : c (g Z) = g Z := by
    have h := hTc
    change c (g Z - Z) = g Z - Z at h
    rw [map_sub, hreal] at h
    simpa only [sub_add_cancel] using congrArg (fun x => x + Z) h
  have hginv : g Z = g.symm Z := by
    simpa only [hreal, hrealg] using hinversion Z
  have hminus : g.symm Z = Z - T := by
    apply g.injective
    rw [g.apply_symm_apply, map_sub, hTg]
    dsimp only [T]
    abel
  have htneg : T = -T := by
    have h : Z + T = Z - T := by
      calc
        Z + T = g Z := by dsimp only [T]; abel
        _ = g.symm Z := hginv
        _ = Z - T := hminus
    exact add_left_cancel (by simpa only [sub_eq_add_neg] using h)
  have htwo : 2 • T = 0 := by
    simpa only [two_nsmul] using (eq_neg_iff_add_eq_zero.mp htneg)
  have hT : T = 0 := eq_zero_of_two_three_nsmul htwo (three_nsmul_kernel A hJT)
  exact sub_eq_zero.mp hT

/-- R5's integral correction. The literal return premise is supplied below by
the proved sign/Galois argument; no trace denominator or torsion preimage is used. -/
theorem integral_torsion_return (A : Window.NormThreeAction M) (c : M →+ M)
    (hc : ∀ x, c (c x) = x) (hanti : ∀ x, c (A.J x) = -A.J (c x))
    (B : AddSubgroup M) (hJB : ∀ x, x ∈ B → A.J x ∈ B)
    (hTor : ∀ t, IsOfFinAddOrder t → t ∈ B)
    (hliteral : ∀ Q Z, Q ∈ B → c Q = -Q → A.J Z = Q → Z ∈ B)
    (Q : M) (hQB : Q ∈ B) (hQanti : c Q = -Q) :
    Window.DivisibleModTorsion A.J Q ↔
      ∃ Y, Y ∈ B ∧ IsOfFinAddOrder (Q - A.J Y) := by
  constructor
  · rintro ⟨Y, hT⟩
    let T := Q - A.J Y
    let Tminus := T - c T
    let Z := Y + c Y
    have hT' : IsOfFinAddOrder T := hT
    have hTminus : IsOfFinAddOrder Tminus := by
      simpa only [Tminus, sub_eq_add_neg] using hT'.add (c.isOfFinAddOrder hT').neg
    have hrealZ : c Z = Z := by simp only [Z, map_add, hc]; abel
    have hJZ : A.J Z = 2 • Q - Tminus := by
      simp only [Z, Tminus, T, map_sub, hanti, hQanti, map_add]
      abel
    have hJZB : A.J Z ∈ B := by
      rw [hJZ]
      exact B.sub_mem (B.nsmul_mem hQB 2) (hTor Tminus hTminus)
    have hJZanti : c (A.J Z) = -A.J Z := by rw [hanti, hrealZ]
    have hZB : Z ∈ B := hliteral (A.J Z) Z hJZB hJZanti rfl
    refine ⟨2 • Z + A.J Q, B.add_mem (B.nsmul_mem hZB 2) (hJB Q hQB), ?_⟩
    have hid : Q - A.J (2 • Z + A.J Q) = 2 • Tminus := by
      rw [map_add, map_nsmul, A.square, hJZ]
      abel
    rw [hid]
    exact hTminus.nsmul
  · rintro ⟨Y, _, hY⟩
    exact ⟨Y, hY⟩

end GroupReturn

section CubicPhases

variable {F : Type*} [Field F]

/-- All cubic phases are explicitly classified by the primitive phase. -/
theorem cubic_phase_cases (ζ ε : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (hε : ε ^ 3 = 1) :
    ε = 1 ∨ ε = ζ ∨ ε = ζ ^ 2 := by
  have hζ₃ := Cell.zeta_cube ζ hζ
  have hfactor : (ε - 1) * (ε - ζ) * (ε - ζ ^ 2) = 0 := by
    linear_combination hε + (ε - ε ^ 2) * hζ + (ε - 1) * hζ₃
  rcases mul_eq_zero.mp hfactor with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

theorem conjugate_cubic_phase (c : F ≃+* F) (ζ ε : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hcζ : c ζ = ζ ^ 2) (hε : ε ^ 3 = 1) :
    c ε = ε⁻¹ := by
  have hζ₃ := Cell.zeta_cube ζ hζ
  have hζ₀ : ζ ≠ 0 := by intro h; rw [h] at hζ; norm_num at hζ
  have hζinv : ζ ^ 2 = ζ⁻¹ := by
    apply mul_right_cancel₀ hζ₀
    rw [inv_mul_cancel₀ hζ₀]
    simpa only [pow_succ] using hζ₃
  have hζ₄ : (ζ ^ 2) ^ 2 = ζ := by
    calc
      _ = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ₃, one_mul]
  rcases cubic_phase_cases ζ ε hζ hε with rfl | rfl | rfl
  · simp
  · exact hcζ.trans hζinv
  · rw [map_pow, hcζ, hζ₄, ← inv_pow, ← hζinv, hζ₄]

end CubicPhases

section FieldPresentation

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Exact field inputs of the rational-cubic argument. In the intended M3
application K is Eisenstein, the generators are real rational cube roots,
and conjugation is the restriction of ordinary complex conjugation. -/
structure RealCubicPresentation (K F : Type*) [Field K] [Field F] [Algebra K F] where
  c : F ≃+* F
  involutive : ∀ x, c (c x) = x
  base_stable : ∀ x : K, c (algebraMap K F x) ∈ (⊥ : IntermediateField K F)
  zeta : F
  zeta_relation : zeta ^ 2 + zeta + 1 = 0
  zeta_base : zeta ∈ (⊥ : IntermediateField K F)
  conjugate_zeta : c zeta = zeta ^ 2
  generators : Set F
  generated : IntermediateField.adjoin K generators = ⊤
  generators_real : ∀ x ∈ generators, c x = x
  generators_cubic : ∀ x ∈ generators, x ^ 3 ∈ (⊥ : IntermediateField K F)

theorem fixed_of_mem_base (g : F ≃ₐ[K] F) {x : F}
    (hx : x ∈ (⊥ : IntermediateField K F)) : g x = x := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
  exact g.commutes a

theorem cubic_phase_mem (P : RealCubicPresentation K F) (L : IntermediateField K F)
    {ε : F} (hε : ε ^ 3 = 1) : ε ∈ L := by
  have hzL : P.zeta ∈ L :=
    (bot_le : (⊥ : IntermediateField K F) ≤ L) P.zeta_base
  rcases cubic_phase_cases P.zeta ε P.zeta_relation hε with rfl | rfl | rfl
  · exact L.one_mem
  · exact hzL
  · simpa only [pow_two] using L.mul_mem hzL hzL

/-- R1 is derived on each real cubic generator and then on its generated field. -/
theorem inversion (P : RealCubicPresentation K F) (g : F ≃ₐ[K] F) (x : F) :
    P.c (g (P.c x)) = g.symm x := by
  let lhs : F →+* F := P.c.toRingHom.comp (g.toRingHom.comp P.c.toRingHom)
  let rhs : F →+* F := g.symm.toRingHom
  have hbase (a : K) : lhs (algebraMap K F a) = rhs (algebraMap K F a) := by
    change P.c (g (P.c (algebraMap K F a))) = g.symm (algebraMap K F a)
    rw [fixed_of_mem_base g (P.base_stable a), P.involutive, g.symm.commutes]
  let E : IntermediateField K F :=
    { lhs.eqLocusField rhs with algebraMap_mem' := hbase }
  have hgen : P.generators ⊆ E := by
    intro r hr
    change P.c (g (P.c r)) = g.symm r
    by_cases hr₀ : r = 0
    · simp [hr₀]
    let ε := g r / r
    have hε₃ : ε ^ 3 = 1 := by
      dsimp only [ε]
      rw [div_pow, ← map_pow, fixed_of_mem_base g (P.generators_cubic r hr),
        div_self (pow_ne_zero 3 hr₀)]
    have hε₀ : ε ≠ 0 := by intro h; rw [h] at hε₃; norm_num at hε₃
    have hεbase : ε ∈ (⊥ : IntermediateField K F) := cubic_phase_mem P ⊥ hε₃
    have hεg : g ε = ε := fixed_of_mem_base g hεbase
    have hgr : g r = ε * r := by dsimp only [ε]; rw [div_mul_cancel₀ _ hr₀]
    have hginv : g.symm r = ε⁻¹ * r := by
      apply g.injective
      rw [g.apply_symm_apply, map_mul, map_inv₀, hεg, hgr]
      rw [← mul_assoc, inv_mul_cancel₀ hε₀, one_mul]
    rw [P.generators_real r hr, hgr, map_mul,
      conjugate_cubic_phase P.c P.zeta ε P.zeta_relation P.conjugate_zeta hε₃,
      P.generators_real r hr, hginv]
  have hle : IntermediateField.adjoin K P.generators ≤ E :=
    IntermediateField.adjoin_le_iff.mpr hgen
  rw [P.generated] at hle
  exact hle (by trivial : x ∈ (⊤ : IntermediateField K F))

end FieldPresentation

section ScalarReturn

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem fixed_of_mem_intermediate (L : IntermediateField K F) (g : F ≃ₐ[K] F)
    (hg : g ∈ L.fixingSubgroup) {x : F} (hx : x ∈ L) : g x = x :=
  (mem_fixingSubgroup_iff (F ≃ₐ[K] F)).mp hg x hx

theorem mem_iff_fixed [IsGalois K F] (L : IntermediateField K F) (x : F) :
    x ∈ L ↔ ∀ g : F ≃ₐ[K] F, g ∈ L.fixingSubgroup → g x = x := by
  have h := IntermediateField.mem_fixedField_iff (H := L.fixingSubgroup) x
  rw [InfiniteGalois.fixedField_fixingSubgroup L] at h
  exact h

/-- Every intermediate field is conjugation-stable, derived from R1. -/
theorem intermediateField_conjugation_stable [IsGalois K F]
    (P : RealCubicPresentation K F) (L : IntermediateField K F) {x : F} (hx : x ∈ L) :
    P.c x ∈ L := by
  apply (mem_iff_fixed L _).mpr
  intro g hg
  have hginv : g.symm x = x :=
    fixed_of_mem_intermediate L g.symm (L.fixingSubgroup.inv_mem hg) hx
  have hi : P.c (g.symm x) = g (P.c x) := by
    simpa only [P.involutive, AlgEquiv.symm_symm] using inversion P g.symm (P.c x)
  rw [hginv] at hi
  exact hi.symm

/-- The decisive R6 calculation: a cubic root with base cube and base norm is
fixed by every base-fixing automorphism. Both hypotheses are used. -/
theorem cubic_root_fixed (P : RealCubicPresentation K F) (L : IntermediateField K F)
    (g : F ≃ₐ[K] F) (hg : g ∈ L.fixingSubgroup) (α : F) (hα₀ : α ≠ 0)
    (hcube : α ^ 3 ∈ L) (hnorm : α * P.c α ∈ L) : g α = α := by
  let ε := g α / α
  have hε₃ : ε ^ 3 = 1 := by
    dsimp only [ε]
    rw [div_pow, ← map_pow, fixed_of_mem_intermediate L g hg hcube,
      div_self (pow_ne_zero 3 hα₀)]
  have hε₀ : ε ≠ 0 := by intro h; rw [h] at hε₃; norm_num at hε₃
  have hεg : g ε = ε := fixed_of_mem_intermediate L g hg (cubic_phase_mem P L hε₃)
  have hgr : g α = ε * α := by dsimp only [ε]; rw [div_mul_cancel₀ _ hα₀]
  have hprod : g α * g (P.c α) = α * P.c α := by
    simpa only [map_mul] using fixed_of_mem_intermediate L g hg hnorm
  have hcancel : ε * g (P.c α) = P.c α := by
    apply mul_left_cancel₀ hα₀
    calc
      α * (ε * g (P.c α)) = g α * g (P.c α) := by rw [hgr]; ring
      _ = α * P.c α := hprod
  have hgc : g (P.c α) = ε⁻¹ * P.c α := by
    apply mul_left_cancel₀ hε₀
    simpa only [← mul_assoc, mul_inv_cancel₀ hε₀, one_mul] using hcancel
  have hconj : P.c (g (P.c α)) = g α := by
    rw [hgc, map_mul, map_inv₀,
      conjugate_cubic_phase P.c P.zeta ε P.zeta_relation P.conjugate_zeta hε₃,
      P.involutive, inv_inv, ← hgr]
  have hginv : g.symm α = g α := (inversion P g α).symm.trans hconj
  have hεinv : g.symm ε = ε := by
    apply g.injective
    rw [g.apply_symm_apply, hεg]
  have hαsq : α = ε * (ε * α) := by
    have h := congrArg g.symm hgr
    rw [g.symm_apply_apply, map_mul, hεinv, hginv, hgr] at h
    exact h
  have hsq : (ε ^ 2 - 1) * α = 0 := by linear_combination -hαsq
  have hε₂ : ε ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hα₀)
  have hε₁ : ε = 1 := by
    calc
      ε = ε ^ 2 * ε := by rw [hε₂, one_mul]
      _ = ε ^ 3 := by ring
      _ = 1 := hε₃
  rw [hgr, hε₁, one_mul]

/-- A cube root whose norm has a cube root in L has its norm in L, because all
cubic phases are already in L. This does not assume the root itself descends. -/
theorem root_norm_mem (P : RealCubicPresentation K F) (L : IntermediateField K F)
    (α β : F) (hα : α ^ 3 = β)
    (hnorm : ∃ b : F, b ∈ L ∧ b ^ 3 = β * P.c β) : α * P.c α ∈ L := by
  by_cases hα₀ : α = 0
  · simp only [hα₀, zero_mul]
    exact L.zero_mem
  obtain ⟨b, hbL, hb⟩ := hnorm
  have hcα₀ : P.c α ≠ 0 := by
    intro h
    apply hα₀
    apply P.c.injective
    simpa only [map_zero] using h
  have hprod₀ : α * P.c α ≠ 0 := mul_ne_zero hα₀ hcα₀
  have hprodpow : (α * P.c α) ^ 3 = b ^ 3 := by
    calc
      _ = β * P.c β := by rw [mul_pow, ← map_pow, hα]
      _ = b ^ 3 := hb.symm
  have hb₀ : b ≠ 0 := by
    intro h
    rw [h] at hprodpow
    exact (pow_ne_zero 3 hprod₀) (by simpa using hprodpow)
  have hphase : (α * P.c α / b) ^ 3 = 1 := by
    rw [div_pow, hprodpow, div_self (pow_ne_zero 3 hb₀)]
  have heq : α * P.c α = (α * P.c α / b) * b := by
    rw [div_mul_cancel₀ _ hb₀]
  rw [heq]
  exact L.mul_mem (cubic_phase_mem P L hphase) hbL

def HasCubeRootIn (L : IntermediateField K F) (β : F) : Prop :=
  ∃ α : F, α ∈ L ∧ α ^ 3 = β

/-- R6: restriction kills no anti-invariant cubic class. Zero is allowed too;
the nonzero cubeclass application is the corresponding special case. -/
theorem cube_return [IsGalois K F] (P : RealCubicPresentation K F)
    (L : IntermediateField K F) (β : F) (hβ : β ∈ L)
    (hnorm : HasCubeRootIn L (β * P.c β)) :
    Cell.HasCubeRoot β ↔ HasCubeRootIn L β := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, ?_, hα⟩
    by_cases hα₀ : α = 0
    · rw [hα₀]
      exact L.zero_mem
    · apply (mem_iff_fixed L α).mpr
      intro g hg
      apply cubic_root_fixed P L g hg α hα₀
      · rwa [hα]
      · exact root_norm_mem P L α β hα hnorm
  · rintro ⟨α, _, hα⟩
    exact ⟨α, hα⟩

end ScalarReturn

section EllipticReturn

open WeierstrassCurve.Affine

variable {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F]

abbrev E6Point (F : Type*) [Field F] := (Cell.E6 F).toAffine.Point

@[simp]
theorem point_conjugateHom_apply (σ : F ≃+* F) (Q : E6Point F) :
    Cell.conjugateHom σ Q = Cell.conjugate σ Q := rfl

/-- The actual coordinate action as an additive equivalence. -/
def pointConjugation (σ : F ≃+* F) : E6Point F ≃+ E6Point F where
  toFun := Cell.conjugate σ
  invFun := Cell.conjugate σ.symm
  left_inv Q := by
    cases Q with
    | zero => rfl
    | some X Y h => simp [Cell.conjugate, Cell.point, Point.mk]
  right_inv Q := by
    cases Q with
    | zero => rfl
    | some X Y h => simp [Cell.conjugate, Cell.point, Point.mk]
  map_add' := Cell.conjugate_add σ

theorem point_conjugation_involutive (σ : F ≃+* F) (hc : ∀ x, σ (σ x) = x)
    (Q : E6Point F) : Cell.conjugateHom σ (Cell.conjugateHom σ Q) = Q := by
  cases Q with
  | zero => rfl
  | some X Y h => simp [Cell.conjugate, Cell.point, Point.mk, hc]

theorem point_conjugation_inversion (P : RealCubicPresentation K F)
    (g : F ≃ₐ[K] F) (Q : E6Point F) :
    Cell.conjugateHom P.c (pointConjugation g.toRingEquiv (Cell.conjugateHom P.c Q)) =
      (pointConjugation g.toRingEquiv).symm Q := by
  cases Q with
  | zero => rfl
  | some X Y h =>
    simp [pointConjugation, Cell.conjugate, Cell.point, Point.mk,
      inversion P g]

theorem point_kernel_fixed (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (σ : F ≃+* F) (Q : E6Point F) (hQ : Cell.cmJHom ζ hζ Q = 0) :
    Cell.conjugateHom σ Q = Q := by
  rcases (Cell.cmJHom_kernel_iff ζ hζ Q).mp hQ with rfl | rfl | rfl
  · exact map_zero _
  · exact Cell.conjugate_kernelPoint σ
  · rw [map_neg]
    exact congrArg Neg.neg (Cell.conjugate_kernelPoint σ)

theorem point_cmJ_commutes (σ : F ≃+* F) (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσζ : σ ζ = ζ) (Q : E6Point F) :
    Cell.conjugateHom σ (Cell.cmJHom ζ hζ Q) =
      Cell.cmJHom ζ hζ (Cell.conjugateHom σ Q) := by
  change Cell.conjugate σ (Cell.cmJ ζ hζ Q) = Cell.cmJ ζ hζ (Cell.conjugate σ Q)
  simp only [Cell.cmJ, Cell.conjugate_add, Cell.conjugate_rho, hσζ]

/-- Actual E6 points defined over L, by their literal coordinates. -/
def DefinedOver (L : IntermediateField K F) : E6Point F → Prop
  | .zero => True
  | .some X Y _ => X ∈ L ∧ Y ∈ L

theorem definedOver_iff_fixed [IsGalois K F] (L : IntermediateField K F)
    (Q : E6Point F) :
    DefinedOver L Q ↔ ∀ g : F ≃ₐ[K] F, g ∈ L.fixingSubgroup →
      Cell.conjugateHom g.toRingEquiv Q = Q := by
  cases Q with
  | zero =>
    constructor
    · intro _ g _
      rfl
    · intro _
      trivial
  | some X Y h =>
    constructor
    · rintro ⟨hX, hY⟩ g hg
      have hfixedX := fixed_of_mem_intermediate L g hg hX
      have hfixedY := fixed_of_mem_intermediate L g hg hY
      simp [Cell.conjugate, Cell.point, Point.mk, hfixedX, hfixedY]
    · intro hfixed
      have hp (g : F ≃ₐ[K] F) (hg : g ∈ L.fixingSubgroup) : g X = X ∧ g Y = Y := by
        simpa only [point_conjugateHom_apply, Cell.conjugate, Cell.point, Point.mk,
          Point.some.injEq, AlgEquiv.coe_ringEquiv] using hfixed g hg
      exact ⟨(mem_iff_fixed L X).mpr (fun g hg => (hp g hg).1),
        (mem_iff_fixed L Y).mpr (fun g hg => (hp g hg).2)⟩

/-- The rational point subgroup is constructed using actual coordinate membership. -/
def rationalPoints [IsGalois K F] (L : IntermediateField K F) : AddSubgroup (E6Point F) where
  carrier := {Q | DefinedOver L Q}
  zero_mem' := trivial
  add_mem' hQ hR := (definedOver_iff_fixed L _).mpr fun g hg => by
    rw [map_add, (definedOver_iff_fixed L _).mp hQ g hg,
      (definedOver_iff_fixed L _).mp hR g hg]
  neg_mem' hQ := (definedOver_iff_fixed L _).mpr fun g hg => by
    rw [map_neg, (definedOver_iff_fixed L _).mp hQ g hg]

def pointAction (P : RealCubicPresentation K F) : Window.NormThreeAction (E6Point F) where
  J := Cell.cmJHom P.zeta P.zeta_relation
  square Q := Cell.cmJ_cmJ P.zeta P.zeta_relation Q

theorem rationalPoints_J_mem [IsGalois K F] (P : RealCubicPresentation K F)
    (L : IntermediateField K F) (Q : E6Point F) (hQ : DefinedOver L Q) :
    DefinedOver L (Cell.cmJHom P.zeta P.zeta_relation Q) := by
  apply (definedOver_iff_fixed L _).mpr
  intro g hg
  rw [point_cmJ_commutes g.toRingEquiv P.zeta P.zeta_relation
    (fixed_of_mem_base g P.zeta_base), (definedOver_iff_fixed L _).mp hQ g hg]

/-- R3 on the actual E6/CM action. The field may be any intermediate field;
finite degree of L is unnecessary for this proof. -/
theorem literal_point_return [IsGalois K F] (P : RealCubicPresentation K F)
    (L : IntermediateField K F) (Q Z : E6Point F) (hQ : DefinedOver L Q)
    (hQanti : Cell.conjugateHom P.c Q = -Q)
    (hZ : Cell.cmJHom P.zeta P.zeta_relation Z = Q) : DefinedOver L Z := by
  apply (definedOver_iff_fixed L Z).mpr
  intro g hg
  exact preimage_fixed (pointAction P) (Cell.conjugateHom P.c)
    (point_conjugation_involutive P.c P.involutive)
    (Cell.conjugate_cmJ P.c P.zeta P.zeta_relation P.conjugate_zeta)
    (point_kernel_fixed P.zeta P.zeta_relation P.c)
    (pointConjugation g.toRingEquiv)
    (point_cmJ_commutes g.toRingEquiv P.zeta P.zeta_relation
      (fixed_of_mem_base g P.zeta_base))
    (point_kernel_fixed P.zeta P.zeta_relation g.toRingEquiv)
    (point_conjugation_inversion P g) Q Z hQanti
    ((definedOver_iff_fixed L Q).mp hQ g hg) hZ

/-- The literal field generated by the actual point's coordinates. -/
def pointField : E6Point F → IntermediateField K F
  | .zero => ⊥
  | .some X Y _ => IntermediateField.adjoin K {X, Y}

omit [CharZero F] in
theorem pointField_le_iff (L : IntermediateField K F) (Q : E6Point F) :
    pointField Q ≤ L ↔ DefinedOver L Q := by
  cases Q with
  | zero => simp [pointField, DefinedOver]
  | some X Y h =>
    simp [pointField, DefinedOver, IntermediateField.adjoin_le_iff,
      Set.insert_subset_iff, Set.singleton_subset_iff]

/-- R4: a real actual point and its J-image generate the same field. -/
theorem pointField_J_eq [IsGalois K F] (P : RealCubicPresentation K F)
    (Z : E6Point F) (hreal : Cell.conjugateHom P.c Z = Z) :
    pointField (K := K) (Cell.cmJHom P.zeta P.zeta_relation Z) =
      pointField (K := K) Z := by
  apply le_antisymm
  · apply (pointField_le_iff (pointField (K := K) Z) _).mpr
    exact rationalPoints_J_mem P (pointField (K := K) Z) Z
      ((pointField_le_iff (pointField (K := K) Z) Z).mp le_rfl)
  · apply (pointField_le_iff
      (pointField (K := K) (Cell.cmJHom P.zeta P.zeta_relation Z)) Z).mpr
    apply literal_point_return P _ (Cell.cmJHom P.zeta P.zeta_relation Z) Z
      ((pointField_le_iff _ _).mp le_rfl)
    · have hr : Cell.conjugate P.c Z = Z := hreal
      rw [point_conjugateHom_apply,
        Cell.conjugate_cmJ P.c P.zeta P.zeta_relation P.conjugate_zeta, hr]
    · rfl

/-- R5 on actual E6 points, under the precise torsion-inventory admission. -/
theorem torsion_corrected_point_return [IsGalois K F] (P : RealCubicPresentation K F)
    (L : IntermediateField K F)
    (hTor : ∀ T : E6Point F, IsOfFinAddOrder T → DefinedOver L T)
    (Q : E6Point F) (hQ : DefinedOver L Q) (hQanti : Cell.conjugateHom P.c Q = -Q) :
    Window.DivisibleModTorsion (Cell.cmJHom P.zeta P.zeta_relation) Q ↔
      ∃ Y : E6Point F, DefinedOver L Y ∧
        IsOfFinAddOrder (Q - Cell.cmJHom P.zeta P.zeta_relation Y) :=
  integral_torsion_return (pointAction P) (Cell.conjugateHom P.c)
    (point_conjugation_involutive P.c P.involutive)
    (Cell.conjugate_cmJ P.c P.zeta P.zeta_relation P.conjugate_zeta)
    (rationalPoints L) (rationalPoints_J_mem P L) hTor
    (literal_point_return P L) Q hQ hQanti

/-- The shared `E(F)_tors ⊆ E[6]` and `E[6] ⊆ E(L)` inventory is enough;
neither assertion is silently inferred from the curve equation. -/
theorem torsion_corrected_return_of_six_inventory [IsGalois K F]
    (P : RealCubicPresentation K F) (L : IntermediateField K F)
    (inventory : ∀ T : E6Point F, IsOfFinAddOrder T → 6 • T = 0)
    (six_defined : ∀ T : E6Point F, 6 • T = 0 → DefinedOver L T)
    (Q : E6Point F) (hQ : DefinedOver L Q) (hQanti : Cell.conjugateHom P.c Q = -Q) :
    Window.DivisibleModTorsion (Cell.cmJHom P.zeta P.zeta_relation) Q ↔
      ∃ Y : E6Point F, DefinedOver L Y ∧
        IsOfFinAddOrder (Q - Cell.cmJHom P.zeta P.zeta_relation Y) :=
  torsion_corrected_point_return P L (fun T hT => six_defined T (inventory T hT)) Q hQ hQanti

/-- Complete integer sums retain anti-reality; this does not assert the same
for arbitrary Eisenstein coefficients. -/
theorem integer_sum_antireal {ι : Type*} [Fintype ι] (σ : F ≃+* F)
    (q : ι → E6Point F) (a : ι → ℤ)
    (hq : ∀ i, Cell.conjugateHom σ (q i) = -q i) :
    Cell.conjugateHom σ (∑ i, a i • q i) = -(∑ i, a i • q i) := by
  simp only [map_sum, map_zsmul, hq, smul_neg, Finset.sum_neg_distrib]

theorem integer_sum_definedOver [IsGalois K F] {ι : Type*} [Fintype ι]
    (L : IntermediateField K F) (q : ι → E6Point F) (a : ι → ℤ)
    (hq : ∀ i, DefinedOver L (q i)) : DefinedOver L (∑ i, a i • q i) := by
  exact (rationalPoints L).sum_mem fun i _ => (rationalPoints L).zsmul_mem (hq i) (a i)

/-- The exact Book consumer: any supplied second J-division of the same real
mark `-JQ` returns integrally to L when Q is the admitted anti-real mark. -/
theorem second_division_point_return [IsGalois K F] (P : RealCubicPresentation K F)
    (L : IntermediateField K F)
    (hTor : ∀ T : E6Point F, IsOfFinAddOrder T → DefinedOver L T)
    (Q : E6Point F) (hQ : DefinedOver L Q) (hQanti : Cell.conjugateHom P.c Q = -Q) :
    Window.DivisibleModTorsion
        ((Cell.cmJHom P.zeta P.zeta_relation).comp (Cell.cmJHom P.zeta P.zeta_relation))
        (-Cell.cmJHom P.zeta P.zeta_relation Q) ↔
      ∃ Y : E6Point F, DefinedOver L Y ∧ IsOfFinAddOrder
        (-Cell.cmJHom P.zeta P.zeta_relation Q -
          (Cell.cmJHom P.zeta P.zeta_relation).comp (Cell.cmJHom P.zeta P.zeta_relation) Y) := by
  constructor
  · intro hdiv
    have hdivQ := (Window.negative_J_divisible_twice_modTorsion_iff
      (pointAction P).J (pointAction P).square Q).mp hdiv
    obtain ⟨Y, hY, hT⟩ :=
      (torsion_corrected_point_return P L hTor Q hQ hQanti).mp hdivQ
    refine ⟨-Y, (rationalPoints L).neg_mem hY, ?_⟩
    have ht := ((pointAction P).J.isOfFinAddOrder hT).neg
    have heq : -(pointAction P).J (Q - (pointAction P).J Y) =
        -(pointAction P).J Q - ((pointAction P).J.comp (pointAction P).J) (-Y) := by
      simp only [map_sub, map_neg, AddMonoidHom.comp_apply]
      abel
    change IsOfFinAddOrder (-(pointAction P).J (Q - (pointAction P).J Y)) at ht
    rw [heq] at ht
    exact ht
  · rintro ⟨Y, _, hY⟩
    exact ⟨Y, hY⟩

end EllipticReturn

/-!
The actual M3 construction, its Galois instance and presentation, and its
six-torsion inventory remain explicit arithmetic inputs. The actual elliptic
CM endomorphism, its square and its real kernel are imported proved statements
from `Cell`, not fields of a transport interface. The theorems supply no
chronological division, no bound on fields of successive different marks,
and no return theorem for arbitrary abelian extensions or arbitrary norm-one
elements whose cubes are not already defined over the base field.
-/

end Langlands.Conjugation
