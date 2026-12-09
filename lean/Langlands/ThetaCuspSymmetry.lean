import Langlands.EisensteinThetaSeries
import Langlands.EisensteinDiscriminantModule
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic

/-!
# Orthogonal symmetry and zero constant coordinates of finite theta transforms

The transforms below are explicit diagonal quadratic-phase and finite Gauss
operators.  Their commutation with an orthogonal permutation is proved by
reindexing the actual sums.  Consequently a nontrivial eigenweight has zero
origin coordinate after every word of these operators.  Identifying such a
word with a cusp slash transform remains an analytic statement, not a field
of an assumed cusp-form interface.
-/

noncomputable section

open scoped BigOperators MatrixGroups ModularForm Classical ComplexConjugate

namespace Langlands.ThetaCuspSymmetry

/-! ## The exact generation of `Γ₁(N)` -/

theorem gamma_le_gamma1 (N : ℕ) : CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma1 N := by
  intro γ hγ
  obtain ⟨ha, _, hc, hd⟩ := CongruenceSubgroup.Gamma_mem.mp hγ
  exact (CongruenceSubgroup.Gamma1_mem N γ).mpr ⟨ha, hd, hc⟩

theorem T_mem_gamma1 (N : ℕ) : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 N := by
  simp [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]

/-- Every matrix in `Γ₁(N)` is an actual level-`N` matrix times an integral
power of `T`.  This includes `N = 0`. -/
theorem gamma1_factor (N : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    ∃ δ ∈ CongruenceSubgroup.Gamma N, ∃ b : ℤ, γ = δ * ModularGroup.T ^ b := by
  obtain ⟨ha, hd, hc⟩ := (CongruenceSubgroup.Gamma1_mem N γ).mp hγ
  have hδ : γ * ModularGroup.T ^ (-(γ 0 1)) ∈ CongruenceSubgroup.Gamma N := by
    apply CongruenceSubgroup.Gamma_mem.mpr
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two,
      ha, hd, hc]
  refine ⟨γ * ModularGroup.T ^ (-(γ 0 1)), hδ, γ 0 1, ?_⟩
  group

theorem gamma1_le_of_gamma_le_T_mem (N : ℕ) (H : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma N ≤ H) (hT : ModularGroup.T ∈ H) :
    CongruenceSubgroup.Gamma1 N ≤ H := by
  intro γ hγ
  obtain ⟨δ, hδ, b, rfl⟩ := gamma1_factor N γ hγ
  exact H.mul_mem (hΓ hδ) (H.zpow_mem hT b)

theorem gamma1_eq_gamma_sup_T (N : ℕ) :
    CongruenceSubgroup.Gamma1 N = CongruenceSubgroup.Gamma N ⊔
      Subgroup.closure ({ModularGroup.T} : Set SL(2, ℤ)) := by
  apply le_antisymm
  · apply gamma1_le_of_gamma_le_T_mem
    · exact le_sup_left
    · exact (show Subgroup.closure ({ModularGroup.T} : Set SL(2, ℤ)) ≤ _ from le_sup_right)
        (Subgroup.subset_closure (Set.mem_singleton _))
  · apply sup_le (gamma_le_gamma1 N)
    apply (Subgroup.closure_le (CongruenceSubgroup.Gamma1 N)).mpr
    intro γ hγ
    obtain rfl := Set.mem_singleton_iff.mp hγ
    exact T_mem_gamma1 N

/-- The stabilizer of the actual right slash action is a subgroup. -/
def slashStabilizer {β G A : Type*} [Group G] [AddMonoid A] [SlashAction β G A]
    (k : β) (f : A) : Subgroup G where
  carrier := {g | f ∣[k] g = f}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change f ∣[k] (g * h) = f
    rw [SlashAction.slash_mul, hg, hh]
  inv_mem' := by
    intro g hg
    change f ∣[k] g⁻¹ = f
    calc
      f ∣[k] g⁻¹ = (f ∣[k] g) ∣[k] g⁻¹ := by rw [hg]
      _ = f ∣[k] (g * g⁻¹) := (SlashAction.slash_mul k g g⁻¹ f).symm
      _ = f := by simp

theorem gamma1_slash_invariant {A : Type*} [AddMonoid A] [SlashAction ℤ SL(2, ℤ) A]
    (N : ℕ) (k : ℤ) (f : A)
    (hΓ : ∀ γ ∈ CongruenceSubgroup.Gamma N, f ∣[k] γ = f)
    (hT : f ∣[k] ModularGroup.T = f) :
    ∀ γ ∈ CongruenceSubgroup.Gamma1 N, f ∣[k] γ = f := by
  exact gamma1_le_of_gamma_le_T_mem N (slashStabilizer k f) hΓ hT

theorem gamma1Real_slash_invariant (N : ℕ) (k : ℤ) (f : UpperHalfPlane → ℂ)
    (hΓ : ∀ γ ∈ CongruenceSubgroup.Gamma N,
      f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ γ) = f)
    (hT : f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) = f) :
    ∀ γ ∈ EisensteinThetaSeries.gamma1Real N, f ∣[k] γ = f := by
  let H : Subgroup (SL(2, ℤ)) :=
    (slashStabilizer k f).comap (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hH : CongruenceSubgroup.Gamma1 N ≤ H :=
    gamma1_le_of_gamma_le_T_mem N H hΓ hT
  intro γ hγ
  obtain ⟨g, hg, rfl⟩ := hγ
  exact hH hg

/-! ## Explicit finite Gauss and quadratic-phase operators -/

section FiniteTransforms

variable {D : Type*} [AddCommGroup D] [Fintype D]

def gaussTransform (B : D → D → ℂ) (c : ℂ) (f : D → ℂ) (x : D) : ℂ :=
  c * ∑ y : D, B x y * f y

def phaseTransform (q : D → ℂ) (n : ℤ) (f : D → ℂ) (x : D) : ℂ := q x ^ n * f x

theorem gaussTransform_commutes (u : D ≃+ D) (B : D → D → ℂ)
    (hB : ∀ x y, B (u x) (u y) = B x y) (c : ℂ) (f : D → ℂ) :
    ∀ x, gaussTransform B c f (u x) = gaussTransform B c (fun y => f (u y)) x := by
  intro x
  have hs : (∑ y : D, B (u x) y * f y) = ∑ y : D, B (u x) (u y) * f (u y) := by
    apply Fintype.sum_equiv u.toEquiv.symm
    intro y
    simp
  simp only [gaussTransform, hs, hB]

omit [Fintype D] in
theorem phaseTransform_commutes (u : D ≃+ D) (q : D → ℂ)
    (hq : ∀ x, q (u x) = q x) (n : ℤ) (f : D → ℂ) :
    ∀ x, phaseTransform q n f (u x) = phaseTransform q n (fun y => f (u y)) x := by
  intro x
  simp only [phaseTransform, hq]

/-- The actual finite Fourier sum preserves an orthogonal eigenweight. -/
theorem gaussTransform_eigen (u : D ≃+ D) (B : D → D → ℂ)
    (hB : ∀ x y, B (u x) (u y) = B x y) (c eig : ℂ) (f : D → ℂ)
    (hf : ∀ x, f (u x) = eig * f x) :
    ∀ x, gaussTransform B c f (u x) = eig * gaussTransform B c f x := by
  intro x
  rw [gaussTransform_commutes u B hB]
  simp only [gaussTransform, hf]
  calc
    c * ∑ y : D, B x y * (eig * f y) = c * (eig * ∑ y : D, B x y * f y) := by
      apply congrArg (c * ·)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = eig * (c * ∑ y : D, B x y * f y) := by ring

omit [Fintype D] in
theorem phaseTransform_eigen (u : D ≃+ D) (q : D → ℂ)
    (hq : ∀ x, q (u x) = q x) (n : ℤ) (eig : ℂ) (f : D → ℂ)
    (hf : ∀ x, f (u x) = eig * f x) :
    ∀ x, phaseTransform q n f (u x) = eig * phaseTransform q n f x := by
  intro x
  simp only [phaseTransform, hq, hf]
  ring

inductive FiniteStep where
  | gauss (normalization : ℂ) (power : ℤ)
  | phase (power : ℤ)

def finiteStep (q : D → ℂ) (B : D → D → ℂ) : FiniteStep → (D → ℂ) → D → ℂ
  | .gauss c n => gaussTransform (fun x y => B x y ^ n) c
  | .phase n => phaseTransform q n

def finiteWord (q : D → ℂ) (B : D → D → ℂ) : List FiniteStep → (D → ℂ) → D → ℂ
  | [], f => f
  | s :: w, f => finiteWord q B w (finiteStep q B s f)

theorem finiteWord_commutes (u : D ≃+ D) (q : D → ℂ) (B : D → D → ℂ)
    (hq : ∀ x, q (u x) = q x) (hB : ∀ x y, B (u x) (u y) = B x y)
    (w : List FiniteStep) (f : D → ℂ) :
    ∀ x, finiteWord q B w f (u x) = finiteWord q B w (fun y => f (u y)) x := by
  induction w generalizing f with
  | nil => intro x; rfl
  | cons s w ih =>
      have hs : (fun y => finiteStep q B s f (u y)) =
          finiteStep q B s (fun y => f (u y)) := by
        funext y
        cases s with
        | gauss c n =>
            exact gaussTransform_commutes u (fun x y => B x y ^ n)
              (fun x y => congrArg (fun z : ℂ => z ^ n) (hB x y)) c f y
        | phase n => exact phaseTransform_commutes u q hq n f y
      intro x
      change finiteWord q B w (finiteStep q B s f) (u x) = _
      rw [ih, hs]
      rfl

theorem finiteWord_eigen (u : D ≃+ D) (q : D → ℂ) (B : D → D → ℂ)
    (hq : ∀ x, q (u x) = q x) (hB : ∀ x y, B (u x) (u y) = B x y)
    (eig : ℂ) (f : D → ℂ) (hf : ∀ x, f (u x) = eig * f x) (w : List FiniteStep) :
    ∀ x, finiteWord q B w f (u x) = eig * finiteWord q B w f x := by
  induction w generalizing f with
  | nil => exact hf
  | cons s w ih =>
      change ∀ x, finiteWord q B w (finiteStep q B s f) (u x) =
        eig * finiteWord q B w (finiteStep q B s f) x
      apply ih (finiteStep q B s f)
      cases s with
      | gauss c n =>
          exact gaussTransform_eigen u (fun x y => B x y ^ n)
            (fun x y => congrArg (fun z : ℂ => z ^ n) (hB x y)) c eig f hf
      | phase n => exact phaseTransform_eigen u q hq n eig f hf

omit [Fintype D] in
theorem eigen_origin_zero (u : D ≃+ D) (eig : ℂ) (heig : eig ≠ 1) (f : D → ℂ)
    (hf : ∀ x, f (u x) = eig * f x) : f 0 = 0 := by
  have h : (eig - 1) * f 0 = 0 := by
    have hh := hf 0
    rw [map_zero] at hh
    linear_combination -hh
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr heig)

/-- Every explicitly composed finite `S`/`T` transform has zero origin
coordinate.  There is no premise about an arbitrary cusp target. -/
theorem finiteWord_origin_zero (u : D ≃+ D) (q : D → ℂ) (B : D → D → ℂ)
    (hq : ∀ x, q (u x) = q x) (hB : ∀ x y, B (u x) (u y) = B x y)
    (eig : ℂ) (heig : eig ≠ 1) (f : D → ℂ) (hf : ∀ x, f (u x) = eig * f x)
    (w : List FiniteStep) : finiteWord q B w f 0 = 0 :=
  eigen_origin_zero u eig heig _ (finiteWord_eigen u q B hq hB eig f hf w)

def polarizedPhase (q : D → ℂ) (x y : D) : ℂ := q (x + y) / (q x * q y)

omit [Fintype D] in
theorem polarizedPhase_preserved (u : D ≃+ D) (q : D → ℂ)
    (hq : ∀ x, q (u x) = q x) (x y : D) :
    polarizedPhase q (u x) (u y) = polarizedPhase q x y := by
  simp only [polarizedPhase, ← map_add, hq]

end FiniteTransforms

/-! ## The coefficient vector supported on the embedded original lattice -/

section Phi

variable {V D : Type*} [AddCommGroup V] [AddCommGroup D] [Fintype V]

/-- The literal finite pushforward of the residue weight along the original
lattice's embedding in the discriminant module. -/
def Phi (j : V →+ D) (f : V → ℂ) (x : D) : ℂ :=
  ∑ a : V, if j a = x then f a else 0

theorem Phi_on_image (j : V →+ D) (hj : Function.Injective j) (f : V → ℂ) (a : V) :
    Phi j f (j a) = f a := by
  simp [Phi, hj.eq_iff]

theorem Phi_origin (j : V →+ D) (hj : Function.Injective j) (f : V → ℂ) :
    Phi j f 0 = f 0 := by simpa only [map_zero] using Phi_on_image j hj f 0

theorem Phi_off_image (j : V →+ D) (f : V → ℂ) (x : D) (hx : x ∉ Set.range j) :
    Phi j f x = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact if_neg (fun h => hx ⟨a, h⟩)

theorem phaseTransform_Phi (j : V →+ D) (f : V → ℂ) (q : D → ℂ)
    (hq : ∀ a, q (j a) = 1) (n : ℤ) : phaseTransform q n (Phi j f) = Phi j f := by
  funext x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨a, rfl⟩ := hx
    simp [phaseTransform, hq]
  · simp only [phaseTransform, Phi_off_image j f x hx, mul_zero]

theorem Phi_eigen (j : V →+ D) (v : V ≃+ V) (u : D ≃+ D)
    (hj : ∀ a, j (v a) = u (j a)) (eig : ℂ) (f : V → ℂ)
    (hf : ∀ a, f (v a) = eig * f a) : ∀ x, Phi j f (u x) = eig * Phi j f x := by
  intro x
  have hs : (∑ a : V, if j a = u x then f a else 0) =
      ∑ a : V, if j (v a) = u x then f (v a) else 0 := by
    apply Fintype.sum_equiv v.toEquiv.symm
    intro a
    simp
  unfold Phi
  rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hj, u.injective.eq_iff, hf]
  split_ifs <;> simp

/-- `Phi` is built from the actual supported weight.  All transformed
origin coefficients vanish by explicit finite orthogonal symmetry. -/
theorem Phi_finiteWord_origin_zero [Fintype D] (j : V →+ D) (v : V ≃+ V) (u : D ≃+ D)
    (hj : ∀ a, j (v a) = u (j a)) (q : D → ℂ) (B : D → D → ℂ)
    (hq : ∀ x, q (u x) = q x) (hB : ∀ x y, B (u x) (u y) = B x y)
    (eig : ℂ) (heig : eig ≠ 1) (f : V → ℂ) (hf : ∀ a, f (v a) = eig * f a)
    (w : List FiniteStep) : finiteWord q B w (Phi j f) 0 = 0 :=
  finiteWord_origin_zero u q B hq hB eig heig _ (Phi_eigen j v u hj eig f hf) w

end Phi

/-! ## The actual binary lattice sums attached to these finite coefficients -/

section LatticePullback

variable {D : Type*} [AddCommGroup D] [Fintype D]

def thetaPullback (r : (ℤ × ℤ) →+ D) (f : D → ℂ) : UpperHalfPlane → ℂ :=
  EisensteinThetaSeries.theta (fun z => f (r z))

omit [AddCommGroup D] in
theorem finite_weight_bound (f : D → ℂ) (x : D) : ‖f x‖ ≤ ∑ y : D, ‖f y‖ :=
  Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)

theorem thetaPullback_zero_at_infty (r : (ℤ × ℤ) →+ D) (f : D → ℂ) (hf : f 0 = 0) :
    UpperHalfPlane.IsZeroAtImInfty (thetaPullback r f) := by
  apply EisensteinThetaSeries.isZeroAtImInfty_theta _
    (show 0 ≤ ∑ y : D, ‖f y‖ from Finset.sum_nonneg fun y _ => norm_nonneg (f y))
    (fun z => finite_weight_bound f (r z))
  change f (r 0) = 0
  rw [map_zero, hf]

/-- An actual lattice-sum consequence of the finite symmetry calculation.
Its identification with a specified cusp slash transform is a separate
analytic equality, not a presumed vanishing-at-cusps premise. -/
theorem thetaPullback_finiteWord_zero_at_infty (r : (ℤ × ℤ) →+ D)
    (u : D ≃+ D) (q : D → ℂ) (B : D → D → ℂ)
    (hq : ∀ x, q (u x) = q x) (hB : ∀ x y, B (u x) (u y) = B x y)
    (eig : ℂ) (heig : eig ≠ 1) (f : D → ℂ) (hf : ∀ x, f (u x) = eig * f x)
    (w : List FiniteStep) :
    UpperHalfPlane.IsZeroAtImInfty (thetaPullback r (finiteWord q B w f)) :=
  thetaPullback_zero_at_infty r _ (finiteWord_origin_zero u q B hq hB eig heig f hf w)

end LatticePullback

/-! ## The Gauss matrix is the actual product of Mathlib discrete transforms -/

section ProductDFT

variable (A B : ℕ) [NeZero A] [NeZero B]

def productKernel (x y : ZMod A × ZMod B) : ℂ :=
  ZMod.stdAddChar (-(y.1 * x.1)) * ZMod.stdAddChar (-(y.2 * x.2))

def productDFT (f : ZMod A × ZMod B → ℂ) (x : ZMod A × ZMod B) : ℂ :=
  ZMod.dft (fun b => ZMod.dft (fun a => f (a, b)) x.1) x.2

/-- The finite Gauss sum is Mathlib's actual two-dimensional DFT, with its
negative-character convention and every normalization shown explicitly. -/
theorem gaussTransform_productKernel (c : ℂ) (f : ZMod A × ZMod B → ℂ)
    (x : ZMod A × ZMod B) :
    gaussTransform (productKernel A B) c f x = c * productDFT A B f x := by
  unfold gaussTransform productKernel productDFT
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply congrArg (c * ·)
  simp only [ZMod.dft_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

set_option maxHeartbeats 800000 in
theorem gaussTransform_frequency (frequency : ZMod A × ZMod B → ZMod A × ZMod B)
    (c : ℂ) (f : ZMod A × ZMod B → ℂ) (x : ZMod A × ZMod B) :
    gaussTransform (fun x y => productKernel A B (frequency x) y) c f x =
      c * productDFT A B f (frequency x) :=
  gaussTransform_productKernel A B c f (frequency x)

end ProductDFT

/-! ## The eigenweight is the actual cubic residue weight -/

section CubicWeight

open EisensteinThetaSeries

local instance datumModulusNeZero {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq) :
    NeZero D.modulus := ⟨D.modulus_pos.ne'⟩

def residueCoordinateMul (M : ℕ) (a b : ZMod M × ZMod M) : ZMod M × ZMod M :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

def residueCoordinateConj (M : ℕ) (a : ZMod M × ZMod M) : ZMod M × ZMod M :=
  (a.1 - a.2, -a.2)

def residueReduction (M : ℕ) : (ℤ × ℤ) →+ (ZMod M × ZMod M) where
  toFun z := (z.1, z.2)
  map_zero' := by simp
  map_add' z w := by simp

private def residueLift {M : ℕ} [NeZero M] (a : ZMod M × ZMod M) : ℤ × ℤ :=
  (a.1.val, a.2.val)

theorem cubic_weight_mul_residue {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq)
    (a b : ZMod D.modulus × ZMod D.modulus) :
    D.weight (residueCoordinateMul D.modulus a b) = D.weight a * D.weight b := by
  have h := D.weight_mul (residueLift a) (residueLift b)
  simpa [residueWeight, coordinateMul, residueCoordinateMul, residueLift] using h

theorem cubic_weight_conjugate_residue {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq)
    (a : ZMod D.modulus × ZMod D.modulus) :
    D.weight (residueCoordinateConj D.modulus a) = conj (D.weight a) := by
  have h := D.weight_conjugate (residueLift a)
  simpa [residueWeight, residueCoordinateConj, residueLift] using h

/-- The CM eigenlaw is deduced from multiplicativity of the actual residue
weight; it is not a cusp-form premise. -/
theorem actual_Phi_finiteWord_origin_zero {q₀ : ℚ} {hq₀ : q₀ ≠ 0}
    (D₀ : CubicResidueDatum q₀ hq₀) {D : Type*} [AddCommGroup D] [Fintype D]
    (j : (ZMod D₀.modulus × ZMod D₀.modulus) →+ D)
    (v : (ZMod D₀.modulus × ZMod D₀.modulus) ≃+ (ZMod D₀.modulus × ZMod D₀.modulus))
    (t : ZMod D₀.modulus × ZMod D₀.modulus)
    (hv : ∀ a, v a = residueCoordinateMul D₀.modulus t a)
    (u : D ≃+ D) (hj : ∀ a, j (v a) = u (j a))
    (q : D → ℂ) (B : D → D → ℂ) (hq : ∀ x, q (u x) = q x)
    (hB : ∀ x y, B (u x) (u y) = B x y) (ht : D₀.weight t ≠ 1)
    (w : List FiniteStep) : finiteWord q B w (Phi j D₀.weight) 0 = 0 := by
  apply Phi_finiteWord_origin_zero j v u hj q B hq hB (D₀.weight t) ht
  intro a
  rw [hv]
  exact cubic_weight_mul_residue D₀ t a

/-- Restriction of the supported vector is exactly the original binary
lattice theta sum, with no replacement observable. -/
theorem actual_Phi_thetaPullback {q₀ : ℚ} {hq₀ : q₀ ≠ 0}
    (D₀ : CubicResidueDatum q₀ hq₀) {D : Type*} [AddCommGroup D]
    (j : (ZMod D₀.modulus × ZMod D₀.modulus) →+ D) (hj : Function.Injective j) :
    thetaPullback (j.comp (residueReduction D₀.modulus)) (Phi j D₀.weight) =
      theta D₀.liftedWeight := by
  funext τ
  unfold thetaPullback theta
  apply tsum_congr
  intro z
  change Phi j D₀.weight (j (residueReduction D₀.modulus z)) * thetaTerm z τ = _
  rw [Phi_on_image j hj]
  rfl

end CubicWeight

/-! ## From native generator laws to every rational cusp -/

def slashSetStabilizer (k : ℤ) (W : Set (UpperHalfPlane → ℂ)) : Subgroup SL(2, ℤ) where
  carrier := {g | ∀ f, f ∣[k] g ∈ W ↔ f ∈ W}
  one_mem' := by intro f; simp
  mul_mem' := by
    intro g h hg hh f
    rw [SlashAction.slash_mul]
    exact (hh (f ∣[k] g)).trans (hg f)
  inv_mem' := by
    intro g hg f
    have h := hg (f ∣[k] g⁻¹)
    simp only [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one] at h
    exact h.symm

/-- `S⁻¹ = S³` and the actual `SL₂(ℤ)` generation theorem turn generator
stability into stability at every integral modular transform. -/
theorem slash_image_of_generators (k : ℤ) (W : Set (UpperHalfPlane → ℂ))
    (hS : ∀ f ∈ W, f ∣[k] ModularGroup.S ∈ W)
    (hT : ∀ f ∈ W, f ∣[k] ModularGroup.T ∈ W)
    (hTi : ∀ f ∈ W, f ∣[k] ModularGroup.T⁻¹ ∈ W)
    (γ : SL(2, ℤ)) : ∀ f ∈ W, f ∣[k] γ ∈ W := by
  have hS3 : ModularGroup.S * ModularGroup.S * ModularGroup.S = ModularGroup.S⁻¹ := by decide
  have hSi : ∀ f ∈ W, f ∣[k] ModularGroup.S⁻¹ ∈ W := by
    intro f hf
    have h := hS _ (hS _ (hS f hf))
    simpa only [← SlashAction.slash_mul, hS3] using h
  let H := slashSetStabilizer k W
  have hSmem : ModularGroup.S ∈ H := by
    intro f
    constructor
    · intro hf
      have h := hSi _ hf
      simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] using h
    · exact hS f
  have hTmem : ModularGroup.T ∈ H := by
    intro f
    constructor
    · intro hf
      have h := hTi _ hf
      simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] using h
    · exact hT f
  have hgen : Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hSmem
    · exact hTmem
  have hγ : γ ∈ H := hgen (by rw [SpecialLinearGroup.SL2Z_generators]; trivial)
  intro f hf
  exact (hγ f).mpr hf

section NativeTheta

variable {D : Type*} [AddCommGroup D] [Fintype D]

def eigenThetaImage (u : D ≃+ D) (eig : ℂ)
    (Θ : (D → ℂ) → UpperHalfPlane → ℂ) : Set (UpperHalfPlane → ℂ) :=
  {F | ∃ f, (∀ x, f (u x) = eig * f x) ∧ Θ f = F}

/-- The all-transform vanishing mechanism uses only explicit finite S/T
operators and their native analytic generator laws.  No cusp-vanishing
conclusion is an input. -/
theorem all_slashes_zero_of_native_ST (u : D ≃+ D) (q : D → ℂ) (B : D → D → ℂ)
    (hq : ∀ x, q (u x) = q x) (hB : ∀ x y, B (u x) (u y) = B x y)
    (hq0 : ∀ x, q x ≠ 0) (eig : ℂ) (heig : eig ≠ 1)
    (Θ : (D → ℂ) → UpperHalfPlane → ℂ) (k : ℤ) (c κ : ℂ)
    (hS : ∀ f, Θ f ∣[k] ModularGroup.S = Θ (gaussTransform B c f))
    (hT : ∀ f, Θ f ∣[k] ModularGroup.T = Θ (phaseTransform q 1 f))
    (hInfinity : ∀ f, Filter.Tendsto (Θ f) UpperHalfPlane.atImInfty (nhds (κ * f 0)))
    (f : D → ℂ) (hf : ∀ x, f (u x) = eig * f x) :
    ∀ γ : SL(2, ℤ), UpperHalfPlane.IsZeroAtImInfty (Θ f ∣[k] γ) := by
  let W := eigenThetaImage u eig Θ
  have hsW : ∀ F ∈ W, F ∣[k] ModularGroup.S ∈ W := by
    rintro F ⟨g, hg, rfl⟩
    exact ⟨gaussTransform B c g, gaussTransform_eigen u B hB c eig g hg, (hS g).symm⟩
  have htW : ∀ F ∈ W, F ∣[k] ModularGroup.T ∈ W := by
    rintro F ⟨g, hg, rfl⟩
    exact ⟨phaseTransform q 1 g, phaseTransform_eigen u q hq 1 eig g hg, (hT g).symm⟩
  have htiW : ∀ F ∈ W, F ∣[k] ModularGroup.T⁻¹ ∈ W := by
    rintro F ⟨g, hg, rfl⟩
    let g' := phaseTransform q (-1) g
    have hinv : phaseTransform q 1 g' = g := by
      funext x
      simp [g', phaseTransform, hq0 x]
    have hmap : Θ g' ∣[k] ModularGroup.T = Θ g := by rw [hT, hinv]
    have he : Θ g' = Θ g ∣[k] ModularGroup.T⁻¹ := by
      calc
        Θ g' = (Θ g' ∣[k] ModularGroup.T) ∣[k] ModularGroup.T⁻¹ := by
          simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
        _ = _ := congrArg (fun F => F ∣[k] ModularGroup.T⁻¹) hmap
    exact ⟨g', phaseTransform_eigen u q hq (-1) eig g hg, he⟩
  intro γ
  obtain ⟨g, hg, he⟩ := slash_image_of_generators k W hsW htW htiW γ (Θ f) ⟨f, hf, rfl⟩
  have hz := eigen_origin_zero u eig heig g hg
  have hl := hInfinity g
  rw [hz, mul_zero] at hl
  rw [← he]
  exact hl

theorem all_gamma1_cusps_zero_of_native_ST (N : ℕ) (u : D ≃+ D)
    (q : D → ℂ) (B : D → D → ℂ) (hq : ∀ x, q (u x) = q x)
    (hB : ∀ x y, B (u x) (u y) = B x y) (hq0 : ∀ x, q x ≠ 0)
    (eig : ℂ) (heig : eig ≠ 1) (Θ : (D → ℂ) → UpperHalfPlane → ℂ) (k : ℤ) (c κ : ℂ)
    (hS : ∀ f, Θ f ∣[k] ModularGroup.S = Θ (gaussTransform B c f))
    (hT : ∀ f, Θ f ∣[k] ModularGroup.T = Θ (phaseTransform q 1 f))
    (hInfinity : ∀ f, Filter.Tendsto (Θ f) UpperHalfPlane.atImInfty (nhds (κ * f 0)))
    (f : D → ℂ) (hf : ∀ x, f (u x) = eig * f x) :
    ∀ {a : OnePoint ℝ}, IsCusp a (EisensteinThetaSeries.gamma1Real N) → a.IsZeroAt (Θ f) k := by
  have hzero := all_slashes_zero_of_native_ST u q B hq hB hq0 eig heig Θ k c κ hS hT hInfinity f hf
  intro a ha
  have hsub : EisensteinThetaSeries.gamma1Real N ≤
      (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* Matrix.GeneralLinearGroup (Fin 2) ℝ).range := by
    intro g hg
    obtain ⟨δ, hδ, rfl⟩ := hg
    exact ⟨δ, rfl⟩
  apply (OnePoint.isZeroAt_iff_forall_SL2Z (IsCusp.mono hsub ha)).mpr
  intro γ _
  exact hzero γ

end NativeTheta

/-! ## Binding to the literal Eisenstein discriminant module -/

section ConcreteDiscriminant

open EisensteinThetaSeries EisensteinDiscriminantModule
attribute [local instance] datumModulusNeZero

def discriminantPhi {q : ℚ} {hq : q ≠ 0} (D₀ : CubicResidueDatum q hq) :
    EisensteinDiscriminantModule.D D₀.modulus → ℂ :=
  Phi (embedResidue D₀.modulus) D₀.weight

theorem discriminantPhi_on_original_lattice {q : ℚ} {hq : q ≠ 0}
    (D₀ : CubicResidueDatum q hq) (a : ZMod D₀.modulus × ZMod D₀.modulus) :
    discriminantPhi D₀ (embedResidue D₀.modulus a) = D₀.weight a :=
  Phi_on_image _ (embedResidue_injective D₀.modulus) _ a

theorem discriminantPhi_support {q : ℚ} {hq : q ≠ 0} (D₀ : CubicResidueDatum q hq)
    (x : EisensteinDiscriminantModule.D D₀.modulus)
    (hx : x ∉ Set.range (embedResidue D₀.modulus)) : discriminantPhi D₀ x = 0 :=
  Phi_off_image _ _ x hx

theorem discriminantPhi_phase {q : ℚ} {hq : q ≠ 0} (D₀ : CubicResidueDatum q hq) (n : ℤ) :
    phaseTransform (qPhase D₀.modulus) n (discriminantPhi D₀) = discriminantPhi D₀ :=
  phaseTransform_Phi _ _ _ (embedResidue_qPhase D₀.modulus) n

/-- The supported coefficient vector recovers the exact original theta
sum on `ℤ[ζ₃]`; the embedding and its injectivity are proved in the literal
Smith-coordinate discriminant module. -/
theorem discriminantPhi_thetaPullback {q : ℚ} {hq : q ≠ 0} (D₀ : CubicResidueDatum q hq) :
    thetaPullback ((embedResidue D₀.modulus).comp (residueReduction D₀.modulus))
      (discriminantPhi D₀) = theta D₀.liftedWeight :=
  actual_Phi_thetaPullback D₀ _ (embedResidue_injective D₀.modulus)

theorem discriminantPhi_normalizedTheta {q : ℚ} {hq : q ≠ 0} (D₀ : CubicResidueDatum q hq) :
    (fun τ => (6 : ℂ)⁻¹ *
      thetaPullback ((embedResidue D₀.modulus).comp (residueReduction D₀.modulus))
        (discriminantPhi D₀) τ) = D₀.normalizedTheta := by
  rw [discriminantPhi_thetaPullback]
  rfl

/-- Multiplication by the actual norm-one residue acts by the actual cubic
weight's scalar on the whole supported discriminant coefficient vector. -/
theorem discriminantPhi_eigen {q : ℚ} {hq : q ≠ 0} (D₀ : CubicResidueDatum q hq)
    (a : ℤ × ℤ)
    (ha : (integralNorm a : ZMod (largeModulus D₀.modulus)) = 1) :
    ∀ x, discriminantPhi D₀ (normOneIsometry D₀.modulus a ha x) =
      D₀.weight ((a.1 : ZMod D₀.modulus), (a.2 : ZMod D₀.modulus)) * discriminantPhi D₀ x := by
  have hv (z : ZMod D₀.modulus × ZMod D₀.modulus) :
      residueIsometry D₀.modulus a ha z =
        residueCoordinateMul D₀.modulus ((a.1 : ZMod D₀.modulus), (a.2 : ZMod D₀.modulus)) z := by
    apply Prod.ext
    · rfl
    · change (a.2 : ZMod D₀.modulus) * z.1 + ((a.1 - a.2 : ℤ) : ZMod D₀.modulus) * z.2 =
        (a.1 : ZMod D₀.modulus) * z.2 + (a.2 : ZMod D₀.modulus) * z.1 -
          (a.2 : ZMod D₀.modulus) * z.2
      push_cast
      ring
  apply Phi_eigen (embedResidue D₀.modulus) (residueIsometry D₀.modulus a ha)
    (normOneIsometry D₀.modulus a ha)
    (fun z => (normOneIsometry_embedResidue D₀.modulus a ha z).symm)
  intro z
  rw [hv]
  exact cubic_weight_mul_residue D₀ _ z

theorem discriminantPhi_finiteWord_origin_zero {q : ℚ} {hq : q ≠ 0}
    (D₀ : CubicResidueDatum q hq) (a : ℤ × ℤ)
    (ha : (integralNorm a : ZMod (largeModulus D₀.modulus)) = 1)
    (heig : D₀.weight ((a.1 : ZMod D₀.modulus), (a.2 : ZMod D₀.modulus)) ≠ 1)
    (w : List FiniteStep) :
    finiteWord (qPhase D₀.modulus) (bPhase D₀.modulus) w (discriminantPhi D₀) 0 = 0 :=
  finiteWord_origin_zero (normOneIsometry D₀.modulus a ha) _ _
    (normOneIsometry_qPhase D₀.modulus a ha) (normOneIsometry_bPhase D₀.modulus a ha)
    _ heig _ (discriminantPhi_eigen D₀ a ha) w

/-- All-cusp vanishing for the actual supported vector follows from its
explicit finite symmetries and the native analytic vector-theta laws.
Constructing that vector-theta function and proving these three analytic
laws are still required; no arbitrary all-cusp target is assumed. -/
theorem discriminantPhi_zero_at_cusps_of_native_ST {q₀ : ℚ} {hq₀ : q₀ ≠ 0}
    (D₀ : CubicResidueDatum q₀ hq₀) (N : ℕ) (a : ℤ × ℤ)
    (ha : (integralNorm a : ZMod (largeModulus D₀.modulus)) = 1)
    (heig : D₀.weight ((a.1 : ZMod D₀.modulus), (a.2 : ZMod D₀.modulus)) ≠ 1)
    (Θ : (EisensteinDiscriminantModule.D D₀.modulus → ℂ) → UpperHalfPlane → ℂ)
    (k : ℤ) (c κ : ℂ)
    (hS : ∀ f, Θ f ∣[k] ModularGroup.S =
      Θ (gaussTransform (fun x y => (bPhase D₀.modulus x y)⁻¹) c f))
    (hT : ∀ f, Θ f ∣[k] ModularGroup.T = Θ (phaseTransform (qPhase D₀.modulus) 1 f))
    (hInfinity : ∀ f, Filter.Tendsto (Θ f) UpperHalfPlane.atImInfty (nhds (κ * f 0))) :
    ∀ {z : OnePoint ℝ}, IsCusp z (gamma1Real N) → z.IsZeroAt (Θ (discriminantPhi D₀)) k := by
  intro z hz
  exact all_gamma1_cusps_zero_of_native_ST N (normOneIsometry D₀.modulus a ha)
    (qPhase D₀.modulus) (fun x y => (bPhase D₀.modulus x y)⁻¹)
    (normOneIsometry_qPhase D₀.modulus a ha)
    (fun x y => congrArg Inv.inv (normOneIsometry_bPhase D₀.modulus a ha x y))
    (fun x => (ZMod.stdAddChar.val_isUnit (quadraticNumerator D₀.modulus x)).ne_zero)
    _ heig Θ k c κ hS hT hInfinity _ (discriminantPhi_eigen D₀ a ha) hz

end ConcreteDiscriminant

end Langlands.ThetaCuspSymmetry
