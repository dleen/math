import Langlands.ThetaCuspSymmetry
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! The actual discriminant-vector theta lift with its physical scaling.
Its restriction to the supported Eisenstein weight recovers the original
binary theta function. The limit at the cusp reads the coefficient at zero. -/
noncomputable section
namespace Langlands.DiscriminantTheta
open EisensteinDiscriminantModule EisensteinThetaSeries ThetaCuspSymmetry
open UpperHalfPlane Complex Filter

variable (M : ℕ) [NeZero M]

def scaleTau (τ : ℍ) : ℍ :=
  ⟨(τ:ℂ)/(largeModulus M : ℂ), by
    rw [Complex.div_natCast_im]
    exact div_pos τ.im_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (largeModulus M)))⟩

def vectorTheta (f : D M → ℂ) (τ : ℍ) : ℂ :=
  (6:ℂ)⁻¹ * theta (fun z => f (smithCoordinates M z)) (scaleTau M τ)

theorem scaleTau_im (τ : ℍ) : (scaleTau M τ).im = τ.im / (largeModulus M) :=
  Complex.div_natCast_im _ _

theorem scaleTau_atInfinity : Tendsto (scaleTau M) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  simp only [Function.comp_def,scaleTau_im]
  exact Filter.Tendsto.atTop_div_const
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (largeModulus M)))
    (show Tendsto UpperHalfPlane.im (comap UpperHalfPlane.im atTop) atTop from tendsto_comap)

theorem vectorTheta_atInfinity (f : D M → ℂ) :
    Tendsto (vectorTheta M f) atImInfty (nhds ((6:ℂ)⁻¹ * f 0)) := by
  have hu (z : ℤ×ℤ) : ‖f (smithCoordinates M z)‖ ≤ ∑ w : D M, ‖f w‖ :=
    finite_weight_bound f _
  have h := (tendsto_theta_atImInfty (fun z => f (smithCoordinates M z))
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hu).comp (scaleTau_atInfinity M)
  have e0 : smithCoordinates M (0,0) = 0 := (smithCoordinates M).map_zero
  change Tendsto (fun τ => (6:ℂ)⁻¹ * theta (fun z => f (smithCoordinates M z)) (scaleTau M τ)) _ _
  simpa only [Function.comp_def,e0] using h.const_mul (6:ℂ)⁻¹

def embedLattice (u : ℤ×ℤ) : ℤ×ℤ :=
  ((M:ℤ)*(u.1-2*u.2),(M:ℤ)*(2*u.1-u.2))

theorem embedLattice_injective : Function.Injective (embedLattice M) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hm : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have e1 := mul_left_cancel₀ hm (congrArg Prod.fst h)
  have e2 := mul_left_cancel₀ hm (congrArg Prod.snd h)
  change a-2*b=c-2*d at e1
  change 2*a-b=2*c-d at e2
  congr 1 <;> omega

omit [NeZero M] in
theorem in_residue_iff (z : ℤ×ℤ) :
    smithCoordinates M z ∈ Set.range (embedResidue M) ↔ z ∈ Set.range (embedLattice M) := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y,rfl⟩ := ZMod.intCast_surjective b
    rw [embedResidue_smith] at h
    have hk : z - embedLattice M (x,y) ∈ (smithCoordinates M).ker := by
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub, sub_eq_zero]
      exact h.symm
    rw [←smithCoordinates_kernel] at hk
    obtain ⟨⟨c,d⟩,he⟩ := hk
    refine ⟨(x+(M:ℤ)*c,y+(M:ℤ)*d),?_⟩
    have e := eq_add_of_sub_eq he.symm
    rw [e,show latticeMul M (c,d) = ((smallModulus M:ℤ)*(c-2*d),(smallModulus M:ℤ)*(2*c-d)) from rfl]
    apply Prod.ext <;> dsimp [embedLattice,smallModulus] <;> ring
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨((x:ZMod M),(y:ZMod M)),embedResidue_smith M x y⟩

theorem thetaTerm_embed (z : ℤ×ℤ) (τ : ℍ) :
    thetaTerm (embedLattice M z) (scaleTau M τ) = thetaTerm z τ := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold thetaTerm
  congr 1
  change 2 * Real.pi * Complex.I * (binaryNorm (embedLattice M z) : ℂ) *
      ((τ:ℂ)/(largeModulus M : ℂ)) = 2 * Real.pi * Complex.I * (binaryNorm z : ℂ) * τ
  dsimp [embedLattice,binaryNorm,largeModulus,smallModulus]
  push_cast
  field_simp [hm]; ring

local instance {q : ℚ} {hq : q ≠ 0} (C : CubicResidueDatum q hq) : NeZero C.modulus :=
  ⟨C.modulus_pos.ne'⟩

set_option maxHeartbeats 800000 in
theorem vectorTheta_original {q : ℚ} {hq : q ≠ 0} (C : CubicResidueDatum q hq) :
    vectorTheta C.modulus (discriminantPhi C) = C.normalizedTheta := by
  funext τ
  unfold vectorTheta CubicResidueDatum.normalizedTheta theta
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  let f := fun z : ℤ×ℤ =>
    discriminantPhi C (smithCoordinates C.modulus z) * thetaTerm z (scaleTau C.modulus τ)
  have hs : Function.support f ⊆ Set.range (embedLattice C.modulus) := by
    intro z hz
    by_contra h
    have hh := (in_residue_iff C.modulus z).not.mpr h
    exact hz (by dsimp [f]; rw [discriminantPhi_support C _ hh, zero_mul])
  calc
    ∑' z, f z = ∑' z, f (embedLattice C.modulus z) :=
      ((embedLattice_injective C.modulus).tsum_eq hs).symm
    _ = _ := by
      apply tsum_congr
      intro z
      change discriminantPhi C (smithCoordinates C.modulus (embedLattice C.modulus z)) *
        thetaTerm (embedLattice C.modulus z) (scaleTau C.modulus τ) = _
      have em : smithCoordinates C.modulus (embedLattice C.modulus z) =
          embedResidue C.modulus ((z.1:ZMod C.modulus),(z.2:ZMod C.modulus)) :=
        (embedResidue_smith C.modulus z.1 z.2).symm
      rw [thetaTerm_embed, em,discriminantPhi_on_original_lattice]
      rfl


set_option maxHeartbeats 800000 in
open scoped ModularForm in
theorem vectorTheta_T (f : D M → ℂ) :
    (vectorTheta M f ∣[(1 : ℤ)] ModularGroup.T) =
      vectorTheta M (phaseTransform (qPhase M) 1 f) := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have hd : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
    rw [ModularGroup.denom_apply, ModularGroup.coe_T]
    norm_num
  rw [hd,one_zpow,mul_one,UpperHalfPlane.modular_T_smul]
  unfold vectorTheta theta
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  apply tsum_congr
  intro z
  have term : thetaTerm z (scaleTau M ((1:ℝ) +ᵥ τ)) =
      qPhase M (smithCoordinates M z) * thetaTerm z (scaleTau M τ) := by
    rw [qPhase_smith,thetaTerm,thetaTerm,← Complex.exp_add]
    apply congrArg Complex.exp
    change _ * (((1:ℝ) +ᵥ τ : ℍ) / (largeModulus M : ℂ)) = _
    simp only [UpperHalfPlane.coe_vadd,Complex.ofReal_one]
    change _ = _ + _ * ((τ:ℂ)/(largeModulus M : ℂ))
    change _ * ((1 + (τ:ℂ))/(largeModulus M:ℂ)) =
      2*Real.pi*Complex.I*(binaryNorm z:ℂ)/(largeModulus M:ℂ) +
        2*Real.pi*Complex.I*(binaryNorm z:ℂ)*((τ:ℂ)/(largeModulus M:ℂ))
    ring
  rw [term]
  dsimp [phaseTransform]
  rw [zpow_one]; ring

end Langlands.DiscriminantTheta
