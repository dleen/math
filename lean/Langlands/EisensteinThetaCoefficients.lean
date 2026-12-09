import Langlands.EisensteinThetaSeries

/-! The actual Fourier expansion, by grouping the absolutely convergent
Eisenstein lattice sum by its integral norm. This compares with Mathlib's
analytic q-expansion, not a new formal-series definition. -/
noncomputable section
namespace Langlands.EisensteinThetaCoefficients

open EisensteinThetaSeries Complex UpperHalfPlane
open scoped BigOperators

def normIndex (z : ℤ × ℤ) : ℕ := (binaryNorm z).toNat

@[simp] theorem normIndex_cast (z : ℤ × ℤ) :
    (normIndex z : ℤ) = binaryNorm z := Int.toNat_of_nonneg (binaryNorm_nonneg z)

def shell (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)-1) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)-1) (n+1))).filter
    (fun u => normIndex u = n)

@[simp] theorem mem_shell {z : ℤ × ℤ} {n : ℕ} : z ∈ shell n ↔ normIndex z = n := by
  simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have hn : binaryNorm z = (n:ℤ) := by rw [←normIndex_cast, h]
  have hs : z.1^2+z.2^2 ≤ 2*(n:ℤ) := by
    rw [← hn]
    dsimp [binaryNorm]
    nlinarith [sq_nonneg (z.1-z.2)]
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2,
    sq_nonneg (z.1+1),sq_nonneg (z.2+1),sq_nonneg (z.1-1),sq_nonneg (z.2-1)]

def shellSum (w : ℤ × ℤ → ℂ) (n : ℕ) : ℂ := ∑ z ∈ shell n, w z

theorem thetaTerm_eq_power (z : ℤ × ℤ) (τ : ℍ) :
    thetaTerm z τ = (Function.Periodic.qParam 1 τ)^(normIndex z) := by
  rw [thetaTerm, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have e : ((normIndex z : ℕ) : ℂ) = (binaryNorm z : ℂ) := by
    exact_mod_cast normIndex_cast z
  rw [e, Complex.ofReal_one, div_one]; ring

theorem hasSum_shells (w : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ z, ‖w z‖ ≤ C) (τ : ℍ) :
    HasSum (fun n => shellSum w n • (Function.Periodic.qParam 1 τ)^n) (theta w τ) := by
  have h := ((summable_weighted_thetaTerm w hC hw τ).hasSum).tsum_fiberwise normIndex
  apply h.congr_fun
  intro n
  let e : ↥(normIndex ⁻¹' {n}) ≃ ↥(shell n) :=
    Equiv.subtypeEquivRight (fun z => by simp)
  have hf (z : ↥(normIndex ⁻¹' {n})) : thetaTerm z.1 τ = (Function.Periodic.qParam 1 τ)^n := by
    rw [thetaTerm_eq_power, show normIndex z.1 = n from z.2]
  simp_rw [hf]
  rw [tsum_mul_right, smul_eq_mul]
  congr 1
  exact ((e.tsum_eq (fun z : ↥(shell n) => w z.1)).trans ((shell n).hasSum w).tsum_eq).symm

theorem theta_periodic (w : ℤ × ℤ → ℂ) :
    Function.Periodic (theta w ∘ UpperHalfPlane.ofComplex) (1:ℂ) := by
  intro z
  by_cases hz : 0 < z.im
  · have hzz : 0 < (z+1).im := by simpa using hz
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hzz] using
      theta_add_one w (⟨z,hz⟩ : ℍ)
  · have hzz : ¬ 0 < (z+1).im := by simpa using hz
    simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt hz),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt hzz)]

theorem theta_qcoeff (w : ℤ × ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ z, ‖w z‖ ≤ C)
    (n : ℕ) : (qExpansion 1 (theta w)).coeff n = shellSum w n := by
  have hs := hasSum_shells w hC hw
  let F : C(ℍ,ℂ) := ⟨theta w,(mdifferentiable_theta w hC hw).continuous⟩
  have hper : Function.Periodic (theta w ∘ UpperHalfPlane.ofComplex) ((1:ℝ):ℂ) := by
    rw [Complex.ofReal_one]; exact theta_periodic w
  exact (qExpansion_coeff_unique F one_pos
    (analyticAt_cuspFunction_zero one_pos hper
      (mdifferentiable_theta w hC hw) (isBoundedAtImInfty_of_hasSum_qExpansion one_pos hs)) hs n).symm


/-- Six units in the Eisenstein norm lattice, with no analytic hypothesis. -/
theorem shell_one :
    shell 1 = {(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)} := by decide

theorem normalizedTheta_eq_theta {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq) :
    D.normalizedTheta = theta (fun z => (6:ℂ)⁻¹ * D.liftedWeight z) := by
  funext τ
  simp only [CubicResidueDatum.normalizedTheta, theta, ←tsum_mul_left, mul_assoc]

theorem normalizedTheta_qcoeff {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq) (n : ℕ) :
    (qExpansion 1 D.normalizedTheta).coeff n = (6:ℂ)⁻¹ * shellSum D.liftedWeight n := by
  rw [normalizedTheta_eq_theta]
  rw [theta_qcoeff _ (by norm_num : (0:ℝ) ≤ 1)]
  · simp [shellSum,Finset.mul_sum]
  · intro z
    rw [norm_mul]
    have h := D.liftedWeight_norm_le_one z
    norm_num
    linarith

theorem normalizedTheta_first {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq) :
    (qExpansion 1 D.normalizedTheta).coeff 1 = 1 := by
  have h1 : D.liftedWeight (1,0) = 1 := by
    simpa [CubicResidueDatum.liftedWeight,residueWeight] using D.weight_one
  have neg' (u : ℤ × ℤ) : D.liftedWeight (-u.1,-u.2) = D.liftedWeight u := D.weight_neg u
  have rot (u : ℤ × ℤ) : D.liftedWeight (-u.2,u.1-u.2) = D.liftedWeight u := D.weight_zeta u
  have h2 : D.liftedWeight (-1,0) = 1 := by simpa using (neg' (1,0)).trans h1
  have h3 : D.liftedWeight (0,1) = 1 := by simpa using (rot (1,0)).trans h1
  have h4 : D.liftedWeight (0,-1) = 1 := by simpa using (neg' (0,1)).trans h3
  have h5 : D.liftedWeight (-1,-1) = 1 := by simpa using (rot (0,1)).trans h3
  have h6 : D.liftedWeight (1,1) = 1 := by simpa using (neg' (-1,-1)).trans h5
  rw [normalizedTheta_qcoeff, shellSum, shell_one]
  norm_num [Finset.sum_insert, h1,h2,h3,h4,h5,h6]

/-- The inert-prime coefficient already has its required value for every
finite weight: the binary norm represents only 0 or 1 modulo 3. -/
theorem shell_empty_of_mod_three {n : ℕ} (h : n % 3 = 2) : shell n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have he := mem_shell.mp hz
  have hn : binaryNorm z = (n:ℤ) := by rw [←normIndex_cast,he]
  have hc : (z.1 : ZMod 3)^2 - z.1 * (z.2 : ZMod 3) + (z.2 : ZMod 3)^2 = (n : ZMod 3) := by
    simpa [binaryNorm] using congrArg (Int.cast : ℤ → ZMod 3) hn
  have hmod : (n : ZMod 3) = 2 := by
    apply (ZMod.natCast_eq_natCast_iff n 2 3).mpr
    exact h
  have hh : ∀ a b : ZMod 3, a^2-a*b+b^2 ≠ 2 := by decide
  exact hh _ _ (hc.trans hmod)

theorem normalizedTheta_inert {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq)
    {n : ℕ} (h : n % 3 = 2) : (qExpansion 1 D.normalizedTheta).coeff n = 0 := by
  rw [normalizedTheta_qcoeff,shellSum,shell_empty_of_mod_three h]
  simp
end Langlands.EisensteinThetaCoefficients
