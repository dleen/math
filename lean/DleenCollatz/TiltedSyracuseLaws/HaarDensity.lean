import DleenCollatz.TiltedSyracuseLaws.PadicLaw
import DleenCollatz.TiltedSyracuseLaws.Geometric

/-!
# Haar cylinder densities and the strict-supercritical L² obstruction

The bound on cylinder energies is proved for any actual Haar density by
integrating `(f-W_n)^2 ≥ 0`. Thus the nonexistence conclusion concerns the
infinite probability measure, not merely a divergent sequence of finite sums.
-/
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical Set MeasureTheory
open scoped ENNReal BigOperators Function
namespace Collatz.TiltedSyracuseLaws.HaarDensity
open Arithmetic CylinderLaw PadicLaw Collision

def cylinder (n : ℕ) (a : Residue n) : Set (PadicInt 3) :=
  PadicInt.toZModPow n ⁻¹' {a}

theorem measurable_cylinder (n : ℕ) (a : Residue n) : MeasurableSet (cylinder n a) :=
  (continuous_toZModPow n).measurable (measurableSet_singleton a)

/-- Normalized Haar assigns mass `3⁻ⁿ` to each conductor-`n` cylinder. -/
theorem haar_cylinder (m : Measure (PadicInt 3)) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] (n : ℕ) (a : Residue n) :
    m (cylinder n a) = ((3 : ℝ≥0∞) ^ n)⁻¹ := by
  have he (a : Residue n) : m (cylinder n a) = m (cylinder n 0) := by
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := 3) n) a
    have h : (fun y : PadicInt 3 => x + y) ⁻¹' cylinder n a = cylinder n 0 := by
      ext y
      simp [cylinder, map_add, hx]
    simpa only [h] using (measure_preimage_add m x (cylinder n a)).symm
  have hcover : (⋃ a : Residue n, cylinder n a) = univ := by ext x; simp [cylinder]
  have hd : Pairwise (Disjoint on (cylinder n)) := by
    intro a b hab
    exact disjoint_left.mpr fun x hxa hxb => hab (hxa.symm.trans hxb)
  have hs := measure_iUnion (μ := m) hd (fun a => measurable_cylinder n a)
  rw [hcover, measure_univ] at hs
  simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  rw [he a]
  apply ENNReal.eq_inv_of_mul_eq_one_left
  simpa only [mul_comm] using hs.symm

/-- Integration of any finite-conductor test under any finite Borel measure. -/
theorem integral_test (μ : Measure (PadicInt 3)) [IsFiniteMeasure μ]
    (n : ℕ) (φ : Residue n → ℝ) :
    (∫ x, φ (PadicInt.toZModPow n x) ∂μ) =
      ∑ u, (μ (cylinder n u)).toReal * φ u := by
  have hi : Integrable φ (μ.map (PadicInt.toZModPow n)) :=
    (continuous_of_discreteTopology : Continuous φ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_map (continuous_toZModPow n).measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable φ (μ.map (PadicInt.toZModPow n))),
    integral_fintype hi]
  apply Finset.sum_congr rfl
  intro u _
  rw [Measure.real, Measure.map_apply (continuous_toZModPow n).measurable
    (measurableSet_singleton u)]
  rfl

theorem law_cylinder (p : PMF ℕ+) (n : ℕ) (a : Residue n) :
    PadicLaw.law p (cylinder n a) = CylinderLaw.law p n a := by
  have h := congrArg (fun μ : Measure (Residue n) => μ {a}) (law_marginal p n)
  simpa [Measure.map_apply (continuous_toZModPow n).measurable, cylinder] using h

/-- Actual Haar cylinder density of the infinite law. -/
def W (p : PMF ℕ+) (n : ℕ) (x : PadicInt 3) : ℝ :=
  density p n (PadicInt.toZModPow n x)

theorem W_continuous (p : PMF ℕ+) (n : ℕ) : Continuous (W p n) :=
  (continuous_of_discreteTopology : Continuous (density p n)).comp (continuous_toZModPow n)

theorem integral_W_sq (p : PMF ℕ+) (m : Measure (PadicInt 3))
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m] (n : ℕ) :
    (∫ x, W p n x ^ 2 ∂m) = cylinderEnergy p n := by
  unfold W
  rw [integral_test m n (fun u => density p n u ^ 2)]
  simp_rw [haar_cylinder, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← Finset.mul_sum]
  rw [cylinderEnergy_eq_uniform_mean_square, div_eq_inv_mul]

/-- Any density of the actual law bounds every cylinder energy by its square integral. -/
theorem energy_le_density_square (p : PMF ℕ+) (m : Measure (PadicInt 3))
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m] {f : PadicInt 3 → ℝ}
    (hf : Integrable f m) (hf0 : ∀ᵐ x ∂m, 0 ≤ f x)
    (hsq : Integrable (fun x => f x ^ 2) m)
    (hLaw : PadicLaw.law p = m.withDensity (fun x => ENNReal.ofReal (f x)))
    (n : ℕ) : cylinderEnergy p n ≤ ∫ x, f x ^ 2 ∂m := by
  have hWsq : Integrable (fun x => W p n x ^ 2) m :=
    ((W_continuous p n).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod : Integrable (fun x => f x * W p n x) m := by
    apply hf.mul_bdd (W_continuous p n).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change |density p n _| ≤ _
      rw [abs_of_nonneg (density_nonneg p n _)]
      exact density_le p n _
  have hpair : (∫ x, f x * W p n x ∂m) = cylinderEnergy p n := by
    have h := integral_withDensity_eq_integral_toReal_smul₀
      hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (W p n)
    have he : (∫ x, W p n x ∂PadicLaw.law p) = ∫ x, f x * W p n x ∂m := by
      rw [hLaw, h]
      apply integral_congr_ae
      filter_upwards [hf0] with x hx
      simp [ENNReal.toReal_ofReal hx]
    rw [← he]
    unfold W
    rw [integral_test]
    simp_rw [law_cylinder]
    unfold density cylinderEnergy cylinderCollision Information.mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hn : 0 ≤ ∫ x, (f x - W p n x) ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have hex : (fun x => (f x - W p n x) ^ 2) =
      fun x => (f x ^ 2 - 2 * (f x * W p n x)) + W p n x ^ 2 := by
    funext x
    ring
  have hexpand : (∫ x, (f x - W p n x) ^ 2 ∂m) =
      (∫ x, f x ^ 2 ∂m) - 2 * (∫ x, f x * W p n x ∂m) +
        (∫ x, W p n x ^ 2 ∂m) := by
    rw [hex]
    calc
      _ = (∫ x, f x ^ 2 - 2 * (f x * W p n x) ∂m) +
          (∫ x, W p n x ^ 2 ∂m) := integral_add (hsq.sub (hprod.const_mul 2)) hWsq
      _ = ((∫ x, f x ^ 2 ∂m) - (∫ x, 2 * (f x * W p n x) ∂m)) +
          (∫ x, W p n x ^ 2 ∂m) := by
        congr 1
        exact integral_sub hsq (hprod.const_mul 2)
      _ = _ := by rw [integral_const_mul]
  rw [hexpand, hpair, integral_W_sq] at hn
  linarith

/-- P12, Theorem D(a): no square-integrable Haar density for `θ>1/2`. -/
theorem geometric_no_L2_density (θ : ℝ) (hθ : (1 / 2 : ℝ) < θ) (h1 : θ < 1)
    (m : Measure (PadicInt 3)) [m.IsAddHaarMeasure] [IsProbabilityMeasure m] :
    ¬ ∃ f : PadicInt 3 → ℝ, MemLp f 2 m ∧ (∀ᵐ x ∂m, 0 ≤ f x) ∧
      PadicLaw.law (Geometric.gap θ (by linarith) h1) =
        m.withDensity (fun x => ENNReal.ofReal (f x)) := by
  rintro ⟨f, hf, hf0, hLaw⟩
  obtain ⟨n, hn⟩ := Geometric.geometric_energy_unbounded θ hθ h1 (∫ x, f x ^ 2 ∂m)
  exact (not_lt_of_ge (energy_le_density_square _ m (hf.integrable (by norm_num))
    hf0 hf.integrable_sq hLaw n)) hn

end Collatz.TiltedSyracuseLaws.HaarDensity
