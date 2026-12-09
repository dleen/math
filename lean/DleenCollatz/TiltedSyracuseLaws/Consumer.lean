import DleenCollatz.TiltedSyracuseLaws.DensityEntropy
import DleenCollatz.TiltedSyracuseLaws.Pinsker

/-! # P12, Lemma `lem:consumer`(b): entropy tails and Pinsker -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Collatz.TiltedSyracuseLaws.Consumer
open Arithmetic CylinderLaw PadicLaw HaarDensity EntropyConsumer DensityMartingale DensityEntropy

theorem integrable_density_test (m : Measure (PadicInt 3)) {f : PadicInt 3 → ℝ}
    (hf : Integrable f m) (n : ℕ) (φ : Residue n → ℝ) :
    Integrable (fun x => f x * φ (PadicInt.toZModPow n x)) m := by
  apply hf.mul_bdd
    (((continuous_of_discreteTopology : Continuous φ).comp
      (continuous_toZModPow n)).aestronglyMeasurable) (c := ∑ u, ‖φ u‖)
  exact ae_of_all _ fun x => Finset.single_le_sum (fun u _ => norm_nonneg (φ u))
    (Finset.mem_univ (PadicInt.toZModPow n x))

theorem integral_density_test (p : PMF ℕ+) (m : Measure (PadicInt 3))
    {f : PadicInt 3 → ℝ} (hf : Integrable f m) (hf0 : ∀ᵐ x ∂m, 0 ≤ f x)
    (hLaw : PadicLaw.law p = m.withDensity (fun x => ENNReal.ofReal (f x)))
    (n : ℕ) (φ : Residue n → ℝ) :
    (∫ x, f x * φ (PadicInt.toZModPow n x) ∂m) = ∑ u, mass p n u * φ u := by
  have he : (∫ x, φ (PadicInt.toZModPow n x) ∂PadicLaw.law p) =
      ∫ x, f x * φ (PadicInt.toZModPow n x) ∂m := by
    rw [hLaw, integral_withDensity_eq_integral_toReal_smul₀
      hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hf0] with x hx
    simp [ENNReal.toReal_ofReal hx]
  rw [← he, integral_test]
  simp_rw [law_cylinder]
  rfl

/-- The reference cylinder density vanishes only where the limiting density
vanishes, almost everywhere. -/
theorem density_support (p : PMF ℕ+) (m : Measure (PadicInt 3))
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m] {f : PadicInt 3 → ℝ}
    (hf : Integrable f m) (hf0 : ∀ᵐ x ∂m, 0 ≤ f x)
    (hcond : ∀ n, W p n =ᵐ[m] m[f | cylinders n]) (n : ℕ) :
    ∀ᵐ x ∂m, W p n x = 0 → f x = 0 := by
  let s : Set (PadicInt 3) := {x | W p n x = 0}
  have hs : MeasurableSet[cylinders n] s := (W_stronglyAdapted p n).measurable (measurableSet_singleton 0)
  have hi : (∫ x in s, f x ∂m) = 0 := by
    rw [← setIntegral_condExp (cylinders.le n) hf hs]
    calc
      _ = ∫ x in s, W p n x ∂m := integral_congr_ae (ae_restrict_of_ae (hcond n).symm)
      _ = 0 := setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hx)
  exact (ae_restrict_iff' (cylinders.le n s hs)).mp
    ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf0) hf.integrableOn).mp hi)

/-- Relative entropy in the paper's density convention, including its actual
quotient inside the logarithm. Zero-reference support is proved separately. -/
def relativeEntropy (m : Measure (PadicInt 3)) (f q : PadicInt 3 → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x / q x) ∂m

/-- The complete summable-information consumer: genuine density, finite
entropy, a.e. and L¹ convergence, exact KL tail, and the sharp Pinsker bound. -/
theorem summable_information_consumer (p : PMF ℕ+) (m : Measure (PadicInt 3))
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m] (h : Summable (Information.information p)) :
    ∃ f : PadicInt 3 → ℝ, Integrable f m ∧ (∀ᵐ x ∂m, 0 ≤ f x) ∧ (∫ x, f x ∂m) = 1 ∧
      PadicLaw.law p = m.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      Integrable (fun x => f x * Real.log (f x)) m ∧
      Tendsto (fun n => eLpNorm (W p n - f) 1 m) atTop (𝓝 0) ∧
      (∀ᵐ x ∂m, Tendsto (fun n => W p n x) atTop (𝓝 (f x))) ∧
      Tendsto (cylinderEntropy p) atTop (𝓝 (∫ x, f x * Real.log (f x) ∂m)) ∧
      ∀ n, relativeEntropy m f (W p n) =
          (∫ x, f x * Real.log (f x) ∂m) - cylinderEntropy p n ∧
        relativeEntropy m f (W p n) ≤ ∑' k, Information.information p (n + k) ∧
        (∫ x, |f x - W p n x| ∂m) ≤ Real.sqrt (2 * ∑' k, Information.information p (n + k)) := by
  obtain ⟨f, hf, hf0, hLaw, hL1, hae⟩ := exists_density_of_summable_information p m h
  have hcond := (W_martingale p m).eq_condExp_of_tendsto_eLpNorm hf hL1
  obtain ⟨hEnt, hEntropy⟩ := entropy_eq_limit p m h hf hf0 hae hcond
  have hf1 : (∫ x, f x ∂m) = 1 := by
    calc
      _ = ∫ x, W p 0 x ∂m := by
        rw [← integral_condExp (cylinders.le 0)]
        exact integral_congr_ae (hcond 0).symm
      _ = 1 := W_integral p m 0
  refine ⟨f, hf, hf0, hf1, hLaw, hEnt, hL1, hae, ?_, fun n => ?_⟩
  · rw [hEntropy]
    exact cylinderEntropy_converges p h
  · have hsupport := density_support p m hf hf0 hcond n
    have hlog : Integrable (fun x => f x * Real.log (W p n x)) m :=
      integrable_density_test m hf n (fun u => Real.log (density p n u))
    have hlogint : (∫ x, f x * Real.log (W p n x) ∂m) = cylinderEntropy p n := by
      change (∫ x, f x * Real.log (density p n (PadicInt.toZModPow n x)) ∂m) = _
      rw [integral_density_test p m hf hf0 hLaw n (fun u => Real.log (density p n u))]
      have he := integral_W_test p m n (fun u => Real.log (density p n u))
      exact he.symm.trans (integral_W_mul_log p m n)
    have hKL : Integrable (fun x => f x * (Real.log (f x) - Real.log (W p n x))) m := by
      exact (hEnt.sub hlog).congr (ae_of_all _ fun x => by dsimp; ring)
    have heq : (fun x => f x * Real.log (f x / W p n x)) =ᵐ[m]
        (fun x => f x * (Real.log (f x) - Real.log (W p n x))) := by
      filter_upwards [hsupport] with x hx
      by_cases hq : W p n x = 0
      · simp [hq, hx hq]
      by_cases hfx : f x = 0
      · simp [hfx]
      rw [Real.log_div hfx hq]
    have hKLexact : relativeEntropy m f (W p n) =
        (∫ x, f x * Real.log (f x) ∂m) - cylinderEntropy p n := by
      rw [relativeEntropy, integral_congr_ae heq]
      simp_rw [mul_sub]
      rw [integral_sub hEnt hlog, hlogint]
    have hδ : Summable (fun k => cylinderEntropy p (k + 1) - cylinderEntropy p k) :=
      h.of_nonneg_of_le (fun k => (cylinderEntropy_increment_bounds p k).1)
        (fun k => (cylinderEntropy_increment_bounds p k).2)
    have hsplit := hδ.sum_add_tsum_nat_add n
    rw [← cylinderEntropy_eq_sum] at hsplit
    have htail : relativeEntropy m f (W p n) =
        ∑' k, (cylinderEntropy p (n + k + 1) - cylinderEntropy p (n + k)) := by
      rw [hKLexact, hEntropy]
      have hs := hsplit
      rw [show (fun k => cylinderEntropy p (k + n + 1) - cylinderEntropy p (k + n)) =
          (fun k => cylinderEntropy p (n + k + 1) - cylinderEntropy p (n + k)) from
        funext fun k => by rw [Nat.add_comm k n]] at hs
      linarith
    have htaille : relativeEntropy m f (W p n) ≤ ∑' k, Information.information p (n + k) := by
      rw [htail]
      exact (hδ.comp_injective (fun a b hab => Nat.add_left_cancel hab)).tsum_le_tsum
        (fun k => (cylinderEntropy_increment_bounds p (n + k)).2)
        (h.comp_injective (fun a b hab => Nat.add_left_cancel hab))
    refine ⟨hKLexact, htaille, ?_⟩
    have hpinsker := Pinsker.integral_abs_sub_sq_le m hf (W_integrable p m n) hf0
      (ae_of_all _ fun x => density_nonneg p n _) hsupport hf1 (W_integral p m n) hKL
    rw [← integral_congr_ae heq] at hpinsker
    have hnonneg : 0 ≤ 2 * ∑' k, Information.information p (n + k) :=
      mul_nonneg (by norm_num) (tsum_nonneg fun k => Information.information_nonneg p (n + k))
    have hs := Real.sq_sqrt hnonneg
    have hnorm : 0 ≤ ∫ x, |f x - W p n x| ∂m := integral_nonneg fun x => abs_nonneg _
    have hs0 := Real.sqrt_nonneg (2 * ∑' k, Information.information p (n + k))
    change _ ≤ 2 * relativeEntropy m f (W p n) at hpinsker
    nlinarith

end Collatz.TiltedSyracuseLaws.Consumer
