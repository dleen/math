import DleenCollatz.TiltedSyracuseLaws.Martingale

/-! # Finite entropy of the density furnished by summable information -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Collatz.TiltedSyracuseLaws.DensityEntropy
open Arithmetic CylinderLaw PadicLaw HaarDensity EntropyConsumer DensityMartingale

private def shiftedEntropy (x : ℝ) : ℝ := x * Real.log x + 1

private theorem shiftedEntropy_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shiftedEntropy x := by
  have h := entropy_term_lower hx (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) = 0 → x = 0)
  simp only [Real.log_one, sub_zero] at h
  unfold shiftedEntropy
  linarith

/-- Fatou and conditional Jensen identify the limiting entropy exactly. -/
theorem entropy_eq_limit (p : PMF ℕ+) (m : Measure (PadicInt 3))
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    (h : Summable (Information.information p)) {f : PadicInt 3 → ℝ}
    (hf : Integrable f m) (hf0 : ∀ᵐ x ∂m, 0 ≤ f x)
    (hae : ∀ᵐ x ∂m, Tendsto (fun n => W p n x) atTop (𝓝 (f x)))
    (hcond : ∀ n, W p n =ᵐ[m] m[f | cylinders n]) :
    Integrable (fun x => f x * Real.log (f x)) m ∧
      (∫ x, f x * Real.log (f x) ∂m) =
        ∑' k, (cylinderEntropy p (k + 1) - cylinderEntropy p k) := by
  let δ : ℕ → ℝ := fun k => cylinderEntropy p (k + 1) - cylinderEntropy p k
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => (cylinderEntropy_increment_bounds p k).1
  have hδ : Summable δ := h.of_nonneg_of_le hδ0 (fun k => (cylinderEntropy_increment_bounds p k).2)
  let D : ℝ := ∑' k, δ k
  have hD : 0 ≤ D := tsum_nonneg hδ0
  have hK (n) : cylinderEntropy p n ≤ D := by
    rw [cylinderEntropy_eq_sum]
    exact hδ.sum_le_tsum _ (fun k _ => hδ0 k)
  have hcont : Continuous shiftedEntropy := Real.continuous_mul_log.add continuous_const
  have hgm (n) : AEStronglyMeasurable (fun x => shiftedEntropy (W p n x)) m :=
    (hcont.comp (W_continuous p n)).aestronglyMeasurable
  have hgi (n) : Integrable (fun x => shiftedEntropy (W p n x)) m :=
    (hcont.comp (W_continuous p n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgn (n) (x) : 0 ≤ shiftedEntropy (W p n x) := shiftedEntropy_nonneg (density_nonneg p n _)
  have hgint (n) : (∫ x, shiftedEntropy (W p n x) ∂m) = cylinderEntropy p n + 1 := by
    unfold shiftedEntropy
    rw [integral_add _ (integrable_const 1), integral_W_mul_log]
    · simp
    · exact (Real.continuous_mul_log.comp (W_continuous p n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hgnorm (n) : eLpNorm (fun x => shiftedEntropy (W p n x)) 1 m =
      ENNReal.ofReal (cylinderEntropy p n + 1) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hgm n)]
    simp_rw [Real.eNorm_of_nonneg (hgn n _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi n) (ae_of_all _ (hgn n)), hgint]
  have hfm : AEStronglyMeasurable (fun x => shiftedEntropy (f x)) m :=
    hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hfn : ∀ᵐ x ∂m, 0 ≤ shiftedEntropy (f x) := hf0.mono fun x hx => shiftedEntropy_nonneg hx
  have hnorm : eLpNorm (fun x => shiftedEntropy (f x)) 1 m ≤ ENNReal.ofReal (D + 1) := by
    apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ))
      (Eventually.of_forall fun n => (hgnorm n).trans_le (ENNReal.ofReal_le_ofReal (by linarith [hK n])))
      hgm hfm
    filter_upwards [hae] with x hx
    exact (hcont.tendsto _).comp hx
  have hfi : Integrable (fun x => shiftedEntropy (f x)) m :=
    memLp_one_iff_integrable.mp (hnorm.trans_lt ENNReal.ofReal_lt_top)
  have he : Integrable (fun x => f x * Real.log (f x)) m := by
    exact (hfi.sub (integrable_const 1)).congr (ae_of_all _ fun x => by
      dsimp [shiftedEntropy]
      ring)
  have hupper : (∫ x, f x * Real.log (f x) ∂m) ≤ D := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfm] at hnorm
    have heq : (∫⁻ x, ‖shiftedEntropy (f x)‖ₑ ∂m) =
        ENNReal.ofReal (∫ x, shiftedEntropy (f x) ∂m) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfi hfn]
      exact lintegral_congr_ae (hfn.mono fun x hx => Real.eNorm_of_nonneg hx)
    rw [heq] at hnorm
    have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hfn),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ D + 1)] at hi
    dsimp [shiftedEntropy] at hi
    rw [integral_add he (integrable_const 1)] at hi
    simpa using hi
  refine ⟨he, le_antisymm hupper ?_⟩
  apply le_of_tendsto (cylinderEntropy_converges p h)
  apply Eventually.of_forall
  intro n
  have hj := Real.convexOn_mul_log.map_condExp_le (cylinders.le n)
    (Real.continuous_mul_log.lowerSemicontinuous.lowerSemicontinuousOn _)
    hf0 isClosed_Ici hf he
  have hi := integral_mono_ae
    ((Real.continuous_mul_log.comp (W_continuous p n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) integrable_condExp
    (by filter_upwards [hcond n, hj] with x hx hjx; simpa [hx] using hjx)
  simp only [Function.comp_apply] at hi
  rwa [integral_W_mul_log, integral_condExp (cylinders.le n)] at hi

/-- The density has finite relative entropy, and its entropy is the limit of
the finite cylinder entropies. This is the qualitative entropy conclusion of
`lem:consumer`(b). -/
theorem finiteEntropyDensity (p : PMF ℕ+) (m : Measure (PadicInt 3))
    [m.IsAddHaarMeasure] [IsProbabilityMeasure m] (h : Summable (Information.information p)) :
    ∃ f : PadicInt 3 → ℝ, Integrable f m ∧ (∀ᵐ x ∂m, 0 ≤ f x) ∧
      PadicLaw.law p = m.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      Integrable (fun x => f x * Real.log (f x)) m ∧
      Tendsto (cylinderEntropy p) atTop (𝓝 (∫ x, f x * Real.log (f x) ∂m)) := by
  obtain ⟨f, hf, hf0, hident, hL1, hae⟩ := exists_density_of_summable_information p m h
  have hcond := (W_martingale p m).eq_condExp_of_tendsto_eLpNorm hf hL1
  obtain ⟨he, hval⟩ := entropy_eq_limit p m h hf hf0 hae hcond
  exact ⟨f, hf, hf0, hident, he, hval ▸ cylinderEntropy_converges p h⟩

end Collatz.TiltedSyracuseLaws.DensityEntropy
