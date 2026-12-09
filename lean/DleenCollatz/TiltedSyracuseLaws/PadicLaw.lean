import DleenCollatz.TiltedSyracuseLaws.InfiniteLaw
import Mathlib.NumberTheory.Padics.ProperSpace

/-! # Realization of the projective law on the 3-adic integers -/
noncomputable section
open Classical Set MeasureTheory Metric Topology TopologicalSpace
namespace Collatz.TiltedSyracuseLaws.PadicLaw
open Arithmetic CylinderLaw InfiniteLaw

instance padicMeasurableSpace : MeasurableSpace (PadicInt 3) := borel _
instance padicBorelSpace : BorelSpace (PadicInt 3) := ⟨rfl⟩

lemma toZModPow_fiber_eq_closedBall (n : ℕ) (x : PadicInt 3) :
    (PadicInt.toZModPow n ⁻¹' ({PadicInt.toZModPow n x} : Set (ZMod (3 ^ n)))) =
      Metric.closedBall x ((3 : ℝ) ^ (-n : ℤ)) := by
  ext y
  rw [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
  change _ ↔ ‖y - x‖ ≤ (3 : ℝ) ^ (-n : ℤ)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) n).symm

lemma continuous_toZModPow (n : ℕ) :
    Continuous (PadicInt.toZModPow (p := 3) n) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt]
  intro s hs
  have hfx : PadicInt.toZModPow (p := 3) n x ∈ s := mem_of_mem_nhds hs
  change (PadicInt.toZModPow (p := 3) n ⁻¹' s) ∈ 𝓝 x
  have hball : Metric.closedBall x ((3 : ℝ) ^ (-n : ℤ)) ⊆
      (PadicInt.toZModPow (p := 3) n) ⁻¹' s := by
    rw [← toZModPow_fiber_eq_closedBall n x]
    intro y hy
    change PadicInt.toZModPow (p := 3) n y ∈
      ({PadicInt.toZModPow (p := 3) n x} : Set (ZMod (3 ^ n))) at hy
    have heq : PadicInt.toZModPow (p := 3) n y = PadicInt.toZModPow n x := by
      simpa only [Set.mem_singleton_iff] using hy
    change PadicInt.toZModPow (p := 3) n y ∈ s
    rw [heq]
    exact hfx
  exact Filter.mem_of_superset
    ((IsUltrametricDist.isOpen_closedBall (r := (3 : ℝ) ^ (-n : ℤ)) x
      (by norm_num)).mem_nhds
      (Metric.mem_closedBall_self
        (le_of_lt (zpow_pos (by norm_num) _)))) hball

/-- Simultaneous reduction to all finite ternary conductors. -/
def encode (x : PadicInt 3) (n : ℕ) : Residue n := PadicInt.toZModPow n x

theorem encode_continuous : Continuous encode :=
  continuous_pi fun n => continuous_toZModPow n

theorem encode_injective : Function.Injective encode := by
  intro x y h
  exact PadicInt.ext_of_toZModPow.mp (congrFun h)

theorem encode_measurableEmbedding : MeasurableEmbedding encode :=
  (encode_continuous.isClosedEmbedding encode_injective).measurableEmbedding

theorem compatible_mem_range {x : ∀ n, Residue n} (hx : Compatible x) : x ∈ range encode := by
  let f : ℕ → ℤ := fun n => (x n).val
  have hf : ∀ n, (3 : ℤ) ^ n ∣ f (n + 1) - f n := by
    intro n
    change ((3 ^ n : ℕ) : ℤ) ∣ f (n + 1) - f n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [f, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
    simpa only [reduceResidue_val] using hx n
  refine ⟨PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 3 hf), ?_⟩
  funext n
  simpa [encode, f] using PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 3 hf n

/-- Measurable inverse on the compatible paths; its values off that null set are immaterial. -/
def realize : (∀ n, Residue n) → PadicInt 3 := encode_measurableEmbedding.invFun

theorem realize_measurable : Measurable realize := encode_measurableEmbedding.measurable_invFun

theorem encode_realize {x : ∀ n, Residue n} (hx : Compatible x) : encode (realize x) = x := by
  obtain ⟨y, rfl⟩ := compatible_mem_range hx
  exact congrArg encode (encode_measurableEmbedding.leftInverse_invFun y)

/-- The infinite tilted Syracuse probability measure, for an arbitrary positive-gap law. -/
def law (p : PMF ℕ+) : Measure (PadicInt 3) := (pathLaw p).map realize

instance law_probability (p : PMF ℕ+) : IsProbabilityMeasure (law p) :=
  by unfold law; infer_instance

/-- The infinite measure has exactly the actual Syracuse cylinder marginals. -/
theorem law_marginal (p : PMF ℕ+) (n : ℕ) :
    (law p).map (PadicInt.toZModPow n) = (CylinderLaw.law p n).toMeasure := by
  rw [law, Measure.map_map (continuous_toZModPow n).measurable realize_measurable]
  have he : (fun x => PadicInt.toZModPow n (realize x)) =ᵐ[pathLaw p] (fun x => x n) := by
    filter_upwards [pathLaw_compatible p] with x hx
    exact congrFun (encode_realize hx) n
  exact (Measure.map_congr he).trans (pathLaw_marginal p n)

/-- Finite joint observations are determined by their largest conductor. -/
theorem restrict_encode (J : Finset ℕ) :
    J.restrict ∘ encode = observe J ∘ (PadicInt.toZModPow (J.sup id)) := by
  funext x j
  exact (congrArg (fun f : PadicInt 3 →+* Residue j => f x)
    (PadicInt.zmod_cast_comp_toZModPow j (J.sup id)
      (Finset.le_sup (f := id) j.property))).symm

/-- Uniqueness of the Borel measure with the actual Syracuse cylinder marginals. -/
theorem eq_law_of_marginals (p : PMF ℕ+) (μ : Measure (PadicInt 3))
    (hμ : ∀ n, μ.map (PadicInt.toZModPow n) = (CylinderLaw.law p n).toMeasure) :
    μ = law p := by
  have hproj : IsProjectiveLimit (μ.map encode) (fun J => (finiteLaw p J).toMeasure) := by
    intro J
    rw [Measure.map_map (by fun_prop) encode_continuous.measurable, restrict_encode,
      ← Measure.map_map (by fun_prop) (continuous_toZModPow _).measurable, hμ]
    exact PMF.toMeasure_map (observe J) _ (by fun_prop)
  have he := hproj.unique (pathLaw_projective p)
  have hi : realize ∘ encode = id := funext encode_measurableEmbedding.leftInverse_invFun
  rw [law, ← he, Measure.map_map realize_measurable encode_continuous.measurable, hi,
    Measure.map_id]

end Collatz.TiltedSyracuseLaws.PadicLaw
