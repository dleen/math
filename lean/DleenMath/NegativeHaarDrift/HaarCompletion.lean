import DleenMath.NegativeHaarDrift.Completion
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Normalized Haar preservation of the fixed-divisor map -/
namespace DleenMath.NegativeHaarDrift.Completion
open MeasureTheory Set
open scoped Classical PowerSeries.WithPiTopology ENNReal

/-- Haar measure on a compact group, normalized on the whole group. -/
noncomputable def compactHaar (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.addHaarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance compactHaar_isHaar (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] : (compactHaar G).IsAddHaarMeasure := by
  unfold compactHaar
  infer_instance

instance compactHaar_isProbability (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] : IsProbabilityMeasure (compactHaar G) where
  measure_univ := by
    exact Measure.addHaarMeasure_self

/-- A finite mixture of measure-preserving branches, with an independent
probability-distributed branch coordinate, is measure preserving. -/
theorem measurePreserving_branches {R S : Type*} [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] [MeasurableSpace S]
    (ν : Measure R) [IsProbabilityMeasure ν] (μ : Measure S) [IsProbabilityMeasure μ]
    (F : R → S → S) (hF : ∀ r, MeasurePreserving (F r) μ μ) :
    MeasurePreserving (fun z : R × S => F z.1 z.2) (ν.prod μ) μ := by
  have hm : Measurable (fun z : R × S => F z.1 z.2) :=
    measurable_from_prod_countable_right (fun r => (hF r).measurable)
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA)]
  have he : (fun r : R => μ (Prod.mk r ⁻¹' ((fun z : R × S => F z.1 z.2) ⁻¹' A))) =
      fun _ => μ A := by
    funext r
    exact (hF r).measure_preimage hA.nullMeasurableSet
  rw [he]
  simp

variable {k : Type*} [Field k] [Fintype k]
    [TopologicalSpace k] [DiscreteTopology k]
    [MeasurableSpace k] [BorelSpace k]
    [MeasurableSpace (PowerSeries k)] [BorelSpace (PowerSeries k)]

/-- The normalized Haar measure on the formal power-series completion. -/
noncomputable def haar : Measure (PowerSeries k) := compactHaar (PowerSeries k)

instance haar_isHaar : (haar (k := k)).IsAddHaarMeasure := by unfold haar; infer_instance
instance haar_isProbability : IsProbabilityMeasure (haar (k := k)) := by unfold haar; infer_instance

theorem split_measurePreserving (b : ℕ) :
    MeasurePreserving (splitHom (k := k) b) haar ((compactHaar (Fin b → k)).prod haar) := by
  exact (splitHom (k := k) b).measurePreserving (continuous_split b) (split_surjective b) (by simp)

theorem branch_measurePreserving {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (r : Fin b → k) :
    MeasurePreserving (branch b p r : PowerSeries k → PowerSeries k) haar haar := by
  let F : PowerSeries k →+ PowerSeries k :=
    { toFun := fun g => multiplier b p r * g
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hsurj : Function.Surjective F := by
    intro g
    obtain ⟨f, hf⟩ := (branch_bijective hb hp r).surjective (g + tail b (multiplier b p r * low r))
    exact ⟨f, add_right_cancel hf⟩
  have hlin : MeasurePreserving F haar haar :=
    F.measurePreserving (continuous_const.mul continuous_id) hsurj rfl
  have htr := measurePreserving_add_left (haar (k := k)) (tail b (multiplier b p r * low r))
  change MeasurePreserving (fun g => multiplier b p r * g + tail b (multiplier b p r * low r)) haar haar
  simpa only [Function.comp_def, F, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_comm] using htr.comp hlin


/-- Multiplication by an arbitrary unit, followed by translation, preserves
normalized Haar measure on the completion. -/
theorem unit_affine_measurePreserving (u : (PowerSeries k)ˣ) (c : PowerSeries k) :
    MeasurePreserving (fun f : PowerSeries k => (u : PowerSeries k) * f + c) haar haar := by
  let F : PowerSeries k →+ PowerSeries k :=
    { toFun := fun f => (u : PowerSeries k) * f
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hs : Function.Surjective F := by
    intro f
    exact ⟨(↑(u⁻¹) : PowerSeries k) * f, u.mul_inv_cancel_left f⟩
  have hlin : MeasurePreserving F haar haar :=
    F.measurePreserving (continuous_const.mul continuous_id) hs rfl
  have htr := measurePreserving_add_left (haar (k := k)) c
  simpa only [Function.comp_def, F, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_comm] using htr.comp hlin

/-- The general fixed-divisor Haar claim from the introduction, in the
residue/tail coordinate `f=r+X^b g`. It covers arbitrary unit multipliers
and arbitrary affine adjustments on the finitely many residue branches. -/
theorem fixed_divisor_measurePreserving (b : ℕ)
    (m : (Fin b → k) → (PowerSeries k)ˣ) (c : (Fin b → k) → PowerSeries k) :
    MeasurePreserving (fun f : PowerSeries k => (m (head b f) : PowerSeries k) * tail b f + c (head b f)) haar haar := by
  have hbranches := measurePreserving_branches (compactHaar (Fin b → k)) (haar (k := k))
    (fun r g => (m r : PowerSeries k) * g + c r) (fun r => unit_affine_measurePreserving (m r) (c r))
  exact hbranches.comp (split_measurePreserving b)

/-- Theorem `exact`, normalized Haar preservation on `k[[X]]`. The proof
uses actual normalized Haar measures and the actual completed map. -/
theorem U_measurePreserving {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    MeasurePreserving (U (k := k) b p) haar haar := by
  have hbranches := measurePreserving_branches (compactHaar (Fin b → k)) (haar (k := k))
    (branch b p) (branch_measurePreserving hb hp)
  have he : U (k := k) b p = (fun z : (Fin b → k) × PowerSeries k => branch b p z.1 z.2) ∘ splitHom b := by
    funext f
    exact U_split b p f
  rw [he]
  exact hbranches.comp (split_measurePreserving b)

end DleenMath.NegativeHaarDrift.Completion
