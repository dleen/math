import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Instances.ZMod

open Set MeasureTheory Metric Topology TopologicalSpace
open scoped ENNReal

namespace Collatz.ShortcutPair

noncomputable section
local instance : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance : BorelSpace (PadicInt 2) := ⟨rfl⟩

noncomputable abbrev haar : Measure (PadicInt 2) :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts (PadicInt 2))

instance : IsProbabilityMeasure haar := by
  constructor
  exact Measure.addHaarMeasure_self

theorem haar_isAddHaarMeasure : Measure.IsAddHaarMeasure haar := inferInstance

theorem haar_univ : haar Set.univ = 1 := by simp [haar]

theorem haar_translate (x : PadicInt 2) (s : Set (PadicInt 2)) :
    haar ((fun y => x + y) ⁻¹' s) = haar s := by
  simp [haar]

lemma toZModPow_fiber_eq_closedBall (n : ℕ) (x : PadicInt 2) :
    (PadicInt.toZModPow n ⁻¹' ({PadicInt.toZModPow n x} : Set (ZMod (2 ^ n)))) =
      Metric.closedBall x ((2 : ℝ) ^ (-n : ℤ)) := by
  ext y
  rw [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
  change _ ↔ ‖y - x‖ ≤ (2 : ℝ) ^ (-n : ℤ)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) n).symm

lemma continuous_toZModPow (n : ℕ) :
    Continuous (PadicInt.toZModPow (p := 2) n) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt]
  intro s hs
  have hfx : PadicInt.toZModPow (p := 2) n x ∈ s := mem_of_mem_nhds hs
  change (PadicInt.toZModPow (p := 2) n ⁻¹' s) ∈ 𝓝 x
  have hball : Metric.closedBall x ((2 : ℝ) ^ (-n : ℤ)) ⊆
      (PadicInt.toZModPow (p := 2) n) ⁻¹' s := by
    rw [← toZModPow_fiber_eq_closedBall n x]
    intro y hy
    change PadicInt.toZModPow (p := 2) n y ∈
      ({PadicInt.toZModPow (p := 2) n x} : Set (ZMod (2 ^ n))) at hy
    have heq : PadicInt.toZModPow (p := 2) n y = PadicInt.toZModPow n x := by
      simpa only [Set.mem_singleton_iff] using hy
    change PadicInt.toZModPow (p := 2) n y ∈ s
    rw [heq]
    exact hfx
  exact Filter.mem_of_superset
    ((IsUltrametricDist.isOpen_closedBall (r := (2 : ℝ) ^ (-n : ℤ)) x
      (by norm_num)).mem_nhds
      (Metric.mem_closedBall_self
        (le_of_lt (zpow_pos (by norm_num) _)))) hball

lemma measurable_toZModPow_fiber (n : ℕ) (a : ZMod (2 ^ n)) :
    MeasurableSet ((PadicInt.toZModPow (p := 2) n) ⁻¹' ({a} : Set (ZMod (2 ^ n)))) := by
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) n) a
  subst a
  rw [toZModPow_fiber_eq_closedBall]
  exact isClosed_closedBall.measurableSet

theorem measure_iUnion_finset_eq_card_mul
    {ι : Type*} [Fintype ι] {s : ι → Set (PadicInt 2)}
    (hmeas : ∀ i, MeasurableSet (s i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hc : ∀ i, haar (s i) = c) :
    haar (⋃ i, s i) = Fintype.card ι * c := by
  rw [measure_iUnion₀]
  · simp [hc]
  · exact fun i j hij => (hdisj i j hij).aedisjoint
  · exact fun i => (hmeas i).nullMeasurableSet

def cylinder (n : ℕ) (a : ZMod (2 ^ n)) : Set (PadicInt 2) :=
  (PadicInt.toZModPow (p := 2) n) ⁻¹' {a}

lemma measurable_cylinder (n : ℕ) (a : ZMod (2 ^ n)) :
    MeasurableSet (cylinder n a) := measurable_toZModPow_fiber n a

theorem cylinders_disjoint (n : ℕ) {a b : ZMod (2 ^ n)} (hab : a ≠ b) :
    Disjoint (cylinder n a) (cylinder n b) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  exact hab (hxa.symm.trans hxb)

theorem cylinders_cover (n : ℕ) :
    (⋃ a : ZMod (2 ^ n), cylinder n a) = Set.univ := by
  ext x
  simp [cylinder]

/-- Translation invariance makes all residue fibers at one precision equally large. -/
theorem haar_cylinder_eq_zero (n : ℕ) (a : ZMod (2 ^ n)) :
    haar (cylinder n a) = haar (cylinder n 0) := by
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) n) a
  have heq : (fun y : PadicInt 2 => x + y) ⁻¹' cylinder n a = cylinder n 0 := by
    ext y
    simp [cylinder, map_add, hx]
  have h := haar_translate x (cylinder n a)
  rw [heq] at h
  exact h.symm

/-- Exact normalized Haar mass of every residue class, including precision zero. -/
theorem haar_cylinder (n : ℕ) (a : ZMod (2 ^ n)) :
    haar (cylinder n a) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hmass := measure_iUnion_finset_eq_card_mul
    (hmeas := measurable_cylinder n)
    (hdisj := fun i j hij => cylinders_disjoint n hij)
    (hc := haar_cylinder_eq_zero n)
  rw [cylinders_cover, haar_univ, ZMod.card] at hmass
  rw [haar_cylinder_eq_zero n a]
  apply ENNReal.eq_inv_of_mul_eq_one_left
  simpa [mul_comm] using hmass.symm

/-- Exact finite-union Haar mass; no independence assumption is involved. -/
theorem haar_cylinder_union (n : ℕ) (R : Finset (ZMod (2 ^ n))) :
    haar (⋃ a ∈ R, cylinder n a) = (R.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
  rw [measure_biUnion_finset]
  · simp [haar_cylinder, div_eq_mul_inv]
  · intro a _ b _ hab
    exact cylinders_disjoint n hab
  · intro a _
    exact measurable_cylinder n a

end
end Collatz.ShortcutPair
