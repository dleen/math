import Langlands.SyracuseMeasureBook.Cylinders
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # The Syracuse law as a Borel probability on the ternary integers

The geometric law is carried by positive gaps. Every sequence of gaps determines
one ternary integer by its compatible residues. Pushing the independent product
law along this continuous map gives exactly the fixed-clock cylinder series.
-/

namespace Langlands.SyracuseMeasureBook

open Filter Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

local instance : MeasurableSpace ℤ_[3] := borel _
local instance : BorelSpace ℤ_[3] := ⟨rfl⟩

def ternaryCylinder (m : ℕ) (x : ℤ_[3]) : Set ℤ_[3] :=
  {y | PadicInt.toZModPow m y = PadicInt.toZModPow m x}

theorem ternaryCylinder_eq_closedBall (m : ℕ) (x : ℤ_[3]) :
    ternaryCylinder m x = Metric.closedBall x ((3:ℝ)^(-(m:ℤ))) := by
  ext y
  change PadicInt.toZModPow m y = PadicInt.toZModPow m x ↔ dist y x ≤ _
  rw [dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow (y-x) m).trans (by
    rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero])).symm

private def firstGaps (m : ℕ) (a : ℕ → ℕ) : Fin m → ℕ := fun i => a i

private lemma tuple_residue {m : ℕ} (a : Fin m → ℕ) (x : ℤ_[3]) :
    wordCompat m (List.ofFn a) x ↔ x ∈ ternaryCylinder m (applySyracuseSim (List.ofFn a) 0) := by
  generalize hw : List.ofFn a = w
  have hl : w.length = m := by rw [← hw,List.length_ofFn]
  exact hl ▸ wordCompat_iff_residue w x 0

private lemma code_exists (a : ℕ → ℕ) : ∃ x : ℤ_[3], ∀ n, wordCompat n (List.ofFn (firstGaps n a)) x := by
  let w := fun n => List.ofFn (firstGaps n a)
  let C := fun n => {x : ℤ_[3] | wordCompat n (w n) x}
  have hcl (n : ℕ) : IsClosed (C n) := by
    have he : C n = ternaryCylinder n (applySyracuseSim (w n) 0) := Set.ext fun x => tuple_residue _ x
    rw [he,ternaryCylinder_eq_closedBall]; exact Metric.isClosed_closedBall
  have step n : w (n+1) = w n ++ [a n] := by
    dsimp [w]; rw [List.ofFn_succ',List.concat_eq_append]; rfl
  have len n : (w n).length = n := List.length_ofFn
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun n x hx => by
    change wordCompat (n+1) (w (n+1)) x at hx
    change wordCompat n (w n) x
    obtain ⟨y,hy⟩ := (wordCompat_iff_exists (w (n+1)) x).mp (by simpa only [len] using hx :
      wordCompat (w (n+1)).length (w (n+1)) x)
    have he : x = applySyracuseSim (w n) (phi (a n) y) := by simpa [step,applySyracuseSim,List.foldr_append] using hy
    simpa only [len] using (wordCompat_iff_exists _ _).mpr ⟨_,he⟩)
    (fun n => ⟨applySyracuseSim (w n) 0, show wordCompat n (w n) _ from by simpa only [len] using wordCompat_apply (w n) 0⟩) (hcl 0).isCompact hcl
  exact ⟨x,mem_iInter.mp hx⟩

noncomputable def gapCode (a : ℕ → ℕ) : ℤ_[3] := (code_exists a).choose

private theorem gapCode_mem (a : ℕ → ℕ) (m : ℕ) :
    gapCode a ∈ ternaryCylinder m (applySyracuseSim (List.ofFn (firstGaps m a)) 0) :=
  (tuple_residue _ _).mp ((code_exists a).choose_spec m)

theorem continuous_gapCode : Continuous gapCode := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt 3 hε
  have H : ∀ᶠ b in 𝓝 a, ∀ i : Fin m, b i = a i := eventually_all.mpr fun i =>
    (continuous_apply (i:ℕ)).continuousAt.preimage_mem_nhds ((isOpen_discrete ({a i}: Set ℕ)).mem_nhds (Set.mem_singleton _))
  filter_upwards [H] with b hb
  have he : firstGaps m b = firstGaps m a := funext hb
  have H₁ := gapCode_mem b m
  rw [he] at H₁
  have hxy : gapCode b ∈ ternaryCylinder m (gapCode a) := H₁.trans (gapCode_mem a m).symm
  exact ((ternaryCylinder_eq_closedBall m (gapCode a)) ▸ hxy).trans_lt hm

private noncomputable def gapPMF (r : ℝ) (hr : 0 < r) (hr' : r < 1) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (gapWeight r n),by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (gapWeight_nonneg hr hr') (gapWeight_sum hr hr').summable,
      (gapWeight_sum hr hr').tsum_eq, ENNReal.ofReal_one]⟩

private noncomputable def independentGaps (r : ℝ) (hr : 0 < r) (hr' : r < 1) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => (gapPMF r hr hr').toMeasure)

noncomputable def syracuseMeasure (r : ℝ) (hr : 0 < r) (hr' : r < 1) : Measure ℤ_[3] :=
  (independentGaps r hr hr').map gapCode

instance (r : ℝ) (hr : 0 < r) (hr' : r < 1) : IsProbabilityMeasure (syracuseMeasure r hr hr') := by
  have : IsProbabilityMeasure (independentGaps r hr hr') := by unfold independentGaps; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff continuous_gapCode.measurable.aemeasurable).mpr inferInstance

private lemma firstGaps_atom {r : ℝ} (hr : 0 < r) (hr' : r < 1) {m : ℕ} (a : Fin m → ℕ) :
    independentGaps r hr hr' (firstGaps m ⁻¹' {a}) = ENNReal.ofReal (tupleWeight r a) := by
  classical
  let t := fun j : ℕ => if hj : j<m then ({a ⟨j,hj⟩}: Set ℕ) else univ
  have he : firstGaps m ⁻¹' {a} = (Finset.range m : Set ℕ).pi t := by
    ext b
    change firstGaps m b = a ↔ ∀ i ∈ Finset.range m, b i ∈ t i
    constructor
    · intro h i hi
      simpa [firstGaps,t,Finset.mem_range.mp hi] using congrFun h ⟨i,Finset.mem_range.mp hi⟩
    · intro h
      funext i
      simpa [firstGaps,t,i.isLt] using h i.val (Finset.mem_range.mpr i.isLt)
  rw [he,independentGaps,Measure.infinitePi_pi _ (fun i hi => by simp [t,Finset.mem_range.mp hi])]
  rw [Finset.prod_range]
  simp only [t,Fin.is_lt,dif_pos]
  unfold tupleWeight
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gapWeight_nonneg hr hr' (a i))]
  exact Finset.prod_congr rfl fun i _ => (gapPMF r hr hr').toMeasure_apply_singleton (a i) (measurableSet_singleton _)

theorem syracuseMeasure_cylinder {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    syracuseMeasure r hr hr' (ternaryCylinder m x) = ENNReal.ofReal (cylMass r m x) := by
  classical
  let P := {a : Fin m → ℕ | wordCompat m (List.ofFn a) x}
  have he : gapCode ⁻¹' ternaryCylinder m x = firstGaps m ⁻¹' P := by
    ext a
    change PadicInt.toZModPow m (gapCode a) = PadicInt.toZModPow m x ↔ wordCompat m _ x
    rw [tuple_residue]
    change _ ↔ (PadicInt.toZModPow m) x = _
    have hc := gapCode_mem a m
    change (PadicInt.toZModPow m) (gapCode a) = _ at hc
    rw [← hc]; exact eq_comm
  rw [syracuseMeasure,Measure.map_apply continuous_gapCode.measurable (by rw [ternaryCylinder_eq_closedBall]; exact Metric.isClosed_closedBall.measurableSet),
    he,← tsum_measure_preimage_singleton (to_countable P) (fun a _ => (measurableSet_singleton a).preimage
      (Measurable.of_eval fun i => measurable_pi_apply i.val))]
  simp_rw [firstGaps_atom hr hr']
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a : P => tupleWeight_nonneg hr hr' a.val)
    ((tupleWeight_sum hr hr' m).summable.subtype (· ∈ P)),cylMass_eq_wordProb hr hr',tsum_subtype]
  congr 1

end

end Langlands.SyracuseMeasureBook
