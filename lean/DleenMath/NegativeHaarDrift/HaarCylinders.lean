import DleenMath.NegativeHaarDrift.HaarCompletion
import DleenMath.NegativeHaarDrift.Coding

/-! # Uniform independent itinerary digits and Haar-null polynomial states -/
namespace DleenMath.NegativeHaarDrift.Completion
open MeasureTheory Set PowerSeries
open scoped Classical PowerSeries.WithPiTopology ENNReal

/-- A branch-dependent measure-preserving map also preserves the joint law
when the branch coordinate is retained. -/
theorem measurePreserving_skew {R S : Type*} [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] [MeasurableSpace S]
    (ν : Measure R) [IsProbabilityMeasure ν] (μ : Measure S) [IsProbabilityMeasure μ]
    (F : R → S → S) (hF : ∀ r, MeasurePreserving (F r) μ μ) :
    MeasurePreserving (fun z : R × S => (z.1, F z.1 z.2)) (ν.prod μ) (ν.prod μ) := by
  have hmF : Measurable (fun z : R × S => F z.1 z.2) :=
    measurable_from_prod_countable_right (fun r => (hF r).measurable)
  have hm := measurable_fst.prodMk hmF
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.prod_apply hA]
  apply lintegral_congr
  intro r
  exact (hF r).measure_preimage (hA.preimage measurable_prodMk_left).nullMeasurableSet

variable {k : Type*} [Field k] [Fintype k]
    [TopologicalSpace k] [DiscreteTopology k]
    [MeasurableSpace k] [BorelSpace k]
    [MeasurableSpace (PowerSeries k)] [BorelSpace (PowerSeries k)]

theorem head_U_measurePreserving {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    MeasurePreserving (fun f : PowerSeries k => (head b f, U b p f))
      haar ((compactHaar (Fin b → k)).prod haar) := by
  have hskew := measurePreserving_skew (compactHaar (Fin b → k)) (haar (k := k))
    (branch b p) (branch_measurePreserving hb hp)
  have he : (fun f : PowerSeries k => (head b f, U b p f)) =
      (fun z : (Fin b → k) × PowerSeries k => (z.1, branch b p z.1 z.2)) ∘ splitHom b := by
    funext f
    simp only [Function.comp_def, splitHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [U_split]
  rw [he]
  exact hskew.comp (split_measurePreserving b)

theorem compactHaar_residue_singleton (b : ℕ) (r : Fin b → k) :
    compactHaar (Fin b → k) {r} = (Fintype.card k : ℝ≥0∞)⁻¹ ^ b := by
  let ν := compactHaar (Fin b → k)
  let c : ℝ≥0∞ := Fintype.card (Fin b → k)
  have hc0 : c ≠ 0 := by dsimp [c]; simp
  have hct : c ≠ ∞ := by dsimp [c]; simp
  have hsum : c * ν {0} = 1 := by
    have hh := sum_measure_singleton (μ := ν) (s := (Finset.univ : Finset (Fin b → k)))
    simp_rw [Measure.addHaar_singleton ν] at hh
    simpa [c] using hh
  calc
    _ = ν {0} := Measure.addHaar_singleton ν r
    _ = c⁻¹ * (c * ν {0}) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ = c⁻¹ := by rw [hsum, mul_one]
    _ = _ := by simp [c, ENNReal.inv_pow]

noncomputable def cylinder (b p N : ℕ) (w : ℕ → Fin b → k) : Set (PowerSeries k) :=
  {f | ∀ i < N, itinerary b p f i = w i}

theorem cylinder_closed (b p N : ℕ) (w : ℕ → Fin b → k) : IsClosed (cylinder b p N w) := by
  have he : cylinder b p N w = ⋂ i : ℕ, ⋂ _hi : i < N, {f : PowerSeries k | itinerary b p f i = w i} := by
    ext f
    simp [cylinder]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp (continuous_itinerary b p)) continuous_const

theorem cylinder_succ (b p N : ℕ) (w : ℕ → Fin b → k) :
    cylinder b p (N + 1) w = (fun f : PowerSeries k => (head b f, U b p f)) ⁻¹'
      ({w 0} ×ˢ cylinder b p N (fun i => w (i + 1))) := by
  ext f
  simp only [cylinder, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · intro h
    refine ⟨h 0 (by omega), ?_⟩
    intro i hi
    exact h (i + 1) (by omega)
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => exact h i (by omega)

/-- Every length-`N` full-residue cylinder has Haar mass `q^(-bN)`.
This is the independent-uniform itinerary law in Theorem `exact`. -/
theorem cylinder_measure {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (N : ℕ) (w : ℕ → Fin b → k) :
    haar (cylinder b p N w) = (Fintype.card k : ℝ≥0∞)⁻¹ ^ (b * N) := by
  induction N generalizing w with
  | zero => simp [cylinder]
  | succ N ih =>
    rw [cylinder_succ, (head_U_measurePreserving hb hp).measure_preimage
      ((measurableSet_singleton (w 0)).prod (cylinder_closed b p N _).measurableSet).nullMeasurableSet,
      Measure.prod_prod, compactHaar_residue_singleton, ih]
    rw [show b * (N + 1) = b + b * N by ring, pow_add]

/-- Haar measure has no atoms in the polynomial completion. -/
instance haar_nullSingleton : NullSingletonClass (haar (k := k)) := by
  have hXinj : Function.Injective (fun n : ℕ => (X : PowerSeries k) ^ n) := by
    intro n m he
    have hh := congrArg PowerSeries.order he
    simpa only [order_X_pow, Nat.cast_inj] using hh
  letI : Infinite (PowerSeries k) := Infinite.of_injective _ hXinj
  have hz : haar (k := k) {(0 : PowerSeries k)} = 0 := by
    by_contra h
    have he := (Set.infinite_univ : (Set.univ : Set (PowerSeries k)).Infinite).meas_eq_top
      ⟨_, h, fun f _ => (Measure.addHaar_singleton (haar (k := k)) f).ge⟩
    simpa using he
  constructor
  intro f
  rw [Measure.addHaar_singleton, hz]

/-- The polynomial ring is Haar null inside `k[[X]]`. -/
theorem polynomials_haar_null :
    haar (Set.range (fun f : Polynomial k => (f : PowerSeries k))) = 0 := by
  exact (Set.countable_range _).measure_zero haar

end DleenMath.NegativeHaarDrift.Completion
