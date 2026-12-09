import Collatz.N04WalkTail

/-!
# Physical-clock tail transfer, including the small-walk payment

`K` is the positive-level direction count and `R` includes departure and
positive-level holdings, excluding zero-level coasts. The clock limit and
small-K moment bound remain explicit source premises. The probability
covering, Markov payment, and parameter-limit passage are proved here.
-/

namespace Collatz.N04ExcursionTail

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

def clockError (K R : Ω → ℝ) (q L : ℝ) : Set Ω :=
  {ω | L < K ω ∧ q * (K ω + 1) < |R ω - 2 * (K ω + 1)|}

def smallClock (K R : Ω → ℝ) (L : ℝ) (ω : Ω) : ℝ :=
  if K ω ≤ L then R ω else 0

omit [MeasurableSpace Ω] in
/-- The upper covering retains long K, its clock error, and small K as
three separate events. -/
theorem upper_cover (K R : Ω → ℝ) {q L t : ℝ} (hq : 0 < 2 + q) :
    {ω | t < R ω} ⊆
      {ω | t / (2 + q) < K ω + 1} ∪
        (clockError K R q L ∪ {ω | t < R ω ∧ K ω ≤ L}) := by
  intro ω hR
  change t < R ω at hR
  by_cases hK : K ω ≤ L
  · exact Or.inr (Or.inr ⟨hR, hK⟩)
  by_cases hE : q * (K ω + 1) < |R ω - 2 * (K ω + 1)|
  · exact Or.inr (Or.inl ⟨lt_of_not_ge hK, hE⟩)
  apply Or.inl
  show t / (2 + q) < K ω + 1
  rw [div_lt_iff₀ hq]
  have h := (abs_le.1 (le_of_not_gt hE)).2
  linarith

omit [MeasurableSpace Ω] in
/-- The lower comparison subtracts only the long-K clock error. The
deadline side condition guarantees that the compared walk is long. -/
theorem lower_cover (K R : Ω → ℝ) {q L t : ℝ}
    (hq : 0 < 2 - q) (hdeadline : L + 1 ≤ t / (2 - q)) :
    {ω | t / (2 - q) < K ω + 1} ⊆
      {ω | t < R ω} ∪ clockError K R q L := by
  intro ω hK
  change t / (2 - q) < K ω + 1 at hK
  by_cases hE : q * (K ω + 1) < |R ω - 2 * (K ω + 1)|
  · exact Or.inr ⟨by linarith, hE⟩
  apply Or.inl
  change t < R ω
  have h := (abs_le.1 (le_of_not_gt hE)).1
  have ht := (div_lt_iff₀ hq).1 hK
  nlinarith

theorem probability_squeeze (μ : Measure Ω) [IsFiniteMeasure μ]
    (K R : Ω → ℝ) {q L t : ℝ}
    (hplus : 0 < 2 + q) (hminus : 0 < 2 - q)
    (hdeadline : L + 1 ≤ t / (2 - q)) :
    μ.real {ω | t / (2 - q) < K ω + 1} - μ.real (clockError K R q L) ≤
      μ.real {ω | t < R ω} ∧
    μ.real {ω | t < R ω} ≤
      μ.real {ω | t / (2 + q) < K ω + 1} +
        μ.real (clockError K R q L) + μ.real {ω | t < R ω ∧ K ω ≤ L} := by
  constructor
  · have h := (measureReal_mono (μ := μ)
      (lower_cover K R hminus hdeadline)).trans
      (measureReal_union_le (μ := μ) _ _)
    linarith
  · have h := (measureReal_mono (μ := μ)
      (upper_cover K R (L := L) (t := t) hplus)).trans
      (measureReal_union_le (μ := μ) _ _)
    have hrest := measureReal_union_le (μ := μ) (clockError K R q L)
      {ω | t < R ω ∧ K ω ≤ L}
    linarith

/-- No holding is conditioned on the future event `K ≤ L`: Markov is
applied to the already bounded complete clock reward. -/
theorem small_clock_markov (μ : Measure Ω) [IsFiniteMeasure μ]
    (K R : Ω → ℝ) (hR : ∀ ω, 0 ≤ R ω) {t L B : ℝ} (ht : 0 < t)
    (hint : Integrable (smallClock K R L) μ)
    (hmoment : ∫ ω, smallClock K R L ω ∂μ ≤ B * Real.sqrt L) :
    t * μ.real {ω | t < R ω ∧ K ω ≤ L} ≤ B * Real.sqrt L := by
  have hnonneg : 0 ≤ᵐ[μ] smallClock K R L := by
    exact ae_of_all _ (fun ω => by
      dsimp [smallClock]
      split_ifs
      · exact hR ω
      · exact le_rfl)
  have hmark := mul_meas_ge_le_integral_of_nonneg hnonneg hint t
  have hsub : {ω | t < R ω ∧ K ω ≤ L} ⊆ {ω | t ≤ smallClock K R L ω} := by
    intro ω hω
    simpa [smallClock, hω.2] using hω.1.le
  exact ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) ht.le).trans hmark).trans
    hmoment

/-- Exact square-root payment at the moving small-K cutoff. -/
theorem small_clock_scaled (μ : Measure Ω) [IsFiniteMeasure μ]
    (K R : Ω → ℝ) (hR : ∀ ω, 0 ≤ R ω) {t η B : ℝ}
    (ht : 0 < t) (hη : 0 ≤ η)
    (hint : Integrable (smallClock K R (η * t)) μ)
    (hmoment : ∫ ω, smallClock K R (η * t) ω ∂μ ≤ B * Real.sqrt (η * t)) :
    Real.sqrt t * μ.real {ω | t < R ω ∧ K ω ≤ η * t} ≤ B * Real.sqrt η := by
  have h := small_clock_markov μ K R hR ht hint hmoment
  rw [Real.sqrt_mul hη] at h
  have hs := Real.sqrt_pos.2 ht
  have ht' := Real.sq_sqrt ht.le
  have h2 : Real.sqrt t * (Real.sqrt t *
      μ.real {ω | t < R ω ∧ K ω ≤ η * t}) ≤
      Real.sqrt t * (B * Real.sqrt η) := by
    calc
      Real.sqrt t * (Real.sqrt t *
          μ.real {ω | t < R ω ∧ K ω ≤ η * t}) =
          t * μ.real {ω | t < R ω ∧ K ω ≤ η * t} := by
            calc
              _ = (Real.sqrt t) ^ 2 * μ.real {ω | t < R ω ∧ K ω ≤ η * t} := by ring
              _ = _ := by rw [ht']
      _ ≤ B * (Real.sqrt η * Real.sqrt t) := h
      _ = Real.sqrt t * (B * Real.sqrt η) := by ring
  exact (mul_le_mul_iff_right₀ hs).mp h2

/-- A complete tail limit from the exact probability squeeze. Lower and
upper walk scales approach two; the error and small-K payments are explicit.
The source adapters for these premises are separate obligations. -/
theorem excursion_tail_limit (μ : Measure Ω) [IsFiniteMeasure μ]
    (K R : Ω → ℝ) (q η : ℕ → ℝ) (B c : ℝ)
    (hplus : ∀ m, 0 < 2 + q m) (hminus : ∀ m, 0 < 2 - q m)
    (hdeadline : ∀ m, ∀ᶠ t : ℝ in atTop, η m * t + 1 ≤ t / (2 - q m))
    (hwalk : Tendsto (fun t => Real.sqrt t * μ.real {ω | t < K ω + 1})
      atTop (𝓝 c))
    (herror : ∀ m, Tendsto (fun t => Real.sqrt t *
      μ.real (clockError K R (q m) (η m * t))) atTop (𝓝 0))
    (hsmall : ∀ m, ∀ᶠ t : ℝ in atTop,
      Real.sqrt t * μ.real {ω | t < R ω ∧ K ω ≤ η m * t} ≤ B * Real.sqrt (η m))
    (hq : Tendsto q atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun t => Real.sqrt t * μ.real {ω | t < R ω}) atTop
      (𝓝 (Real.sqrt 2 * c)) := by
  let lower : ℕ → ℝ → ℝ := fun m t =>
    Real.sqrt t * μ.real {ω | t / (2 - q m) < K ω + 1} -
      Real.sqrt t * μ.real (clockError K R (q m) (η m * t))
  let upper : ℕ → ℝ → ℝ := fun m t =>
    Real.sqrt t * μ.real {ω | t / (2 + q m) < K ω + 1} +
      Real.sqrt t * μ.real (clockError K R (q m) (η m * t)) + B * Real.sqrt (η m)
  apply N04WalkTail.tendsto_of_parameter_squeezes _ lower upper
    (fun m => Real.sqrt (2 - q m) * c)
    (fun m => Real.sqrt (2 + q m) * c + B * Real.sqrt (η m)) (Real.sqrt 2 * c)
  · intro m
    simpa [lower] using
      (N04WalkTail.scaled_tail_limit _ c hwalk (hminus m)).sub (herror m)
  · intro m
    simpa [upper] using ((N04WalkTail.scaled_tail_limit _ c hwalk (hplus m)).add
      (herror m)).add_const (B * Real.sqrt (η m))
  · simpa using (((tendsto_const_nhds.sub hq).sqrt).mul_const c)
  · simpa using ((((tendsto_const_nhds.add hq).sqrt).mul_const c).add
      (hη.sqrt.const_mul B))
  · intro m
    filter_upwards [hdeadline m] with t ht
    have h := (probability_squeeze μ K R (hplus m) (hminus m) ht).1
    have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)
    simpa [lower, mul_sub] using hh
  · intro m
    filter_upwards [hdeadline m, hsmall m] with t ht hs
    have h := (probability_squeeze μ K R (hplus m) (hminus m) ht).2
    have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)
    dsimp [upper]
    nlinarith

end
end Collatz.N04ExcursionTail
