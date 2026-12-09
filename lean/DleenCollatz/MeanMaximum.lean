import Mathlib
import Collatz.Terras.Parity.Residue

/-!
# Mean relative maxima of Collatz trajectories

Finite expectations below are literal weighted sums. A finite filtration is
represented by its equivalence relations (the atoms of the sigma algebras).
This avoids all almost-everywhere qualifications on zero-mass atoms.

The main endpoints are `FiniteMartingale.finite_reverse_LlogL`,
`finite_relative_maxima_shortcut`, `finite_relative_maxima_ordinary`,
`growing_horizons_shortcut`, `growing_horizons_ordinary`,
`allTime_logarithmic_lower_bound`, and `jarvis_mean_diverges`.
The explicit schedule is verified in `logarithmicHorizon_length` and
`logarithmicHorizon_small`.

Theorem 2 is collected in `theorem_two` and proved in `shortcutMean_exact_asymptotic`,
`matchedMean_exact_asymptotic`, and `ordinaryMean_exact_asymptotic`.
`spitzer_coefficient_identity`, `spitzer_formal_identity`, and
`spitzer_normalized_generating` give finite, formal exponential, and real
normalized versions of Spitzer's identity. The proof identifies the record
slope with the ballot constant and bounds the nominal linear error uniformly.

The literal-clock proof uses finite tilted-clock variance and Chebyshev bounds
to compare filtered record sums at horizons `(4/7 ± ε) t`. Thus the factor `8/7`
needs no infinite-path strong-law or integrability assumption. Exact parity
blocks and nonnegative affine remainders transfer all three results to integer
starts. The strict decimal enclosure is established by integer and rational
certificates checked by the kernel.

The older `FirstHitRecord*` modules concern a different geometric-valuation
record law. The older `Ballot*` modules count the relevant admissible Boolean
language, and `BinomialCountMoments` proves fair count-class moments; none
supplies the Spitzer identity or this paper's mean-maximum conclusions.
-/

namespace Collatz.MeanMaximum

open Finset Function Filter
open scoped BigOperators Topology ENNReal

noncomputable section

def d : ℝ := 3 / 4 * Real.log 3 - Real.log 2
def gamma : ℝ := d / (3 * Real.log (3 / 2))
def kappa : ℝ := 2 * gamma / Real.log 2
def reverseConstant (r : ℝ) : ℝ := r * Real.log r / (r - 1)

lemma d_pos : 0 < d := by
  have h : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  dsimp [d]
  linarith

lemma gamma_pos : 0 < gamma :=
  div_pos d_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

lemma kappa_pos : 0 < kappa :=
  div_pos (mul_pos (by norm_num) gamma_pos) (Real.log_pos (by norm_num))

lemma reverseConstant_pos {r : ℝ} (hr : 1 < r) : 0 < reverseConstant r :=
  div_pos (mul_pos (by linarith) (Real.log_pos hr)) (by linarith)

/-- The scalar chord inequality used to pay for a record. -/
theorem mul_log_le_record_cost {r u : ℝ} (hr : 1 < r) (hu : 1 ≤ u) (hur : u ≤ r) :
    u * Real.log u ≤ reverseConstant r * (u - 1) := by
  rcases eq_or_lt_of_le hu with h | h
  · simp [← h]
  rcases eq_or_lt_of_le hur with h' | h'
  · rw [h']
    dsimp [reverseConstant]
    rw [div_mul_cancel₀ _ (by linarith : r - 1 ≠ 0)]
  have hc := Real.convexOn_mul_log.secant_mono_aux1
    (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (show r ∈ Set.Ici (0 : ℝ) by change 0 ≤ r; linarith) h h'
  simp only [Real.log_one, mul_zero, zero_add] at hc
  dsimp [reverseConstant]
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < r - 1 by linarith)]
  convert hc using 1 <;> ring

def expectation {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * f ω

lemma expectation_add {Ω : Type*} [Fintype Ω] (p f g : Ω → ℝ) :
    expectation p (fun ω => f ω + g ω) = expectation p f + expectation p g := by
  simp [expectation, mul_add, sum_add_distrib]

lemma expectation_sub {Ω : Type*} [Fintype Ω] (p f g : Ω → ℝ) :
    expectation p (fun ω => f ω - g ω) = expectation p f - expectation p g := by
  simp [expectation, mul_sub, sum_sub_distrib]

lemma expectation_const_mul {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) (c : ℝ) :
    expectation p (fun ω => c * f ω) = c * expectation p f := by
  simp [expectation, mul_left_comm, ← mul_sum]

lemma expectation_mono {Ω : Type*} [Fintype Ω] {p f g : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (h : ∀ ω, f ω ≤ g ω) :
    expectation p f ≤ expectation p g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hp ω)

/-- The running maximum includes time zero. -/
def runningMax (Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => Z 0
  | j + 1 => max (runningMax Z j) (Z (j + 1))

lemma le_runningMax (Z : ℕ → ℝ) (j : ℕ) : Z j ≤ runningMax Z j := by
  cases j with
  | zero => rfl
  | succ j => exact le_max_right _ _

lemma runningMax_mono (Z : ℕ → ℝ) : Monotone (runningMax Z) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

lemma runningMax_congr {Z W : ℕ → ℝ} {j : ℕ} (h : ∀ i ≤ j, Z i = W i) :
    runningMax Z j = runningMax W j := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    simp only [runningMax]
    rw [ih (fun i hi => h i (by omega)), h (j + 1) le_rfl]

lemma runningMax_pos {Z : ℕ → ℝ} (h : 0 < Z 0) (j : ℕ) : 0 < runningMax Z j :=
  h.trans_le ((runningMax_mono Z) (Nat.zero_le j))

/-- Finite probability, filtration, and martingale in the test-function formulation.
`info j` identifies outcomes in the same time-`j` atom. The last field is
the usual conditional-expectation identity, expressed as finite sums.
-/
structure FiniteMartingale (Ω : Type*) [Fintype Ω] (K : ℕ) where
  mass : Ω → ℝ
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  mass_sum : ∑ ω, mass ω = 1
  info : ℕ → Setoid Ω
  filtration : ∀ i j, i ≤ j → ∀ a b, (info j).r a b → (info i).r a b
  value : ℕ → Ω → ℝ
  adapted : ∀ j a b, (info j).r a b → value j a = value j b
  initial : ∀ ω, value 0 ω = 1
  positive : ∀ j, j ≤ K → ∀ ω, 0 < value j ω
  martingale : ∀ i j, i ≤ j → j ≤ K → ∀ f : Ω → ℝ,
    (∀ a b, (info i).r a b → f a = f b) →
    expectation mass (fun ω => value j ω * f ω) =
      expectation mass (fun ω => value i ω * f ω)

namespace FiniteMartingale

variable {Ω : Type*} [Fintype Ω] {K : ℕ} (M : FiniteMartingale Ω K)

def record (j : ℕ) (ω : Ω) : ℝ := runningMax (fun i => M.value i ω) j
def logIncrement (j : ℕ) (ω : Ω) : ℝ :=
  Real.log (M.record (j + 1) ω) - Real.log (M.record j ω)

lemma record_pos (j : ℕ) (ω : Ω) : 0 < M.record j ω := by
  apply runningMax_pos
  rw [M.initial]
  norm_num

lemma record_adapted (i j : ℕ) (hij : i ≤ j) (a b : Ω)
    (h : (M.info j).r a b) : M.record i a = M.record i b := by
  apply runningMax_congr
  intro k hk
  exact M.adapted k a b (M.filtration k j (hk.trans hij) a b h)

lemma logIncrement_adapted (j : ℕ) (a b : Ω) (h : (M.info (j + 1)).r a b) :
    M.logIncrement j a = M.logIncrement j b := by
  dsimp [logIncrement]
  rw [M.record_adapted (j + 1) (j + 1) le_rfl a b h,
    M.record_adapted j (j + 1) (by omega) a b h]

lemma record_pays (j : ℕ) (ω : Ω) :
    M.value (j + 1) ω * M.logIncrement j ω =
      M.record (j + 1) ω * M.logIncrement j ω := by
  by_cases h : M.value (j + 1) ω ≤ M.record j ω
  · have he : M.record (j + 1) ω = M.record j ω := max_eq_left h
    simp [logIncrement, he]
  · have he : M.record (j + 1) ω = M.value (j + 1) ω := max_eq_right (le_of_not_ge h)
    rw [he]

/-- Lemma 1: the finite reverse `L log L` inequality, with only record jumps bounded. -/
theorem finite_reverse_LlogL {r : ℝ} (hr : 1 < r)
    (hjump : ∀ j, j < K → ∀ ω, M.record (j + 1) ω ≤ r * M.record j ω) :
    expectation M.mass (fun ω => M.value K ω * Real.log (M.value K ω)) ≤
      reverseConstant r * (expectation M.mass (M.record K) - 1) := by
  have ht (ω : Ω) : Real.log (M.record K ω) =
      ∑ j ∈ range K, M.logIncrement j ω := by
    simp only [logIncrement]
    rw [sum_range_sub (fun j => Real.log (M.record j ω))]
    simp [record, runningMax, M.initial]
  calc
    _ ≤ expectation M.mass (fun ω => M.value K ω * Real.log (M.record K ω)) := by
      apply expectation_mono M.mass_nonneg
      intro ω
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (M.positive K le_rfl ω) (le_runningMax _ _))
        (M.positive K le_rfl ω).le
    _ = ∑ j ∈ range K,
        expectation M.mass (fun ω => M.value (j + 1) ω * M.logIncrement j ω) := by
      simp_rw [ht, mul_sum]
      simp only [expectation, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      exact M.martingale (j + 1) K (by simpa using mem_range.mp hj) le_rfl _
        (M.logIncrement_adapted j)
    _ = ∑ j ∈ range K,
        expectation M.mass (fun ω => M.record (j + 1) ω * M.logIncrement j ω) := by
      simp_rw [M.record_pays]
    _ ≤ ∑ j ∈ range K,
        expectation M.mass (fun ω => reverseConstant r *
          (M.record (j + 1) ω - M.record j ω)) := by
      apply sum_le_sum
      intro j hj
      apply expectation_mono M.mass_nonneg
      intro ω
      have hp := M.record_pos j ω
      have hp' := M.record_pos (j + 1) ω
      have hm : M.record j ω ≤ M.record (j + 1) ω := le_max_left _ _
      have hs := mul_log_le_record_cost hr
        ((le_div_iff₀ hp).mpr (by simpa using hm))
        ((div_le_iff₀ hp).mpr (hjump j (mem_range.mp hj) ω))
      have hs' := mul_le_mul_of_nonneg_right hs hp.le
      rw [Real.log_div hp'.ne' hp.ne'] at hs'
      dsimp [logIncrement]
      convert hs' using 1 <;> field_simp
    _ = reverseConstant r * (expectation M.mass (M.record K) - 1) := by
      simp_rw [expectation_const_mul, expectation_sub]
      rw [← mul_sum, sum_range_sub (fun j => expectation M.mass (M.record j))]
      simp [expectation, record, runningMax, M.initial, M.mass_sum]

end FiniteMartingale


abbrev Word (k : ℕ) := Fin k → Bool

def multiplier (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2

lemma multiplier_pos (b : Bool) : 0 < multiplier b := by
  cases b <;> norm_num [multiplier]

lemma multiplier_le (b : Bool) : multiplier b ≤ 3 / 2 := by
  cases b <;> norm_num [multiplier]

def coefficient : (k : ℕ) → Word k → ℝ
  | 0, _ => 1
  | k + 1, w => coefficient k (Fin.init w) * multiplier (w (Fin.last k))

def wordMaximum : (k : ℕ) → Word k → ℝ
  | 0, _ => 1
  | k + 1, w => max (wordMaximum k (Fin.init w)) (coefficient (k + 1) w)

def average (k : ℕ) (f : Word k → ℝ) : ℝ := (∑ w, f w) / 2 ^ k

lemma average_mono {k : ℕ} {f g : Word k → ℝ} (h : ∀ w, f w ≤ g w) :
    average k f ≤ average k g :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

lemma average_const (k : ℕ) (c : ℝ) : average k (fun _ => c) = c := by
  simp [average, Fintype.card_fin, Fintype.card_bool]

lemma average_add (k : ℕ) (f g : Word k → ℝ) :
    average k (fun w => f w + g w) = average k f + average k g := by
  simp [average, sum_add_distrib, add_div]

lemma average_sub (k : ℕ) (f g : Word k → ℝ) :
    average k (fun w => f w - g w) = average k f - average k g := by
  simp [average, sum_sub_distrib, sub_div]

lemma average_mul (k : ℕ) (c : ℝ) (f : Word k → ℝ) :
    average k (fun w => c * f w) = c * average k f := by
  simp [average, ← mul_sum, mul_div_assoc]

lemma average_snoc (k : ℕ) (f : Word (k + 1) → ℝ) :
    average (k + 1) f =
      (average k (fun w => f (Fin.snoc w false)) +
       average k (fun w => f (Fin.snoc w true))) / 2 := by
  have he := (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp f
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at he
  dsimp [Fin.snocEquiv] at he
  dsimp [average]
  rw [← he, pow_succ]
  ring

lemma average_init (k : ℕ) (f : Word k → ℝ) :
    average (k + 1) (fun w => f (Fin.init w)) = average k f := by
  rw [average_snoc]
  simp only [Fin.init_snoc]
  ring

lemma coefficient_pos (k : ℕ) (w : Word k) : 0 < coefficient k w := by
  induction k with
  | zero => norm_num [coefficient]
  | succ k ih => exact mul_pos (ih _) (multiplier_pos _)

lemma coefficient_le_maximum (k : ℕ) (w : Word k) : coefficient k w ≤ wordMaximum k w := by
  cases k with
  | zero => rfl
  | succ k => exact le_max_right _ _

lemma one_le_wordMaximum (k : ℕ) (w : Word k) : 1 ≤ wordMaximum k w := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih _).trans (le_max_left _ _)

lemma wordMaximum_pos (k : ℕ) (w : Word k) : 0 < wordMaximum k w :=
  zero_lt_one.trans_le (one_le_wordMaximum k w)

lemma average_coefficient (k : ℕ) : average k (coefficient k) = 1 := by
  induction k with
  | zero => simp [average, coefficient]
  | succ k ih =>
    rw [average_snoc]
    simp only [coefficient, Fin.init_snoc, Fin.snoc_last, multiplier, Bool.false_eq_true,
      ↓reduceIte]
    simp_rw [mul_comm (coefficient k _) _, average_mul]
    rw [ih]
    ring

lemma log_multiplier_false : Real.log (multiplier false) = -Real.log 2 := by
  norm_num [multiplier, Real.log_div]

lemma log_multiplier_true : Real.log (multiplier true) = Real.log 3 - Real.log 2 := by
  norm_num [multiplier, Real.log_div]

lemma entropy_step (x : ℝ) (hx : 0 < x) :
    ((x * multiplier false) * Real.log (x * multiplier false) +
      (x * multiplier true) * Real.log (x * multiplier true)) / 2 =
        x * Real.log x + d * x := by
  rw [Real.log_mul hx.ne' (multiplier_pos false).ne',
    Real.log_mul hx.ne' (multiplier_pos true).ne',
    log_multiplier_false, log_multiplier_true]
  norm_num [multiplier, d]
  ring

lemma average_entropy (k : ℕ) :
    average k (fun w => coefficient k w * Real.log (coefficient k w)) = k * d := by
  induction k with
  | zero => simp [average, coefficient]
  | succ k ih =>
    rw [average_snoc]
    simp only [coefficient, Fin.init_snoc, Fin.snoc_last]
    rw [← average_add, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← average_mul]
    have hs : (fun w : Word k => (2 : ℝ)⁻¹ *
        ((coefficient k w * multiplier false) * Real.log (coefficient k w * multiplier false) +
         (coefficient k w * multiplier true) * Real.log (coefficient k w * multiplier true))) =
        (fun w => coefficient k w * Real.log (coefficient k w) + d * coefficient k w) := by
      funext w
      convert entropy_step _ (coefficient_pos k w) using 1; ring
    rw [hs, average_add, average_mul, ih, average_coefficient]
    push_cast
    ring

/-- One deterministic step of the record-potential argument. -/
lemma record_potential_step {r x R : ℝ} (hr : 1 < r) (hx : 0 < x) (hR : 0 < R)
    (hxR : x ≤ r * R) :
    x * Real.log (max R x) ≤ x * Real.log R +
      reverseConstant r * (max R x - R) := by
  by_cases h : x ≤ R
  · simp [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]
    have hs := mul_log_le_record_cost hr
      ((le_div_iff₀ hR).mpr (by linarith)) ((div_le_iff₀ hR).mpr hxR)
    have hs' := mul_le_mul_of_nonneg_right hs hR.le
    rw [Real.log_div hx.ne' hR.ne'] at hs'
    have he : x / R * (Real.log x - Real.log R) * R =
        x * Real.log x - x * Real.log R := by field_simp
    have he' : reverseConstant r * (x / R - 1) * R =
        reverseConstant r * (x - R) := by field_simp
    rw [he, he'] at hs'
    linarith

lemma reverseConstant_three_halves : reverseConstant (3 / 2) = 3 * Real.log (3 / 2) := by
  dsimp [reverseConstant]
  ring

lemma average_record_potential (k : ℕ) :
    average k (fun w => coefficient k w * Real.log (wordMaximum k w)) ≤
      reverseConstant (3 / 2) * (average k (wordMaximum k) - 1) := by
  induction k with
  | zero => simp [average, coefficient, wordMaximum]
  | succ k ih =>
    have hp (w : Word (k + 1)) := record_potential_step
      (by norm_num : (1 : ℝ) < 3 / 2) (coefficient_pos (k + 1) w)
      (wordMaximum_pos k (Fin.init w))
      (show coefficient (k + 1) w ≤ 3 / 2 * wordMaximum k (Fin.init w) from
        (mul_le_mul (coefficient_le_maximum k (Fin.init w))
          (multiplier_le _) (multiplier_pos _).le
          (wordMaximum_pos k (Fin.init w)).le).trans_eq (mul_comm _ _))
    have ha := average_mono hp
    have he : average (k + 1) (fun w => coefficient (k + 1) w *
        Real.log (wordMaximum k (Fin.init w))) =
        average k (fun w => coefficient k w * Real.log (wordMaximum k w)) := by
      rw [average_snoc]
      simp only [coefficient, Fin.init_snoc, Fin.snoc_last]
      have hf (b : Bool) :
          (fun w : Word k => coefficient k w * multiplier b * Real.log (wordMaximum k w)) =
          (fun w => multiplier b * (coefficient k w * Real.log (wordMaximum k w))) := by
        funext w; ring
      simp_rw [hf, average_mul]
      norm_num [multiplier]
      ring
    change average (k + 1) (fun w => coefficient (k + 1) w *
      Real.log (wordMaximum (k + 1) w)) ≤ _ at ha
    simp_rw [average_add, average_mul, average_sub, average_init, he] at ha
    change _ ≤ _ + reverseConstant (3 / 2) *
      (average (k + 1) (wordMaximum (k + 1)) - average k (wordMaximum k)) at ha
    linarith

/-- The paper's finite multiplier maximum lemma under the exact fair-word law. -/
theorem finite_multiplier_maximum (k : ℕ) :
    1 + gamma * k ≤ average k (wordMaximum k) := by
  have he := average_mono (fun w : Word k =>
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (coefficient_pos k w) (coefficient_le_maximum k w))
      (coefficient_pos k w).le)
  rw [average_entropy] at he
  have h := he.trans (average_record_potential k)
  rw [reverseConstant_three_halves] at h
  have hc : 0 < 3 * Real.log (3 / 2) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  dsimp [gamma]
  have h' := (div_le_iff₀ hc).mpr (h.trans_eq (mul_comm _ _))
  rw [mul_div_right_comm] at h'
  rw [show (k : ℝ) / (3 * Real.log (3 / 2)) * d =
    d / (3 * Real.log (3 / 2)) * k by ring] at h'
  linarith


open Terras

lemma parityPrefix_init (k n : ℕ) : Fin.init (parityPrefix (k + 1) n) = parityPrefix k n := rfl

lemma coefficient_parity_step (k n : ℕ) :
    coefficient (k + 1) (parityPrefix (k + 1) n) =
      coefficient k (parityPrefix k n) * multiplier (parityBit (accelerated^[k] n)) := rfl

lemma multiplier_step_le (n : ℕ) :
    multiplier (parityBit n) * (n : ℝ) ≤ (accelerated n : ℝ) := by
  by_cases h : Even n
  · have he : (2 : ℝ) * (accelerated n : ℝ) = n := by
      exact_mod_cast two_mul_accelerated_eq_of_even h
    simp [parityBit, h, multiplier]
    linarith
  · have he : (2 : ℝ) * (accelerated n : ℝ) = 3 * n + 1 := by
      exact_mod_cast two_mul_accelerated_eq_of_not_even h
    simp [parityBit, h, multiplier]
    linarith

/-- The nonnegative affine remainder, in the inequality form needed for maxima. -/
theorem coefficient_le_iterate (k n : ℕ) :
    coefficient k (parityPrefix k n) * n ≤ (accelerated^[k] n : ℝ) := by
  induction k with
  | zero => simp [coefficient]
  | succ k ih =>
    rw [coefficient_parity_step, mul_right_comm]
    calc
      _ ≤ (accelerated^[k] n : ℝ) * multiplier (parityBit (accelerated^[k] n)) :=
        mul_le_mul_of_nonneg_right ih (multiplier_pos _).le
      _ ≤ (accelerated^[k + 1] n : ℝ) := by
        simpa [Function.iterate_succ_apply', mul_comm] using multiplier_step_le (accelerated^[k] n)

/-- Natural-valued finite maximum, including the starting point. -/
def trajectoryMaximum (f : ℕ → ℕ) (k n : ℕ) : ℕ :=
  (range (k + 1)).sup (fun j => f^[j] n)

def shortcutHeight (k n : ℕ) : ℕ := trajectoryMaximum accelerated k n
def ordinaryHeight (k n : ℕ) : ℕ := trajectoryMaximum standard k n

lemma iterate_le_trajectoryMaximum (f : ℕ → ℕ) {j k n : ℕ} (h : j ≤ k) :
    f^[j] n ≤ trajectoryMaximum f k n :=
  le_sup (f := fun j => f^[j] n) (mem_range.mpr (by omega))

lemma trajectoryMaximum_mono (f : ℕ → ℕ) {j k n : ℕ} (h : j ≤ k) :
    trajectoryMaximum f j n ≤ trajectoryMaximum f k n := by
  apply Finset.sup_le
  intro i hi
  exact iterate_le_trajectoryMaximum f (by have := mem_range.mp hi; omega)

lemma start_le_trajectoryMaximum (f : ℕ → ℕ) (k n : ℕ) : n ≤ trajectoryMaximum f k n :=
  iterate_le_trajectoryMaximum f (Nat.zero_le k)

lemma trajectoryMaximum_zero (f : ℕ → ℕ) (n : ℕ) : trajectoryMaximum f 0 n = n := by
  simp [trajectoryMaximum]

lemma trajectoryMaximum_succ (f : ℕ → ℕ) (k n : ℕ) :
    trajectoryMaximum f (k + 1) n = max (trajectoryMaximum f k n) (f^[k + 1] n) := by
  unfold trajectoryMaximum
  rw [range_add_one, Finset.sup_insert]
  exact max_comm _ _

/-- Pointwise shortcut transfer; no assumption about the eventual orbit. -/
theorem wordMaximum_le_shortcutHeight (k n : ℕ) :
    wordMaximum k (parityPrefix k n) * n ≤ (shortcutHeight k n : ℝ) := by
  induction k with
  | zero => simp [wordMaximum, shortcutHeight, trajectoryMaximum_zero]
  | succ k ih =>
    rw [wordMaximum, parityPrefix_init, max_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
    rw [shortcutHeight, trajectoryMaximum_succ, Nat.cast_max]
    exact max_le_max ih (coefficient_le_iterate (k + 1) n)

/-- Number of ordinary steps in the first `k` shortcut blocks. -/
def ordinaryClock : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => ordinaryClock k n + if Even (accelerated^[k] n) then 1 else 2

lemma ordinaryClock_le (k n : ℕ) : ordinaryClock k n ≤ 2 * k := by
  induction k with
  | zero => simp [ordinaryClock]
  | succ k ih =>
    dsimp [ordinaryClock]
    split_ifs <;> omega

lemma standard_twice_of_odd {n : ℕ} (h : ¬ Even n) : standard^[2] n = accelerated n := by
  have he : Even (standard n) := by
    rw [standard_eq_two_mul_accelerated_of_not_even h]
    exact even_two_mul _
  rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply']
  simp only [Function.iterate_one]
  change standard (standard n) = _
  rw [show standard (standard n) = standard n / 2 from collatzStep_eq_div_two_of_even he,
    standard_eq_two_mul_accelerated_of_not_even h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Exact coupling of the ordinary and shortcut clocks. -/
theorem ordinaryClock_iterate (k n : ℕ) :
    standard^[ordinaryClock k n] n = accelerated^[k] n := by
  induction k with
  | zero => simp [ordinaryClock]
  | succ k ih =>
    rw [ordinaryClock, Nat.add_comm (ordinaryClock k n), Function.iterate_add_apply, ih,
      Function.iterate_succ_apply']
    split_ifs with h
    · exact (accelerated_eq_standard_of_even h).symm
    · exact standard_twice_of_odd h


/-- An odd block visits twice its shortcut endpoint before ordinary time `2(k+1)`. -/
lemma doubled_endpoint_le_height (k n : ℕ) (h : ¬ Even (accelerated^[k] n)) :
    2 * accelerated^[k + 1] n ≤ ordinaryHeight (2 * (k + 1)) n := by
  have hc := ordinaryClock_le k n
  have hv : standard^[ordinaryClock k n + 1] n = 2 * accelerated^[k + 1] n := by
    rw [Function.iterate_succ_apply', ordinaryClock_iterate,
      standard_eq_two_mul_accelerated_of_not_even h, Function.iterate_succ_apply']
  rw [← hv]
  exact iterate_le_trajectoryMaximum standard (by omega)

/-- Pointwise ordinary transfer in the precise `2R-1` form. -/
theorem wordMaximum_le_ordinaryHeight (k n : ℕ) :
    (2 * wordMaximum k (parityPrefix k n) - 1) * n ≤ (ordinaryHeight (2 * k) n : ℝ) := by
  induction k with
  | zero => norm_num [wordMaximum, ordinaryHeight, trajectoryMaximum_zero]
  | succ k ih =>
    have hm : (ordinaryHeight (2 * k) n : ℝ) ≤ ordinaryHeight (2 * (k + 1)) n := by
      exact_mod_cast trajectoryMaximum_mono standard (n := n) (by omega : 2 * k ≤ 2 * (k + 1))
    by_cases h : Even (accelerated^[k] n)
    · have hc : coefficient (k + 1) (parityPrefix (k + 1) n) ≤
          wordMaximum k (parityPrefix k n) := by
        rw [coefficient_parity_step]
        simp only [parityBit, h, not_true_eq_false, decide_false, multiplier, Bool.false_eq_true,
          ↓reduceIte]
        have hp := coefficient_pos k (parityPrefix k n)
        have hl := coefficient_le_maximum k (parityPrefix k n)
        linarith
      simpa only [wordMaximum, parityPrefix_init, max_eq_left hc] using ih.trans hm
    · have hd : (2 : ℝ) * (accelerated^[k + 1] n : ℝ) ≤ ordinaryHeight (2 * (k + 1)) n := by
        exact_mod_cast doubled_endpoint_le_height k n h
      have ha := coefficient_le_iterate (k + 1) n
      rw [wordMaximum, parityPrefix_init]
      rcases le_total (coefficient (k + 1) (parityPrefix (k + 1) n))
          (wordMaximum k (parityPrefix k n)) with hle | hle
      · rw [max_eq_left hle]
        exact ih.trans hm
      · rw [max_eq_right hle]
        nlinarith [show (0 : ℝ) ≤ n by positivity]

/-- Each complete block realizes the fair word law exactly once. -/
theorem complete_block_sum (k a : ℕ) (f : Word k → ℝ) :
    (∑ i ∈ range (2 ^ k), f (parityPrefix k (a + i + 1))) = ∑ w, f w := by
  have hinj : Function.Injective (fun i : Fin (2 ^ k) => parityPrefix k (a + i.val + 1)) := by
    intro i j hij
    have hm := modEq_twoPow_of_parityPrefix_eq hij
    have hm' := Nat.ModEq.add_left_cancel' a (Nat.ModEq.add_right_cancel' 1 hm)
    apply Fin.ext
    change (i : ℕ) % 2 ^ k = (j : ℕ) % 2 ^ k at hm'
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm'
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Word k) := by
    simp [Word, Fintype.card_fin, Fintype.card_bool]
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)

lemma complete_blocks_sum (k q : ℕ) (f : Word k → ℝ) :
    (∑ i ∈ range (q * 2 ^ k), f (parityPrefix k (i + 1))) = q * ∑ w, f w := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, complete_block_sum]
    push_cast
    ring

/-- Discarding only a nonnegative incomplete final block. -/
theorem word_average_transfer (N k : ℕ) (hN : 0 < N) (f : Word k → ℝ)
    (hf : ∀ w, 0 ≤ f w) (g : ℕ → ℝ) (hg : ∀ n, 0 < n → f (parityPrefix k n) ≤ g n) :
    ((2 ^ k * (N / 2 ^ k) : ℕ) : ℝ) / N * average k f ≤
      (∑ i ∈ range N, g (i + 1)) / N := by
  have hle : N / 2 ^ k * 2 ^ k ≤ N := Nat.div_mul_le_self N (2 ^ k)
  have hs : (N / 2 ^ k : ℕ) * (∑ w, f w) ≤ ∑ i ∈ range N, g (i + 1) := by
    rw [← complete_blocks_sum]
    calc
      _ ≤ ∑ i ∈ range N, f (parityPrefix k (i + 1)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun i _ _ => hf _)
      _ ≤ _ := sum_le_sum fun i _ => hg (i + 1) (by omega)
  have hq : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [average]
  have he : ((2 ^ k * (N / 2 ^ k) : ℕ) : ℝ) / N * ((∑ w, f w) / 2 ^ k) =
      ((N / 2 ^ k : ℕ) : ℝ) * (∑ w, f w) / N := by
    push_cast
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)

/-- Fraction of starts in complete dyadic blocks. -/
def blockFraction (N k : ℕ) : ℝ := ((2 ^ k * (N / 2 ^ k) : ℕ) : ℝ) / N

def shortcutMean (N k : ℕ) : ℝ :=
  (∑ i ∈ range N, (shortcutHeight k (i + 1) : ℝ) / (i + 1)) / N

def ordinaryMean (N k : ℕ) : ℝ :=
  (∑ i ∈ range N, (ordinaryHeight k (i + 1) : ℝ) / (i + 1)) / N

/-- Theorem 1, shortcut horizon. -/
theorem finite_relative_maxima_shortcut (N k : ℕ) (hN : 0 < N) :
    blockFraction N k * (1 + gamma * k) ≤ shortcutMean N k := by
  have ht := word_average_transfer N k hN (wordMaximum k)
    (fun w => (wordMaximum_pos k w).le)
    (fun n => (shortcutHeight k n : ℝ) / n)
    (fun n hn => (le_div_iff₀ (by exact_mod_cast hn)).mpr (wordMaximum_le_shortcutHeight k n))
  exact (mul_le_mul_of_nonneg_left (finite_multiplier_maximum k)
    (by unfold blockFraction; positivity)).trans (by
      simpa [blockFraction, shortcutMean] using ht)

/-- Theorem 1, fixed ordinary horizon `2k`. -/
theorem finite_relative_maxima_ordinary (N k : ℕ) (hN : 0 < N) :
    blockFraction N k * (1 + 2 * gamma * k) ≤ ordinaryMean N (2 * k) := by
  have ht := word_average_transfer N k hN (fun w => 2 * wordMaximum k w - 1)
    (fun w => by have := one_le_wordMaximum k w; linarith)
    (fun n => (ordinaryHeight (2 * k) n : ℝ) / n)
    (fun n hn => (le_div_iff₀ (by exact_mod_cast hn)).mpr (wordMaximum_le_ordinaryHeight k n))
  rw [average_sub, average_mul, average_const] at ht
  have hm := finite_multiplier_maximum k
  have hb : 0 ≤ blockFraction N k := by unfold blockFraction; positivity
  have ht' : blockFraction N k * (2 * average k (wordMaximum k) - 1) ≤
      ordinaryMean N (2 * k) := by simpa [blockFraction, ordinaryMean] using ht
  exact (mul_le_mul_of_nonneg_left (by linarith :
    1 + 2 * gamma * k ≤ 2 * average k (wordMaximum k) - 1) hb).trans ht'


lemma blockFraction_eq (N k : ℕ) (hN : 0 < N) :
    blockFraction N k = 1 - ((N % 2 ^ k : ℕ) : ℝ) / N := by
  have h := Nat.mod_add_div N (2 ^ k)
  have h' : ((N % 2 ^ k : ℕ) : ℝ) + ((2 ^ k * (N / 2 ^ k) : ℕ) : ℝ) = N := by
    exact_mod_cast h
  unfold blockFraction
  field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hN)]
  linarith

lemma blockFraction_fixed_tendsto (k : ℕ) :
    Tendsto (fun N => blockFraction N k) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => 1 - ((N % 2 ^ k : ℕ) : ℝ) / N) atTop (𝓝 (1 - 0 : ℝ)) :=
    tendsto_const_nhds.sub
      (tendsto_mod_div_atTop_nhds_zero_nat (show 0 < 2 ^ k by positivity))
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (blockFraction_eq N k hN).symm

/-- Complete blocks occupy asymptotically all starts under the small-cylinder hypothesis. -/
theorem blockFraction_schedule_tendsto (K : ℕ → ℕ)
    (hsmall : Tendsto (fun N => (2 : ℝ) ^ K N / N) atTop (𝓝 0)) :
    Tendsto (fun N => blockFraction N (K N)) atTop (𝓝 1) := by
  have hrem : Tendsto (fun N => ((N % 2 ^ K N : ℕ) : ℝ) / N) atTop (𝓝 0) := by
    apply squeeze_zero (fun N => by positivity) _ hsmall
    intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast (Nat.mod_lt N (show 0 < 2 ^ K N by positivity)).le
  have h : Tendsto (fun N : ℕ => 1 - ((N % 2 ^ K N : ℕ) : ℝ) / N)
      atTop (𝓝 (1 - 0 : ℝ)) := tendsto_const_nhds.sub hrem
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (blockFraction_eq N (K N) hN).symm

lemma log_nat_tendsto : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma normalized_bound_tendsto (K : ℕ → ℕ) (c : ℝ)
    (hlen : Tendsto (fun N => (K N : ℝ) / Real.log N) atTop (𝓝 (1 / Real.log 2)))
    (hsmall : Tendsto (fun N => (2 : ℝ) ^ K N / N) atTop (𝓝 0)) :
    Tendsto (fun N => blockFraction N (K N) * (1 + c * K N) / Real.log N)
      atTop (𝓝 (c / Real.log 2)) := by
  have hlen' := (log_nat_tendsto.const_div_atTop (1 : ℝ)).add (hlen.const_mul c)
  have he : Tendsto (fun N => (1 + c * K N) / Real.log N)
      atTop (𝓝 (c / Real.log 2)) := by
    simp_rw [add_div, mul_div_assoc]
    simpa only [zero_add, mul_one_div] using hlen'
  have h := (blockFraction_schedule_tendsto K hsmall).mul he
  simpa only [one_mul, mul_div_assoc] using h

/-- Corollary 1, shortcut horizon. The liminf uses extended nonnegative reals. -/
theorem growing_horizons_shortcut (K : ℕ → ℕ)
    (hlen : Tendsto (fun N => (K N : ℝ) / Real.log N) atTop (𝓝 (1 / Real.log 2)))
    (hsmall : Tendsto (fun N => (2 : ℝ) ^ K N / N) atTop (𝓝 0)) :
    ENNReal.ofReal (kappa / 2) ≤
      liminf (fun N => ENNReal.ofReal (shortcutMean N (K N) / Real.log N)) atTop := by
  have h := normalized_bound_tendsto K gamma hlen hsmall
  have he : gamma / Real.log 2 = kappa / 2 := by unfold kappa; ring
  rw [he] at h
  rw [← (ENNReal.continuous_ofReal.tendsto _ |>.comp h).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (finite_relative_maxima_shortcut N (K N) (by omega))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))

/-- Corollary 1, fixed ordinary horizon `2K(N)`. -/
theorem growing_horizons_ordinary (K : ℕ → ℕ)
    (hlen : Tendsto (fun N => (K N : ℝ) / Real.log N) atTop (𝓝 (1 / Real.log 2)))
    (hsmall : Tendsto (fun N => (2 : ℝ) ^ K N / N) atTop (𝓝 0)) :
    ENNReal.ofReal kappa ≤
      liminf (fun N => ENNReal.ofReal (ordinaryMean N (2 * K N) / Real.log N)) atTop := by
  have h := normalized_bound_tendsto K (2 * gamma) hlen hsmall
  change Tendsto _ _ (𝓝 kappa) at h
  rw [← (ENNReal.continuous_ofReal.tendsto _ |>.comp h).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (finite_relative_maxima_ordinary N (K N) (by omega))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))

/-- The supremum of the literal ordinary orbit; infinity is allowed. -/
def allTimeHeight (n : ℕ) : ℝ≥0∞ := ⨆ j : ℕ, (standard^[j] n : ℝ≥0∞)

def allTimeMean (N : ℕ) : ℝ≥0∞ :=
  (∑ i ∈ range N, allTimeHeight (i + 1) / (i + 1)) / N

lemma ordinaryHeight_le_allTimeHeight (k n : ℕ) :
    (ordinaryHeight k n : ℝ≥0∞) ≤ allTimeHeight n := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (range (k + 1))
    (show (range (k + 1)).Nonempty from ⟨0, by simp⟩) (fun j => standard^[j] n)
  unfold ordinaryHeight trajectoryMaximum
  rw [hj]
  exact le_iSup (fun j : ℕ => (standard^[j] n : ℝ≥0∞)) j

lemma ordinaryMean_le_allTimeMean (N k : ℕ) (hN : 0 < N) :
    ENNReal.ofReal (ordinaryMean N k) ≤ allTimeMean N := by
  rw [ordinaryMean, ENNReal.ofReal_div_of_pos (by exact_mod_cast hN),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  simp only [ENNReal.ofReal_natCast]
  unfold allTimeMean
  apply ENNReal.div_le_div_right
  apply sum_le_sum
  intro i hi
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
  norm_num only [ENNReal.ofReal_add (Nat.cast_nonneg i) (by norm_num : (0 : ℝ) ≤ 1),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  exact ENNReal.div_le_div_right (ordinaryHeight_le_allTimeHeight k (i + 1)) _

/-- Jarvis's question: the all-time mean tends to infinity, unconditionally.
This proof only needs fixed finite horizons, so no orbit-boundedness or
choice of a growing schedule is hidden in the statement.
-/
theorem jarvis_mean_diverges : Tendsto allTimeMean atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top
  intro m
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) / (2 * gamma))
  have hc : 0 < 2 * gamma := mul_pos (by norm_num) gamma_pos
  have hk' : (m : ℝ) < 1 + 2 * gamma * k := by
    have := (div_lt_iff₀ hc).mp hk
    nlinarith
  have hlim : Tendsto (fun N => blockFraction N k * (1 + 2 * gamma * k))
      atTop (𝓝 (1 + 2 * gamma * k)) := by
    simpa using (blockFraction_fixed_tendsto k).mul_const (1 + 2 * gamma * k)
  filter_upwards [hlim.eventually (lt_mem_nhds hk'), eventually_ge_atTop 1] with N hval hN
  calc
    (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) := by simp
    _ < ENNReal.ofReal (blockFraction N k * (1 + 2 * gamma * k)) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hval
    _ ≤ ENNReal.ofReal (ordinaryMean N (2 * k)) :=
      ENNReal.ofReal_le_ofReal (finite_relative_maxima_ordinary N k hN)
    _ ≤ allTimeMean N := ordinaryMean_le_allTimeMean N (2 * k) hN


/-- The explicit logarithmic schedule in the paper (naturally truncated at zero). -/
def logarithmicHorizon (N : ℕ) : ℕ :=
  ⌊(Real.log N - 2 * Real.log (Real.log N)) / Real.log 2⌋₊

private def realHorizon (N : ℕ) : ℝ :=
  (Real.log N - 2 * Real.log (Real.log N)) / Real.log 2

lemma realHorizon_ratio_tendsto :
    Tendsto (fun N => realHorizon N / Real.log N) atTop (𝓝 (1 / Real.log 2)) := by
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_nat_tendsto
  have h : Tendsto (fun N : ℕ => (1 - 2 * (Real.log (Real.log N) / Real.log N)) / Real.log 2)
      atTop (𝓝 ((1 - 2 * 0) / Real.log 2)) :=
    (tendsto_const_nhds.sub (hll.const_mul 2)).div_const _
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hl : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  unfold realHorizon
  field_simp

lemma realHorizon_tendsto : Tendsto realHorizon atTop atTop :=
  log_nat_tendsto.num (one_div_pos.mpr (Real.log_pos (by norm_num))) realHorizon_ratio_tendsto

/-- The explicit schedule has the required asymptotic length. -/
theorem logarithmicHorizon_length :
    Tendsto (fun N => (logarithmicHorizon N : ℝ) / Real.log N)
      atTop (𝓝 (1 / Real.log 2)) := by
  have hf : Tendsto (fun N => (⌊realHorizon N⌋₊ : ℝ) / realHorizon N) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp realHorizon_tendsto
  have h := hf.mul realHorizon_ratio_tendsto
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [realHorizon_tendsto.eventually_gt_atTop 0] with N hN
  change (⌊realHorizon N⌋₊ : ℝ) / realHorizon N * (realHorizon N / Real.log N) =
    (⌊realHorizon N⌋₊ : ℝ) / Real.log N
  field_simp [ne_of_gt hN]

/-- The sharper cylinder estimate used by the explicit schedule. -/
theorem logarithmicHorizon_cylinder_bound :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ logarithmicHorizon N / N ≤ 1 / (Real.log N) ^ 2 := by
  filter_upwards [realHorizon_tendsto.eventually_ge_atTop 0, eventually_ge_atTop 2] with N hR hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf := Nat.floor_le hR
  have he : (logarithmicHorizon N : ℝ) * Real.log 2 ≤
      Real.log N - 2 * Real.log (Real.log N) :=
    (le_div_iff₀ h2).mp hf
  have hp := Real.exp_le_exp.mpr he
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_sub, Real.exp_log hn] at hp
  have hpow : Real.exp (2 * Real.log (Real.log N)) = (Real.log N) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (Real.log N) =
      Real.log (Real.log N) + Real.log (Real.log N) by ring,
      Real.exp_add, Real.exp_log hl]
    ring
  rw [hpow] at hp
  exact (div_le_div_of_nonneg_right hp hn.le).trans_eq (by field_simp)

/-- The dyadic cylinders are negligible for the displayed schedule. -/
theorem logarithmicHorizon_small :
    Tendsto (fun N => (2 : ℝ) ^ logarithmicHorizon N / N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 1 / (Real.log N) ^ 2) atTop (𝓝 0) := by
    simpa only [one_div_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (log_nat_tendsto.const_div_atTop (1 : ℝ)).pow 2
  exact squeeze_zero' (Eventually.of_forall (fun N => by positivity))
    logarithmicHorizon_cylinder_bound h

/-- The schedule from the paper gives the asserted shortcut logarithmic lower bound. -/
theorem logarithmic_lower_bound_shortcut :
    ENNReal.ofReal (kappa / 2) ≤
      liminf (fun N => ENNReal.ofReal
        (shortcutMean N (logarithmicHorizon N) / Real.log N)) atTop :=
  growing_horizons_shortcut logarithmicHorizon logarithmicHorizon_length logarithmicHorizon_small

/-- The schedule from the paper gives the asserted ordinary logarithmic lower bound. -/
theorem logarithmic_lower_bound_ordinary :
    ENNReal.ofReal kappa ≤
      liminf (fun N => ENNReal.ofReal
        (ordinaryMean N (2 * logarithmicHorizon N) / Real.log N)) atTop :=
  growing_horizons_ordinary logarithmicHorizon logarithmicHorizon_length logarithmicHorizon_small

/-- Corollary 1's all-time logarithmic lower bound, allowing infinite orbit heights. -/
theorem allTime_logarithmic_lower_bound :
    ENNReal.ofReal kappa ≤
      liminf (fun N => allTimeMean N / ENNReal.ofReal (Real.log N)) atTop := by
  apply logarithmic_lower_bound_ordinary.trans
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [ENNReal.ofReal_div_of_pos
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))]
  exact ENNReal.div_le_div_right
    (ordinaryMean_le_allTimeMean N (2 * logarithmicHorizon N) (by omega)) _


/-! ## The tilted law and the convergent series for the ballot constant

This section identifies and controls the constant's defining series.
Spitzer's finite and formal exponential identities are proved below.
-/

/-- The half-moment contraction factor. -/
def rho : ℝ := (Real.sqrt (1 / 2) + Real.sqrt (3 / 2)) / 2

lemma rho_pos : 0 < rho := by unfold rho; positivity

lemma rho_eq : rho = (1 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
  unfold rho
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_one]
  ring

lemma rho_lt_97 : rho < 97 / 100 := by
  have ha : 0 ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt (3 / 2 : ℝ) := Real.sqrt_nonneg _
  have ha2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hb2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hab2 : (Real.sqrt (1 / 2 : ℝ) * Real.sqrt (3 / 2 : ℝ)) ^ 2 = 3 / 4 := by
    rw [mul_pow, ha2, hb2]
    norm_num
  have hab : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (3 / 2 : ℝ) < 87 / 100 := by
    nlinarith [mul_nonneg ha hb]
  unfold rho
  nlinarith [sq_nonneg (Real.sqrt (1 / 2 : ℝ) + Real.sqrt (3 / 2 : ℝ) - 194 / 100)]

lemma rho_lt_one : rho < 1 := rho_lt_97.trans (by norm_num)

/-- Exact half moment, common to the fair law and the inverse half moment under the tilt. -/
theorem average_sqrt_coefficient (k : ℕ) :
    average k (fun w => Real.sqrt (coefficient k w)) = rho ^ k := by
  induction k with
  | zero => simp [average, coefficient]
  | succ k ih =>
    rw [average_snoc]
    simp only [coefficient, Fin.init_snoc, Fin.snoc_last]
    simp_rw [Real.sqrt_mul (coefficient_pos k _).le]
    simp_rw [mul_comm (Real.sqrt (coefficient k _)) _, average_mul]
    rw [ih]
    simp only [multiplier, Bool.false_eq_true, ↓reduceIte, pow_succ, rho]
    ring

/-- Product Bernoulli law with success probability `3/4`. -/
def tiltedMass : (k : ℕ) → Word k → ℝ
  | 0, _ => 1
  | k + 1, w => tiltedMass k (Fin.init w) * (if w (Fin.last k) then 3 / 4 else 1 / 4)

/-- The density of the tilted law relative to fair words is exactly `A_k`. -/
theorem tiltedMass_eq (k : ℕ) (w : Word k) :
    tiltedMass k w = coefficient k w / 2 ^ k := by
  induction k with
  | zero => simp [tiltedMass, coefficient]
  | succ k ih =>
    rw [tiltedMass, coefficient, ih, pow_succ]
    cases w (Fin.last k) <;> norm_num [multiplier] <;> ring

lemma tiltedMass_nonneg (k : ℕ) (w : Word k) : 0 ≤ tiltedMass k w := by
  rw [tiltedMass_eq]
  exact div_nonneg (coefficient_pos k w).le (by positivity)

theorem change_of_measure (k : ℕ) (f : Word k → ℝ) :
    expectation (tiltedMass k) f = average k (fun w => coefficient k w * f w) := by
  simp only [expectation, tiltedMass_eq, average, div_mul_eq_mul_div, sum_div]

theorem tiltedMass_sum (k : ℕ) : ∑ w, tiltedMass k w = 1 := by
  simpa only [tiltedMass_eq, sum_div, average] using average_coefficient k

def fairPositiveTail (k : ℕ) : ℝ :=
  average k (fun w => if 1 < coefficient k w then 1 else 0)

def tiltedNegativeTail (k : ℕ) : ℝ :=
  expectation (tiltedMass k) (fun w => if coefficient k w < 1 then 1 else 0)

lemma fairPositiveTail_nonneg (k : ℕ) : 0 ≤ fairPositiveTail k := by
  unfold fairPositiveTail average
  positivity

lemma tiltedNegativeTail_nonneg (k : ℕ) : 0 ≤ tiltedNegativeTail k := by
  unfold tiltedNegativeTail expectation
  exact sum_nonneg fun w _ => mul_nonneg (tiltedMass_nonneg k w) (by positivity)

/-- The fair positive tail has the exponential Chernoff bound used in Theorem 2. -/
theorem fairPositiveTail_le (k : ℕ) : fairPositiveTail k ≤ rho ^ k := by
  rw [← average_sqrt_coefficient]
  apply average_mono
  intro w
  split_ifs with h
  · exact Real.one_le_sqrt.mpr h.le
  · exact Real.sqrt_nonneg _

/-- The negative tail under the tilt has the same exponential bound. -/
theorem tiltedNegativeTail_le (k : ℕ) : tiltedNegativeTail k ≤ rho ^ k := by
  rw [tiltedNegativeTail, change_of_measure, ← average_sqrt_coefficient]
  apply average_mono
  intro w
  split_ifs with h
  · simpa only [mul_one] using Real.le_sqrt_self_iff.mpr h.le
  · simpa only [mul_zero] using Real.sqrt_nonneg (coefficient k w)

/-- Index zero denotes the paper's `j=1` summand. -/
def ballotSeriesTerm (n : ℕ) : ℝ :=
  (fairPositiveTail (n + 1) + tiltedNegativeTail (n + 1)) / (n + 1)

lemma ballotSeriesTerm_nonneg (n : ℕ) : 0 ≤ ballotSeriesTerm n := by
  exact div_nonneg (add_nonneg (fairPositiveTail_nonneg _) (tiltedNegativeTail_nonneg _))
    (by positivity)

theorem ballotSeriesTerm_le (n : ℕ) : ballotSeriesTerm n ≤ 2 * rho ^ n := by
  have ht := add_le_add (fairPositiveTail_le (n + 1)) (tiltedNegativeTail_le (n + 1))
  have hd : (1 : ℝ) ≤ (n : ℝ) + 1 := by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  calc
    _ ≤ (rho ^ (n + 1) + rho ^ (n + 1)) / (n + 1) :=
      div_le_div_of_nonneg_right ht (by positivity)
    _ ≤ rho ^ (n + 1) + rho ^ (n + 1) := div_le_self (add_nonneg (pow_nonneg rho_pos.le _) (pow_nonneg rho_pos.le _)) hd
    _ ≤ 2 * rho ^ n := by rw [pow_succ]; nlinarith [pow_nonneg rho_pos.le n, rho_lt_one]

/-- Absolute convergence of the two-tail series defining `C_*`. -/
theorem ballotSeries_summable : Summable ballotSeriesTerm :=
  Summable.of_nonneg_of_le ballotSeriesTerm_nonneg ballotSeriesTerm_le
    ((summable_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left 2)

/-- The paper's ballot constant, with probabilities evaluated on exact finite words. -/
def ballotConstant : ℝ := Real.exp (-(∑' n : ℕ, ballotSeriesTerm n))

theorem ballotConstant_pos : 0 < ballotConstant := Real.exp_pos _

theorem ballotConstant_le_one : ballotConstant ≤ 1 := by
  unfold ballotConstant
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (tsum_nonneg ballotSeriesTerm_nonneg)

/-- An explicit geometric tail bound for the defining series. -/
theorem ballotSeries_tail_bound (m : ℕ) :
    (∑' n : ℕ, ballotSeriesTerm (n + m)) ≤ 2 * rho ^ m / (1 - rho) := by
  have hcomp (n : ℕ) : ballotSeriesTerm (n + m) ≤ (2 * rho ^ m) * rho ^ n := by
    calc
      _ ≤ 2 * rho ^ (n + m) := ballotSeriesTerm_le _
      _ = _ := by rw [pow_add]; ring
  have hsum : Summable (fun n : ℕ => (2 * rho ^ m) * rho ^ n) :=
    (summable_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left _
  have hsum' : Summable (fun n : ℕ => ballotSeriesTerm (n + m)) :=
    Summable.of_nonneg_of_le (fun n => ballotSeriesTerm_nonneg _) hcomp hsum
  calc
    _ ≤ ∑' n : ℕ, (2 * rho ^ m) * rho ^ n := hsum'.tsum_le_tsum hcomp hsum
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one rho_pos.le rho_lt_one]; ring


/-- Exact recursion for the ordinary maximum through the matched shortcut blocks. -/
lemma matchedHeight_succ (k n : ℕ) :
    ordinaryHeight (ordinaryClock (k + 1) n) n =
      max (ordinaryHeight (ordinaryClock k n) n)
        (if Even (accelerated^[k] n) then accelerated^[k + 1] n
         else 2 * accelerated^[k + 1] n) := by
  by_cases he : Even (accelerated^[k] n)
  · have ha : standard (accelerated^[k] n) = accelerated^[k + 1] n := by
      rw [Function.iterate_succ_apply']
      exact (accelerated_eq_standard_of_even he).symm
    rw [ordinaryClock, ite_eq_left he, ordinaryHeight, trajectoryMaximum_succ,
      Function.iterate_succ_apply', ordinaryClock_iterate, ha, ite_eq_left he]
    rfl
  · have hmid : standard^[ordinaryClock k n + 1] n = 2 * accelerated^[k + 1] n := by
      rw [Function.iterate_succ_apply', ordinaryClock_iterate,
        standard_eq_two_mul_accelerated_of_not_even he, Function.iterate_succ_apply']
    have hend := ordinaryClock_iterate (k + 1) n
    simp only [ordinaryClock, ite_eq_right he] at hend
    rw [ordinaryClock, ite_eq_right he, ordinaryHeight,
      show ordinaryClock k n + 2 = (ordinaryClock k n + 1) + 1 by omega,
      trajectoryMaximum_succ, trajectoryMaximum_succ, hmid]
    rw [show ordinaryClock k n + 1 + 1 = ordinaryClock k n + 2 by omega, hend]
    rw [ite_eq_right he, max_assoc, max_eq_left (by omega :
      accelerated^[k + 1] n ≤ 2 * accelerated^[k + 1] n)]
    rfl

/-- The exact finite factor-two bridge used for Theorem 2's matched ordinary clock. -/
theorem matched_height_bounds (k n : ℕ) :
    (2 : ℝ) * shortcutHeight k n - n ≤ ordinaryHeight (ordinaryClock k n) n ∧
      (ordinaryHeight (ordinaryClock k n) n : ℝ) ≤ 2 * shortcutHeight k n := by
  induction k with
  | zero =>
    norm_num [shortcutHeight, ordinaryHeight, ordinaryClock, trajectoryMaximum_zero]
    constructor <;> nlinarith [show (0 : ℝ) ≤ n by positivity]
  | succ k ih =>
    have hs : shortcutHeight (k + 1) n =
        max (shortcutHeight k n) (accelerated^[k + 1] n) := trajectoryMaximum_succ accelerated k n
    rw [matchedHeight_succ, hs]
    by_cases he : Even (accelerated^[k] n)
    · have hsmall : accelerated^[k + 1] n ≤ shortcutHeight k n := by
        have hs : accelerated^[k] n ≤ shortcutHeight k n :=
          iterate_le_trajectoryMaximum accelerated (n := n) (le_refl k)
        have hacc : 2 * accelerated^[k + 1] n = accelerated^[k] n := by
          rw [Function.iterate_succ_apply']
          exact two_mul_accelerated_eq_of_even he
        omega
      rw [ite_eq_left he, max_eq_left hsmall, Nat.cast_max]
      have hx : (accelerated^[k + 1] n : ℝ) ≤ shortcutHeight k n := by exact_mod_cast hsmall
      constructor
      · exact ih.1.trans (le_max_left _ _)
      · apply max_le ih.2
        have hR : (0 : ℝ) ≤ shortcutHeight k n := by positivity
        linarith
    · rw [ite_eq_right he, Nat.cast_max, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
      constructor
      · rcases le_total (shortcutHeight k n) (accelerated^[k + 1] n) with h | h
        · rw [max_eq_right (show (shortcutHeight k n : ℝ) ≤ accelerated^[k + 1] n by exact_mod_cast h)]
          exact (sub_le_self _ (Nat.cast_nonneg n)).trans (le_max_right _ _)
        · rw [max_eq_left (show (accelerated^[k + 1] n : ℝ) ≤ shortcutHeight k n by exact_mod_cast h)]
          exact ih.1.trans (le_max_left _ _)
      · exact max_le (ih.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

/-- Ordinary mean through the start-dependent matched clock `D_k(n)`. -/
def matchedMean (N k : ℕ) : ℝ :=
  (∑ i ∈ range N, (ordinaryHeight (ordinaryClock k (i + 1)) (i + 1) : ℝ) / (i + 1)) / N

/-- The two matched means differ by at most one after applying the factor two. -/
theorem matchedMean_sub_two_shortcutMean (N k : ℕ) (hN : 0 < N) :
    |matchedMean N k - 2 * shortcutMean N k| ≤ 1 := by
  have hterm (i : ℕ) :
      2 * ((shortcutHeight k (i + 1) : ℝ) / (i + 1)) - 1 ≤
          (ordinaryHeight (ordinaryClock k (i + 1)) (i + 1) : ℝ) / (i + 1) ∧
      (ordinaryHeight (ordinaryClock k (i + 1)) (i + 1) : ℝ) / (i + 1) ≤
          2 * ((shortcutHeight k (i + 1) : ℝ) / (i + 1)) := by
    have h := matched_height_bounds k (i + 1)
    simp only [Nat.cast_add, Nat.cast_one] at h
    have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    constructor
    · rw [le_div_iff₀ hp]
      convert h.1 using 1; field_simp
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h.2 hp.le
  have hlo := sum_le_sum (s := range N) (fun i _ => (hterm i).1)
  have hhi := sum_le_sum (s := range N) (fun i _ => (hterm i).2)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at hlo
  simp only [← mul_sum] at hhi
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo' := div_le_div_of_nonneg_right hlo hp.le
  have hhi' := div_le_div_of_nonneg_right hhi hp.le
  rw [sub_div, mul_div_assoc, div_self hp.ne'] at hlo'
  rw [mul_div_assoc] at hhi'
  rw [abs_le]
  constructor <;> dsimp [matchedMean, shortcutMean] <;> linarith


/-- Number of odd multipliers in a finite chronological word. -/
def oddCount : (k : ℕ) → Word k → ℕ
  | 0, _ => 0
  | k + 1, w => oddCount k (Fin.init w) + if w (Fin.last k) then 1 else 0

/-- Closed form matching the paper's `A_j = 3^{J_j}/2^j`. -/
theorem coefficient_closed_form (k : ℕ) (w : Word k) :
    coefficient k w = (3 : ℝ) ^ oddCount k w / 2 ^ k := by
  induction k with
  | zero => simp [coefficient, oddCount]
  | succ k ih =>
    rw [coefficient, oddCount, ih]
    cases w (Fin.last k) <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ, multiplier]
    all_goals norm_num only [Bool.false_eq_true, ↓reduceIte]; ring

/-- The logarithmic random walk `S_k` of Theorem 2. -/
def logWalk (k : ℕ) (w : Word k) : ℝ := Real.log (coefficient k w)

theorem logWalk_eq (k : ℕ) (w : Word k) :
    logWalk k w = oddCount k w * Real.log 3 - k * Real.log 2 := by
  rw [logWalk, coefficient_closed_form,
    Real.log_div (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))
      (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow, Real.log_pow]

/-- There is no zero logarithmic increment sum at a positive time. -/
theorem coefficient_ne_one (k : ℕ) (w : Word (k + 1)) : coefficient (k + 1) w ≠ 1 := by
  rw [coefficient_closed_form]
  intro h
  have he : (3 : ℝ) ^ oddCount (k + 1) w = 2 ^ (k + 1) :=
    (div_eq_one_iff_eq (by positivity)).mp h
  have hn : (3 : ℕ) ^ oddCount (k + 1) w = 2 ^ (k + 1) := by exact_mod_cast he
  have ho : Odd ((3 : ℕ) ^ oddCount (k + 1) w) := (by decide : Odd (3 : ℕ)).pow
  rw [hn] at ho
  have hd : 2 ∣ 2 ^ (k + 1) := by
    exact ⟨2 ^ k, by simp [pow_succ, Nat.mul_comm]⟩
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)

theorem logWalk_ne_zero (k : ℕ) (w : Word (k + 1)) : logWalk (k + 1) w ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (coefficient_pos _ _) (coefficient_ne_one _ _)

theorem fairPositiveTail_log (k : ℕ) :
    fairPositiveTail k = average k (fun w => if 0 < logWalk k w then 1 else 0) := by
  unfold fairPositiveTail logWalk
  simp_rw [Real.log_pos_iff (coefficient_pos k _).le]

theorem tiltedNegativeTail_log (k : ℕ) :
    tiltedNegativeTail k =
      expectation (tiltedMass k) (fun w => if logWalk k w < 0 then 1 else 0) := by
  unfold tiltedNegativeTail logWalk
  simp_rw [Real.log_neg_iff (coefficient_pos k _)]


/-! ## Exact binomial evaluation and numerical certificates -/

/-- Regroup a fair-word observable by its exact binomial count classes. -/
theorem average_oddCount (k : ℕ) (f : ℕ → ℝ) :
    average k (fun w => f (oddCount k w)) =
      (∑ b ∈ range (k + 1), (k.choose b : ℝ) * f b) / 2 ^ k := by
  induction k generalizing f with
  | zero => simp [average, oddCount]
  | succ k ih =>
    rw [average_snoc]
    simp only [oddCount, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [ih f, ih (fun b => f (b + 1)), Finset.sum_choose_succ_mul (fun b _ => f b) k, pow_succ]
    ring

/-- The integer numerator in the paper's two-binomial-tail summand. -/
def binomialNumerator (k : ℕ) : ℕ :=
  ∑ b ∈ range (k + 1), k.choose b * (if 2 ^ k < 3 ^ b then 2 ^ k else 3 ^ b)

lemma coefficient_gt_one_iff (k b : ℕ) :
    1 < (3 : ℝ) ^ b / 2 ^ k ↔ 2 ^ k < 3 ^ b := by
  rw [lt_div_iff₀ (by positivity), one_mul]
  norm_cast

/-- Exact rational formula for each summand; no approximation of logarithms is used. -/
theorem ballotSeriesTerm_binomial (n : ℕ) :
    ballotSeriesTerm n = (binomialNumerator (n + 1) : ℝ) /
      ((n + 1) * (4 : ℝ) ^ (n + 1)) := by
  have hf (w : Word (n + 1)) :
      (if 1 < coefficient (n + 1) w then (1 : ℝ) else 0) +
        coefficient (n + 1) w * (if coefficient (n + 1) w < 1 then 1 else 0) =
      (if 2 ^ (n + 1) < 3 ^ oddCount (n + 1) w then 1
       else (3 : ℝ) ^ oddCount (n + 1) w / 2 ^ (n + 1)) := by
    have hc := coefficient_gt_one_iff (n + 1) (oddCount (n + 1) w)
    rw [← coefficient_closed_form] at hc
    simp only [← hc]
    by_cases h : 1 < coefficient (n + 1) w
    · simp [h, not_lt_of_ge h.le]
    · have hlt : coefficient (n + 1) w < 1 :=
        lt_of_le_of_ne (le_of_not_gt h) (coefficient_ne_one n w)
      simp only [ite_eq_right h, ite_eq_left hlt, mul_one, zero_add]
      exact coefficient_closed_form _ _
  rw [ballotSeriesTerm, fairPositiveTail, tiltedNegativeTail, change_of_measure, ← average_add]
  simp_rw [hf]
  rw [average_oddCount (n + 1) (fun b => if 2 ^ (n + 1) < 3 ^ b then (1 : ℝ)
    else (3 : ℝ) ^ b / 2 ^ (n + 1))]
  have h4 : (4 : ℝ) ^ (n + 1) = (2 ^ (n + 1)) * 2 ^ (n + 1) := by
    rw [← mul_pow]; norm_num
  rw [h4]
  unfold binomialNumerator
  push_cast
  field_simp
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  split_ifs <;> field_simp

/-- Force a closed natural to a numeral before passing it to the next arithmetic
state. This keeps kernel evaluation from rebuilding nested unevaluated states. -/
def withNatValue (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

lemma withNatValue_eq (n : ℕ) (f : ℕ → ℕ) : withNatValue n f = f n := by
  cases n <;> rfl

/-- A linear-time binomial-row evaluator, with the current binomial coefficient
and power of three carried explicitly. -/
def binomialNumeratorLoop (k q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | r + 1, b, c, p =>
      withNatValue b fun b => withNatValue c fun c => withNatValue p fun p =>
        c * (if q < p then q else p) +
          binomialNumeratorLoop k q r (b + 1) (c * (k - b) / (b + 1)) (p * 3)

def fastBinomialNumerator (k : ℕ) : ℕ :=
  withNatValue k fun k => withNatValue (2 ^ k) fun q =>
    binomialNumeratorLoop k q (k + 1) 0 1 1

lemma binomialNumeratorLoop_eq (k r b : ℕ) :
    binomialNumeratorLoop k (2 ^ k) r b (k.choose b) (3 ^ b) =
      ∑ i ∈ range r, k.choose (b + i) *
        (if 2 ^ k < 3 ^ (b + i) then 2 ^ k else 3 ^ (b + i)) := by
  induction r generalizing b with
  | zero => simp [binomialNumeratorLoop]
  | succ r ih =>
    have hc : k.choose b * (k - b) / (b + 1) = k.choose (b + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    rw [binomialNumeratorLoop, withNatValue_eq, withNatValue_eq, withNatValue_eq,
      hc, ← pow_succ, ih, sum_range_succ']
    simp only [add_zero, Nat.add_left_comm, Nat.add_comm]

theorem fastBinomialNumerator_eq (k : ℕ) : fastBinomialNumerator k = binomialNumerator k := by
  simpa only [fastBinomialNumerator, withNatValue_eq, binomialNumerator, Nat.choose_zero_right, pow_zero, zero_add]
    using binomialNumeratorLoop_eq k (k + 1) 0


/-- A fixed rational contraction factor for reproducible integer certificates. -/
def certificateRatio : ℝ := 97 / 100

lemma ballotSeriesTerm_le_sharp (n : ℕ) :
    ballotSeriesTerm n ≤ 2 * certificateRatio ^ (n + 1) / (n + 1) := by
  have hp : rho ^ (n + 1) ≤ certificateRatio ^ (n + 1) :=
    pow_le_pow_left₀ rho_pos.le rho_lt_97.le _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (add_le_add (fairPositiveTail_le _) (tiltedNegativeTail_le _)).trans (by linarith)

/-- The precise rational tail bound `t_m` stated in the paper. -/
theorem ballotSeries_tail_bound_sharp (m : ℕ) :
    (∑' n : ℕ, ballotSeriesTerm (n + m)) ≤
      2 * certificateRatio ^ (m + 1) / ((m + 1) * (1 - certificateRatio)) := by
  have hq : 0 ≤ certificateRatio := by norm_num [certificateRatio]
  have hq' : certificateRatio < 1 := by norm_num [certificateRatio]
  have hcomp (n : ℕ) : ballotSeriesTerm (n + m) ≤
      (2 * certificateRatio ^ (m + 1) / (m + 1)) * certificateRatio ^ n := by
    calc
      _ ≤ 2 * certificateRatio ^ (n + m + 1) / (n + m + 1) := by
        simpa only [Nat.cast_add] using ballotSeriesTerm_le_sharp (n + m)
      _ ≤ 2 * certificateRatio ^ (n + m + 1) / (m + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      _ = _ := by rw [show n + m + 1 = (m + 1) + n by omega, pow_add]; ring
  have hsum := (summable_geometric_of_lt_one hq hq').mul_left
    (2 * certificateRatio ^ (m + 1) / (m + 1))
  have hs := Summable.of_nonneg_of_le (fun n => ballotSeriesTerm_nonneg (n + m)) hcomp hsum
  calc
    _ ≤ _ := hs.tsum_le_tsum hcomp hsum
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- An integer lower approximation to one summand, on a prescribed fixed mesh. -/
def ballotScaledTerm (n P : ℕ) : ℕ :=
  P * fastBinomialNumerator (n + 1) / ((n + 1) * 4 ^ (n + 1))

/-- Accumulate rounded-down summands without rational normalization overhead. -/
def ballotScaledPartial : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, P => ballotScaledPartial m P + ballotScaledTerm m P

lemma ballotScaledTerm_bounds (n P : ℕ) (hP : 0 < P) :
    (ballotScaledTerm n P : ℝ) / P ≤ ballotSeriesTerm n ∧
      ballotSeriesTerm n ≤ ((ballotScaledTerm n P : ℝ) + 1) / P := by
  let a := fastBinomialNumerator (n + 1)
  let D := (n + 1) * 4 ^ (n + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hs : ballotSeriesTerm n = (a : ℝ) / D := by
    rw [ballotSeriesTerm_binomial, ← fastBinomialNumerator_eq]
    dsimp [a, D]
    push_cast
    rfl
  have hlo : (ballotScaledTerm n P : ℝ) * D ≤ (P : ℝ) * a := by
    exact_mod_cast Nat.div_mul_le_self (P * a) D
  have hhi : (P : ℝ) * a < (D : ℝ) * ((ballotScaledTerm n P : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (P * a) hD
  rw [hs]
  constructor
  · apply (div_le_div_iff₀ hPr hDr).mpr
    nlinarith
  · apply (div_le_div_iff₀ hDr hPr).mpr
    nlinarith

lemma ballotScaledPartial_bounds (m P : ℕ) (hP : 0 < P) :
    (ballotScaledPartial m P : ℝ) / P ≤ ∑ n ∈ range m, ballotSeriesTerm n ∧
      (∑ n ∈ range m, ballotSeriesTerm n) ≤ ((ballotScaledPartial m P : ℝ) + m) / P := by
  induction m with
  | zero => simp [ballotScaledPartial]
  | succ m ih =>
    have ht := ballotScaledTerm_bounds m P hP
    simp only [ballotScaledPartial, sum_range_succ, Nat.cast_add, Nat.cast_one, add_div] at *
    constructor <;> linarith


/-- One bounded block of the fixed-mesh certificate. -/
def ballotScaledBlock (start : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, P => ballotScaledBlock start m P + ballotScaledTerm (start + m) P

lemma ballotScaledPartial_add (s m P : ℕ) :
    ballotScaledPartial (s + m) P = ballotScaledPartial s P + ballotScaledBlock s m P := by
  induction m with
  | zero => simp [ballotScaledBlock]
  | succ m ih => simp [ballotScaledPartial, ballotScaledBlock, ih, Nat.add_assoc]

lemma ballotScaledPartial_blocks (r b P : ℕ) :
    ballotScaledPartial (b * r) P =
      ∑ i ∈ range b, ballotScaledBlock (i * r) r P := by
  induction b with
  | zero => simp [ballotScaledPartial]
  | succ b ih => rw [Nat.succ_mul, ballotScaledPartial_add, ih, sum_range_succ]


/-- Lower and upper rational cutoffs for one quarter of the exponent. -/
def exponentCertificateLower : ℚ := 554527978414066417716360587423322022553794 / 10 ^ 42
def exponentCertificateUpper : ℚ := 554527978414066417716360587423322142888408 / 10 ^ 42

def exponentialTaylor (m : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ range m, x ^ i / (i.factorial : ℚ)

lemma exponentialTaylor_cast (m : ℕ) (x : ℚ) :
    (exponentialTaylor m x : ℝ) = ∑ i ∈ range m, (x : ℝ) ^ i / (i.factorial : ℝ) := by
  simp only [exponentialTaylor]
  push_cast
  rfl

/-- A uniform Taylor error sufficient for the displayed decimal precision. -/
lemma exponentialTaylor_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - ∑ i ∈ range 85, x ^ i / (i.factorial : ℝ)| ≤ 2 / (Nat.factorial 85 : ℝ) := by
  have hpow : |x| ^ 85 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  calc
    _ ≤ |x| ^ 85 * ((86 : ℝ) / ((Nat.factorial 85 : ℝ) * 85)) :=
      Real.exp_bound hx (by decide : 0 < (85 : ℕ))
    _ ≤ 1 * ((86 : ℝ) / ((Nat.factorial 85 : ℝ) * 85)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ 2 / (Nat.factorial 85 : ℝ) := by norm_num

lemma exponentialTaylor_bounds (x : ℚ) (hx : |(x : ℝ)| ≤ 1) :
    ((exponentialTaylor 85 x - 2 / (Nat.factorial 85 : ℚ) : ℚ) : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤ ((exponentialTaylor 85 x + 2 / (Nat.factorial 85 : ℚ) : ℚ) : ℝ) := by
  have h := exponentialTaylor_error hx
  rw [← exponentialTaylor_cast] at h
  rw [abs_le] at h
  push_cast
  constructor <;> linarith

lemma ballotConstant_bounds_of_exponent_bounds {a b : ℝ}
    (h : 4 * a ≤ ∑' n : ℕ, ballotSeriesTerm n) (h' : (∑' n : ℕ, ballotSeriesTerm n) ≤ 4 * b) :
    Real.exp (-b) ^ 4 ≤ ballotConstant ∧ ballotConstant ≤ Real.exp (-a) ^ 4 := by
  have he (x : ℝ) : Real.exp (-x) ^ 4 = Real.exp (-(4 * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, he, ballotConstant]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩


namespace Spitzer

/- The finite projection argument follows Wendel's algebraic proof:
J. G. Wendel, Spitzer's formula: a short proof, Proc. AMS 9 (1958), 905-908,
https://doi.org/10.1090/S0002-9939-1958-0103531-2.
All measure algebra and formal-series identities used here are proved below. -/

open scoped NNReal

/-- Finite signed laws of a nonnegative running record and endpoint. -/
abbrev RecordAlgebra := MonoidAlgebra ℝ (ℝ≥0 × ℝ≥0)

def clamp (x : ℝ≥0 × ℝ≥0) : ℝ≥0 × ℝ≥0 := (max x.1 x.2, x.2)

/-- Update the running record after multiplying in one more endpoint step. -/
def projection : RecordAlgebra →ₗ[ℝ] RecordAlgebra :=
  MonoidAlgebra.mapDomainLinearMap ℝ ℝ clamp

lemma projection_single (x : ℝ≥0 × ℝ≥0) (c : ℝ) :
    projection (MonoidAlgebra.single x c) = MonoidAlgebra.single (clamp x) c := by
  simp [projection]

lemma projection_one : projection 1 = 1 := by
  change projection (MonoidAlgebra.single (1, 1) 1) = MonoidAlgebra.single (1, 1) 1
  simp [projection_single, clamp]

lemma projection_baxter_single (x y : ℝ≥0 × ℝ≥0) (c d : ℝ) :
    projection (MonoidAlgebra.single x c) * projection (MonoidAlgebra.single y d) +
      projection (MonoidAlgebra.single x c * MonoidAlgebra.single y d) =
    projection (projection (MonoidAlgebra.single x c) * MonoidAlgebra.single y d) +
      projection (MonoidAlgebra.single x c * projection (MonoidAlgebra.single y d)) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨u, v⟩
  simp only [projection_single, MonoidAlgebra.single_mul_single]
  rcases le_total b a with h | h <;> rcases le_total v u with h' | h'
  · have hh : b * v ≤ a * u := mul_le_mul h h' (by positivity) (by positivity)
    simp [clamp, max_eq_left h, max_eq_left h', max_eq_left hh]
  · have hh : b * v ≤ a * v := mul_le_mul_of_nonneg_right h (by positivity)
    simp [clamp, max_eq_left h, max_eq_right h', max_eq_left hh, add_comm]
  · have hh : b * v ≤ b * u := mul_le_mul_of_nonneg_left h' (by positivity)
    simp [clamp, max_eq_right h, max_eq_left h', max_eq_left hh]
  · have hh : a * u ≤ b * v := mul_le_mul h h' (by positivity) (by positivity)
    have ha : a * v ≤ b * v := mul_le_mul_of_nonneg_right h (by positivity)
    have hu : b * u ≤ b * v := mul_le_mul_of_nonneg_left h' (by positivity)
    simp [clamp, max_eq_right h, max_eq_right h', max_eq_right hh,
      max_eq_right ha, max_eq_right hu]

/-- The finite-law Baxter identity underlying Spitzer's formula. -/
theorem projection_baxter (x y : RecordAlgebra) :
    projection x * projection y + projection (x * y) =
      projection (projection x * y) + projection (x * projection y) := by
  induction x using MonoidAlgebra.induction_linear generalizing y with
  | zero => simp
  | add x z hx hz =>
    simp only [map_add, add_mul]
    linear_combination hx y + hz y
  | single x c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz =>
      simp only [map_add, mul_add]
      linear_combination hy + hz
    | single y d => exact projection_baxter_single x y c d

/-- Iterated finite-law record projection. -/
def projectedPowers (a : RecordAlgebra) : ℕ → RecordAlgebra
  | 0 => 1
  | n + 1 => projection (a * projectedPowers a n)

/-- Finite coefficient form of Spitzer's identity, before applying a character. -/
theorem projectedPowers_newton (a : RecordAlgebra) (n : ℕ) :
    (n + 1 : ℝ) • projectedPowers a (n + 1) =
      ∑ k ∈ range (n + 1), projection (a ^ (k + 1)) * projectedPowers a (n - k) := by
  induction n with
  | zero => simp [projectedPowers]
  | succ n ih =>
    let H (k : ℕ) := projection (a ^ (k + 1) * projectedPowers a (n + 1 - k))
    have hstep (k : ℕ) (hk : k ∈ range (n + 1)) :
        projection (a ^ (k + 1)) * projectedPowers a (n + 1 - k) =
          projection (a * (projection (a ^ (k + 1)) * projectedPowers a (n - k))) +
            (H k - H (k + 1)) := by
      have hi : n + 1 - k = (n - k) + 1 := by have := mem_range.mp hk; omega
      have hj : n + 1 - (k + 1) = n - k := by omega
      have hb := projection_baxter (a ^ (k + 1)) (a * projectedPowers a (n - k))
      have he : projection (a ^ (k + 1) * (a * projectedPowers a (n - k))) =
          projection (a ^ (k + 1 + 1) * projectedPowers a (n - k)) := by
        congr 1; ring
      have he' : projection (projection (a ^ (k + 1)) * (a * projectedPowers a (n - k))) =
          projection (a * (projection (a ^ (k + 1)) * projectedPowers a (n - k))) := by
        congr 1; ring
      rw [he, he'] at hb
      dsimp [H]
      rw [hi, hj, projectedPowers]
      linear_combination hb
    have hs : (∑ k ∈ range (n + 1),
        projection (a ^ (k + 1)) * projectedPowers a (n + 1 - k)) =
      (∑ k ∈ range (n + 1),
        projection (a * (projection (a ^ (k + 1)) * projectedPowers a (n - k)))) +
        ∑ k ∈ range (n + 1), (H k - H (k + 1)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl hstep
    have hf : (∑ k ∈ range (n + 1),
        projection (a * (projection (a ^ (k + 1)) * projectedPowers a (n - k)))) =
        (n + 1 : ℝ) • projectedPowers a (n + 1 + 1) := by
      rw [← map_sum, ← mul_sum, ← ih]
      simp only [mul_smul_comm, map_smul]
      rfl
    rw [sum_range_succ, hs, hf, sum_range_sub' H]
    simp only [H, Nat.sub_zero, Nat.sub_self, zero_add, pow_one, projectedPowers,
      mul_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

/-- The fair two-point multiplier law. -/
def nnMultiplier (b : Bool) : ℝ≥0 := ⟨multiplier b, (multiplier_pos b).le⟩

def stepLaw : RecordAlgebra :=
  (1 / 2 : ℝ) • ∑ b : Bool, MonoidAlgebra.single (1, nnMultiplier b) (1 : ℝ)

def wordLaw (k : ℕ) (g : Word k → ℝ≥0 × ℝ≥0) : RecordAlgebra :=
  (1 / (2 : ℝ) ^ k) • ∑ w, MonoidAlgebra.single (g w) (1 : ℝ)

lemma wordLaw_zero (g : Word 0 → ℝ≥0 × ℝ≥0) :
    wordLaw 0 g = MonoidAlgebra.single (g Fin.elim0) 1 := by
  have hg (w : Word 0) : g w = g Fin.elim0 := congrArg g (Subsingleton.elim _ _)
  simp [wordLaw, hg, Word]

lemma wordLaw_snoc (k : ℕ) (g : Word (k + 1) → ℝ≥0 × ℝ≥0) :
    wordLaw (k + 1) g =
      (1 / 2 : ℝ) • ∑ b : Bool, wordLaw k (fun w => g (Fin.snoc w b)) := by
  have he := (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp
    (fun w => MonoidAlgebra.single (g w) (1 : ℝ))
  simp only [Fintype.sum_prod_type] at he
  dsimp [Fin.snocEquiv] at he
  unfold wordLaw
  rw [← he]
  have hc : 1 / (2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 ^ k) := by rw [pow_succ]; ring
  rw [hc]
  simp only [smul_sum, mul_smul]
  simp

lemma mapped_step_wordLaw (f : (ℝ≥0 × ℝ≥0) → (ℝ≥0 × ℝ≥0))
    (k : ℕ) (g : Word k → ℝ≥0 × ℝ≥0) :
    MonoidAlgebra.mapDomainLinearMap ℝ ℝ f (stepLaw * wordLaw k g) =
      wordLaw (k + 1) (fun w => f ((1, nnMultiplier (w (Fin.last k))) * g (Fin.init w))) := by
  rw [wordLaw_snoc]
  simp only [stepLaw, wordLaw, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum,
    map_smul, map_sum, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.mapDomainLinearMap_single, one_mul, Fin.init_snoc, Fin.snoc_last]
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  simp only [mul_comm (1 / (2 : ℝ) ^ k) (1 / 2 : ℝ)]

/-- Exact nonnegative state carried by a word. -/
def jointState (k : ℕ) (w : Word k) : ℝ≥0 × ℝ≥0 :=
  (⟨wordMaximum k w, (wordMaximum_pos k w).le⟩,
   ⟨coefficient k w, (coefficient_pos k w).le⟩)

def endpointState (k : ℕ) (w : Word k) : ℝ≥0 × ℝ≥0 :=
  (1, ⟨coefficient k w, (coefficient_pos k w).le⟩)

lemma jointState_snoc (k : ℕ) (w : Word (k + 1)) :
    jointState (k + 1) w =
      clamp ((1, nnMultiplier (w (Fin.last k))) * jointState k (Fin.init w)) := by
  apply Prod.ext <;> apply Subtype.ext
  · change max (wordMaximum k (Fin.init w))
      (coefficient k (Fin.init w) * multiplier (w (Fin.last k))) =
      max (1 * wordMaximum k (Fin.init w))
        (multiplier (w (Fin.last k)) * coefficient k (Fin.init w))
    rw [one_mul, mul_comm (multiplier (w (Fin.last k)))]
  · change coefficient k (Fin.init w) * multiplier (w (Fin.last k)) =
      multiplier (w (Fin.last k)) * coefficient k (Fin.init w)
    ring

lemma endpointState_snoc (k : ℕ) (w : Word (k + 1)) :
    endpointState (k + 1) w =
      (1, nnMultiplier (w (Fin.last k))) * endpointState k (Fin.init w) := by
  apply Prod.ext
  · simp [endpointState]
  · apply Subtype.ext
    change coefficient k (Fin.init w) * multiplier (w (Fin.last k)) =
      multiplier (w (Fin.last k)) * coefficient k (Fin.init w)
    ring

/-- The projected convolution recursion is the actual finite running-maximum law. -/
theorem projectedPowers_wordLaw (k : ℕ) :
    projectedPowers stepLaw k = wordLaw k (jointState k) := by
  induction k with
  | zero =>
    simp [projectedPowers, wordLaw_zero, jointState, wordMaximum, coefficient]
    rfl
  | succ k ih =>
    rw [projectedPowers, ih, projection, mapped_step_wordLaw]
    congr 1
    funext w
    exact (jointState_snoc k w).symm

theorem powers_wordLaw (k : ℕ) : stepLaw ^ k = wordLaw k (endpointState k) := by
  induction k with
  | zero =>
    simp [wordLaw_zero, endpointState, coefficient]
    rfl
  | succ k ih =>
    have hm := mapped_step_wordLaw id k (endpointState k)
    have hid (x : RecordAlgebra) : MonoidAlgebra.mapDomainLinearMap ℝ ℝ id x = x := by
      simp [MonoidAlgebra.mapDomainLinearMap]
    rw [hid] at hm
    rw [pow_succ', ih, hm]
    congr 1
    funext w
    exact (endpointState_snoc k w).symm

def firstCharacter : (ℝ≥0 × ℝ≥0) →* ℝ where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := by simp

def evaluate : RecordAlgebra →ₐ[ℝ] ℝ := MonoidAlgebra.lift ℝ ℝ _ firstCharacter

lemma evaluate_wordLaw (k : ℕ) (g : Word k → ℝ≥0 × ℝ≥0) :
    evaluate (wordLaw k g) = average k (fun w => (g w).1) := by
  simp [evaluate, wordLaw, average, MonoidAlgebra.lift_single,
    firstCharacter, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

theorem evaluate_projectedPowers (k : ℕ) :
    evaluate (projectedPowers stepLaw k) = average k (wordMaximum k) := by
  rw [projectedPowers_wordLaw, evaluate_wordLaw]
  rfl

theorem evaluate_projected_power (k : ℕ) :
    evaluate (projection (stepLaw ^ k)) =
      average k (fun w => max 1 (coefficient k w)) := by
  rw [powers_wordLaw]
  have hp : projection (wordLaw k (endpointState k)) =
      wordLaw k (fun w => clamp (endpointState k w)) := by
    simp [wordLaw, projection]
  rw [hp, evaluate_wordLaw]
  rfl


end Spitzer

/-- The one-time transform in Spitzer's identity, evaluated by the two tilted tails. -/
theorem average_max_coefficient (n : ℕ) :
    average (n + 1) (fun w => max 1 (coefficient (n + 1) w)) =
      2 - fairPositiveTail (n + 1) - tiltedNegativeTail (n + 1) := by
  have hp (w : Word (n + 1)) :
      (max 1 (coefficient (n + 1) w) +
        (if 1 < coefficient (n + 1) w then (1 : ℝ) else 0)) +
        coefficient (n + 1) w * (if coefficient (n + 1) w < 1 then 1 else 0) =
      1 + coefficient (n + 1) w := by
    by_cases h : 1 < coefficient (n + 1) w
    · simp [max_eq_right h.le, h, not_lt_of_ge h.le, add_comm]
    · have h' : coefficient (n + 1) w < 1 :=
        lt_of_le_of_ne (le_of_not_gt h) (coefficient_ne_one n w)
      simp [max_eq_left h'.le, h, h']
  have he := congrArg (average (n + 1)) (funext hp)
  simp only [average_add, average_const, average_coefficient] at he
  have hn : average (n + 1) (fun w => coefficient (n + 1) w *
      (if coefficient (n + 1) w < 1 then (1 : ℝ) else 0)) = tiltedNegativeTail (n + 1) :=
    (change_of_measure _ _).symm
  rw [hn] at he
  change average (n + 1) (fun w => max 1 (coefficient (n + 1) w)) +
    fairPositiveTail (n + 1) + tiltedNegativeTail (n + 1) = 1 + 1 at he
  linarith

/-- Spitzer's identity in exact finite coefficient form for the fair multiplier maximum.
It uniquely determines every finite mean, without a limiting or integrability premise. -/
theorem spitzer_coefficient_identity (n : ℕ) :
    (n + 1 : ℝ) * average (n + 1) (wordMaximum (n + 1)) =
      ∑ k ∈ range (n + 1),
        (2 - fairPositiveTail (k + 1) - tiltedNegativeTail (k + 1)) *
          average (n - k) (wordMaximum (n - k)) := by
  have h := congrArg Spitzer.evaluate (Spitzer.projectedPowers_newton Spitzer.stepLaw n)
  simp only [map_smul, map_sum, map_mul, smul_eq_mul,
    Spitzer.evaluate_projectedPowers, Spitzer.evaluate_projected_power] at h
  simpa only [average_max_coefficient] using h



/-! ## Decreasing record rewards and the nominal linear growth rate -/

lemma init_cons (k : ℕ) (b : Bool) (w : Word (k + 1)) :
    Fin.init (Fin.cons (α := fun _ => Bool) b w) = Fin.cons (α := fun _ => Bool) b (Fin.init w) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma coefficient_cons (k : ℕ) (b : Bool) (w : Word k) :
    coefficient (k + 1) (Fin.cons (α := fun _ => Bool) b w) = multiplier b * coefficient k w := by
  induction k with
  | zero => simp [coefficient]
  | succ k ih =>
    change coefficient (k + 1) (Fin.init (Fin.cons (α := fun _ => Bool) b w)) *
        multiplier ((Fin.cons (α := fun _ => Bool) b w) (Fin.last (k + 1))) = _
    rw [init_cons, Fin.cons_last, ih]
    change (multiplier b * coefficient k (Fin.init w)) * multiplier (w (Fin.last k)) =
      multiplier b * (coefficient k (Fin.init w) * multiplier (w (Fin.last k)))
    ring

lemma wordMaximum_cons (k : ℕ) (b : Bool) (w : Word k) :
    wordMaximum (k + 1) (Fin.cons (α := fun _ => Bool) b w) = max 1 (multiplier b * wordMaximum k w) := by
  induction k with
  | zero => simp [wordMaximum, coefficient]
  | succ k ih =>
    change max (wordMaximum (k + 1) (Fin.init (Fin.cons (α := fun _ => Bool) b w)))
        (coefficient (k + 1 + 1) (Fin.cons (α := fun _ => Bool) b w)) =
      max 1 (multiplier b * max (wordMaximum k (Fin.init w)) (coefficient (k + 1) w))
    rw [init_cons, ih, coefficient_cons, mul_max_of_nonneg _ _ (multiplier_pos b).le]
    exact max_assoc _ _ _

lemma average_cons (k : ℕ) (f : Word (k + 1) → ℝ) :
    average (k + 1) f =
      (average k (fun w => f (Fin.cons (α := fun _ => Bool) false w)) +
       average k (fun w => f (Fin.cons (α := fun _ => Bool) true w))) / 2 := by
  have he := (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp f
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at he
  dsimp [Fin.consEquiv] at he
  dsimp [average]
  rw [← he, pow_succ]
  ring

def nominalMean (k : ℕ) : ℝ := average k (wordMaximum k)

def recordIncrement (k : ℕ) (w : Word (k + 1)) : ℝ :=
  wordMaximum (k + 1) w - wordMaximum k (Fin.init w)

def recordIncrementMean (k : ℕ) : ℝ := average (k + 1) (recordIncrement k)

lemma recordIncrement_nonneg (k : ℕ) (w : Word (k + 1)) : 0 ≤ recordIncrement k w :=
  sub_nonneg.mpr (le_max_left _ _)

lemma recordIncrementMean_eq (k : ℕ) :
    recordIncrementMean k = nominalMean (k + 1) - nominalMean k := by
  change average (k + 1) (fun w => wordMaximum (k + 1) w - wordMaximum k (Fin.init w)) = _
  rw [average_sub, average_init]
  rfl

lemma recordIncrementMean_nonneg (k : ℕ) : 0 ≤ recordIncrementMean k := by
  have h := average_mono (recordIncrement_nonneg k)
  simpa only [average_const, recordIncrementMean] using h

/-- Prepending a multiplier can only reduce its scaled contribution to a new record. -/
lemma recordIncrement_cons_le (k : ℕ) (b : Bool) (w : Word (k + 1)) :
    recordIncrement (k + 1) (Fin.cons (α := fun _ => Bool) b w) ≤ multiplier b * recordIncrement k w := by
  unfold recordIncrement
  rw [wordMaximum_cons, init_cons, wordMaximum_cons]
  have h := max_sub_max_le_max (1 : ℝ) (multiplier b * wordMaximum (k + 1) w)
    1 (multiplier b * wordMaximum k (Fin.init w))
  have hp : 0 ≤ multiplier b *
      (wordMaximum (k + 1) w - wordMaximum k (Fin.init w)) :=
    mul_nonneg (multiplier_pos b).le (recordIncrement_nonneg k w)
  calc
    _ ≤ _ := h
    _ = _ := by rw [sub_self, ← mul_sub, max_eq_right hp]

/-- Concavity of the nominal expected maximum, proved at the exact finite-word level. -/
theorem recordIncrementMean_antitone : Antitone recordIncrementMean := by
  apply antitone_nat_of_succ_le
  intro k
  have hb (b : Bool) :
      average (k + 1) (fun w => recordIncrement (k + 1) (Fin.cons (α := fun _ => Bool) b w)) ≤
        multiplier b * recordIncrementMean k := by
    have h := average_mono (recordIncrement_cons_le k b)
    simpa only [average_mul, recordIncrementMean] using h
  have hf := hb false
  have ht := hb true
  rw [recordIncrementMean, average_cons]
  norm_num [multiplier] at hf ht
  linarith

lemma recordIncrementMean_zero : recordIncrementMean 0 = 1 / 4 := by
  rw [recordIncrementMean_eq, nominalMean, average_snoc]
  norm_num [nominalMean, average, wordMaximum, coefficient, multiplier, Fin.snoc_zero]

lemma recordIncrementMean_le_one (k : ℕ) : recordIncrementMean k ≤ 1 := by
  have h := recordIncrementMean_antitone (Nat.zero_le k)
  rw [recordIncrementMean_zero] at h
  linarith

def recordSlope : ℝ := ⨅ k : ℕ, recordIncrementMean k

theorem recordIncrementMean_tendsto : Tendsto recordIncrementMean atTop (𝓝 recordSlope) :=
  tendsto_atTop_ciInf recordIncrementMean_antitone
    ⟨0, by rintro _ ⟨k, rfl⟩; exact recordIncrementMean_nonneg k⟩

lemma nominalMean_eq_sum_records (k : ℕ) :
    nominalMean k = 1 + ∑ i ∈ range k, recordIncrementMean i := by
  simp only [recordIncrementMean_eq, sum_range_sub]
  have h0 : nominalMean 0 = 1 := by simp [nominalMean, average, wordMaximum]
  rw [h0]
  ring

/-- The finite-word mean has a genuine linear growth rate; its identification with
`ballotConstant` additionally uses the analytic form of Spitzer's identity. -/
theorem nominalMean_ratio_tendsto :
    Tendsto (fun k : ℕ => nominalMean k / k) atTop (𝓝 recordSlope) := by
  have h := tendsto_inv_atTop_nhds_zero_nat.add recordIncrementMean_tendsto.cesaro
  simp only [zero_add] at h
  convert h using 1
  funext k
  rw [nominalMean_eq_sum_records]
  ring

lemma gamma_le_recordSlope : gamma ≤ recordSlope := by
  apply ge_of_tendsto nominalMean_ratio_tendsto
  filter_upwards [eventually_ge_atTop 1] with k hk
  apply (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr
  have h := finite_multiplier_maximum k
  change 1 + gamma * k ≤ nominalMean k at h
  linarith



lemma recordSlope_pos : 0 < recordSlope := gamma_pos.trans_le gamma_le_recordSlope

lemma nominalMean_nonneg (k : ℕ) : 0 ≤ nominalMean k := by
  rw [nominalMean_eq_sum_records]
  exact add_nonneg (by norm_num) (sum_nonneg (fun i _ => recordIncrementMean_nonneg i))

lemma nominalMean_le (k : ℕ) : nominalMean k ≤ k + 1 := by
  rw [nominalMean_eq_sum_records]
  calc
    _ ≤ 1 + ∑ i ∈ range k, (1 : ℝ) :=
      add_le_add (le_refl 1) (sum_le_sum (fun i _ => recordIncrementMean_le_one i))
    _ = _ := by simp; ring

/-! ## Spitzer's exponential generating identity as a formal power series -/

/-- The exponent `∑_{j≥1} z^j E[max(1,A_j)]/j`; the zero coefficient vanishes. -/
def spitzerExponent : PowerSeries ℝ := PowerSeries.mk (fun n =>
  average n (fun w => max 1 (coefficient n w)) / n)

lemma spitzerExponent_zero : PowerSeries.constantCoeff spitzerExponent = 0 := by
  simp [spitzerExponent]

lemma powerSeries_linearODE_unique (F G H : PowerSeries ℝ)
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : PowerSeries.derivative F = H * F)
    (hG : PowerSeries.derivative G = H * G) : F = G := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hf := congrArg (PowerSeries.coeff n) hF
      have hg := congrArg (PowerSeries.coeff n) hG
      rw [PowerSeries.coeff_derivative] at hf hg
      have he : PowerSeries.coeff n (H * F) = PowerSeries.coeff n (H * G) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply sum_congr rfl
        intro ij hij
        have hs := HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ih ij.2 (by omega)]
      have hm : PowerSeries.coeff (n + 1) F * (n + 1) =
          PowerSeries.coeff (n + 1) G * (n + 1) := hf.trans (he.trans hg.symm)
      exact mul_right_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0) hm

/-- Spitzer's complete exponential identity for all finite maximum coefficients.
Substitution is formal, so this statement needs no analytic convergence premise. -/
theorem spitzer_formal_identity :
    PowerSeries.mk nominalMean = PowerSeries.subst spitzerExponent (PowerSeries.exp ℝ) := by
  let H : PowerSeries ℝ := PowerSeries.mk (fun n =>
    average (n + 1) (fun w => max 1 (coefficient (n + 1) w)))
  have he : PowerSeries.derivative spitzerExponent = H := by
    apply PowerSeries.ext
    intro n
    simp only [spitzerExponent, PowerSeries.coeff_derivative, PowerSeries.coeff_mk, H]
    field_simp
    simp only [Nat.cast_add, Nat.cast_one]
  have hf : PowerSeries.derivative (PowerSeries.mk nominalMean) =
      H * PowerSeries.mk nominalMean := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk, H]
    have hh := spitzer_coefficient_identity n
    simp only [nominalMean, average_max_coefficient] at *
    convert hh using 1; ring
  have hsub : PowerSeries.HasSubst spitzerExponent :=
    PowerSeries.HasSubst.of_constantCoeff_zero' spitzerExponent_zero
  have hg : PowerSeries.derivative (PowerSeries.subst spitzerExponent (PowerSeries.exp ℝ)) =
      H * PowerSeries.subst spitzerExponent (PowerSeries.exp ℝ) := by
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, he, mul_comm]
  apply powerSeries_linearODE_unique _ _ H _ hf hg
  rw [PowerSeries.constantCoeff_mk]
  change nominalMean 0 = MvPowerSeries.constantCoeff
    (PowerSeries.subst spitzerExponent (PowerSeries.exp ℝ))
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (show MvPowerSeries.constantCoeff spitzerExponent = 0 from spitzerExponent_zero)]
  simp [nominalMean, average, wordMaximum]

/-! ## The tilted ordinary clock -/

lemma tilted_expectation_const (k : ℕ) (c : ℝ) :
    expectation (tiltedMass k) (fun _ => c) = c := by
  simp only [expectation, ← sum_mul, tiltedMass_sum, one_mul]

lemma tilted_expectation_snoc (k : ℕ) (f : Word (k + 1) → ℝ) :
    expectation (tiltedMass (k + 1)) f =
      1 / 4 * expectation (tiltedMass k) (fun w => f (Fin.snoc w false)) +
      3 / 4 * expectation (tiltedMass k) (fun w => f (Fin.snoc w true)) := by
  rw [change_of_measure, average_snoc]
  simp only [coefficient, Fin.init_snoc, Fin.snoc_last]
  have he (b : Bool) :
      average k (fun w => coefficient k w * multiplier b * f (Fin.snoc w b)) =
      multiplier b * expectation (tiltedMass k) (fun w => f (Fin.snoc w b)) := by
    rw [change_of_measure, ← average_mul]
    congr 1
    funext w
    ring
  rw [he, he]
  norm_num [multiplier]
  ring

theorem tilted_oddCount_mean (k : ℕ) :
    expectation (tiltedMass k) (fun w => (oddCount k w : ℝ)) = 3 / 4 * k := by
  induction k with
  | zero => simp [oddCount, tilted_expectation_const]
  | succ k ih =>
    rw [tilted_expectation_snoc]
    simp only [oddCount, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
      add_zero, Nat.cast_add, Nat.cast_one]
    rw [expectation_add, tilted_expectation_const, ih]
    ring

/-- Exact variance of the Bernoulli-`3/4` odd count. -/
theorem tilted_oddCount_variance (k : ℕ) :
    expectation (tiltedMass k) (fun w => ((oddCount k w : ℝ) - 3 / 4 * k) ^ 2) =
      3 / 16 * k := by
  induction k with
  | zero => simp [oddCount, tilted_expectation_const]
  | succ k ih =>
    rw [tilted_expectation_snoc, ← expectation_const_mul, ← expectation_const_mul,
      ← expectation_add]
    have hf : (fun w : Word k =>
        (1 / 4 : ℝ) * ((oddCount (k + 1) (Fin.snoc w false) : ℝ) - 3 / 4 * (k + 1)) ^ 2 +
        (3 / 4 : ℝ) * ((oddCount (k + 1) (Fin.snoc w true) : ℝ) - 3 / 4 * (k + 1)) ^ 2) =
      (fun w => ((oddCount k w : ℝ) - 3 / 4 * k) ^ 2 + 3 / 16) := by
      funext w
      simp only [oddCount, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
        add_zero, Nat.cast_add, Nat.cast_one]
      ring
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hf, expectation_add, ih, tilted_expectation_const]
    ring

/-- Ordinary duration of a word of `k` shortcut blocks. -/
def wordClock (k : ℕ) (w : Word k) : ℕ := k + oddCount k w

theorem ordinaryClock_eq_wordClock (k n : ℕ) :
    ordinaryClock k n = wordClock k (parityPrefix k n) := by
  induction k with
  | zero => simp [ordinaryClock, wordClock, oddCount]
  | succ k ih =>
    simp only [ordinaryClock, wordClock, oddCount, parityPrefix_init] at *
    change ordinaryClock k n + (if Even (accelerated^[k] n) then 1 else 2) =
      (k + 1) + (oddCount k (parityPrefix k n) +
        if parityBit (accelerated^[k] n) then 1 else 0)
    by_cases h : Even (accelerated^[k] n) <;> simp [parityBit, h] <;> omega

/-- The tilted ordinary clock has mean `7k/4`. -/
theorem tilted_wordClock_mean (k : ℕ) :
    expectation (tiltedMass k) (fun w => (wordClock k w : ℝ)) = 7 / 4 * k := by
  simp only [wordClock, Nat.cast_add, expectation_add, tilted_expectation_const, tilted_oddCount_mean]
  ring

theorem tilted_wordClock_variance (k : ℕ) :
    expectation (tiltedMass k) (fun w => ((wordClock k w : ℝ) - 7 / 4 * k) ^ 2) =
      3 / 16 * k := by
  have hf : (fun w : Word k => ((wordClock k w : ℝ) - 7 / 4 * k) ^ 2) =
      (fun w => ((oddCount k w : ℝ) - 3 / 4 * k) ^ 2) := by
    funext w
    simp only [wordClock, Nat.cast_add]
    ring
  rw [hf, tilted_oddCount_variance]

/-- Finite Chebyshev bound for the literal ordinary clock under the record tilt. -/
theorem tilted_wordClock_deviation (k : ℕ) (t : ℝ) (ht : 0 < t) :
    expectation (tiltedMass k)
      (fun w => if t ≤ |(wordClock k w : ℝ) - 7 / 4 * k| then (1 : ℝ) else 0) ≤
      (3 / 16 * k) / t ^ 2 := by
  have hp (w : Word k) :
      (if t ≤ |(wordClock k w : ℝ) - 7 / 4 * k| then (1 : ℝ) else 0) ≤
        ((wordClock k w : ℝ) - 7 / 4 * k) ^ 2 / t ^ 2 := by
    split_ifs with h
    · rw [le_div_iff₀ (sq_pos_of_pos ht), one_mul]
      nlinarith [sq_abs ((wordClock k w : ℝ) - 7 / 4 * k)]
    · positivity
  have h := expectation_mono (tiltedMass_nonneg k) hp
  have he : expectation (tiltedMass k)
      (fun w => ((wordClock k w : ℝ) - 7 / 4 * k) ^ 2 / t ^ 2) = (3 / 16 * k) / t ^ 2 := by
    simp only [expectation, ← mul_div_assoc, ← sum_div]
    rw [show (∑ w : Word k, tiltedMass k w * ((wordClock k w : ℝ) - 7 / 4 * k) ^ 2) =
      3 / 16 * (k : ℝ) from tilted_wordClock_variance k]
  exact h.trans_eq he


def tiltedClockRatioTail (k : ℕ) (ε : ℝ) : ℝ :=
  expectation (tiltedMass k) (fun w =>
    if ε ≤ |(wordClock k w : ℝ) / k - 7 / 4| then 1 else 0)

lemma tiltedClockRatioTail_nonneg (k : ℕ) (ε : ℝ) : 0 ≤ tiltedClockRatioTail k ε := by
  unfold tiltedClockRatioTail expectation
  exact sum_nonneg fun w _ => mul_nonneg (tiltedMass_nonneg k w) (by positivity)

/-- Finite-horizon law of large numbers for the ordinary clock under the record tilt. -/
theorem tilted_wordClock_ratio_concentrates (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k => tiltedClockRatioTail k ε) atTop (𝓝 0) := by
  have hbound : ∀ᶠ k : ℕ in atTop,
      tiltedClockRatioTail k ε ≤ (3 / (16 * ε ^ 2)) / k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    have ho (w : Word k) :
        (ε ≤ |(wordClock k w : ℝ) / k - 7 / 4|) ↔
          ε * k ≤ |(wordClock k w : ℝ) - 7 / 4 * k| := by
      rw [show (wordClock k w : ℝ) / k - 7 / 4 =
        ((wordClock k w : ℝ) - 7 / 4 * k) / k by field_simp,
        abs_div, abs_of_pos hp, le_div_iff₀ hp]
    unfold tiltedClockRatioTail
    simp only [ho]
    have h := tilted_wordClock_deviation k (ε * k) (mul_pos hε hp)
    have he : (3 / 16 * (k : ℝ)) / (ε * k) ^ 2 = (3 / (16 * ε ^ 2)) / k := by
      field_simp
    exact h.trans_eq he
  exact squeeze_zero' (Eventually.of_forall (fun k => tiltedClockRatioTail_nonneg k ε)) hbound
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

lemma inverse_clock_error_le {x : ℝ} (hx : 1 ≤ x) :
    |2 / x - 8 / 7| ≤ 2 * |x - 7 / 4| := by
  have hp : 0 < x := by linarith
  have he : 2 / x - 8 / 7 = (-8 / 7) * (x - 7 / 4) / x := by field_simp; ring
  rw [he, abs_div, abs_mul, abs_of_pos hp]
  norm_num
  exact (div_le_self (by positivity) hx).trans (by nlinarith [abs_nonneg (x - 7 / 4)])

/-- The reciprocal tilted-clock conversion has the precise factor `8/7`.
This is a concentration theorem for clocks, separate from the maximum-reward transfer. -/
theorem tilted_ordinary_clock_factor (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k => expectation (tiltedMass k) (fun w =>
      if ε ≤ |2 * (k : ℝ) / wordClock k w - 8 / 7| then (1 : ℝ) else 0)) atTop (𝓝 0) := by
  have hb : ∀ᶠ k : ℕ in atTop,
      expectation (tiltedMass k) (fun w =>
        if ε ≤ |2 * (k : ℝ) / wordClock k w - 8 / 7| then (1 : ℝ) else 0) ≤
      tiltedClockRatioTail k (ε / 2) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    apply expectation_mono (tiltedMass_nonneg k)
    intro w
    have hD : (k : ℝ) ≤ wordClock k w := by
      exact_mod_cast (show k ≤ wordClock k w by unfold wordClock; omega)
    have hx : 1 ≤ (wordClock k w : ℝ) / k := (le_div_iff₀ hp).mpr (by simpa using hD)
    have h := inverse_clock_error_le hx
    have he : 2 / ((wordClock k w : ℝ) / k) = 2 * k / wordClock k w := by field_simp
    rw [he] at h
    split_ifs with ha hb <;> norm_num at *
    linarith
  have hnonneg (k : ℕ) : 0 ≤ expectation (tiltedMass k) (fun w =>
      if ε ≤ |2 * (k : ℝ) / wordClock k w - 8 / 7| then (1 : ℝ) else 0) := by
    unfold expectation
    exact sum_nonneg fun w _ => mul_nonneg (tiltedMass_nonneg k w) (by positivity)
  exact squeeze_zero' (Eventually.of_forall hnonneg) hb
    (tilted_wordClock_ratio_concentrates (ε / 2) (by linarith))


/-! ## Real generating functions -/

def nominalGenerating (z : ℝ) : ℝ :=
  1 + ∑' n : ℕ, nominalMean (n + 1) * z ^ (n + 1)

lemma nominalGenerating_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => nominalMean n * z ^ n) := by
  have hr : ‖(|z| : ℝ)‖ < 1 := by simpa using hz
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_geometric_of_norm_lt_one hr)
  have hs' : Summable (fun n : ℕ => ((n : ℝ) + 1) * |z| ^ n) := by
    apply hs.congr
    intro n
    simp only [pow_one]
    ring
  apply Summable.of_norm_bounded hs'
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (nominalMean_nonneg n)]
  exact mul_le_mul_of_nonneg_right (nominalMean_le n) (pow_nonneg (abs_nonneg _) _)

lemma nominalGenerating_eq_tsum (z : ℝ) (hz : |z| < 1) :
    nominalGenerating z = ∑' n : ℕ, nominalMean n * z ^ n := by
  rw [(nominalGenerating_summable z hz).tsum_eq_zero_add]
  simp [nominalGenerating, nominalMean, average, wordMaximum]

lemma nominalGenerating_hasDerivAt (z : ℝ) (hz : |z| < 1) :
    HasDerivAt nominalGenerating
      (∑' n : ℕ, nominalMean (n + 1) * (n + 1) * z ^ n) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr : 0 < r := (abs_nonneg z).trans_lt hzr
  have hrnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hr] using hr1
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 2 hrnorm).add
    (summable_geometric_of_norm_lt_one hrnorm)).mul_left 4
  have hs' : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ 2 + 1) * r ^ n) := by
    apply hs.congr
    intro n
    ring
  have hd (n : ℕ) (y : ℝ) (_ : y ∈ Set.Ioo (-r) r) :
      HasDerivAt (fun x : ℝ => nominalMean (n + 1) * x ^ (n + 1))
        (nominalMean (n + 1) * (n + 1) * y ^ n) y := by
    convert (hasDerivAt_pow (n + 1) y).const_mul (nominalMean (n + 1)) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) :
      ‖nominalMean (n + 1) * (n + 1) * y ^ n‖ ≤ 4 * ((n : ℝ) ^ 2 + 1) * r ^ n := by
    have hy' : |y| ≤ r := (abs_lt.mpr hy).le
    have hv : nominalMean (n + 1) ≤ (n : ℝ) + 2 := by
      have hv' := nominalMean_le (n + 1)
      norm_num only [Nat.cast_add, Nat.cast_one] at hv'
      linarith
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (nominalMean_nonneg (n + 1)), abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity)]
    calc
      _ ≤ ((n : ℝ) + 2) * (n + 1) * r ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_right hv (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hy' n) (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]) (pow_nonneg hr.le n)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := by constructor <;> linarith
  have hz' : z ∈ Set.Ioo (-r) r := abs_lt.mp hzr
  have hsum0 : Summable (fun n : ℕ => nominalMean (n + 1) * (0 : ℝ) ^ (n + 1)) := by simp
  exact (hasDerivAt_tsum_of_isPreconnected hs' isOpen_Ioo isPreconnected_Ioo hd hb h0 hsum0 hz').const_add 1


def entropyTail (n : ℕ) : ℝ := fairPositiveTail (n + 1) + tiltedNegativeTail (n + 1)

def oneTimeTransform (n : ℕ) : ℝ := average (n + 1) (fun w => max 1 (coefficient (n + 1) w))

def transformGenerating (z : ℝ) : ℝ := ∑' n : ℕ, oneTimeTransform n * z ^ n
def tailGenerating (z : ℝ) : ℝ := ∑' n : ℕ, entropyTail n * z ^ n
def exponentGenerating (z : ℝ) : ℝ := ∑' n : ℕ, ballotSeriesTerm n * z ^ (n + 1)

lemma entropyTail_nonneg (n : ℕ) : 0 ≤ entropyTail n :=
  add_nonneg (fairPositiveTail_nonneg _) (tiltedNegativeTail_nonneg _)

lemma entropyTail_le (n : ℕ) : entropyTail n ≤ 2 * rho ^ n := by
  have h := add_le_add (fairPositiveTail_le (n + 1)) (tiltedNegativeTail_le (n + 1))
  rw [pow_succ] at h
  have hp := pow_nonneg rho_pos.le n
  dsimp [entropyTail]
  nlinarith [rho_lt_one]

lemma oneTimeTransform_bounds (n : ℕ) : 0 ≤ oneTimeTransform n ∧ oneTimeTransform n ≤ 2 := by
  have hl := average_mono (fun w : Word (n + 1) =>
    (le_max_of_le_left (by norm_num : (0 : ℝ) ≤ 1) : 0 ≤ max 1 (coefficient (n + 1) w)))
  have hn := add_nonneg (fairPositiveTail_nonneg (n + 1)) (tiltedNegativeTail_nonneg (n + 1))
  constructor
  · simpa only [average_const, oneTimeTransform] using hl
  · rw [oneTimeTransform, average_max_coefficient]
    linarith

lemma transformGenerating_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => oneTimeTransform n * z ^ n) := by
  have hr : ‖(|z| : ℝ)‖ < 1 := by simpa using hz
  apply Summable.of_norm_bounded ((summable_geometric_of_norm_lt_one hr).mul_left 2)
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (oneTimeTransform_bounds n).1]
  exact mul_le_mul_of_nonneg_right (oneTimeTransform_bounds n).2 (by positivity)

lemma tailGenerating_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => entropyTail n * z ^ n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left 2)
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (entropyTail_nonneg n)]
  calc
    _ ≤ entropyTail n * 1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (abs_nonneg _) hz.le) (entropyTail_nonneg n)
    _ ≤ _ := by simpa only [mul_one] using entropyTail_le n

lemma transformGenerating_add_tail (z : ℝ) (hz : |z| < 1) :
    transformGenerating z + tailGenerating z = 2 / (1 - z) := by
  rw [transformGenerating, tailGenerating,
    ← (transformGenerating_summable z hz).tsum_add (tailGenerating_summable z hz)]
  have hp (n : ℕ) : oneTimeTransform n * z ^ n + entropyTail n * z ^ n = 2 * z ^ n := by
    rw [oneTimeTransform, average_max_coefficient, entropyTail]
    ring
  simp_rw [hp]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (show ‖z‖ < 1 by simpa using hz)]
  ring

set_option maxHeartbeats 1000000 in
lemma exponentGenerating_hasDerivAt (z : ℝ) (hz : |z| < 1) :
    HasDerivAt exponentGenerating (tailGenerating z) z := by
  have hs := (summable_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left 2
  have hd (n : ℕ) (y : ℝ) (_ : y ∈ Set.Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun x => ballotSeriesTerm n * x ^ (n + 1)) (entropyTail n * y ^ n) y := by
    have he : ballotSeriesTerm n * (n + 1) = entropyTail n := by
      unfold ballotSeriesTerm entropyTail
      exact div_mul_cancel₀ _ (by positivity)
    rw [← he, mul_assoc]
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (hasDerivAt_pow (n + 1) y).const_mul (ballotSeriesTerm n)
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
      ‖entropyTail n * y ^ n‖ ≤ 2 * rho ^ n := by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (entropyTail_nonneg n)]
    have hy' : |y| ≤ 1 := (abs_lt.mpr hy).le
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hy')
      (entropyTail_nonneg n)).trans (by simpa only [mul_one] using entropyTail_le n)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hs0 : Summable (fun n : ℕ => ballotSeriesTerm n * (0 : ℝ) ^ (n + 1)) := by simp
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (x : ℝ) => ballotSeriesTerm n * x ^ (n + 1))
    (g' := fun n x => entropyTail n * x ^ n) hs isOpen_Ioo isPreconnected_Ioo hd hb h0 hs0 (abs_lt.mp hz)

lemma exponentGenerating_eq (z : ℝ) :
    exponentGenerating z = z * ∑' n : ℕ, ballotSeriesTerm n * z ^ n := by
  rw [exponentGenerating, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

lemma exponentGenerating_tendsto :
    Tendsto exponentGenerating (𝓝[<] (1 : ℝ)) (𝓝 (∑' n : ℕ, ballotSeriesTerm n)) := by
  have h := Real.tendsto_tsum_powerSeries_nhdsWithin_lt ballotSeries_summable.hasSum.tendsto_sum_nat
  have hz : Tendsto (fun z : ℝ => z) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    (continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa only [one_mul, ← exponentGenerating_eq] using hz.mul h

lemma nominalGenerating_derivative_ode (z : ℝ) (hz : |z| < 1) :
    (∑' n : ℕ, nominalMean (n + 1) * (n + 1) * z ^ n) =
      transformGenerating z * nominalGenerating z := by
  have ha := transformGenerating_summable z hz
  have hv := nominalGenerating_summable z hz
  have han : Summable (fun n : ℕ => ‖oneTimeTransform n * z ^ n‖) := ha.norm
  have hvn : Summable (fun n : ℕ => ‖nominalMean n * z ^ n‖) := hv.norm
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm han hvn
  rw [transformGenerating, nominalGenerating_eq_tsum z hz, hprod]
  apply tsum_congr
  intro n
  have hn : (n + 1 : ℝ) * nominalMean (n + 1) =
      ∑ k ∈ range (n + 1), oneTimeTransform k * nominalMean (n - k) := by
    simpa only [oneTimeTransform, nominalMean, average_max_coefficient] using spitzer_coefficient_identity n
  rw [mul_comm (nominalMean (n + 1)), hn, sum_mul]
  apply sum_congr rfl
  intro k hk
  have hp : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hk; omega)]
  calc
    _ = oneTimeTransform k * nominalMean (n - k) * (z ^ k * z ^ (n - k)) := by rw [hp]
    _ = _ := by ring


def normalizedGenerating (z : ℝ) : ℝ :=
  (1 - z) ^ 2 * nominalGenerating z * Real.exp (exponentGenerating z)

lemma normalizedGenerating_hasDerivAt (z : ℝ) (hz : |z| < 1) :
    HasDerivAt normalizedGenerating 0 z := by
  have hF := nominalGenerating_hasDerivAt z hz
  rw [nominalGenerating_derivative_ode z hz] at hF
  have hJ := exponentGenerating_hasDerivAt z hz
  have hP := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).pow 2
  have hQ := (hP.mul hF).mul ((Real.hasDerivAt_exp (exponentGenerating z)).comp z hJ)
  have hz1 : 1 - z ≠ 0 := by have := (abs_lt.mp hz).2; linarith
  have hT := (eq_div_iff hz1).mp (transformGenerating_add_tail z hz)
  have hprod := congrArg
    (fun x : ℝ => (1 - z) * nominalGenerating z * Real.exp (exponentGenerating z) * x) hT
  convert hQ using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Function.comp_apply, Function.id_def]
  linear_combination -hprod

lemma normalizedGenerating_zero : normalizedGenerating 0 = 1 := by
  simp [normalizedGenerating, nominalGenerating, exponentGenerating]

/-- The normalized real generating form of Spitzer's identity. -/
theorem spitzer_normalized_generating (z : ℝ) (hz : |z| < 1) :
    (1 - z) ^ 2 * nominalGenerating z = Real.exp (-exponentGenerating z) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :=
    normalizedGenerating_hasDerivAt x (abs_lt.mpr hx)
  have he := (isOpen_Ioo : IsOpen (Set.Ioo (-1 : ℝ) 1)).is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) (abs_lt.mp hz) (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  rw [normalizedGenerating_zero] at he
  change (1 - z) ^ 2 * nominalGenerating z * Real.exp (exponentGenerating z) = 1 at he
  rw [Real.exp_neg, ← one_div]
  exact (eq_div_iff (Real.exp_pos _).ne').mpr he

lemma nominalGenerating_normalized_tendsto :
    Tendsto (fun z : ℝ => (1 - z) ^ 2 * nominalGenerating z)
      (𝓝[<] 1) (𝓝 ballotConstant) := by
  have h := (Real.continuous_exp.tendsto _).comp exponentGenerating_tendsto.neg
  change Tendsto _ _ (𝓝 ballotConstant) at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with z hz
  exact (spitzer_normalized_generating z (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩)).symm


def recordLoss (n : ℕ) : ℝ := recordIncrementMean n - recordIncrementMean (n + 1)
def recordGenerating (z : ℝ) : ℝ := ∑' n : ℕ, recordIncrementMean n * z ^ n
def lossGenerating (z : ℝ) : ℝ := ∑' n : ℕ, recordLoss n * z ^ n

lemma recordLoss_nonneg (n : ℕ) : 0 ≤ recordLoss n :=
  sub_nonneg.mpr (recordIncrementMean_antitone (by omega : n ≤ n + 1))

lemma recordLoss_hasSum : HasSum recordLoss (recordIncrementMean 0 - recordSlope) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg recordLoss_nonneg]
  have h : Tendsto (fun n : ℕ => recordIncrementMean 0 - recordIncrementMean n)
      atTop (𝓝 (recordIncrementMean 0 - recordSlope)) :=
    tendsto_const_nhds.sub recordIncrementMean_tendsto
  apply h.congr'
  exact Eventually.of_forall (fun n => (sum_range_sub' recordIncrementMean n).symm)

lemma boundedGenerating_summable (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (z : ℝ) (hz : |z| < 1) : Summable (fun n : ℕ => a n * z ^ n) := by
  have hr : ‖(|z| : ℝ)‖ < 1 := by simpa using hz
  apply Summable.of_norm_bounded (summable_geometric_of_norm_lt_one hr)
  intro n
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (ha n).1]
  exact (mul_le_mul_of_nonneg_right (ha n).2 (by positivity)).trans_eq (one_mul _)

lemma recordGenerating_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => recordIncrementMean n * z ^ n) :=
  boundedGenerating_summable recordIncrementMean
    (fun n => ⟨recordIncrementMean_nonneg n, recordIncrementMean_le_one n⟩) z hz

lemma lossGenerating_tendsto :
    Tendsto lossGenerating (𝓝[<] (1 : ℝ)) (𝓝 (recordIncrementMean 0 - recordSlope)) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt recordLoss_hasSum.tendsto_sum_nat

lemma nominalGenerating_record_relation (z : ℝ) (hz : |z| < 1) :
    (1 - z) * nominalGenerating z = 1 + z * recordGenerating z := by
  have hv := nominalGenerating_summable z hz
  have ht : Summable (fun n : ℕ => nominalMean (n + 1) * z ^ (n + 1)) := by
    simpa only [Function.comp_def, Nat.succ_eq_add_one] using hv.comp_injective Nat.succ_injective
  have hs : Summable (fun n : ℕ => nominalMean n * z ^ (n + 1)) := by
    simpa only [pow_succ, mul_assoc] using hv.mul_right z
  have hd : (∑' n : ℕ, nominalMean (n + 1) * z ^ (n + 1)) -
      (∑' n : ℕ, nominalMean n * z ^ (n + 1)) = z * recordGenerating z := by
    rw [← ht.tsum_sub hs, recordGenerating, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [recordIncrementMean_eq, pow_succ]
    ring
  have h1 : (∑' n : ℕ, nominalMean (n + 1) * z ^ (n + 1)) = nominalGenerating z - 1 := by
    unfold nominalGenerating
    ring
  have h2 : (∑' n : ℕ, nominalMean n * z ^ (n + 1)) = z * nominalGenerating z := by
    rw [nominalGenerating_eq_tsum z hz, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  rw [h1, h2] at hd
  linear_combination hd

lemma recordGenerating_loss_relation (z : ℝ) (hz : |z| < 1) :
    (1 - z) * recordGenerating z = recordIncrementMean 0 - z * lossGenerating z := by
  have hu := recordGenerating_summable z hz
  have ht : Summable (fun n : ℕ => recordIncrementMean (n + 1) * z ^ n) :=
    boundedGenerating_summable (fun n => recordIncrementMean (n + 1))
      (fun n => ⟨recordIncrementMean_nonneg _, recordIncrementMean_le_one _⟩) z hz
  have hd : lossGenerating z = recordGenerating z -
      ∑' n : ℕ, recordIncrementMean (n + 1) * z ^ n := by
    rw [lossGenerating, recordGenerating, ← hu.tsum_sub ht]
    apply tsum_congr
    intro n
    unfold recordLoss
    ring
  have hs := hu.tsum_eq_zero_add
  have h2 : z * (∑' n : ℕ, recordIncrementMean (n + 1) * z ^ n) =
      recordGenerating z - recordIncrementMean 0 := by
    rw [← tsum_mul_left]
    simp only [recordGenerating, pow_zero, mul_one] at hs ⊢
    have hp : (∑' n : ℕ, z * (recordIncrementMean (n + 1) * z ^ n)) =
        ∑' n : ℕ, recordIncrementMean (n + 1) * z ^ (n + 1) := by
      apply tsum_congr
      intro n
      rw [pow_succ]
      ring
    rw [hp]
    linarith
  have hd' := congrArg (fun x : ℝ => z * x) hd
  linear_combination hd' - h2

lemma nominalGenerating_normalized_record (z : ℝ) (hz : |z| < 1) :
    (1 - z) ^ 2 * nominalGenerating z =
      (1 - z) + z * (recordIncrementMean 0 - z * lossGenerating z) := by
  calc
    _ = (1 - z) * ((1 - z) * nominalGenerating z) := by ring
    _ = (1 - z) * (1 + z * recordGenerating z) := by rw [nominalGenerating_record_relation z hz]
    _ = (1 - z) + z * ((1 - z) * recordGenerating z) := by ring
    _ = _ := by rw [recordGenerating_loss_relation z hz]

lemma nominalGenerating_recordSlope_tendsto :
    Tendsto (fun z : ℝ => (1 - z) ^ 2 * nominalGenerating z) (𝓝[<] 1) (𝓝 recordSlope) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    (continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun z : ℝ =>
      (1 - z) + z * (recordIncrementMean 0 - z * lossGenerating z)) (𝓝[<] 1)
      (𝓝 ((1 - 1) + 1 * (recordIncrementMean 0 - 1 * (recordIncrementMean 0 - recordSlope)))) :=
    (tendsto_const_nhds.sub hz).add
      (hz.mul (tendsto_const_nhds.sub (hz.mul lossGenerating_tendsto)))
  have h' : Tendsto (fun z : ℝ =>
      (1 - z) + z * (recordIncrementMean 0 - z * lossGenerating z)) (𝓝[<] 1) (𝓝 recordSlope) := by
    have heq : ((1 : ℝ) - 1) + 1 * (recordIncrementMean 0 -
        1 * (recordIncrementMean 0 - recordSlope)) = recordSlope := by ring
    simpa only [heq] using h
  apply h'.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with z hz
  exact (nominalGenerating_normalized_record z (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩)).symm

/-- The asymptotic record slope is exactly the two-binomial-tail ballot constant. -/
theorem recordSlope_eq_ballotConstant : recordSlope = ballotConstant :=
  tendsto_nhds_unique nominalGenerating_recordSlope_tendsto nominalGenerating_normalized_tendsto

/-- Exact leading constant for the fair finite-word maximum. -/
theorem nominalMean_ratio_ballotConstant :
    Tendsto (fun k : ℕ => nominalMean k / k) atTop (𝓝 ballotConstant) := by
  rw [← recordSlope_eq_ballotConstant]
  exact nominalMean_ratio_tendsto


/-! ## A bounded nominal linear error -/

lemma nominalMean_newton (n : ℕ) :
    (n + 1 : ℝ) * nominalMean (n + 1) =
      ∑ k ∈ range (n + 1), (2 - entropyTail k) * nominalMean (n - k) := by
  exact (spitzer_coefficient_identity n).trans (sum_congr rfl (fun k _ => by
    dsimp [entropyTail, nominalMean]
    ring))

lemma recordIncrementMean_newton (n : ℕ) :
    (n + 1 : ℝ) * recordIncrementMean n = 1 - entropyTail n +
      ∑ k ∈ range n, (1 - entropyTail k) * recordIncrementMean (n - 1 - k) := by
  have hv0 : nominalMean 0 = 1 := by simp [nominalMean, average, wordMaximum]
  cases n with
  | zero =>
    have h := nominalMean_newton 0
    norm_num only [zero_add, sum_range_one, Nat.sub_self, one_mul] at h
    rw [hv0, mul_one] at h
    rw [recordIncrementMean_eq, hv0]
    norm_num only [zero_add, one_mul, sum_range_zero, add_zero]
    linarith
  | succ n =>
    have hhi := nominalMean_newton (n + 1)
    have hlo := nominalMean_newton n
    rw [sum_range_succ, Nat.sub_self, hv0, mul_one] at hhi
    have hd : (∑ k ∈ range (n + 1), (2 - entropyTail k) * nominalMean (n + 1 - k)) -
        (∑ k ∈ range (n + 1), (2 - entropyTail k) * nominalMean (n - k)) =
        ∑ k ∈ range (n + 1), (2 - entropyTail k) * recordIncrementMean (n - k) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      rw [recordIncrementMean_eq,
        show n - k + 1 = n + 1 - k by have := mem_range.mp hk; omega]
      ring
    have hs : (∑ k ∈ range (n + 1), (2 - entropyTail k) * recordIncrementMean (n - k)) =
        (∑ k ∈ range (n + 1), recordIncrementMean (n - k)) +
        ∑ k ∈ range (n + 1), (1 - entropyTail k) * recordIncrementMean (n - k) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      ring
    have hr : (∑ k ∈ range (n + 1), recordIncrementMean (n - k)) = nominalMean (n + 1) - 1 := by
      have h := sum_range_reflect recordIncrementMean (n + 1)
      simp only [Nat.add_sub_cancel] at h
      have hv := nominalMean_eq_sum_records (n + 1)
      linarith
    simp only [Nat.add_sub_cancel]
    rw [recordIncrementMean_eq (n + 1)]
    push_cast at hhi hlo ⊢
    linear_combination hhi - hlo + hd + hs + hr

lemma entropyTail_summable : Summable entropyTail :=
  Summable.of_nonneg_of_le entropyTail_nonneg entropyTail_le
    ((summable_geometric_of_lt_one rho_pos.le rho_lt_one).mul_left 2)

def recordErrorBudget : ℝ := ∑' n : ℕ, entropyTail n

lemma recordSlope_le_increment (n : ℕ) : recordSlope ≤ recordIncrementMean n :=
  recordIncrementMean_antitone.le_of_tendsto recordIncrementMean_tendsto n

lemma recordFiniteExcess_le (n : ℕ) :
    (∑ i ∈ range n, (recordIncrementMean i - recordIncrementMean n)) ≤ recordErrorBudget := by
  have hn := recordIncrementMean_newton n
  have hs : (∑ k ∈ range n, (1 - entropyTail k) * recordIncrementMean (n - 1 - k)) =
      (∑ k ∈ range n, recordIncrementMean (n - 1 - k)) -
        ∑ k ∈ range n, entropyTail k * recordIncrementMean (n - 1 - k) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    ring
  have hr := sum_range_reflect recordIncrementMean n
  rw [hs, hr] at hn
  have hw : (∑ k ∈ range n, entropyTail k * recordIncrementMean (n - 1 - k)) ≤
      ∑ k ∈ range n, entropyTail k := by
    apply sum_le_sum
    intro k hk
    exact (mul_le_mul_of_nonneg_left (recordIncrementMean_le_one _) (entropyTail_nonneg k)).trans_eq (mul_one _)
  have ht := entropyTail_summable.sum_add_tsum_nat_add (n + 1)
  rw [sum_range_succ] at ht
  have ht0 : 0 ≤ ∑' k : ℕ, entropyTail (k + (n + 1)) := tsum_nonneg (fun k => entropyTail_nonneg _)
  have hu := recordIncrementMean_le_one n
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  dsimp [recordErrorBudget]
  nlinarith

lemma recordPartialExcess_le (m : ℕ) :
    (∑ i ∈ range m, recordIncrementMean i) - (m : ℝ) * recordSlope ≤ recordErrorBudget := by
  have hp (n : ℕ) (hn : m ≤ n) :
      (∑ i ∈ range m, recordIncrementMean i) - (m : ℝ) * recordIncrementMean n ≤ recordErrorBudget := by
    have hs : (∑ i ∈ range m, (recordIncrementMean i - recordIncrementMean n)) ≤
        ∑ i ∈ range n, (recordIncrementMean i - recordIncrementMean n) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
      intro i hi hnot
      exact sub_nonneg.mpr (recordIncrementMean_antitone (by have := mem_range.mp hi; omega))
    have h := hs.trans (recordFiniteExcess_le n)
    simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using h
  have hlim : Tendsto (fun n : ℕ => (∑ i ∈ range m, recordIncrementMean i) -
      (m : ℝ) * recordIncrementMean n) atTop
      (𝓝 ((∑ i ∈ range m, recordIncrementMean i) - (m : ℝ) * recordSlope)) :=
    tendsto_const_nhds.sub (recordIncrementMean_tendsto.const_mul (m : ℝ))
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m, hp⟩)

/-- The nominal form of Theorem 2: the linear error is uniformly bounded at every horizon. -/
theorem nominalMean_linear_error (k : ℕ) :
    |nominalMean k - ballotConstant * k| ≤ 1 + recordErrorBudget := by
  have hu := recordPartialExcess_le k
  have hl : 0 ≤ (∑ i ∈ range k, recordIncrementMean i) - (k : ℝ) * recordSlope := by
    have h := sum_nonneg (s := range k) (fun i _ => sub_nonneg.mpr (recordSlope_le_increment i))
    simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using h
  rw [← recordSlope_eq_ballotConstant, nominalMean_eq_sum_records]
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith


/-! ## Nonnegative affine remainders and integer transfer -/

def affineRemainder : (k : ℕ) → Word k → ℝ
  | 0, _ => 0
  | k + 1, w => affineRemainder k (Fin.init w) * multiplier (w (Fin.last k)) +
      if w (Fin.last k) then 1 / 2 else 0

def remainderTotal : (k : ℕ) → Word k → ℝ
  | 0, _ => 0
  | k + 1, w => remainderTotal k (Fin.init w) + affineRemainder (k + 1) w

lemma affineRemainder_nonneg (k : ℕ) (w : Word k) : 0 ≤ affineRemainder k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact add_nonneg (mul_nonneg (ih _) (multiplier_pos _).le) (by split_ifs <;> norm_num)

lemma remainderTotal_nonneg (k : ℕ) (w : Word k) : 0 ≤ remainderTotal k w := by
  induction k with
  | zero => rfl
  | succ k ih => exact add_nonneg (ih _) (affineRemainder_nonneg _ _)

lemma average_affineRemainder (k : ℕ) : average k (affineRemainder k) = k / 4 := by
  induction k with
  | zero => simp [average, affineRemainder]
  | succ k ih =>
    rw [average_snoc]
    simp only [affineRemainder, Fin.init_snoc, Fin.snoc_last]
    simp only [multiplier, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [average_add, average_const]
    simp_rw [mul_comm (affineRemainder k _) _, average_mul]
    rw [ih]
    push_cast
    ring

lemma average_remainderTotal (k : ℕ) :
    average k (remainderTotal k) = k * (k + 1) / 8 := by
  induction k with
  | zero => simp [average, remainderTotal]
  | succ k ih =>
    change average (k + 1) (fun w => remainderTotal k (Fin.init w) + affineRemainder (k + 1) w) = _
    rw [average_add, average_init, ih, average_affineRemainder]
    push_cast
    ring

lemma accelerated_affine_step (n : ℕ) :
    (accelerated n : ℝ) = multiplier (parityBit n) * n + if parityBit n then 1 / 2 else 0 := by
  by_cases h : Even n
  · have he : (2 : ℝ) * (accelerated n : ℝ) = n := by exact_mod_cast two_mul_accelerated_eq_of_even h
    simp [parityBit, h, multiplier]
    linarith
  · have he : (2 : ℝ) * (accelerated n : ℝ) = 3 * n + 1 := by
      exact_mod_cast two_mul_accelerated_eq_of_not_even h
    simp [parityBit, h, multiplier]
    linarith

theorem affine_formula (k n : ℕ) :
    (accelerated^[k] n : ℝ) =
      coefficient k (parityPrefix k n) * n + affineRemainder k (parityPrefix k n) := by
  induction k with
  | zero => simp [coefficient, affineRemainder]
  | succ k ih =>
    rw [Function.iterate_succ_apply', accelerated_affine_step, ih,
      coefficient_parity_step, affineRemainder, parityPrefix_init]
    change _ = coefficient k (parityPrefix k n) * multiplier (parityBit (accelerated^[k] n)) * n +
      (affineRemainder k (parityPrefix k n) * multiplier (parityBit (accelerated^[k] n)) +
        if parityBit (accelerated^[k] n) then 1 / 2 else 0)
    ring

lemma shortcutHeight_le_nominal_add_remainder (k n : ℕ) :
    (shortcutHeight k n : ℝ) ≤ wordMaximum k (parityPrefix k n) * n + remainderTotal k (parityPrefix k n) := by
  induction k with
  | zero => simp [shortcutHeight, trajectoryMaximum_zero, wordMaximum, remainderTotal]
  | succ k ih =>
    have hR : wordMaximum k (parityPrefix k n) ≤ wordMaximum (k + 1) (parityPrefix (k + 1) n) := by
      change wordMaximum k (parityPrefix k n) ≤ max _ _
      exact le_max_left _ _
    have hA := coefficient_le_maximum (k + 1) (parityPrefix (k + 1) n)
    have hRn := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg n)
    have hAn := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg n)
    have hB := affineRemainder_nonneg (k + 1) (parityPrefix (k + 1) n)
    have hS := remainderTotal_nonneg k (parityPrefix k n)
    rw [shortcutHeight, trajectoryMaximum_succ, Nat.cast_max, affine_formula,
      remainderTotal, parityPrefix_init]
    dsimp only [shortcutHeight] at ih
    apply max_le <;> linarith

/-- The pointwise affine error in the shortcut maximum. -/
theorem shortcut_relative_error (k n : ℕ) (hn : 0 < n) :
    0 ≤ (shortcutHeight k n : ℝ) / n - wordMaximum k (parityPrefix k n) ∧
    (shortcutHeight k n : ℝ) / n - wordMaximum k (parityPrefix k n) ≤
      remainderTotal k (parityPrefix k n) / n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := (le_div_iff₀ hp).mpr (wordMaximum_le_shortcutHeight k n)
  have hu := (div_le_div_of_nonneg_right (shortcutHeight_le_nominal_add_remainder k n) hp.le)
  rw [add_div, mul_div_cancel_right₀ _ hp.ne'] at hu
  constructor <;> linarith


def wordSum (N k : ℕ) (f : Word k → ℝ) : ℝ :=
  ∑ i ∈ range N, f (parityPrefix k (i + 1))

lemma wordSum_bounds (N k : ℕ) (f : Word k → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (N / 2 ^ k : ℕ) * (∑ w, f w) ≤ wordSum N k f ∧
      wordSum N k f ≤ ((N / 2 ^ k + 1 : ℕ) : ℝ) * ∑ w, f w := by
  have hlo : N / 2 ^ k * 2 ^ k ≤ N := Nat.div_mul_le_self _ _
  have hhi : N ≤ (N / 2 ^ k + 1) * 2 ^ k := by
    have h := (Nat.lt_mul_div_succ N (show 0 < 2 ^ k by positivity)).le
    simpa only [Nat.mul_comm] using h
  constructor
  · rw [← complete_blocks_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hlo) (fun i _ _ => hf _)
  · calc
      _ ≤ ∑ i ∈ range ((N / 2 ^ k + 1) * 2 ^ k), f (parityPrefix k (i + 1)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hhi) (fun i _ _ => hf _)
      _ = _ := complete_blocks_sum _ _ _

lemma total_eq_average (k : ℕ) (f : Word k → ℝ) :
    (∑ w, f w) = (2 : ℝ) ^ k * average k f := by
  unfold average
  field_simp

lemma average_nonneg (k : ℕ) (f : Word k → ℝ) (hf : ∀ w, 0 ≤ f w) : 0 ≤ average k f := by
  unfold average
  exact div_nonneg (sum_nonneg (fun w _ => hf w)) (by positivity)

/-- Exact incomplete-block error for every nonnegative word observable. -/
theorem wordSum_error (N k : ℕ) (f : Word k → ℝ) (hf : ∀ w, 0 ≤ f w) :
    |wordSum N k f - N * average k f| ≤ (2 : ℝ) ^ k * average k f := by
  have hs := wordSum_bounds N k f hf
  rw [total_eq_average] at hs
  have h0 := average_nonneg k f hf
  have hnlo : ((N / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (2 ^ k)
  have hnhi : (N : ℝ) ≤ (((N / 2 ^ k : ℕ) : ℝ) + 1) * (2 : ℝ) ^ k := by
    have h := (Nat.lt_mul_div_succ N (show 0 < 2 ^ k by positivity)).le
    exact_mod_cast h.trans_eq (Nat.mul_comm _ _)
  have hl := mul_le_mul_of_nonneg_right
    (show (N : ℝ) - 2 ^ k ≤ ((N / 2 ^ k : ℕ) : ℝ) * 2 ^ k by nlinarith) h0
  have hu := mul_le_mul_of_nonneg_right
    (show (((N / 2 ^ k : ℕ) : ℝ) + 1) * 2 ^ k ≤ (N : ℝ) + 2 ^ k by nlinarith) h0
  norm_num only [Nat.cast_add, Nat.cast_one] at hs
  rw [abs_le]
  constructor <;> nlinarith

lemma wordMean_error (N k : ℕ) (hN : 0 < N) (f : Word k → ℝ) (hf : ∀ w, 0 ≤ f w) :
    |wordSum N k f / N - average k f| ≤ ((2 : ℝ) ^ k / N) * average k f := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have he : wordSum N k f / N - average k f =
      (wordSum N k f - N * average k f) / N := by field_simp
  rw [he, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (wordSum_error N k f hf) hp.le).trans_eq (by ring)

/-- A simple weighted transfer bound suffices at logarithmic horizons. -/
lemma wordWeightedSum_le (N k : ℕ) (f : Word k → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (∑ i ∈ range N, f (parityPrefix k (i + 1)) / (i + 1)) ≤
      (1 + (((N / 2 ^ k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) * ∑ w, f w := by
  have hQ : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hp (i : ℕ) : f (parityPrefix k (i + 1)) / (i + 1) ≤
      (if i < 2 ^ k then f (parityPrefix k (i + 1)) else 0) +
        f (parityPrefix k (i + 1)) / (2 : ℝ) ^ k := by
    by_cases h : i < 2 ^ k
    · rw [ite_eq_left h]
      exact (div_le_self (hf _) (by have h : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)).trans
        (le_add_of_nonneg_right (div_nonneg (hf _) hQ.le))
    · rw [ite_eq_right h, zero_add]
      apply div_le_div_of_nonneg_left (hf _) hQ
      exact_mod_cast (show 2 ^ k ≤ i + 1 by omega)
  have hs := sum_le_sum (s := range N) (fun i _ => hp i)
  rw [sum_add_distrib, ← sum_div] at hs
  have hhead : (∑ i ∈ range N, if i < 2 ^ k then f (parityPrefix k (i + 1)) else 0) ≤ ∑ w, f w := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ i ∈ range (2 ^ k), f (parityPrefix k (i + 1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact mem_range.mpr (mem_filter.mp hi).2
        · exact fun i _ _ => hf _
      _ = _ := by simpa only [zero_add] using complete_block_sum k 0 f
  have htail := (div_le_div_of_nonneg_right (wordSum_bounds N k f hf).2 hQ.le)
  change wordSum N k f / (2 : ℝ) ^ k ≤ _ at htail
  calc
    _ ≤ _ := hs
    _ ≤ (∑ w, f w) + (((N / 2 ^ k + 1 : ℕ) : ℝ) * ∑ w, f w) / (2 : ℝ) ^ k :=
      add_le_add hhead htail
    _ = _ := by ring


/-- Uniform finite quantitative transfer from integer shortcut means to word means. -/
theorem shortcutMean_word_error (N k : ℕ) (hN : 0 < N) :
    |shortcutMean N k - nominalMean k| ≤
      ((2 : ℝ) ^ k / N) * nominalMean k +
        (k * (k + 1) / 8) * ((2 : ℝ) ^ k / N + 1 / (2 : ℝ) ^ k + 1 / N) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let P := wordSum N k (wordMaximum k) / N
  have hpoint (i : ℕ) := shortcut_relative_error k (i + 1) (by omega)
  have hlo : 0 ≤ shortcutMean N k - P := by
    have h := sum_nonneg (s := range N) (fun i _ => (hpoint i).1)
    have h' := div_nonneg h hp.le
    simpa only [shortcutMean, P, wordSum, sum_sub_distrib, sub_div, Nat.cast_add, Nat.cast_one] using h'
  have hdiff : shortcutMean N k - P ≤
      (∑ i ∈ range N, remainderTotal k (parityPrefix k (i + 1)) / (i + 1)) / N := by
    have h := sum_le_sum (s := range N) (fun i _ => (hpoint i).2)
    have h' := div_le_div_of_nonneg_right h hp.le
    simpa only [shortcutMean, P, wordSum, sum_sub_distrib, sub_div, Nat.cast_add, Nat.cast_one] using h'
  have hweighted := div_le_div_of_nonneg_right
    (wordWeightedSum_le N k (remainderTotal k) (remainderTotal_nonneg k)) hp.le
  rw [total_eq_average, average_remainderTotal] at hweighted
  have hq : ((N / 2 ^ k : ℕ) : ℝ) / N ≤ 1 / (2 : ℝ) ^ k := by
    apply (div_le_div_iff₀ hp hQ).mpr
    simpa only [one_mul] using (show ((N / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ N by
      exact_mod_cast Nat.div_mul_le_self N (2 ^ k))
  have hq' : ((N / 2 ^ k + 1 : ℕ) : ℝ) / N ≤ 1 / (2 : ℝ) ^ k + 1 / N := by
    push_cast
    rw [add_div]
    linarith
  have hB0 : (0 : ℝ) ≤ (k : ℝ) * (k + 1) / 8 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hq' hB0
  have he : ((1 + ((N / 2 ^ k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) *
      ((2 : ℝ) ^ k * ((k : ℝ) * (k + 1) / 8))) / N =
      ((k : ℝ) * (k + 1) / 8) * ((2 : ℝ) ^ k / N + ((N / 2 ^ k + 1 : ℕ) : ℝ) / N) := by
    field_simp
  rw [he] at hweighted
  have hBound : shortcutMean N k - P ≤
      ((k : ℝ) * (k + 1) / 8) * ((2 : ℝ) ^ k / N + 1 / (2 : ℝ) ^ k + 1 / N) := by
    nlinarith [hdiff.trans hweighted]
  have hword := wordMean_error N k hN (wordMaximum k) (fun w => (wordMaximum_pos k w).le)
  change |P - nominalMean k| ≤ ((2 : ℝ) ^ k / N) * nominalMean k at hword
  have h := abs_sub_le (shortcutMean N k) P (nominalMean k)
  rw [abs_of_nonneg hlo] at h
  nlinarith

/-- Matching lower cylinder estimate for the explicit logarithmic schedule. -/
lemma logarithmicHorizon_inverse_cylinder_bound :
    ∀ᶠ N : ℕ in atTop, 1 / (2 : ℝ) ^ logarithmicHorizon N ≤ 2 * (Real.log N) ^ 2 / N := by
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf := (Nat.lt_floor_add_one (realHorizon N)).le
  have he : Real.log N - 2 * Real.log (Real.log N) ≤
      ((logarithmicHorizon N : ℝ) + 1) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hf h2.le
    change realHorizon N * Real.log 2 ≤ ((logarithmicHorizon N : ℝ) + 1) * Real.log 2 at h
    dsimp [realHorizon] at h
    field_simp at h
    simpa only [mul_comm] using h
  have hx := Real.exp_le_exp.mpr he
  have hlog : Real.exp (2 * Real.log (Real.log N)) = (Real.log N) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (Real.log N) = Real.log (Real.log N) + Real.log (Real.log N) by ring,
      Real.exp_add, Real.exp_log hl]
    ring
  rw [Real.exp_sub, Real.exp_log hn, hlog, add_mul, one_mul, Real.exp_add,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hx
  apply (div_le_div_iff₀ (show (0 : ℝ) < 2 ^ logarithmicHorizon N by positivity) hn).mpr
  have h := (div_le_iff₀ (sq_pos_of_pos hl)).mp hx
  nlinarith


def shortcutTransferMajorant (N : ℕ) : ℝ :=
  ((logarithmicHorizon N : ℝ) + 1) / (Real.log N) ^ 2 +
    ((logarithmicHorizon N : ℝ) * (logarithmicHorizon N + 1) / 8) *
      (1 / (Real.log N) ^ 2 + 2 * (Real.log N) ^ 2 / N + 1 / N)

lemma shortcutTransferMajorant_tendsto :
    Tendsto shortcutTransferMajorant atTop (𝓝 ((1 / Real.log 2) ^ 2 / 8)) := by
  have hk := logarithmicHorizon_length
  have hi := log_nat_tendsto.const_div_atTop (1 : ℝ)
  have h4 : Tendsto (fun N : ℕ => (Real.log N) ^ 4 / N) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (Real.log N) ^ 2 / N) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => 1 + 2 * ((Real.log N) ^ 4 / N) + (Real.log N) ^ 2 / N)
      atTop (𝓝 (1 : ℝ)) := by
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [mul_zero, add_zero] using (hOne.add (h4.const_mul 2)).add h2
  have h := ((hk.add hi).mul hi).add (((hk.mul (hk.add hi)).div_const 8).mul ht)
  have h' : Tendsto (fun N : ℕ =>
      ((logarithmicHorizon N : ℝ) / Real.log N + 1 / Real.log N) * (1 / Real.log N) +
      (((logarithmicHorizon N : ℝ) / Real.log N) *
        ((logarithmicHorizon N : ℝ) / Real.log N + 1 / Real.log N) / 8) *
        (1 + 2 * ((Real.log N) ^ 4 / N) + (Real.log N) ^ 2 / N))
      atTop (𝓝 ((1 / Real.log 2) ^ 2 / 8)) := by
    simpa only [add_zero, mul_zero, zero_add, mul_one, pow_two] using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hl : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  unfold shortcutTransferMajorant
  field_simp

lemma shortcutMean_word_error_logarithmic :
    ∀ᶠ N : ℕ in atTop,
      |shortcutMean N (logarithmicHorizon N) - nominalMean (logarithmicHorizon N)| ≤
        shortcutTransferMajorant N := by
  filter_upwards [logarithmicHorizon_cylinder_bound, logarithmicHorizon_inverse_cylinder_bound,
    eventually_ge_atTop 2] with N hQ hQi hN
  have hn : 0 < N := by omega
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : ((2 : ℝ) ^ logarithmicHorizon N / N) * nominalMean (logarithmicHorizon N) ≤
      ((logarithmicHorizon N : ℝ) + 1) / (Real.log N) ^ 2 := by
    calc
      _ ≤ (1 / (Real.log N) ^ 2) * nominalMean (logarithmicHorizon N) :=
        mul_le_mul_of_nonneg_right hQ (nominalMean_nonneg _)
      _ ≤ (1 / (Real.log N) ^ 2) * ((logarithmicHorizon N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (nominalMean_le _) (by positivity)
      _ = _ := by ring
  have hR := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hQ hQi) (le_refl (1 / (N : ℝ))))
    (show (0 : ℝ) ≤ (logarithmicHorizon N : ℝ) * (logarithmicHorizon N + 1) / 8 by positivity)
  have h := shortcutMean_word_error N (logarithmicHorizon N) hn
  exact h.trans (add_le_add hC hR)

/-- Theorem 2, shortcut horizon: the exact integer mean is `C_* K + O(1)`. -/
theorem shortcutMean_exact_asymptotic :
    (fun N : ℕ => shortcutMean N (logarithmicHorizon N) - ballotConstant * logarithmicHorizon N)
      =O[atTop] (fun _ => (1 : ℝ)) := by
  let C := (1 / Real.log 2) ^ 2 / 8 + 1
  have hC : (1 / Real.log 2) ^ 2 / 8 < C := by dsimp [C]; linarith
  have hmajor := shortcutTransferMajorant_tendsto.eventually (gt_mem_nhds hC)
  refine Asymptotics.IsBigO.of_bound (C + (1 + recordErrorBudget)) ?_
  filter_upwards [shortcutMean_word_error_logarithmic, hmajor] with N hN hC'
  simp only [Real.norm_eq_abs, norm_one, mul_one]
  have hn := nominalMean_linear_error (logarithmicHorizon N)
  have h := abs_sub_le (shortcutMean N (logarithmicHorizon N)) (nominalMean (logarithmicHorizon N))
    (ballotConstant * logarithmicHorizon N)
  linarith

/-- Theorem 2, matched ordinary horizon: `2 C_* K + O(1)`. -/
theorem matchedMean_exact_asymptotic :
    (fun N : ℕ => matchedMean N (logarithmicHorizon N) - 2 * ballotConstant * logarithmicHorizon N)
      =O[atTop] (fun _ => (1 : ℝ)) := by
  have hm : (fun N : ℕ => matchedMean N (logarithmicHorizon N) -
      2 * shortcutMean N (logarithmicHorizon N)) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [Real.norm_eq_abs, norm_one, mul_one, one_mul] using
      matchedMean_sub_two_shortcutMean N (logarithmicHorizon N) hN
  have h := hm.add (shortcutMean_exact_asymptotic.const_mul_left (2 : ℝ))
  convert h using 1
  funext N
  ring


/-! ## Literal ordinary horizons -/

lemma wordClock_succ (k : ℕ) (w : Word (k + 1)) :
    wordClock (k + 1) w = wordClock k (Fin.init w) +
      if w (Fin.last k) then 2 else 1 := by
  change (k + 1) + (oddCount k (Fin.init w) + if w (Fin.last k) then 1 else 0) =
    (k + oddCount k (Fin.init w)) + if w (Fin.last k) then 2 else 1
  split_ifs <;> omega

lemma wordClock_prev_le (k : ℕ) (w : Word (k + 1)) :
    wordClock k (Fin.init w) ≤ wordClock (k + 1) w := by
  rw [wordClock_succ]
  split_ifs <;> omega

def horizonMaximum (t : ℕ) : (k : ℕ) → Word k → ℝ
  | 0, _ => 1
  | k + 1, w => if wordClock (k + 1) w ≤ t + 1 then
      max (horizonMaximum t k (Fin.init w)) (coefficient (k + 1) w)
    else horizonMaximum t k (Fin.init w)

lemma horizonMaximum_active (t k : ℕ) (w : Word k) (h : wordClock k w ≤ t + 1) :
    horizonMaximum t k w = wordMaximum k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := (wordClock_prev_le k w).trans h
    rw [horizonMaximum, ite_eq_left h, ih _ hp]
    rfl

lemma horizonMaximum_prev_le (t k : ℕ) (w : Word (k + 1)) :
    horizonMaximum t k (Fin.init w) ≤ horizonMaximum t (k + 1) w := by
  rw [horizonMaximum]
  split_ifs
  · exact le_max_left _ _
  · rfl

lemma one_le_horizonMaximum (t k : ℕ) (w : Word k) : 1 ≤ horizonMaximum t k w := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih _).trans (horizonMaximum_prev_le t k w)

lemma horizonMaximum_le (t k : ℕ) (w : Word k) : horizonMaximum t k w ≤ wordMaximum k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [horizonMaximum, wordMaximum]
    split_ifs
    · exact max_le_max (ih _) le_rfl
    · exact (ih _).trans (le_max_left _ _)

lemma coefficient_le_horizonMaximum (t k : ℕ) (w : Word k) (h : wordClock k w ≤ t + 1) :
    coefficient k w ≤ horizonMaximum t k w := by
  rw [horizonMaximum_active t k w h]
  exact coefficient_le_maximum _ _

lemma horizonMaximum_increment (t k : ℕ) (w : Word (k + 1)) :
    horizonMaximum t (k + 1) w = horizonMaximum t k (Fin.init w) +
      if wordClock (k + 1) w ≤ t + 1 then recordIncrement k w else 0 := by
  by_cases h : wordClock (k + 1) w ≤ t + 1
  · have hp := (wordClock_prev_le k w).trans h
    rw [ite_eq_left h, horizonMaximum_active t (k + 1) w h,
      horizonMaximum_active t k (Fin.init w) hp]
    unfold recordIncrement
    ring
  · simp [horizonMaximum, h]

def activeRecordMean (t k : ℕ) : ℝ := average (k + 1) (fun w =>
  if wordClock (k + 1) w ≤ t + 1 then recordIncrement k w else 0)

lemma average_horizonMaximum (t k : ℕ) :
    average k (horizonMaximum t k) = 1 + ∑ i ∈ range k, activeRecordMean t i := by
  induction k with
  | zero => simp [average, horizonMaximum]
  | succ k ih =>
    have he : horizonMaximum t (k + 1) = (fun w => horizonMaximum t k (Fin.init w) +
        if wordClock (k + 1) w ≤ t + 1 then recordIncrement k w else 0) :=
      funext (horizonMaximum_increment t k)
    rw [he, average_add, average_init, ih, sum_range_succ]
    unfold activeRecordMean
    ring

lemma recordIncrement_le_coefficient (k : ℕ) (w : Word (k + 1)) :
    recordIncrement k w ≤ coefficient (k + 1) w := by
  have hp := (one_le_wordMaximum k (Fin.init w))
  change max (wordMaximum k (Fin.init w)) (coefficient (k + 1) w) -
    wordMaximum k (Fin.init w) ≤ coefficient (k + 1) w
  rcases le_total (coefficient (k + 1) w) (wordMaximum k (Fin.init w)) with h | h
  · rw [max_eq_left h]
    have := coefficient_pos (k + 1) w
    linarith
  · rw [max_eq_right h]
    linarith

lemma activeRecordMean_nonneg (t k : ℕ) : 0 ≤ activeRecordMean t k := by
  apply average_nonneg
  intro w
  split_ifs <;> first | exact recordIncrement_nonneg _ _ | rfl

lemma activeRecordMean_le (t k : ℕ) : activeRecordMean t k ≤ recordIncrementMean k := by
  apply average_mono
  intro w
  split_ifs
  · rfl
  · exact recordIncrement_nonneg _ _

lemma activeRecordMean_missed (t k : ℕ) :
    recordIncrementMean k - activeRecordMean t k ≤
      expectation (tiltedMass (k + 1)) (fun w => if t + 1 < wordClock (k + 1) w then 1 else 0) := by
  rw [recordIncrementMean, activeRecordMean, ← average_sub, change_of_measure]
  apply average_mono
  intro w
  by_cases h : wordClock (k + 1) w ≤ t + 1
  · simp [h, not_lt_of_ge h]
  · simp only [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero, mul_one]
    exact recordIncrement_le_coefficient k w

lemma activeRecordMean_probability (t k : ℕ) :
    activeRecordMean t k ≤ expectation (tiltedMass (k + 1))
      (fun w => if wordClock (k + 1) w ≤ t + 1 then 1 else 0) := by
  rw [activeRecordMean, change_of_measure]
  apply average_mono
  intro w
  split_ifs
  · simpa only [mul_one] using recordIncrement_le_coefficient k w
  · simp

def literalWordMaximum (t : ℕ) (w : Word t) : ℝ := 2 * horizonMaximum t t w

lemma literalWordMaximum_nonneg (t : ℕ) (w : Word t) : 0 ≤ literalWordMaximum t w := by
  have h := one_le_horizonMaximum t t w
  unfold literalWordMaximum
  linarith

lemma average_literalWordMaximum (t : ℕ) :
    average t (literalWordMaximum t) = 2 * (1 + ∑ i ∈ range t, activeRecordMean t i) := by
  change average t (fun w => 2 * horizonMaximum t t w) = _
  rw [average_mul, average_horizonMaximum]

lemma average_literalWordMaximum_le (t : ℕ) :
    average t (literalWordMaximum t) ≤ 2 * nominalMean t := by
  change average t (fun w => 2 * horizonMaximum t t w) ≤ _
  rw [average_mul]
  exact mul_le_mul_of_nonneg_left (average_mono (horizonMaximum_le t t)) (by norm_num)

lemma horizonMaximum_parity_mono (t n : ℕ) : Monotone (fun k => horizonMaximum t k (parityPrefix k n)) :=
  monotone_nat_of_le_succ (fun k => by
    simpa only [parityPrefix_init] using horizonMaximum_prev_le t k (parityPrefix (k + 1) n))

lemma remainderTotal_parity_mono (n : ℕ) : Monotone (fun k => remainderTotal k (parityPrefix k n)) :=
  monotone_nat_of_le_succ (fun k => by
    change remainderTotal k (parityPrefix k n) ≤ remainderTotal k (parityPrefix k n) + _
    exact le_add_of_nonneg_right (affineRemainder_nonneg _ _))

lemma affineRemainder_le_total (k : ℕ) (w : Word k) : affineRemainder k w ≤ remainderTotal k w := by
  cases k with
  | zero => rfl
  | succ k => exact le_add_of_nonneg_left (remainderTotal_nonneg k (Fin.init w))

/-- Every ordinary observation is either a shortcut endpoint or its odd-block double. -/
theorem ordinary_time_representation (q n : ℕ) :
    ∃ j ≤ q, (ordinaryClock j n = q ∧ standard^[q] n = accelerated^[j] n) ∨
      (ordinaryClock j n = q + 1 ∧ standard^[q] n = 2 * accelerated^[j] n) := by
  induction q with
  | zero => exact ⟨0, le_rfl, Or.inl ⟨rfl, rfl⟩⟩
  | succ q ih =>
    obtain ⟨j, hj, he | he⟩ := ih
    · rcases he with ⟨hclock, hvalue⟩
      by_cases hb : Even (accelerated^[j] n)
      · refine ⟨j + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
        · simp [ordinaryClock, hb, hclock]
        · rw [Function.iterate_succ_apply', hvalue, ← accelerated_eq_standard_of_even hb,
            Function.iterate_succ_apply']
      · refine ⟨j + 1, by omega, Or.inr ⟨?_, ?_⟩⟩
        · simp [ordinaryClock, hb, hclock]
        · rw [Function.iterate_succ_apply', hvalue,
            standard_eq_two_mul_accelerated_of_not_even hb, Function.iterate_succ_apply']
    · rcases he with ⟨hclock, hvalue⟩
      refine ⟨j, by omega, Or.inl ⟨hclock, ?_⟩⟩
      rw [Function.iterate_succ_apply', hvalue]
      change collatzStep (2 * accelerated^[j] n) = _
      rw [collatzStep_eq_div_two_of_even (even_two_mul _), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]


lemma horizonMaximum_le_ordinaryHeight (t k n : ℕ) :
    (2 * horizonMaximum t k (parityPrefix k n) - 1) * n ≤ (ordinaryHeight t n : ℝ) := by
  induction k with
  | zero =>
    have h : (n : ℝ) ≤ ordinaryHeight t n := by exact_mod_cast start_le_trajectoryMaximum standard t n
    convert h using 1
    norm_num [horizonMaximum]
  | succ k ih =>
    by_cases hc : wordClock (k + 1) (parityPrefix (k + 1) n) ≤ t + 1
    · have hp : wordClock k (parityPrefix k n) ≤ t + 1 := by
        simpa only [parityPrefix_init] using (wordClock_prev_le k (parityPrefix (k + 1) n)).trans hc
      rw [horizonMaximum, ite_eq_left hc, parityPrefix_init]
      by_cases he : Even (accelerated^[k] n)
      · have ha : coefficient (k + 1) (parityPrefix (k + 1) n) ≤
            horizonMaximum t k (parityPrefix k n) := by
          rw [horizonMaximum_active t k _ hp, coefficient_parity_step]
          simp only [parityBit, he, not_true_eq_false, decide_false, multiplier, Bool.false_eq_true, ↓reduceIte]
          have h := coefficient_le_maximum k (parityPrefix k n)
          have h0 := coefficient_pos k (parityPrefix k n)
          linarith
        rw [max_eq_left ha]
        exact ih
      · have hclock : ordinaryClock k n + 1 ≤ t := by
          rw [← ordinaryClock_eq_wordClock, ordinaryClock, ite_eq_right he] at hc
          omega
        have hv : standard^[ordinaryClock k n + 1] n = 2 * accelerated^[k + 1] n := by
          rw [Function.iterate_succ_apply', ordinaryClock_iterate,
            standard_eq_two_mul_accelerated_of_not_even he, Function.iterate_succ_apply']
        have hd : (2 : ℝ) * (accelerated^[k + 1] n : ℝ) ≤ ordinaryHeight t n := by
          have h := iterate_le_trajectoryMaximum standard (n := n) hclock
          rw [hv] at h
          exact_mod_cast h
        have ha := coefficient_le_iterate (k + 1) n
        rcases le_total (coefficient (k + 1) (parityPrefix (k + 1) n))
            (horizonMaximum t k (parityPrefix k n)) with h | h
        · rw [max_eq_left h]
          exact ih
        · rw [max_eq_right h]
          nlinarith [show (0 : ℝ) ≤ n by positivity]
    · simpa only [horizonMaximum, ite_eq_right hc, parityPrefix_init] using ih

lemma ordinaryHeight_le_horizon_add_remainder (t n : ℕ) :
    (ordinaryHeight t n : ℝ) ≤
      2 * horizonMaximum t t (parityPrefix t n) * n + 2 * remainderTotal t (parityPrefix t n) := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_mem_eq_sup (range (t + 1))
    (show (range (t + 1)).Nonempty from ⟨0, by simp⟩) (fun q => standard^[q] n)
  have hqt : q ≤ t := by have := mem_range.mp hq; omega
  change (((range (t + 1)).sup (fun q => standard^[q] n) : ℕ) : ℝ) ≤ _
  rw [hmax]
  obtain ⟨j, hj, he⟩ := ordinary_time_representation q n
  have hclock : wordClock j (parityPrefix j n) ≤ t + 1 := by
    rw [← ordinaryClock_eq_wordClock]
    rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have ha := (coefficient_le_horizonMaximum t j (parityPrefix j n) hclock).trans
    (horizonMaximum_parity_mono t n (hj.trans hqt))
  have hb := (affineRemainder_le_total j (parityPrefix j n)).trans
    (remainderTotal_parity_mono n (hj.trans hqt))
  have hn := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)
  have hvalue : (accelerated^[j] n : ℝ) ≤
      horizonMaximum t t (parityPrefix t n) * n + remainderTotal t (parityPrefix t n) := by
    rw [affine_formula]
    exact add_le_add hn hb
  rcases he with ⟨_, hv⟩ | ⟨_, hv⟩
  · rw [hv]
    have hr := one_le_horizonMaximum t t (parityPrefix t n)
    have hs := remainderTotal_nonneg t (parityPrefix t n)
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  · rw [hv]
    push_cast
    linarith

/-- Pointwise literal-clock transfer, including the possible initial-value error. -/
lemma ordinary_relative_error (t n : ℕ) (hn : 0 < n) :
    |(ordinaryHeight t n : ℝ) / n - literalWordMaximum t (parityPrefix t n)| ≤
      1 + 2 * (remainderTotal t (parityPrefix t n) / n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := (le_div_iff₀ hp).mpr (horizonMaximum_le_ordinaryHeight t t n)
  have hu := div_le_div_of_nonneg_right (ordinaryHeight_le_horizon_add_remainder t n) hp.le
  rw [add_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc] at hu
  have hs := div_nonneg (remainderTotal_nonneg t (parityPrefix t n)) hp.le
  unfold literalWordMaximum
  rw [abs_le]
  constructor <;> linarith


lemma wordWeightedMean_le (N k : ℕ) (hN : 0 < N) (f : Word k → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (∑ i ∈ range N, f (parityPrefix k (i + 1)) / (i + 1)) / N ≤
      average k f * ((2 : ℝ) ^ k / N + 1 / (2 : ℝ) ^ k + 1 / N) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h := div_le_div_of_nonneg_right (wordWeightedSum_le N k f hf) hp.le
  rw [total_eq_average] at h
  have hq : ((N / 2 ^ k : ℕ) : ℝ) / N ≤ 1 / (2 : ℝ) ^ k := by
    apply (div_le_div_iff₀ hp hQ).mpr
    simpa only [one_mul] using (show ((N / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ N by
      exact_mod_cast Nat.div_mul_le_self N (2 ^ k))
  have hq' : ((N / 2 ^ k + 1 : ℕ) : ℝ) / N ≤ 1 / (2 : ℝ) ^ k + 1 / N := by
    push_cast
    rw [add_div]
    linarith
  have he : ((1 + ((N / 2 ^ k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) *
      ((2 : ℝ) ^ k * average k f)) / N =
      average k f * ((2 : ℝ) ^ k / N + ((N / 2 ^ k + 1 : ℕ) : ℝ) / N) := by field_simp
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left hq' (average_nonneg k f hf)
  nlinarith

lemma mean_transfer_abs (N k : ℕ) (hN : 0 < N) (f : Word k → ℝ) (hf : ∀ w, 0 ≤ f w)
    (g : ℕ → ℝ) (a b : ℝ) (hb : 0 ≤ b)
    (hpoint : ∀ n, 0 < n → |g n - f (parityPrefix k n)| ≤
      a + b * (remainderTotal k (parityPrefix k n) / n)) :
    |(∑ i ∈ range N, g (i + 1)) / N - average k f| ≤
      a + b * (k * (k + 1) / 8) * ((2 : ℝ) ^ k / N + 1 / (2 : ℝ) ^ k + 1 / N) +
        ((2 : ℝ) ^ k / N) * average k f := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let P := wordSum N k f / N
  have hdiff : |(∑ i ∈ range N, g (i + 1)) / N - P| ≤
      a + b * ((∑ i ∈ range N, remainderTotal k (parityPrefix k (i + 1)) / (i + 1)) / N) := by
    have hs := (abs_sum_le_sum_abs (fun i : ℕ => g (i + 1) - f (parityPrefix k (i + 1))) (range N)).trans
      (sum_le_sum (fun i _ => hpoint (i + 1) (by omega)))
    have h := div_le_div_of_nonneg_right hs hp.le
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, add_div, Nat.cast_add, Nat.cast_one] at h
    rw [mul_div_cancel_left₀ _ hp.ne'] at h
    change _ ≤ _ at h
    have he : |(∑ i ∈ range N, g (i + 1)) / N - P| =
        |(∑ i ∈ range N, (g (i + 1) - f (parityPrefix k (i + 1))))| / N := by
      dsimp [P, wordSum]
      rw [← sub_div, abs_div, abs_of_pos hp, sum_sub_distrib]
    rw [he, sum_sub_distrib]
    convert h using 1; ring
  have hS := wordWeightedMean_le N k hN (remainderTotal k) (remainderTotal_nonneg k)
  rw [average_remainderTotal] at hS
  have hbS := mul_le_mul_of_nonneg_left hS hb
  have hword := wordMean_error N k hN f hf
  change |P - average k f| ≤ _ at hword
  have htri := abs_sub_le ((∑ i ∈ range N, g (i + 1)) / N) P (average k f)
  nlinarith

lemma shortcutTransferExpression_log_bound :
    ∀ᶠ N : ℕ in atTop,
      ((2 : ℝ) ^ logarithmicHorizon N / N) * nominalMean (logarithmicHorizon N) +
        ((logarithmicHorizon N : ℝ) * (logarithmicHorizon N + 1) / 8) *
          ((2 : ℝ) ^ logarithmicHorizon N / N + 1 / (2 : ℝ) ^ logarithmicHorizon N + 1 / N) ≤
        shortcutTransferMajorant N := by
  filter_upwards [logarithmicHorizon_cylinder_bound, logarithmicHorizon_inverse_cylinder_bound,
    eventually_ge_atTop 2] with N hQ hQi hN
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : ((2 : ℝ) ^ logarithmicHorizon N / N) * nominalMean (logarithmicHorizon N) ≤
      ((logarithmicHorizon N : ℝ) + 1) / (Real.log N) ^ 2 := by
    calc
      _ ≤ (1 / (Real.log N) ^ 2) * nominalMean (logarithmicHorizon N) :=
        mul_le_mul_of_nonneg_right hQ (nominalMean_nonneg _)
      _ ≤ (1 / (Real.log N) ^ 2) * ((logarithmicHorizon N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (nominalMean_le _) (by positivity)
      _ = _ := by ring
  have hR := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hQ hQi) (le_refl (1 / (N : ℝ))))
    (show (0 : ℝ) ≤ (logarithmicHorizon N : ℝ) * (logarithmicHorizon N + 1) / 8 by positivity)
  exact add_le_add hC hR

lemma ordinaryMean_word_error_logarithmic :
    ∀ᶠ N : ℕ in atTop,
      |ordinaryMean N (logarithmicHorizon N) -
          average (logarithmicHorizon N) (literalWordMaximum (logarithmicHorizon N))| ≤
        1 + 2 * shortcutTransferMajorant N := by
  filter_upwards [shortcutTransferExpression_log_bound, eventually_ge_atTop 1] with N hB hN
  have h := mean_transfer_abs N (logarithmicHorizon N) hN
    (literalWordMaximum (logarithmicHorizon N)) (literalWordMaximum_nonneg _)
    (fun n => (ordinaryHeight (logarithmicHorizon N) n : ℝ) / n) 1 2 (by norm_num)
    (fun n hn => ordinary_relative_error (logarithmicHorizon N) n hn)
  have hc := mul_le_mul_of_nonneg_left (average_literalWordMaximum_le (logarithmicHorizon N))
    (show (0 : ℝ) ≤ (2 : ℝ) ^ logarithmicHorizon N / N by positivity)
  simp only [Nat.cast_add, Nat.cast_one] at h
  change |ordinaryMean N (logarithmicHorizon N) - _| ≤ _ at h
  nlinarith


lemma activeRecordMean_missed_le (t k : ℕ) (g : ℝ) (hg : 0 < g)
    (hgap : 7 / 4 * ((k + 1 : ℕ) : ℝ) + g ≤ (t : ℝ) + 1) :
    recordIncrementMean k - activeRecordMean t k ≤ (3 / 16 * ((k + 1 : ℕ) : ℝ)) / g ^ 2 := by
  apply (activeRecordMean_missed t k).trans
  apply (expectation_mono (tiltedMass_nonneg (k + 1)) ?_).trans
    (tilted_wordClock_deviation (k + 1) g hg)
  intro w
  by_cases h : t + 1 < wordClock (k + 1) w
  · have hv : (t : ℝ) + 1 < (wordClock (k + 1) w : ℝ) := by exact_mod_cast h
    have ha : g ≤ |(wordClock (k + 1) w : ℝ) - 7 / 4 * ((k + 1 : ℕ) : ℝ)| :=
      (show g ≤ (wordClock (k + 1) w : ℝ) - 7 / 4 * ((k + 1 : ℕ) : ℝ) by linarith).trans (le_abs_self _)
    norm_num only [Nat.cast_add, Nat.cast_one] at ha
    simp [h, ha]
  · simp only [ite_eq_right h]
    split_ifs <;> norm_num

lemma activeRecordMean_late_le (t k : ℕ) (g : ℝ) (hg : 0 < g)
    (hgap : (t : ℝ) + 1 + g ≤ 7 / 4 * ((k + 1 : ℕ) : ℝ)) :
    activeRecordMean t k ≤ (3 / 16 * ((k + 1 : ℕ) : ℝ)) / g ^ 2 := by
  apply (activeRecordMean_probability t k).trans
  apply (expectation_mono (tiltedMass_nonneg (k + 1)) ?_).trans
    (tilted_wordClock_deviation (k + 1) g hg)
  intro w
  by_cases h : wordClock (k + 1) w ≤ t + 1
  · have hv : (wordClock (k + 1) w : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast h
    have ha : g ≤ |(wordClock (k + 1) w : ℝ) - 7 / 4 * ((k + 1 : ℕ) : ℝ)| :=
      (show g ≤ -((wordClock (k + 1) w : ℝ) - 7 / 4 * ((k + 1 : ℕ) : ℝ)) by linarith).trans (neg_le_abs _)
    norm_num only [Nat.cast_add, Nat.cast_one] at ha
    simp [h, ha]
  · simp only [ite_eq_right h]
    split_ifs <;> norm_num

lemma average_horizonMaximum_lower (t L : ℕ) (hLt : L ≤ t) (g : ℝ) (hg : 0 < g)
    (hgap : 7 / 4 * (L : ℝ) + g ≤ (t : ℝ) + 1) :
    nominalMean L - (t : ℝ) * ((3 / 16 * t) / g ^ 2) ≤ average t (horizonMaximum t t) := by
  have hp (i : ℕ) (hi : i ∈ range L) : recordIncrementMean i - activeRecordMean t i ≤
      (3 / 16 * (t : ℝ)) / g ^ 2 := by
    have hil : ((i + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (show i + 1 ≤ L by have := mem_range.mp hi; omega)
    have hit : ((i + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show i + 1 ≤ t by have := mem_range.mp hi; omega)
    exact (activeRecordMean_missed_le t i g hg (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg g))
  have hs := sum_le_sum (s := range L) hp
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have ht : (∑ i ∈ range L, activeRecordMean t i) ≤ ∑ i ∈ range t, activeRecordMean t i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hLt) (fun i _ _ => activeRecordMean_nonneg t i)
  have hscale := mul_le_mul_of_nonneg_right (show (L : ℝ) ≤ t by exact_mod_cast hLt)
    (show (0 : ℝ) ≤ (3 / 16 * (t : ℝ)) / g ^ 2 by positivity)
  rw [average_horizonMaximum, nominalMean_eq_sum_records]
  linarith

lemma average_horizonMaximum_upper (t L : ℕ) (hLt : L ≤ t) (g : ℝ) (hg : 0 < g)
    (hgap : (t : ℝ) + 1 + g ≤ 7 / 4 * ((L + 1 : ℕ) : ℝ)) :
    average t (horizonMaximum t t) ≤ nominalMean L + (t : ℝ) * ((3 / 16 * t) / g ^ 2) := by
  have hp (i : ℕ) (hi : i ∈ range (t - L)) : activeRecordMean t (L + i) ≤
      (3 / 16 * (t : ℝ)) / g ^ 2 := by
    have hil : ((L + 1 : ℕ) : ℝ) ≤ ((L + i + 1 : ℕ) : ℝ) := by exact_mod_cast (show L + 1 ≤ L + i + 1 by omega)
    have hit : ((L + i + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show L + i + 1 ≤ t by have := mem_range.mp hi; omega)
    exact (activeRecordMean_late_le t (L + i) g hg (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg g))
  have hs := sum_le_sum (s := range (t - L)) hp
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  have hscale := mul_le_mul_of_nonneg_right (show ((t - L : ℕ) : ℝ) ≤ t by exact_mod_cast Nat.sub_le t L)
    (show (0 : ℝ) ≤ (3 / 16 * (t : ℝ)) / g ^ 2 by positivity)
  have hprefix := sum_le_sum (s := range L) (fun i _ => activeRecordMean_le t i)
  have hsplit : (∑ i ∈ range t, activeRecordMean t i) =
      (∑ i ∈ range L, activeRecordMean t i) + ∑ i ∈ range (t - L), activeRecordMean t (L + i) := by
    calc
      _ = ∑ i ∈ range (L + (t - L)), activeRecordMean t i := by rw [Nat.add_sub_of_le hLt]
      _ = _ := by rw [sum_range_add]
  rw [average_horizonMaximum, hsplit, nominalMean_eq_sum_records]
  linarith


def literalLowerLength (ε : ℝ) (t : ℕ) : ℕ := ⌊(4 / 7 - ε) * t⌋₊
def literalUpperLength (ε : ℝ) (t : ℕ) : ℕ := ⌈(4 / 7 + ε) * t⌉₊

lemma literalWordMean_epsilon_bounds (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 7)
    (t : ℕ) (ht : 0 < t) :
    2 * (nominalMean (literalLowerLength ε t) - 3 / (49 * ε ^ 2)) ≤ average t (literalWordMaximum t) ∧
      average t (literalWordMaximum t) ≤ 2 * (nominalMean (literalUpperLength ε t) + 12 / (49 * ε ^ 2)) := by
  have hp : (0 : ℝ) < t := by exact_mod_cast ht
  have hlow : (0 : ℝ) ≤ 4 / 7 - ε := by linarith
  have hhigh : (0 : ℝ) ≤ 4 / 7 + ε := by linarith
  have hL : literalLowerLength ε t ≤ t := Nat.floor_le_of_le
    (by have := mul_le_mul_of_nonneg_right (show (4 / 7 : ℝ) - ε ≤ 1 by linarith) hp.le; simpa using this)
  have hU : literalUpperLength ε t ≤ t := Nat.ceil_le.mpr
    (by have := mul_le_mul_of_nonneg_right (show (4 / 7 : ℝ) + ε ≤ 1 by linarith) hp.le; simpa using this)
  have hfloor : (literalLowerLength ε t : ℝ) ≤ (4 / 7 - ε) * t := Nat.floor_le (mul_nonneg hlow hp.le)
  have hceil : (4 / 7 + ε) * (t : ℝ) ≤ literalUpperLength ε t := Nat.le_ceil _
  have hleft := average_horizonMaximum_lower t (literalLowerLength ε t) hL
    ((7 * ε / 4) * t) (by positivity) (by nlinarith)
  have hright := average_horizonMaximum_upper t (literalUpperLength ε t) hU
    ((7 * ε / 8) * t) (by positivity) (by push_cast; nlinarith)
  have hl : (t : ℝ) * ((3 / 16 * t) / (((7 * ε / 4) * t) ^ 2)) = 3 / (49 * ε ^ 2) := by
    field_simp
    ring
  have hu : (t : ℝ) * ((3 / 16 * t) / (((7 * ε / 8) * t) ^ 2)) = 12 / (49 * ε ^ 2) := by
    field_simp
    ring
  rw [hl] at hleft
  rw [hu] at hright
  have he : average t (literalWordMaximum t) = 2 * average t (horizonMaximum t t) := by
    change average t (fun w => 2 * horizonMaximum t t w) = _
    rw [average_mul]
  rw [he]
  constructor <;> linarith

lemma nominalMean_scaled_tendsto (L : ℕ → ℕ) (a : ℝ)
    (hL : Tendsto (fun t => (L t : ℝ) / t) atTop (𝓝 a)) :
    Tendsto (fun t => nominalMean (L t) / t) atTop (𝓝 (ballotConstant * a)) := by
  have he : Tendsto (fun t : ℕ => (nominalMean (L t) - ballotConstant * L t) / t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ᶠ t : ℕ in atTop,
        ‖(nominalMean (L t) - ballotConstant * L t) / t‖ ≤ (1 + recordErrorBudget) / t := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have hp : (0 : ℝ) < t := by exact_mod_cast ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (nominalMean_linear_error (L t)) hp.le
    exact squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _)) hb
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1 + recordErrorBudget))
  have h := he.add (hL.const_mul ballotConstant)
  simp only [zero_add] at h
  apply h.congr
  intro t
  ring

lemma literalLowerBound_tendsto (ε : ℝ) (hε : ε < 1 / 7) :
    Tendsto (fun t : ℕ => 2 * (nominalMean (literalLowerLength ε t) - 3 / (49 * ε ^ 2)) / t)
      atTop (𝓝 (2 * (ballotConstant * (4 / 7 - ε)))) := by
  have hL : Tendsto (fun t : ℕ => (literalLowerLength ε t : ℝ) / t)
      atTop (𝓝 (4 / 7 - ε)) :=
    (tendsto_nat_floor_mul_div_atTop (by linarith : (0 : ℝ) ≤ 4 / 7 - ε)).comp tendsto_natCast_atTop_atTop
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (3 / (49 * ε ^ 2))
  have h := ((nominalMean_scaled_tendsto _ _ hL).sub hc).const_mul 2
  simp only [sub_zero] at h
  apply h.congr
  intro t
  ring

lemma literalUpperBound_tendsto (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun t : ℕ => 2 * (nominalMean (literalUpperLength ε t) + 12 / (49 * ε ^ 2)) / t)
      atTop (𝓝 (2 * (ballotConstant * (4 / 7 + ε)))) := by
  have hL : Tendsto (fun t : ℕ => (literalUpperLength ε t : ℝ) / t)
      atTop (𝓝 (4 / 7 + ε)) :=
    (tendsto_nat_ceil_mul_div_atTop (by linarith : (0 : ℝ) ≤ 4 / 7 + ε)).comp tendsto_natCast_atTop_atTop
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (12 / (49 * ε ^ 2))
  have h := ((nominalMean_scaled_tendsto _ _ hL).add hc).const_mul 2
  simp only [add_zero] at h
  apply h.congr
  intro t
  ring

/-- The exact nominal literal-clock slope. The proof uses finite clock concentration,
so it needs neither a strong-law assumption nor an infinite word probability space. -/
theorem literalWordMean_ratio_tendsto :
    Tendsto (fun t : ℕ => average t (literalWordMaximum t) / t)
      atTop (𝓝 ((8 / 7) * ballotConstant)) := by
  have hC := ballotConstant_pos
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := min (1 / 14 : ℝ) (((8 / 7) * ballotConstant - a) / (4 * ballotConstant + 1))
    have hd : 0 < 4 * ballotConstant + 1 := by positivity
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) hd)
    have hε' : ε < 1 / 7 := (min_le_left _ _).trans_lt (by norm_num)
    have he := (le_div_iff₀ hd).mp (min_le_right (1 / 14 : ℝ)
      (((8 / 7) * ballotConstant - a) / (4 * ballotConstant + 1)))
    have hlim : a < 2 * (ballotConstant * (4 / 7 - ε)) := by
      change ε * (4 * ballotConstant + 1) ≤ _ at he
      nlinarith [mul_nonneg hε.le hC.le]
    have hnear := (literalLowerBound_tendsto ε hε').eventually (lt_mem_nhds hlim)
    filter_upwards [hnear, eventually_ge_atTop 1] with t ht ht'
    exact ht.trans_le (div_le_div_of_nonneg_right
      (literalWordMean_epsilon_bounds ε hε hε' t ht').1 (Nat.cast_nonneg t))
  · intro b hb
    let ε := min (1 / 14 : ℝ) ((b - (8 / 7) * ballotConstant) / (4 * ballotConstant + 1))
    have hd : 0 < 4 * ballotConstant + 1 := by positivity
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) hd)
    have hε' : ε < 1 / 7 := (min_le_left _ _).trans_lt (by norm_num)
    have he := (le_div_iff₀ hd).mp (min_le_right (1 / 14 : ℝ)
      ((b - (8 / 7) * ballotConstant) / (4 * ballotConstant + 1)))
    have hlim : 2 * (ballotConstant * (4 / 7 + ε)) < b := by
      change ε * (4 * ballotConstant + 1) ≤ _ at he
      nlinarith [mul_nonneg hε.le hC.le]
    have hnear := (literalUpperBound_tendsto ε hε).eventually (gt_mem_nhds hlim)
    filter_upwards [hnear, eventually_ge_atTop 1] with t ht ht'
    exact (div_le_div_of_nonneg_right (literalWordMean_epsilon_bounds ε hε hε' t ht').2
      (Nat.cast_nonneg t)).trans_lt ht


lemma logarithmicHorizon_tendsto : Tendsto logarithmicHorizon atTop atTop :=
  tendsto_nat_floor_atTop.comp realHorizon_tendsto

/-- The literal ordinary-clock mean has the exact leading coefficient `8 C_*/7`. -/
theorem ordinaryMean_ratio_tendsto :
    Tendsto (fun N : ℕ => ordinaryMean N (logarithmicHorizon N) / logarithmicHorizon N)
      atTop (𝓝 ((8 / 7) * ballotConstant)) := by
  have hK : Tendsto (fun N : ℕ => (logarithmicHorizon N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp logarithmicHorizon_tendsto
  have hb : Tendsto (fun N : ℕ => (1 + 2 * shortcutTransferMajorant N) / logarithmicHorizon N)
      atTop (𝓝 0) :=
    (tendsto_const_nhds.add (shortcutTransferMajorant_tendsto.const_mul 2)).div_atTop hK
  have he : Tendsto (fun N : ℕ => (ordinaryMean N (logarithmicHorizon N) -
      average (logarithmicHorizon N) (literalWordMaximum (logarithmicHorizon N))) / logarithmicHorizon N)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ N : ℕ in atTop,
        ‖(ordinaryMean N (logarithmicHorizon N) -
          average (logarithmicHorizon N) (literalWordMaximum (logarithmicHorizon N))) / logarithmicHorizon N‖ ≤
        (1 + 2 * shortcutTransferMajorant N) / logarithmicHorizon N := by
      filter_upwards [ordinaryMean_word_error_logarithmic,
        logarithmicHorizon_tendsto.eventually_ge_atTop 1] with N hN hKN
      have hp : (0 : ℝ) < logarithmicHorizon N := by exact_mod_cast hKN
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right hN hp.le
    exact squeeze_zero' (Eventually.of_forall (fun N => norm_nonneg _)) hbound hb
  have hnom := literalWordMean_ratio_tendsto.comp logarithmicHorizon_tendsto
  have h := he.add hnom
  simp only [zero_add] at h
  apply h.congr
  intro N
  dsimp only [Function.comp_apply]
  ring

/-- Theorem 2, literal ordinary horizon: `(8/7) C_* K + o(K)`. -/
theorem ordinaryMean_exact_asymptotic :
    (fun N : ℕ => ordinaryMean N (logarithmicHorizon N) -
      (8 / 7) * ballotConstant * logarithmicHorizon N) =o[atTop]
      (fun N : ℕ => (logarithmicHorizon N : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [logarithmicHorizon_tendsto.eventually_ge_atTop 1] with N hN
    intro hz
    have hp : (0 : ℝ) < logarithmicHorizon N := by exact_mod_cast hN
    exact (hp.ne' hz).elim
  · have h := ordinaryMean_ratio_tendsto.sub_const ((8 / 7) * ballotConstant)
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards [logarithmicHorizon_tendsto.eventually_ge_atTop 1] with N hN
    have hp : (0 : ℝ) < logarithmicHorizon N := by exact_mod_cast hN
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne']


/-! ## Linear-time evaluation of the two binomial tails -/

def lowCount (n r : ℕ) : ℕ := ∑ b ∈ range r, n.choose b
def lowWeight (n r : ℕ) : ℕ := ∑ b ∈ range r, n.choose b * 3 ^ b

lemma lowCount_add (n r : ℕ) : lowCount n (r + 1) = lowCount n r + n.choose r :=
  sum_range_succ _ _

lemma lowWeight_add (n r : ℕ) : lowWeight n (r + 1) = lowWeight n r + n.choose r * 3 ^ r :=
  sum_range_succ _ _

lemma lowCount_pascal (n r : ℕ) :
    lowCount (n + 1) (r + 1) = lowCount n (r + 1) + lowCount n r := by
  induction r with
  | zero => simp [lowCount]
  | succ r ih =>
    rw [lowCount_add, ih, Nat.choose_succ_succ, lowCount_add n (r + 1), lowCount_add n r]
    simp only [Nat.succ_eq_add_one]
    omega

lemma lowWeight_pascal (n r : ℕ) :
    lowWeight (n + 1) (r + 1) = lowWeight n (r + 1) + 3 * lowWeight n r := by
  induction r with
  | zero => simp [lowWeight]
  | succ r ih =>
    rw [lowWeight_add, ih, Nat.choose_succ_succ, lowWeight_add n (r + 1), lowWeight_add n r, pow_succ]
    ring

lemma lowCount_same (n r : ℕ) (hr : 1 ≤ r) :
    lowCount (n + 1) r + n.choose (r - 1) = 2 * lowCount n r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [lowCount_pascal, lowCount_add]
  simp only [Nat.add_sub_cancel]
  omega

lemma lowWeight_same (n r : ℕ) (hr : 1 ≤ r) :
    lowWeight (n + 1) r + n.choose (r - 1) * 3 ^ r = 4 * lowWeight n r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [lowWeight_pascal, lowWeight_add, pow_succ]
  simp only [Nat.add_sub_cancel]
  ring

lemma lowCount_increase (n r : ℕ) :
    lowCount (n + 1) (r + 1) = 2 * lowCount n r + n.choose r := by
  rw [lowCount_pascal, lowCount_add]
  omega

lemma lowWeight_increase (n r : ℕ) :
    lowWeight (n + 1) (r + 1) = 4 * lowWeight n r + n.choose r * 3 ^ r := by
  rw [lowWeight_pascal, lowWeight_add]
  ring

structure TailState where
  q : ℕ
  r : ℕ
  p : ℕ
  c : ℕ
  d : ℕ
  l : ℕ
  v : ℕ

def TailState.Correct (n : ℕ) (s : TailState) : Prop :=
  s.q = 2 ^ n ∧ s.p = 3 ^ s.r ∧ 1 ≤ s.r ∧ s.r ≤ n + 1 ∧
    3 ^ (s.r - 1) ≤ s.q ∧ s.q < s.p ∧ s.c = n.choose s.r ∧
    s.d = n.choose (s.r - 1) ∧ s.l = lowCount n s.r ∧ s.v = lowWeight n s.r

def initialTailState : TailState := ⟨1, 1, 3, 0, 1, 1, 1⟩

lemma initialTailState_correct : TailState.Correct 0 initialTailState := by
  norm_num [TailState.Correct, initialTailState, lowCount, lowWeight]

def tailStep (n : ℕ) (s : TailState) : TailState :=
  if 2 * s.q < s.p then
    ⟨2 * s.q, s.r, s.p, s.c + s.d, s.d * (n + 1) / (n + 2 - s.r),
      2 * s.l - s.d, 4 * s.v - s.d * s.p⟩
  else
    ⟨2 * s.q, s.r + 1, 3 * s.p, s.c * (n + 1) / (s.r + 1), s.c + s.d,
      2 * s.l + s.c, 4 * s.v + s.c * s.p⟩

lemma tailStep_correct (n : ℕ) (s : TailState) (hs : TailState.Correct n s) :
    TailState.Correct (n + 1) (tailStep n s) := by
  rcases hs with ⟨hq, hp, hr, hrn, hlo, hhi, hc, hd, hl, hv⟩
  have hpascal : n.choose s.r + n.choose (s.r - 1) = (n + 1).choose s.r := by
    obtain ⟨r, hrr⟩ : ∃ r, s.r = r + 1 := ⟨s.r - 1, by omega⟩
    rw [hrr, Nat.add_sub_cancel, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega
  by_cases h : 2 * s.q < s.p
  · have hden : 0 < n + 2 - s.r := by omega
    have hm : n.choose (s.r - 1) * (n + 1) / (n + 2 - s.r) =
        (n + 1).choose (s.r - 1) := by
      have he : n + 1 - (s.r - 1) = n + 2 - s.r := by omega
      rw [Nat.choose_mul_succ_eq, he, Nat.mul_div_cancel _ hden]
    have hL := lowCount_same n s.r hr
    have hV := lowWeight_same n s.r hr
    simp only [tailStep, ite_eq_left h, TailState.Correct]
    constructor
    · rw [hq, pow_succ]; omega
    constructor
    · exact hp
    constructor
    · exact hr
    constructor
    · omega
    constructor
    · omega
    constructor
    · exact h
    constructor
    · rw [hc, hd, hpascal]
    constructor
    · rw [hd, hm]
    constructor
    · rw [hl, hd, ← hL, Nat.add_sub_cancel]
    · rw [hv, hd, hp, ← hV, Nat.add_sub_cancel]
  · have hm : n.choose s.r * (n + 1) / (s.r + 1) = (n + 1).choose (s.r + 1) := by
      rw [Nat.mul_comm _ (n + 1), Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (by omega)]
    have hp0 : 0 < s.p := by rw [hp]; positivity
    simp only [tailStep, ite_eq_right h, TailState.Correct]
    constructor
    · rw [hq, pow_succ]; omega
    constructor
    · rw [hp, pow_succ]; omega
    constructor
    · omega
    constructor
    · omega
    constructor
    · simp only [Nat.add_sub_cancel]
      rw [← hp]
      omega
    constructor
    · omega
    constructor
    · rw [hc, hm]
    constructor
    · simp only [Nat.add_sub_cancel]
      rw [hc, hd, hpascal]
    constructor
    · rw [hl, hc, lowCount_increase]
    · rw [hv, hc, hp, lowWeight_increase]


lemma binomialNumerator_cut (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n + 1)
    (hlo : 3 ^ (r - 1) ≤ 2 ^ n) (hhi : 2 ^ n < 3 ^ r) :
    binomialNumerator n = 2 ^ n * (2 ^ n - lowCount n r) + lowWeight n r := by
  let T := ∑ i ∈ range (n + 1 - r), n.choose (r + i)
  have ht : lowCount n r + T = 2 ^ n := by
    have h : (∑ b ∈ range (r + (n + 1 - r)), n.choose b) =
        lowCount n r + T := by rw [sum_range_add]; rfl
    rw [Nat.add_sub_of_le hrn, Nat.sum_range_choose] at h
    exact h.symm
  have hn : binomialNumerator n = lowWeight n r + 2 ^ n * T := by
    change (∑ b ∈ range (n + 1), n.choose b * (if 2 ^ n < 3 ^ b then 2 ^ n else 3 ^ b)) =
      (∑ b ∈ range r, n.choose b * 3 ^ b) + 2 ^ n * T
    conv_lhs => rw [show n + 1 = r + (n + 1 - r) by omega, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro b hb
      have hp : 3 ^ b ≤ 2 ^ n := (Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) (by have := mem_range.mp hb; omega)).trans hlo
      simp [not_lt_of_ge hp]
    · unfold T
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hp : 2 ^ n < 3 ^ (r + i) := hhi.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) (by omega))
      simp [hp, Nat.mul_comm]
  have he : T = 2 ^ n - lowCount n r := by omega
  rw [hn, he]
  omega

def tailNumerator (s : TailState) : ℕ := s.q * (s.q - s.l) + s.v

lemma tailNumerator_correct (n : ℕ) (s : TailState) (hs : TailState.Correct n s) :
    tailNumerator s = binomialNumerator n := by
  rcases hs with ⟨hq, hp, hr, hrn, hlo, hhi, hc, hd, hl, hv⟩
  have h := binomialNumerator_cut n s.r hr hrn
    (by simpa only [hq] using hlo) (by simpa only [hq, hp] using hhi)
  simpa only [tailNumerator, hq, hl, hv] using h.symm

/-- Eagerly expose every integer state field to the kernel before the next update. -/
def withTailState (s : TailState) (f : TailState → ℕ) : ℕ :=
  withNatValue s.q fun q => withNatValue s.r fun r => withNatValue s.p fun p =>
  withNatValue s.c fun c => withNatValue s.d fun d => withNatValue s.l fun l =>
  withNatValue s.v fun v => f ⟨q, r, p, c, d, l, v⟩

lemma withTailState_eq (s : TailState) (f : TailState → ℕ) : withTailState s f = f s := by
  cases s
  simp only [withTailState, withNatValue_eq]

def tailCertificateLoop (P : ℕ) : ℕ → ℕ → TailState → ℕ → ℕ
  | _, 0, _, a => a
  | n, m + 1, s, a =>
      withNatValue n fun n => withTailState s fun s => withNatValue a fun a =>
        let s' := tailStep n s
        tailCertificateLoop P (n + 1) m s'
          (a + P * tailNumerator s' / ((n + 1) * s'.q ^ 2))

lemma tailCertificateLoop_eq (m n P : ℕ) (s : TailState) (a : ℕ) (hs : TailState.Correct n s) :
    tailCertificateLoop P n m s a = a + ∑ i ∈ range m, ballotScaledTerm (n + i) P := by
  induction m generalizing n s a with
  | zero => simp [tailCertificateLoop]
  | succ m ih =>
    have hs' := tailStep_correct n s hs
    have ht : P * tailNumerator (tailStep n s) / ((n + 1) * (tailStep n s).q ^ 2) =
        ballotScaledTerm n P := by
      rw [tailNumerator_correct (n + 1) _ hs', ballotScaledTerm, fastBinomialNumerator_eq, hs'.1]
      have hp : (2 ^ (n + 1) : ℕ) ^ 2 = 4 ^ (n + 1) := by rw [pow_two, ← mul_pow]; rfl
      rw [hp]
    rw [tailCertificateLoop, withNatValue_eq, withTailState_eq, withNatValue_eq]
    dsimp only
    rw [ih (n + 1) (tailStep n s) _ hs', ht, sum_range_succ']
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.add_zero]

def fastTailCertificate (m P : ℕ) : ℕ := tailCertificateLoop P 0 m initialTailState 0

lemma ballotScaledPartial_eq_sum (m P : ℕ) :
    ballotScaledPartial m P = ∑ n ∈ range m, ballotScaledTerm n P := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ballotScaledPartial, sum_range_succ, ih]

theorem fastTailCertificate_eq (m P : ℕ) : fastTailCertificate m P = ballotScaledPartial m P := by
  have h := tailCertificateLoop_eq m 0 P initialTailState 0 initialTailState_correct
  simpa only [fastTailCertificate, Nat.zero_add, ← ballotScaledPartial_eq_sum] using h


def exponentialCertificateLower : ℚ :=
  exponentialTaylor 85 (-exponentCertificateUpper) - 2 / (Nat.factorial 85 : ℚ)

def exponentialCertificateUpper : ℚ :=
  exponentialTaylor 85 (-exponentCertificateLower) + 2 / (Nat.factorial 85 : ℚ)

def decimalCertificateLower : ℚ := 108814365910709589199444250901027125 / 10 ^ 36
def decimalCertificateUpper : ℚ := 108814365910709589199444250901027178 / 10 ^ 36

set_option Elab.async false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem exponentialCertificate_arithmetic :
    0 ≤ exponentialCertificateLower ∧
      decimalCertificateLower < exponentialCertificateLower ^ 4 ∧
      exponentialCertificateUpper ^ 4 < decimalCertificateUpper := by
  decide +kernel

lemma ballotConstant_decimal_of_exponent_certificate
    (h : 4 * (exponentCertificateLower : ℝ) ≤ ∑' n : ℕ, ballotSeriesTerm n)
    (h' : (∑' n : ℕ, ballotSeriesTerm n) ≤ 4 * (exponentCertificateUpper : ℝ)) :
    (decimalCertificateLower : ℝ) < ballotConstant ∧
      ballotConstant < (decimalCertificateUpper : ℝ) := by
  have hc := ballotConstant_bounds_of_exponent_bounds h h'
  have heB := exponentialTaylor_bounds (-exponentCertificateUpper)
    (by norm_num [exponentCertificateUpper])
  have heA := exponentialTaylor_bounds (-exponentCertificateLower)
    (by norm_num [exponentCertificateLower])
  have hB : (exponentialCertificateLower : ℝ) ≤ Real.exp (-(exponentCertificateUpper : ℝ)) := by
    simpa only [exponentialCertificateLower, Rat.cast_neg] using heB.1
  have hA : Real.exp (-(exponentCertificateLower : ℝ)) ≤ (exponentialCertificateUpper : ℝ) := by
    simpa only [exponentialCertificateUpper, Rat.cast_neg] using heA.2
  have h0 : (0 : ℝ) ≤ exponentialCertificateLower := by
    exact_mod_cast exponentialCertificate_arithmetic.1
  have hl : (decimalCertificateLower : ℝ) < (exponentialCertificateLower : ℝ) ^ 4 := by
    exact_mod_cast exponentialCertificate_arithmetic.2.1
  have hu : (exponentialCertificateUpper : ℝ) ^ 4 < (decimalCertificateUpper : ℝ) := by
    exact_mod_cast exponentialCertificate_arithmetic.2.2
  exact ⟨(hl.trans_le (pow_le_pow_left₀ h0 hB 4)).trans_le hc.1,
    (hc.2.trans (pow_le_pow_left₀ (Real.exp_pos _).le hA 4)).trans_lt hu⟩

/-! The finite exponent sum is evaluated by the proved linear-time tail recurrence. -/

set_option Elab.async false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem fastTailCertificate_2400 :
    fastTailCertificate 2400 (10 ^ 50) =
      221811191365626567086544234969328809021517918570978 := by
  decide +kernel

/-- Exact fixed-mesh lower sum through all 2400 binomial rows. -/
theorem ballotScaledPartial_2400 :
    ballotScaledPartial 2400 (10 ^ 50) =
      221811191365626567086544234969328809021517918570978 :=
  (fastTailCertificate_eq 2400 (10 ^ 50)).symm.trans fastTailCertificate_2400

set_option Elab.async false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem exponentCertificate_mesh_arithmetic :
    4 * exponentCertificateLower ≤
      (221811191365626567086544234969328809021517918570978 : ℚ) / 10 ^ 50 ∧
    ((221811191365626567086544234969328809021517918570978 : ℚ) + 2400) / 10 ^ 50 +
        2 * (97 / 100 : ℚ) ^ 2401 / (2401 * (1 - 97 / 100)) ≤
      4 * exponentCertificateUpper := by
  decide +kernel

/-- Certified bracket for one quarter of the complete infinite series. -/
theorem ballotExponent_bounds :
    4 * (exponentCertificateLower : ℝ) ≤ ∑' n : ℕ, ballotSeriesTerm n ∧
      (∑' n : ℕ, ballotSeriesTerm n) ≤ 4 * (exponentCertificateUpper : ℝ) := by
  have hm := ballotScaledPartial_bounds 2400 (10 ^ 50) (by positivity)
  rw [ballotScaledPartial_2400] at hm
  have hs := ballotSeries_summable.sum_add_tsum_nat_add 2400
  have ht := ballotSeries_tail_bound_sharp 2400
  have ht0 : 0 ≤ ∑' n : ℕ, ballotSeriesTerm (n + 2400) :=
    tsum_nonneg (fun n => ballotSeriesTerm_nonneg _)
  have hL : 4 * (exponentCertificateLower : ℝ) ≤
      (221811191365626567086544234969328809021517918570978 : ℝ) / 10 ^ 50 := by
    have h := (Rat.cast_le (K := ℝ)).mpr exponentCertificate_mesh_arithmetic.1
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using h
  have hU : ((221811191365626567086544234969328809021517918570978 : ℝ) + 2400) / 10 ^ 50 +
      2 * certificateRatio ^ 2401 / (2401 * (1 - certificateRatio)) ≤
        4 * (exponentCertificateUpper : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr exponentCertificate_mesh_arithmetic.2
    dsimp [certificateRatio]
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one] using h
  constructor <;> linarith

/-- The strict decimal enclosure in Theorem 2, certified entirely by the kernel. -/
theorem ballotConstant_decimal_enclosure :
    (0.108814365910709589199444250901027125 : ℝ) < ballotConstant ∧
      ballotConstant < 0.108814365910709589199444250901027178 := by
  have h := ballotConstant_decimal_of_exponent_certificate
    ballotExponent_bounds.1 ballotExponent_bounds.2
  norm_num [decimalCertificateLower, decimalCertificateUpper] at h ⊢
  exact h


/-- The complete three-clock asymptotic and strict numerical enclosure of Theorem 2. -/
theorem theorem_two :
    ((fun N : ℕ => shortcutMean N (logarithmicHorizon N) - ballotConstant * logarithmicHorizon N)
      =O[atTop] (fun _ => (1 : ℝ))) ∧
    ((fun N : ℕ => matchedMean N (logarithmicHorizon N) - 2 * ballotConstant * logarithmicHorizon N)
      =O[atTop] (fun _ => (1 : ℝ))) ∧
    ((fun N : ℕ => ordinaryMean N (logarithmicHorizon N) -
      (8 / 7) * ballotConstant * logarithmicHorizon N) =o[atTop]
      (fun N : ℕ => (logarithmicHorizon N : ℝ))) ∧
    ((0.108814365910709589199444250901027125 : ℝ) < ballotConstant ∧
      ballotConstant < 0.108814365910709589199444250901027178) :=
  ⟨shortcutMean_exact_asymptotic, matchedMean_exact_asymptotic,
    ordinaryMean_exact_asymptotic, ballotConstant_decimal_enclosure⟩

/-! Every declaration in this module is checked against the standard axiom whitelist. -/
run_cmd do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if `Collatz.MeanMaximum |>.isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "{name} uses an unsupported axiom: {axiomName}"
      count := count + 1
  Lean.logInfo m!"MeanMaximum: checked {count} declarations; only propext, Classical.choice, Quot.sound."


end
end Collatz.MeanMaximum
