import Collatz.N04PrefixPathPayment
import Collatz.N04DyadicRarePayment
import Collatz.N04ActualLagPayment

/-!+# Actual high-clock payment from full predictable prefixes

A single lag window is chosen at fixed cap and coefficient. The onset may
depend on the signed departure, through its two actual postdeparture states.
The universal prefix event is measured before the excursion selects its
complete epoch count; no future-conditioned lifetime law is introduced.
-/

namespace Collatz.N04HighClockRarePayment

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04ActualClockEndpoints Collatz.N04ActualClockPayments
open Collatz.N04PrefixPathPayment Collatz.N04FullPredictablePrefix
open Collatz.N04DyadicRarePayment Collatz.N04ActualLagPayment
open Collatz.N04EpochExtraction
open scoped ENNReal Topology Classical

def highBad (k L n : ℕ) (x : OddOffset) (δ : ℝ) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧ δ * ((K x W : ℝ) + 1) < |highPayment k L x W|}

def universalHighPrefixBad (k L n : ℕ) (p : State) (δ : ℝ) : Set Tape :=
  {Z | ∃ v : ℕ, n ≤ v ∧ ENNReal.ofReal (δ * ((v : ℝ) + 1)) <
    fullPredictablePrefix k L p v Z}

theorem measurableSet_universalHighPrefixBad (k L n : ℕ) (p : State) (δ : ℝ) :
    MeasurableSet (universalHighPrefixBad k L n p δ) := by
  have heq : universalHighPrefixBad k L n p δ =
      ⋃ v : ℕ, {Z | n ≤ v ∧ ENNReal.ofReal (δ * ((v : ℝ) + 1)) <
        fullPredictablePrefix k L p v Z} := by
    ext Z
    simp only [universalHighPrefixBad, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq]
  apply MeasurableSet.iUnion
  intro v
  by_cases hv : n ≤ v
  · simp only [hv, true_and]
    exact measurableSet_lt measurable_const (measurable_fullPredictablePrefix k L p v)
  · simp only [hv, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

/-- The complete high payment selects one of the unconditioned suffix
prefix events at its actual epoch total. Departure and return conventions
are inherited from the literal endpoint dictionary. -/
theorem highBad_subset_firstbit (k L n : ℕ) (x : OddOffset) (δ : ℝ) (hδ : 0 < δ) :
    highBad k L n x δ ⊆
      (bitEvent false ∩ shift 1 ⁻¹' universalHighPrefixBad k L (n / 2)
        (advance ⟨0, (x : ℤ)⟩ false) δ) ∪
      (bitEvent true ∩ shift 1 ⁻¹' universalHighPrefixBad k L (n / 2)
        (advance ⟨0, (x : ℤ)⟩ true) δ) := by
  intro W hW
  obtain ⟨hret, hnK, hbad⟩ := hW
  have hKT := K_add_one_eq_two_T x W hret
  have hT : 1 ≤ T x W := by omega
  have hcut : n / 2 ≤ T x W := by omega
  have hKTR : (K x W : ℝ) + 1 = 2 * (T x W : ℝ) := by exact_mod_cast hKT
  have hTR : (1 : ℝ) ≤ T x W := by exact_mod_cast hT
  have hthreshold : δ * ((T x W : ℝ) + 1) ≤ δ * ((K x W : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hpositive : 0 < |highPayment k L x W| :=
    lt_trans (by positivity : 0 < δ * ((K x W : ℝ) + 1)) hbad
  have hbadE : ENNReal.ofReal (δ * ((T x W : ℝ) + 1)) <
      ENNReal.ofReal |highPayment k L x W| :=
    (ENNReal.ofReal_lt_ofReal_iff hpositive).mpr (hthreshold.trans_lt hbad)
  have hpaid := complete_high_payment_prefix_le k L x W hret
  have he : shift 1 W ∈ universalHighPrefixBad k L (n / 2) (start x W) δ :=
    ⟨T x W, hcut, hbadE.trans_le hpaid⟩
  cases hb : W 0
  · refine Or.inl ⟨hb, ?_⟩
    change shift 1 W ∈ universalHighPrefixBad k L (n / 2) (advance ⟨0, (x : ℤ)⟩ false) δ
    simpa only [start, hb] using he
  · refine Or.inr ⟨hb, ?_⟩
    change shift 1 W ∈ universalHighPrefixBad k L (n / 2) (advance ⟨0, (x : ℤ)⟩ true) δ
    simpa only [start, hb] using he

theorem highBad_mass_le_prefix_average (k L n : ℕ) (x : OddOffset) (δ : ℝ) (hδ : 0 < δ) :
    clockTapeLaw (highBad k L n x δ) ≤
      (2 : ℝ≥0∞)⁻¹ * clockTapeLaw (universalHighPrefixBad k L (n / 2)
        (advance ⟨0, (x : ℤ)⟩ false) δ) +
      (2 : ℝ≥0∞)⁻¹ * clockTapeLaw (universalHighPrefixBad k L (n / 2)
        (advance ⟨0, (x : ℤ)⟩ true) δ) := by
  have h := (measure_mono (μ := clockTapeLaw) (highBad_subset_firstbit k L n x δ hδ)).trans
    (measure_union_le (μ := clockTapeLaw) _ _)
  rw [firstbit_future_mass false _ (measurableSet_universalHighPrefixBad _ _ _ _ _),
    firstbit_future_mass true _ (measurableSet_universalHighPrefixBad _ _ _ _ _)] at h
  exact h

theorem sqrt_nat_le_two_sqrt_half (n : ℕ) (hn : 4 ≤ n) :
    Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n / 2 : ℕ) : ℝ) := by
  have hnat : n ≤ 4 * (n / 2) := by omega
  have hreal : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ Real.sqrt (4 * ((n / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hreal
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num

/-- One concrete lag window pays the actual high-clock exceptional event
at every fixed signed departure. The onset is allowed to depend on that
departure; the window and critical coefficient do not. -/
theorem exists_highPayment_small_sqrt_budget (k : ℕ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : OddOffset, ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n : ℝ) * clockTapeLaw.real (highBad k L n x δ) ≤ 32 * C / δ := by
  obtain ⟨L, hL, hbudget⟩ := exists_fullPrefix_small_sqrt_budget k C hC
  refine ⟨L, hL, ?_⟩
  intro x
  let pf : State := advance ⟨0, (x : ℤ)⟩ false
  let pt : State := advance ⟨0, (x : ℤ)⟩ true
  have hf : pf.level = 1 := by simp [pf, x.property]
  have ht : pt.level = 1 := by simp [pt, x.property]
  have hpf : pf = ⟨1, pf.offset⟩ := by
    rcases pf with ⟨s, D⟩
    change s = 1 at hf
    subst s
    rfl
  have hpt : pt = ⟨1, pt.offset⟩ := by
    rcases pt with ⟨s, D⟩
    change s = 1 at ht
    subst s
    rfl
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (hbudget pf.offset)
  obtain ⟨Nt, hNt⟩ := eventually_atTop.mp (hbudget pt.offset)
  let N := max Nf Nt
  refine eventually_atTop.mpr ⟨max 4 (2 * (N + 1)), ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hhalf : N ≤ n / 2 := by omega
  have hhalfpos : 0 < n / 2 := by omega
  have hbf (m : ℕ) (hm : N ≤ m) :
      (∫⁻ Z, fullPredictablePrefix k L pf m Z ∂clockTapeLaw) ≤
        ENNReal.ofReal (C * Real.sqrt (m : ℝ)) := by
    rw [hpf]
    exact hNf m ((le_max_left Nf Nt).trans hm)
  have hbt (m : ℕ) (hm : N ≤ m) :
      (∫⁻ Z, fullPredictablePrefix k L pt m Z ∂clockTapeLaw) ≤
        ENNReal.ofReal (C * Real.sqrt (m : ℝ)) := by
    rw [hpt]
    exact hNt m ((le_max_right Nf Nt).trans hm)
  have hpay (p : State) (hb : ∀ m, N ≤ m →
      (∫⁻ Z, fullPredictablePrefix k L p m Z ∂clockTapeLaw) ≤
        ENNReal.ofReal (C * Real.sqrt (m : ℝ))) :
      clockTapeLaw (universalHighPrefixBad k L (n / 2) p δ) ≤
        ENNReal.ofReal (8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ))) :=
    universal_prefix_sqrt_payment clockTapeLaw (fullPredictablePrefix k L p)
      (measurable_fullPredictablePrefix k L p) (fullPredictablePrefix_mono k L p)
      C δ hC.le hδ N (n / 2) hhalfpos hhalf hb
  have hmass := highBad_mass_le_prefix_average k L n x δ hδ
  have hmass' : clockTapeLaw (highBad k L n x δ) ≤
      ENNReal.ofReal (8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ))) := by
    apply hmass.trans
    have hmf : (2 : ℝ≥0∞)⁻¹ * clockTapeLaw (universalHighPrefixBad k L (n / 2) pf δ) ≤
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ))) := by
      simpa only [mul_comm] using mul_le_mul_left (hpay pf hbf) ((2 : ℝ≥0∞)⁻¹)
    have hmt : (2 : ℝ≥0∞)⁻¹ * clockTapeLaw (universalHighPrefixBad k L (n / 2) pt δ) ≤
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ))) := by
      simpa only [mul_comm] using mul_le_mul_left (hpay pt hbt) ((2 : ℝ≥0∞)⁻¹)
    have hh := add_le_add hmf hmt
    have heq (a : ℝ≥0∞) : (2 : ℝ≥0∞)⁻¹ * a + (2 : ℝ≥0∞)⁻¹ * a = a := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    simpa only [pf, pt, heq] using hh
  have hreal : clockTapeLaw.real (highBad k L n x δ) ≤
      8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass'
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hsqrt : 0 < Real.sqrt ((n / 2 : ℕ) : ℝ) := by positivity
  have hratio : 2 * Real.sqrt ((n / 2 : ℕ) : ℝ) *
      (8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ))) = 16 * C / δ := by
    field_simp [hδ.ne', hsqrt.ne']
    ring
  calc
    _ ≤ Real.sqrt (n : ℝ) * (8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hreal (Real.sqrt_nonneg _)
    _ ≤ 2 * Real.sqrt ((n / 2 : ℕ) : ℝ) *
        (8 * C / (δ * Real.sqrt ((n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right (sqrt_nat_le_two_sqrt_half n hn4) (by positivity)
    _ = 16 * C / δ := hratio
    _ ≤ 32 * C / δ := by
      have hnon : 0 ≤ C / δ := by positivity
      calc
        16 * C / δ = 16 * (C / δ) := by ring
        _ ≤ 32 * (C / δ) := mul_le_mul_of_nonneg_right (by norm_num) hnon
        _ = 32 * C / δ := by ring

end
end Collatz.N04HighClockRarePayment
