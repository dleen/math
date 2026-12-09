import Collatz.ShortcutPairBurnin
import Collatz.ShortcutPairDiscountTail
import Collatz.ShortcutPairStopping

/-!
# Quantitative transfer from a uniform discounted absorption bound

The assumption in this module is named explicitly. The finite binary estimates
below turn that assumption into a logarithmic-offset survival bound and into
vanishing survival from every state. Discharging the assumption is separate.
-/

namespace Collatz.ShortcutPair.Quantitative

open Filter
open scoped Topology

noncomputable section

/-- The uniform discounted absorption estimate needed by the transfer. -/
def UniformDiscountBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ β : ℝ, 0 ≤ β → β < 1 → ∀ N : ℕ, ∀ p : State,
    Binary.discountCost advance (fun q => q = absorbed) β (fun _ => 1 - β) N p ≤
      C * (1 + (p.level : ℝ) + Moments.normalizedMoment p) * Real.sqrt (1 - β)

/-- Forgetting the discount yields an ordinary finite-horizon subsolution. -/
theorem discountCost_unweighted_subsolution {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (N : ℕ) (p : State) :
    Binary.discountCost advance (fun q => q = absorbed) β (fun _ => 1 - β) N p ≤
      1 - β + Binary.avg advance
        (Binary.discountCost advance (fun q => q = absorbed) β (fun _ => 1 - β) N) p := by
  have ha : 0 ≤ Binary.avg advance
      (Binary.discountCost advance (fun q => q = absorbed) β (fun _ => 1 - β) N) p :=
    Binary.avg_nonneg advance
      (fun q => (Binary.discountCost_nonneg_le_one advance (fun r => r = absorbed)
        hβ0 hβ1 N q).1) p
  by_cases hp : p = absorbed
  · rw [Binary.discountCost_stop advance (fun q => q = absorbed) β (fun _ => 1 - β) N hp]
    linarith
  · have hs := Binary.discountCost_subsolution advance (fun q => q = absorbed)
      hβ0 hβ1 N p hp
    have hm := mul_le_mul_of_nonneg_right hβ1 ha
    linarith

/-- At logarithmic burn-in time, the two state-dependent terms have bounded averages. -/
theorem discountCost_after_burnin {C β : ℝ} (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbound : ∀ N : ℕ, ∀ p : State,
      Binary.discountCost advance (fun q => q = absorbed) β (fun _ => 1 - β) N p ≤
        C * (1 + (p.level : ℝ) + Moments.normalizedMoment p) * Real.sqrt (1 - β))
    (N : ℕ) (D : ℤ) :
    Binary.discountCost advance (fun q => q = absorbed) β (fun _ => 1 - β) N ⟨0, D⟩ ≤
      (Burnin.burninLength D : ℝ) * (1 - β) +
        C * Real.sqrt (1 - β) * (102 + Real.sqrt (Burnin.burninLength D : ℝ)) := by
  have hi := Binary.subsolution_iterate advance
    (discountCost_unweighted_subsolution hβ0 hβ1.le N) (Burnin.burninLength D) ⟨0, D⟩
  have hm := Binary.expect_mono advance (fun p => hbound N p)
    (Burnin.burninLength D) ⟨0, D⟩
  have heq : (fun p : State =>
      C * (1 + (p.level : ℝ) + Moments.normalizedMoment p) * Real.sqrt (1 - β)) =
      (fun p => (C * Real.sqrt (1 - β)) *
        ((1 + (p.level : ℝ)) + Moments.normalizedMoment p)) := by
    funext p
    ring
  rw [heq, Binary.expect_smul, Binary.expect_add, Binary.expect_add,
    Binary.expect_const] at hm
  have hb := Burnin.normalizedMoment_at_burnin D
  have hl := Burnin.level_expect_zero_le_sqrt (Burnin.burninLength D) D
  have hc : 0 ≤ C * Real.sqrt (1 - β) := mul_nonneg hC (Real.sqrt_nonneg _)
  have hsum : 1 + Binary.expect advance (Burnin.burninLength D)
        (fun p => (p.level : ℝ)) ⟨0, D⟩ +
      Binary.expect advance (Burnin.burninLength D) Moments.normalizedMoment ⟨0, D⟩ ≤
        102 + Real.sqrt (Burnin.burninLength D : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hc
  linarith

/-- A square-root comparison with a convenient absolute constant. -/
theorem sqrt_ratio_le_eleven {a b n : ℝ} (hb : 0 ≤ b) (hn : 0 < n)
    (hab : a ≤ 121 * b) : Real.sqrt (a / n) ≤ 11 * Real.sqrt (b / n) := by
  have hs := Real.sq_sqrt (div_nonneg hb hn.le)
  have hd := div_le_div_of_nonneg_right hab hn.le
  rw [mul_div_assoc] at hd
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith

/-- Elementary comparisons for a discount chosen from the requested horizon. -/
theorem tail_scale_comparisons {k n : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * (1 / (2 * n)) ≤ Real.sqrt (k / n) ∧
      Real.sqrt (1 / (2 * n)) ≤ Real.sqrt (k / n) ∧
      Real.sqrt (1 / (2 * n)) * Real.sqrt k ≤ Real.sqrt (k / n) := by
  have hk0 : 0 ≤ k := by linarith
  have hn : 0 < n := by linarith
  have hx0 : 0 ≤ k / n := div_nonneg hk0 hn.le
  have hx1 : k / n ≤ 1 := (div_le_one hn).mpr hkn
  have hr0 := Real.sqrt_nonneg (k / n)
  have hr2 := Real.sq_sqrt hx0
  have hxr : k / n ≤ Real.sqrt (k / n) := by nlinarith
  have hd : 0 ≤ 1 / (2 * n) := by positivity
  have hdk : k * (1 / (2 * n)) ≤ k / n := by
    have hh : k / (2 * n) ≤ k / n :=
      (div_le_div_iff₀ (by positivity) hn).mpr (by nlinarith)
    simpa only [mul_one_div] using hh
  have hdle : 1 / (2 * n) ≤ k / n :=
    (div_le_div_iff₀ (by positivity) hn).mpr (by nlinarith)
  refine ⟨hdk.trans hxr, Real.sqrt_le_sqrt hdle, ?_⟩
  rw [← Real.sqrt_mul hd]
  apply Real.sqrt_le_sqrt
  simpa only [mul_comm] using hdk

/-- The logarithmic survival estimate, with the more general integer offset domain. -/
theorem square_root_survival_int_of_discount_bound (h : UniformDiscountBound) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ D : ℤ, ∀ n : ℕ, 1 ≤ n →
      Binary.survival advance (fun q => q = absorbed) n ⟨0, D⟩ ≤
        C' * Real.sqrt ((1 + Real.log (1 + |(D : ℝ)|)) / (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := h
  have hC0 : 0 ≤ C := by linarith
  refine ⟨5000 * C, by linarith, ?_⟩
  intro D n hn
  have hnpos : 0 < n := by omega
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlog : 0 ≤ Real.log (1 + |(D : ℝ)|) :=
    Real.log_nonneg (by linarith [abs_nonneg (D : ℝ)])
  have hheight : 0 ≤ 1 + Real.log (1 + |(D : ℝ)|) := by linarith
  have hroot := Real.sqrt_nonneg ((1 + Real.log (1 + |(D : ℝ)|)) / (n : ℝ))
  have hk := Burnin.burninLength_pos D
  have hkreal : (1 : ℝ) ≤ Burnin.burninLength D := by exact_mod_cast hk
  have hklog := Burnin.burninLength_le_logarithmic D
  by_cases hkn : Burnin.burninLength D ≤ n
  · have hknreal : (Burnin.burninLength D : ℝ) ≤ n := by exact_mod_cast hkn
    have hβ0 := Binary.tailDiscount_nonneg hnpos
    have hβ1 := Binary.tailDiscount_lt_one hnpos
    have hb := discountCost_after_burnin hC0 hβ0 hβ1
      (hbound (Binary.tailDiscount n) hβ0 hβ1) n D
    have hs := Binary.survival_le_four_discountCost advance (fun q => q = absorbed)
      hnpos (⟨0, D⟩ : State)
    have hδ : 1 - Binary.tailDiscount n = 1 / (2 * (n : ℝ)) := by
      simp only [Binary.tailDiscount]
      ring
    rw [hδ] at hb hs
    obtain ⟨hfirst, hsecond, hthird⟩ := tail_scale_comparisons hkreal hknreal
    have hsum : Real.sqrt (1 / (2 * (n : ℝ))) *
        (102 + Real.sqrt (Burnin.burninLength D : ℝ)) ≤
        103 * Real.sqrt ((Burnin.burninLength D : ℝ) / (n : ℝ)) := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hsum hC0
    have hr0 := Real.sqrt_nonneg ((Burnin.burninLength D : ℝ) / (n : ℝ))
    have hCr := mul_le_mul_of_nonneg_right hC hr0
    have hsurv : Binary.survival advance (fun q => q = absorbed) n ⟨0, D⟩ ≤
        416 * C * Real.sqrt ((Burnin.burninLength D : ℝ) / (n : ℝ)) := by
      nlinarith
    have hratio := sqrt_ratio_le_eleven hheight hnreal
      (show (Burnin.burninLength D : ℝ) ≤
        121 * (1 + Real.log (1 + |(D : ℝ)|)) by nlinarith)
    have hscale := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ 416 * C by positivity)
    have hCrfinal := mul_nonneg hC0 hroot
    nlinarith
  · have hnsmall : (n : ℝ) ≤ 121 * (1 + Real.log (1 + |(D : ℝ)|)) := by
      have hnk : (n : ℝ) ≤ Burnin.burninLength D := by exact_mod_cast (by omega : n ≤ Burnin.burninLength D)
      nlinarith
    have hratio := sqrt_ratio_le_eleven hheight hnreal hnsmall
    rw [div_self (ne_of_gt hnreal), Real.sqrt_one] at hratio
    have hs := (Binary.survival_nonneg_le_one advance (fun q => q = absorbed) n
      (⟨0, D⟩ : State)).2
    have hCr := mul_le_mul_of_nonneg_right hC hroot
    nlinarith

/-- The requested natural-offset instance of the logarithmic survival estimate. -/
theorem square_root_survival_of_discount_bound (h : UniformDiscountBound) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ D n : ℕ, 1 ≤ n →
      Binary.survival advance (fun q => q = absorbed) n ⟨0, D⟩ ≤
        C' * Real.sqrt ((1 + Real.log (1 + |(D : ℝ)|)) / (n : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := square_root_survival_int_of_discount_bound h
  refine ⟨C, hC, ?_⟩
  intro D n hn
  simpa using hb (D : ℤ) n hn

/-- The chosen discount tends to one with a vanishing square-root deficit. -/
theorem tail_scale_tendsto_zero :
    Tendsto (fun n : ℕ => Real.sqrt (1 / (2 * (n : ℝ)))) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hd : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => 1 / (2 * (n : ℝ))) =
        (fun n : ℕ => (1 / 2 : ℝ) * (1 / (n : ℝ))) := by
      funext n
      ring
    rw [heq]
    simpa using hi.const_mul (1 / 2 : ℝ)
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hd

/-- The same assumption forces survival to vanish from every initial state. -/
theorem survival_tendsto_zero_of_discount_bound (h : UniformDiscountBound) (p : State) :
    Tendsto (fun n : ℕ => Binary.survival advance (fun q => q = absorbed) n p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := h
  have ht : Tendsto (fun n : ℕ =>
      (4 * C * (1 + (p.level : ℝ) + Moments.normalizedMoment p)) *
        Real.sqrt (1 / (2 * (n : ℝ)))) atTop (𝓝 0) := by
    simpa using tail_scale_tendsto_zero.const_mul
      (4 * C * (1 + (p.level : ℝ) + Moments.normalizedMoment p))
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun n =>
      (Binary.survival_nonneg_le_one advance (fun q => q = absorbed) n p).1)) _ ht
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : 0 < n := by omega
  have hβ0 := Binary.tailDiscount_nonneg hnpos
  have hβ1 := Binary.tailDiscount_lt_one hnpos
  have hs := Binary.survival_le_four_discountCost advance (fun q => q = absorbed) hnpos p
  have hd := hb (Binary.tailDiscount n) hβ0 hβ1 n p
  have hδ : 1 - Binary.tailDiscount n = 1 / (2 * (n : ℝ)) := by
    simp only [Binary.tailDiscount]
    ring
  rw [hδ] at hd hs
  nlinarith

#print axioms discountCost_unweighted_subsolution
#print axioms discountCost_after_burnin
#print axioms sqrt_ratio_le_eleven
#print axioms tail_scale_comparisons
#print axioms square_root_survival_int_of_discount_bound
#print axioms square_root_survival_of_discount_bound
#print axioms tail_scale_tendsto_zero
#print axioms survival_tendsto_zero_of_discount_bound

end
end Collatz.ShortcutPair.Quantitative
