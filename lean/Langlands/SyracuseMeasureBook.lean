import Langlands.ComponentDensity85
import Langlands.SyracuseMeasureBook.Hausdorff
import Langlands.SyracuseMeasureBook.Law
import Langlands.SyracuseMeasureBook.Renewal
import Langlands.SyracuseMeasureBook.Heredity
import Langlands.SyracuseMeasureBook.Surplus
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The tilted Syracuse cylinder and conformal clock inequalities -/

namespace Langlands.SyracuseMeasureBook

open Filter Topology

/-- One conformal telescope step, with the sign assumption from Round 11. -/
theorem exponential_telescope_bound {Λ lam a prev curr : ℝ} (hΛ : 0 < Λ) (hl : lam ≤ Λ)
    (hstep : prev - curr = (Λ - lam) * a) (hprev : prev ≤ Λ * a) :
    curr ≤ (lam / Λ) * prev := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hΛ]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hprev),
    congrArg (· * Λ) hstep]

private theorem limsup_root_le {f : ℕ → ℝ} {C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q)
    (hf : ∀ n, 0 ≤ f n) (hb : ∀ᶠ n in atTop, f n ≤ C * q^n) :
    limsup (fun n : ℕ => f n ^ (1/(n : ℝ))) atTop ≤ q := by
  have ht : Tendsto (fun n : ℕ => C ^ (1/(n : ℝ)) * q) atTop (𝓝 q) := by
    simpa using ((tendsto_const_nhds (x := C)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (.inl hC.ne')).mul (tendsto_const_nhds (x := q))
  rw [← ht.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_le atTop (fun n => Real.rpow_nonneg (hf n) _))
    ht.isBoundedUnder_le
  filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0
  simpa [Real.mul_rpow hC.le (pow_nonneg hq n), one_div,
    Real.pow_rpow_inv_natCast hq hn0.ne'] using Real.rpow_le_rpow (hf n) hn (by positivity : 0 ≤ 1/(n : ℝ))

/-- Integrated stationary minima inherit the exponential ceiling of the telescope. -/
theorem exponential_telescope_limsup {Λ lam : ℝ} (hl : 0 < lam) (hgap : lam < Λ)
    {a b f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hb : ∀ n, 0 ≤ b n) (hfa : ∀ n, f n ≤ a n)
    (hstep : ∀ n, b n - b (n+1) = (Λ-lam)*a (n+1)) (hprev : ∀ n, b n ≤ Λ*a (n+1)) :
    Λ * limsup (fun n : ℕ => f n ^ (1/(n : ℝ))) atTop ≤ lam := by
  let q := lam / Λ
  have hΛ := hl.trans hgap
  have hq : 0 < q := div_pos hl hΛ
  have hpow (n : ℕ) : b n ≤ b 0 * q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ q * b n := exponential_telescope_bound hΛ hgap.le (hstep n) (hprev n)
        _ ≤ q * (b 0 * q^n) := by gcongr
        _ = _ := by ring
  have h := limsup_root_le (f := f) (C := (b 0+1)/((Λ-lam)*q)) (q := q)
    (div_pos (by linarith [hb 0]) (mul_pos (sub_pos.mpr hgap) hq)) hq.le hf
  rw [mul_comm, ← le_div_iff₀ hΛ]
  apply h
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (sub_pos.mpr hgap) hq), pow_succ]
  have ha : f (k+1)*(Λ-lam) ≤ b 0*q^k := by
    nlinarith [hstep k, hb (k+1), hpow k, mul_le_mul_of_nonneg_right (hfa (k+1)) (sub_nonneg.mpr hgap.le)]
  nlinarith [mul_le_mul_of_nonneg_right ha hq.le, pow_nonneg hq.le (k+1), pow_succ q k]

/-- The three peak-split bases each leave a uniform margin below 19/20. -/
theorem thick_split_bases {r : ℝ} (hr : 1 / 2 ≤ r) (hr' : r ≤ 8 / 15) :
    r ^ (Real.logb 2 3 - 1) < 19 / 20 ∧
    2 / 3 * (2 * r)^5 < 19 / 20 ∧ 6 * (6 * r / 5)^5 < 19 / 20 := by
  have h : 1 / 2 ≤ Real.logb 2 3 - 1 := by
    have : (3 : ℝ) / 2 ≤ Real.logb 2 3 := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      rw [show (3 : ℝ) / 2 = (3 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.rpow_mul (by norm_num),
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hbase : 0 < r := by linarith
  refine ⟨(Real.rpow_le_rpow_of_exponent_ge hbase (by linarith) h).trans_lt ?_, ?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  · calc
      _ ≤ 2 / 3 * (2 * (8 / 15 : ℝ))^5 := by gcongr
      _ < _ := by norm_num
  · calc
      _ ≤ 6 * (6 * (8 / 15 : ℝ) / 5)^5 := by gcongr
      _ < _ := by norm_num

/-- The strictly convex tilt denominator takes the value four at both endpoints. -/
theorem fair_tilt_strict {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (2 : ℝ)^p + 3 * ((2 : ℝ)/3)^p < 4 := by
  have chord {a : ℝ} (ha : 0 < a) (h : a ≠ 1) : a^p < 1 - p + p * a := by
    have he := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log a))
      (Ne.symm (Real.log_ne_zero_of_pos_of_ne_one ha h)) (sub_pos.mpr hp') hp (sub_add_cancel 1 p)
    simpa [smul_eq_mul, Real.rpow_def_of_pos ha, mul_comm, Real.exp_log ha] using he
  linarith [chord (a := 2) (by norm_num) (by norm_num),
    chord (a := 2 / 3) (by norm_num) (by norm_num)]

/-- The geometric waiting parameter in component tilt `p`. -/
noncomputable def tiltRatio (p : ℝ) : ℝ := 1 / (1+3^(p-1))

noncomputable def meanWeight (p : ℝ) : ℝ := 2^(-p) + 1/3 * ((3 : ℝ)/2)^p

/-- Cylinder density relative to probability Haar on units at positive depth. -/
noncomputable def cylDensity (r : ℝ) (m : ℕ) (x : ℤ_[3]) : ℝ :=
  2/3 * 3^m * cylMass r m x

private lemma tilt_mem (p : ℝ) : 0 < tiltRatio p ∧ tiltRatio p < 1 := by
  unfold tiltRatio
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))

/-- The tilted Syracuse probability; the fair law has component parameter one. -/
noncomputable def piMeasure (p : ℝ) := syracuseMeasure (tiltRatio p) (tilt_mem p).1 (tilt_mem p).2

theorem piMeasure_cylinder (p : ℝ) (m : ℕ) (x : ℤ_[3]) :
    piMeasure p (ternaryCylinder m x) = ENNReal.ofReal (cylMass (tiltRatio p) m x) :=
  syracuseMeasure_cylinder (tilt_mem p).1 (tilt_mem p).2 m x

@[simp] theorem tiltRatio_one : tiltRatio 1 = 1/2 := by norm_num [tiltRatio]

instance piMeasure_isProbabilityMeasure (p : ℝ) : MeasureTheory.IsProbabilityMeasure (piMeasure p) := by
  unfold piMeasure
  infer_instance

/-- Tao's fair cylinder series, with the original clock as dyadic exponent. -/
theorem piMeasure_one_cylinder (m : ℕ) (x : ℤ_[3]) :
    piMeasure 1 (ternaryCylinder m x) = ENNReal.ofReal (∑' t, (countClock m t x:ℝ)*(1/2:ℝ)^t) := by
  rw [piMeasure_cylinder,tiltRatio_one]
  congr 1
  apply tsum_congr
  intro t
  by_cases ht : m ≤ t
  · rw [show (1-1/2:ℝ)=1/2 by norm_num,mul_assoc,← pow_add,Nat.add_sub_of_le ht]
  · have he : clockWords m t x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hs,hp,_⟩ := mem_clockWords.mp ha
      exact ht (by simpa [wordClock,Fin.sum_ofFn,hs] using length_le_wordClock (List.forall_mem_ofFn_iff.mpr hp))
    simp [countClock,he]

theorem near_fair_tilt {p : ℝ} (hp : 9/10 ≤ p) (hp' : p ≤ 1) :
    tiltRatio p ∈ Set.Icc (1/2 : ℝ) (8/15) := by
  have h := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 3) (sub_nonpos.mpr hp')
  have hlow : 7/8 ≤ (3:ℝ)^(p-1) := by
    by_contra! h'
    have H := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h'.le 10
    rw [← Real.rpow_mul_natCast (by norm_num)] at H
    have hcmp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (by linarith : -1 ≤ (p-1)*(10:ℝ))
    norm_num at hcmp H
    linarith
  unfold tiltRatio
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma mean_times_ratio (p : ℝ) : meanWeight p * tiltRatio p = 2^(-p) := by
  simp only [meanWeight, tiltRatio, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one,
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- Stationarity in the original component clock after dividing by unit Haar mass. -/
theorem cylDensity_stationarity (p : ℝ) (m : ℕ) (x : ℤ_[3]) :
    meanWeight p * cylDensity (tiltRatio p) (m+1) x =
      2^(-p) * cylDensity (tiltRatio p) (m+1) (2*x) +
        ((3 : ℝ)/2)^p * splitAt (cylDensity (tiltRatio p) m) x := by
  have hr := tilt_mem p
  have ht := mean_times_ratio p
  have hv : meanWeight p * (1-tiltRatio p) * 3 = ((3 : ℝ)/2)^p := by
    rw [mul_sub, ht]; unfold meanWeight; ring
  unfold cylDensity
  rw [cylMass_stationarity hr.1 hr.2, pow_succ]
  have hs : splitAt (fun y => 2/3 * 3^m * cylMass (tiltRatio p) m y) x =
      2/3 * 3^m * splitAt (cylMass (tiltRatio p) m) x := by unfold splitAt; split <;> simp
  rw [hs, ← ht, ← hv]
  ring

/-- Fair mass with the long-clock cutoff, on the same Haar normalization as the density. -/
noncomputable def fairLongDensity (m : ℕ) (x : ℤ_[3]) : ℝ :=
  2/3 * 3^m * ∑' t, if 2*m ≤ t then (countClock m t x : ℝ) * (1/2 : ℝ)^t else 0

private theorem longWeight {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1) {m t : ℕ} (ht : 2*m ≤ t) :
    (4*(1-r)*r)^m * (1/2 : ℝ)^t ≤ (1-r)^m * r^(t-m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 2*m+j-m = m+j by omega, pow_add, pow_add, pow_mul]
  calc
    _ = (1-r)^m * (r^m * (1/2 : ℝ)^j) := by
      rw [← mul_assoc, ← mul_pow]
      rw [show 4*(1-r)*r*(1/2:ℝ)^2 = (1-r)*r by ring, mul_pow, mul_assoc]
    _ ≤ _ := by gcongr

/-- Pointwise fair-to-tilted transfer before taking any minimum or limit. -/
theorem fairLongDensity_le_tilted {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    (4*(1-r)*r)^m * fairLongDensity m x ≤ cylDensity r m x := by
  have hr0 : 0 < r := by linarith
  let f := fun t : ℕ => if 2*m ≤ t then (countClock m t x : ℝ) * (1/2 : ℝ)^t else 0
  let g := fun t : ℕ => (countClock m t x : ℝ)*(1-r)^m*r^(t-m)
  let A := (4*(1-r)*r)^m
  have hn t : 0 ≤ A*f t := by dsimp [A,f]; split <;> positivity
  have h t : A*f t ≤ g t := by
    dsimp [A,f,g]
    split_ifs with ht
    · calc
        _ = (countClock m t x : ℝ) * ((4*(1-r)*r)^m * (1/2)^t) := by ring
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (longWeight hr hr' ht)
                      (Nat.cast_nonneg (countClock m t x) (α := ℝ))
    · simp; positivity
  have hs : Summable g := cylMass_summable hr0 hr' m x
  have H := (Summable.of_nonneg_of_le hn h hs).tsum_le_tsum h hs
  rw [tsum_mul_left] at H
  change A * (2/3 * 3^m * ∑' t, f t) ≤ 2/3 * 3^m * ∑' t, g t
  linarith only [mul_le_mul_of_nonneg_left H (by positivity : (0 : ℝ) ≤ 2/3 * 3^m)]

theorem fair_tilt_margin {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    1 < meanWeight p * (4*(1-tiltRatio p)*tiltRatio p) := by
  have he : meanWeight p * (4*(1-tiltRatio p)*tiltRatio p) *
      ((2 : ℝ)^p + 3*((2 : ℝ)/3)^p) = 4 := by
    rw [show meanWeight p * (4*(1-tiltRatio p)*tiltRatio p) =
      4*(1-tiltRatio p)*(meanWeight p*tiltRatio p) by ring, mean_times_ratio]
    simp only [tiltRatio, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one,
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  by_contra h
  nlinarith only [he, fair_tilt_strict hp hp', mul_nonneg
    (show 0 ≤ (2 : ℝ)^p + 3*((2 : ℝ)/3)^p by positivity)
    (sub_nonneg.mpr (le_of_not_gt h))]

/-- Worst cylinder averages over the actual ternary units. -/
noncomputable def minDensity (r : ℝ) (m : ℕ) : ℝ := ⨅ x : ℤ_[3]ˣ, cylDensity r m x

noncomputable def minLongDensity (m : ℕ) : ℝ := ⨅ x : ℤ_[3]ˣ, fairLongDensity m x

private lemma long_nonneg (m : ℕ) (x : ℤ_[3]) : 0 ≤ fairLongDensity m x := by
  exact mul_nonneg (by positivity) (tsum_nonneg (fun t => by split_ifs <;> positivity))

private lemma minLong_nonneg (m : ℕ) : 0 ≤ minLongDensity m := le_ciInf (fun _ => long_nonneg m _)

private lemma minDensity_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) : 0 ≤ minDensity r m :=
  le_ciInf fun _ => mul_nonneg (by positivity) (cylMass_mem_Icc hr hr' _ _).1

private lemma minDensity_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]ˣ) :
    minDensity r m ≤ cylDensity r m x := by
  apply ciInf_le _ x
  exact ⟨0, by rintro _ ⟨y,rfl⟩; exact mul_nonneg (by positivity) (cylMass_mem_Icc hr hr' _ _).1⟩

theorem minLong_transfer {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1) (m : ℕ) :
    (4*(1-r)*r)^m * minLongDensity m ≤ minDensity r m := by
  apply le_ciInf
  intro x
  apply le_trans _ (fairLongDensity_le_tilted hr hr' m x)
  have hr0 : 0 < r := by linarith
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr'.le)) hr0.le) _)
  apply ciInf_le _ x
  exact ⟨0,by rintro _ ⟨y,rfl⟩; exact long_nonneg m _⟩

private theorem min_scaled {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d m : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    (⨅ x : ℤ_[3]ˣ, A * retainedMass r d m x) = A * retainedMinimum r d m := by
  obtain ⟨u,hu⟩ := retainedMinimum_attained hr hr' d m
  have hb : BddBelow (Set.range (fun x : ℤ_[3]ˣ => A*retainedMass r d m x)) := by
    refine ⟨A*retainedMinimum r d m,?_⟩
    rintro _ ⟨x,rfl⟩
    exact mul_le_mul_of_nonneg_left (retainedMinimum_le hr hr' _ _ _) ha
  exact le_antisymm (hu ▸ ciInf_le hb u) (le_ciInf fun x => mul_le_mul_of_nonneg_left
    (retainedMinimum_le hr hr' _ _ _) ha)

private lemma minLong_eq (m : ℕ) :
    minLongDensity m = 2/3*3^m*retainedMinimum (1/2) 2 m := by
  unfold minLongDensity fairLongDensity
  simp_rw [← retainedMass_fair_long]
  exact min_scaled (by norm_num) (by norm_num) _ _ (by positivity)

private lemma minDensity_eq {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    minDensity r m = 2/3*3^m*retainedMinimum r 0 m := by
  unfold minDensity cylDensity
  simp_rw [← retainedMass_zero_cutoff hr hr']
  exact min_scaled hr hr' _ _ (by positivity)

noncomputable def L (p : ℝ) : ℝ := 3*retainedRate (tiltRatio p) 0

noncomputable def L_H : ℝ := 3*retainedRate (1/2) 2

private lemma normalized_min_limit {r : ℝ} (hr : 0 < r) (hr' : r < 1) {d : ℕ} (hd : d ≤ 2) :
    Tendsto (fun m : ℕ => ((2/3 : ℝ)*3^m*retainedMinimum r d m) ^ (1/(m:ℝ))) atTop (𝓝 (3*retainedRate r d)) := by
  obtain ⟨_,ht,_⟩ := retained_rate_and_root hr hr' hd
  have hc : Tendsto (fun m : ℕ => (2/3:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2/3:ℝ))).rpow tendsto_one_div_atTop_nhds_zero_nat (.inl (by norm_num))
  have hmul := (hc.mul_const 3).mul ht
  simp only [one_mul] at hmul
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨u,hu⟩ := retainedMinimum_attained hr hr' d m
  have hn := (retained_pos hr hr' hd m u.isUnit).le
  rw [hu] at hn
  simp [Real.mul_rpow (by positivity : 0 ≤ (2/3:ℝ)*3^m) hn,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) m),one_div,Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 3) hm.ne']

theorem minDensity_root_limit (p : ℝ) :
    Tendsto (fun m : ℕ => minDensity (tiltRatio p) m ^ (1/(m:ℝ))) atTop (𝓝 (L p)) := by
  simp_rw [minDensity_eq (tilt_mem p).1 (tilt_mem p).2]
  exact normalized_min_limit (tilt_mem p).1 (tilt_mem p).2 (by decide)

theorem minLong_root_limit : Tendsto (fun m : ℕ => minLongDensity m ^ (1/(m:ℝ))) atTop (𝓝 L_H) := by
  simp_rw [minLong_eq]
  exact normalized_min_limit (by norm_num) (by norm_num) (by decide)

theorem fair_longClock_supermultiplicative {m : ℕ} (hm : 0 < m) (n : ℕ) (x : ℤ_[3]) :
    (5/14:ℝ)*fairLongDensity m x*minLongDensity n ≤ fairLongDensity (m+n) x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [fairLongDensity, fairLongDensity,minLong_eq,← retainedMass_fair_long,← retainedMass_fair_long,pow_add]
  have h := fair_retained_split 2 m n x
  change (5/14:ℝ)*(2/3*3^(m+1)*_)*(2/3*3^n*_) ≤ (2/3*(3^(m+1)*3^n))*_
  calc
    _ = ((2/3:ℝ)*3^(m+1)*3^n) * ((5/21:ℝ)*retainedMass (1/2) 2 (m+1) x*retainedMinimum (1/2) 2 n) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2/3:ℝ)*3^(m+1)*3^n)

theorem fixed_root_record : ∃ x : ℤ_[3]ˣ, ∀ j > 0, minLongDensity j ≤ fairLongDensity j x ∧
    fairLongDensity j x ≤ (14/5:ℝ)*L_H^j := by
  obtain ⟨_,_,x,h⟩ := retained_rate_and_root (r := 1/2) (d := 2) (by norm_num) (by norm_num) (by decide)
  refine ⟨x,fun j hj => ?_⟩
  obtain ⟨hl,hu⟩ := h j hj
  rw [minLong_eq, fairLongDensity,← retainedMass_fair_long,L_H,mul_pow]
  norm_num [carryFraction] at hu
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),by
    nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 3^j)]⟩

theorem upper_local_dim_attained (p : ℝ) :
    ∃ x : ℤ_[3]ˣ, Tendsto (fun m : ℕ => localExponent (tiltRatio p) m x) atTop
      (𝓝 (1-Real.logb 3 (L p))) ∧ upperLocalDim (tiltRatio p) x = 1-Real.logb 3 (L p) ∧
      lowerLocalDim (tiltRatio p) x = 1-Real.logb 3 (L p) := by
  let r := tiltRatio p
  have hr := tilt_mem p
  obtain ⟨hL,hmin,x,hx⟩ := retained_rate_and_root (d := 0) hr.1 hr.2 (by decide)
  let c := carryFraction r
  have hc : 0 < c := by dsimp [c,r,carryFraction]; have := hr.1; positivity
  have hcroot : Tendsto (fun n : ℕ => c^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c)).rpow tendsto_one_div_atTop_nhds_zero_nat (.inl hc.ne')
  have hlimHi : Tendsto (fun m : ℕ => retainedRate r 0 / c^(1/(m:ℝ))) atTop (𝓝 (retainedRate r 0)) := by
    have H := (tendsto_const_nhds (x := retainedRate r 0)).div hcroot one_ne_zero
    rw [div_one] at H
    exact H
  have H : Tendsto (fun m : ℕ => cylMass r m x ^ (1/(m:ℝ))) atTop (𝓝 (retainedRate r 0)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hlimHi
    · filter_upwards [eventually_gt_atTop 0] with m hm
      obtain ⟨u,hu⟩ := retainedMinimum_attained hr.1 hr.2 0 m
      apply Real.rpow_le_rpow (hu ▸ (retained_pos hr.1 hr.2 (by decide : 0≤2) m u.isUnit).le) _ (by positivity)
      simpa [r,retainedMass_zero_cutoff hr.1 hr.2] using (hx m hm).1
    · filter_upwards [eventually_gt_atTop 0] with m hm
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hc _),← Real.mul_rpow (cylMass_mem_Icc hr.1 hr.2 m x).1 hc.le,
        ← Real.pow_rpow_inv_natCast hL.le hm.ne', ← one_div]
      apply Real.rpow_le_rpow (mul_nonneg (cylMass_mem_Icc hr.1 hr.2 _ _).1 hc.le) _ (by positivity)
      simpa [mul_comm,r,c,retainedMass_zero_cutoff hr.1 hr.2] using (hx m hm).2
  have h₃ : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdim : 1-Real.logb 3 (L p) = -Real.log (retainedRate r 0)/Real.log 3 := by
    rw [Real.logb,L,Real.log_mul (by norm_num) hL.ne']
    dsimp [r]; field_simp; ring
  have hlim : Tendsto (fun m : ℕ => localExponent r m x) atTop (𝓝 (1-Real.logb 3 (L p))) := by
    rw [hdim]
    apply ((H.log hL.ne').neg.div_const (Real.log 3)).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have ha := (pow_pos (mul_pos (sub_pos.mpr hr.2) (pow_pos hr.1 5)) m).trans_le (cylMass_unit_floor hr.1 hr.2 m x.isUnit)
    rw [Real.log_rpow ha]
    unfold localExponent
    ring
  exact ⟨x,hlim,hlim.limsup_eq,hlim.liminf_eq⟩

/-- The record-root dimension is a ceiling at every unit. -/
theorem upperLocalDim_le (p : ℝ) (x : ℤ_[3]ˣ) :
    upperLocalDim (tiltRatio p) x ≤ 1-Real.logb 3 (L p) := by
  let r := tiltRatio p
  have hr := tilt_mem p
  obtain ⟨hL,hmin,_⟩ := retained_rate_and_root (d := 0) hr.1 hr.2 (by decide)
  have h₃ := (Real.log_pos (by norm_num : (1:ℝ)<3)).ne'
  have heq : 1-Real.logb 3 (L p) = -Real.log (retainedRate r 0)/Real.log 3 := by
    rw [Real.logb,L,Real.log_mul (by norm_num) hL.ne']; dsimp [r]; field_simp; ring
  have hm (m : ℕ) : 0 < retainedMinimum r 0 m := by
    obtain ⟨y,hy⟩ := retainedMinimum_attained hr.1 hr.2 0 m
    exact hy ▸ retained_pos hr.1 hr.2 (by decide : 0≤2) m y.isUnit
  have ht := (hmin.log hL.ne').neg.div_const (Real.log 3)
  rw [heq,← ht.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_le atTop (fun m => by
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (cylMass_mem_Icc hr.1 hr.2 m x).1
      (cylMass_mem_Icc hr.1 hr.2 m x).2)) (by positivity))) ht.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with m h0
  change localExponent r m x ≤ -Real.log (retainedMinimum r 0 m ^ (1/(m:ℝ)))/Real.log 3
  rw [Real.log_rpow (hm m)]
  have hlog := Real.log_le_log (hm m) ((retainedMinimum_le hr.1 hr.2 0 m x).trans_eq (retainedMass_zero_cutoff hr.1 hr.2 _ _))
  unfold localExponent
  have hm0 : (0:ℝ) < m := by exact_mod_cast h0
  have h₃' : (0:ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  field_simp
  linarith

private theorem fair_rate_transfer
    (hf : Tendsto (fun m : ℕ => minLongDensity m ^ (1/(m : ℝ))) atTop (𝓝 1)) :
    ∀ p : ℝ, 0 < p → p < 1 → (meanWeight p)⁻¹ <
      liminf (fun m : ℕ => minDensity (tiltRatio p) m ^ (1/(m : ℝ))) atTop := by
  intro p hp hp'
  let r := tiltRatio p
  let A := 4*(1-r)*r
  have hr := tilt_mem p
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hr.2)) hr.1
  have hmean : 0 < meanWeight p := by dsimp [meanWeight]; positivity
  have hhalf : 1/2 ≤ r := by
    rw [show r = 1/(1+3^(p-1)) by rfl,div_le_div_iff₀ (by norm_num) (by positivity)]
    have := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 3) (sub_nonpos.mpr hp'.le)
    linarith
  have hlim : Tendsto (fun m : ℕ => A * minLongDensity m^(1/(m:ℝ))) atTop (𝓝 A) := by
    simpa using hf.const_mul A
  apply lt_of_lt_of_le (b := A)
  · exact (inv_lt_iff_one_lt_mul₀ hmean).mpr (by simpa [A,r,mul_comm] using fair_tilt_margin hp hp')
  · rw [← hlim.liminf_eq]
    apply liminf_le_liminf _ hlim.isBoundedUnder_ge (isCoboundedUnder_ge_of_eventually_le atTop (x := 3) ?_)
    · filter_upwards [eventually_gt_atTop 0] with m hm
      simpa [A,r,Real.mul_rpow (pow_nonneg hA.le m) (minLong_nonneg m),one_div,
        Real.pow_rpow_inv_natCast hA.le hm.ne'] using Real.rpow_le_rpow
          (mul_nonneg (pow_nonneg hA.le m) (minLong_nonneg m)) (minLong_transfer hhalf hr.2 m)
          (by positivity : 0 ≤ 1/(m:ℝ))
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hb : minDensity r m ≤ (3:ℝ)^m := by
        apply (minDensity_le hr.1 hr.2 m 1).trans
        unfold cylDensity
        have := (cylMass_mem_Icc hr.1 hr.2 m (1 : ℤ_[3]ˣ)).2
        nlinarith only [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 3^m),
          pow_nonneg (by norm_num : (0:ℝ) ≤ 3) m]
      simpa [one_div,Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 3) hm.ne'] using
        Real.rpow_le_rpow (minDensity_nonneg hr.1 hr.2 m) hb (by positivity : 0 ≤ 1/(m:ℝ))

noncomputable def exactClockDensity (m t : ℕ) (x : ℤ_[3]) : ℝ :=
  3^m * (1/2:ℝ)^t * countClock m t x

private def clockWindow (m : ℕ) := Finset.Icc (2*m) (6*m)

private theorem window_nonempty (m : ℕ) : (clockWindow m).Nonempty :=
  ⟨2*m, Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

noncomputable def D (m : ℕ) (x : ℤ_[3]) : ℝ :=
  (clockWindow m).sup' (window_nonempty m) (fun t => exactClockDensity m t x)

private lemma D_nonneg (m : ℕ) (x : ℤ_[3]) : 0 ≤ D m x :=
  (by unfold exactClockDensity; positivity : 0 ≤ exactClockDensity m (2*m) x).trans
    (Finset.le_sup' (fun t => exactClockDensity m t x) (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))

private lemma fair_summable (m : ℕ) (x : ℤ_[3]) :
    Summable (fun t : ℕ => if 2*m ≤ t then (countClock m t x:ℝ)*(1/2:ℝ)^t else 0) := by
  apply Summable.of_nonneg_of_le _ _ (cylMass_summable (r := 1/2) (by norm_num) (by norm_num) m x)
  · intro t; split_ifs <;> positivity
  · intro t; split_ifs with ht
    · norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num]
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
    · positivity

theorem D_le_fairLong (m : ℕ) (x : ℤ_[3]) : D m x ≤ 3/2*fairLongDensity m x := by
  apply Finset.sup'_le
  intro t ht
  have H := (fair_summable m x).le_tsum t (fun i _ => by split_ifs <;> positivity)
  rw [if_pos (Finset.mem_Icc.mp ht).1] at H
  unfold exactClockDensity fairLongDensity
  nlinarith only [mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ) ≤ 3^m)]

private lemma overClock {m t : ℕ} (ht : 6*m ≤ t) :
    (1/2:ℝ)^t ≤ (64/243:ℝ)^m*((1-3/4:ℝ)^m*(3/4:ℝ)^(t-m)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 6*m+j-m=5*m+j by omega, pow_add,pow_mul,pow_add,pow_mul]
  calc
    _ ≤ ((1/2:ℝ)^6)^m*(3/4:ℝ)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
      norm_num

theorem fairLong_window_upper (m : ℕ) (x : ℤ_[3]) :
    fairLongDensity m x ≤ 2/3*(4*m+1)*D m x + (64/81:ℝ)^m := by
  classical
  let F := fun t => if t ∈ clockWindow m then D m x else 0
  let G := fun t => (64/81:ℝ)^m * ((countClock m t x:ℝ)*(1-3/4:ℝ)^m*(3/4:ℝ)^(t-m))
  let W := fun t : ℕ => if 2*m ≤ t then exactClockDensity m t x else 0
  have hF : HasSum F ((4*m+1)*D m x) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (f := F) (s := clockWindow m) (fun t ht => if_neg ht)
    have he : (∑ t ∈ clockWindow m, F t) = (4*m+1)*D m x := by
      calc
        _ = ∑ _ ∈ clockWindow m, D m x := Finset.sum_congr rfl fun t ht => if_pos ht
        _ = _ := by simp [clockWindow,show 6*m+1-2*m=4*m+1 by omega]
    exact he ▸ h
  have hG := (cylMass_summable (r := 3/4) (by norm_num) (by norm_num) m x).hasSum.mul_left ((64/81:ℝ)^m)
  have hG' : HasSum G ((64/81:ℝ)^m*cylMass (3/4) m x) := hG
  have h t : W t ≤ F t + G t := by
    have hg : 0 ≤ G t := by dsimp [G]; positivity
    have hf : 0 ≤ F t := by dsimp [F]; split <;> first | exact D_nonneg m x | rfl
    dsimp only [W]
    split_ifs with ht
    · by_cases h' : t ≤ 6*m
      · have hm : t ∈ clockWindow m := Finset.mem_Icc.mpr ⟨ht,h'⟩
        exact (Finset.le_sup' (fun t => exactClockDensity m t x) hm).trans (by change D m x ≤ F t + G t; rw [show F t = D m x from if_pos hm]; exact le_add_of_nonneg_right hg)
      · apply le_add_of_nonneg_of_le hf
        have H := mul_le_mul_of_nonneg_left (overClock (by omega : 6*m ≤ t))
          (show (0:ℝ) ≤ 3^m*(countClock m t x:ℝ) by positivity)
        have he : (3:ℝ)^m*(64/243:ℝ)^m = (64/81:ℝ)^m := by rw [← mul_pow]; norm_num
        dsimp [G,exactClockDensity]
        rw [← he]
        linarith only [H]
    · exact add_nonneg hf hg
  have hn t : 0 ≤ W t := by dsimp [W,exactClockDensity]; split <;> positivity
  have H := (Summable.of_nonneg_of_le hn h (hF.add hG').summable).tsum_le_tsum h (hF.add hG').summable
  rw [(hF.add hG').tsum_eq] at H
  have he : fairLongDensity m x = 2/3 * ∑' t, W t := by
    unfold fairLongDensity
    rw [mul_assoc,← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro t
    dsimp [W,exactClockDensity]; split_ifs <;> ring
  rw [he]
  nlinarith only [H,mul_le_mul_of_nonneg_left (cylMass_mem_Icc (by norm_num : (0:ℝ)<3/4) (by norm_num) m x).2
    (by positivity : 0 ≤ (64/81:ℝ)^m),pow_nonneg (by norm_num : (0:ℝ) ≤ 64/81) m]

private theorem minLong_le (m : ℕ) (x : ℤ_[3]ˣ) : minLongDensity m ≤ fairLongDensity m x := by
  apply ciInf_le _ x
  exact ⟨0,by rintro _ ⟨u,rfl⟩; exact long_nonneg m _⟩

private theorem L_H_pos : 0 < L_H := mul_pos (by norm_num)
  (retained_rate_and_root (r := 1/2) (by norm_num) (by norm_num) (by decide : 2 ≤ 2)).1

private theorem L_H_le_one : L_H ≤ 1 := by
  apply le_of_tendsto minLong_root_limit
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  apply Real.rpow_le_one (minLong_nonneg _) _ (by positivity)
  rw [minLong_eq,pow_succ]
  linarith only [retainedMinimum_mean_le (r := 1/2) (by norm_num) (by norm_num) 2 n]

theorem fixed_root_criterion_iff : L_H = 1 ↔ ∀ x : ℤ_[3]ˣ,
    1 ≤ limsup (fun m : ℕ => D m x ^ (1/(m:ℝ))) atTop := by
  constructor
  · intro h x
    by_contra! hn
    let f := fun m : ℕ => D m x ^ (1/(m:ℝ))
    obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hn (by norm_num : (64/81:ℝ)<1))
    have hq0 : 0 < q := lt_trans (by norm_num : (0:ℝ)<64/81) ((le_max_right _ _).trans_lt hq)
    have hb : atTop.IsBoundedUnder (· ≤ ·) f := by
      refine ⟨6,?_⟩
      change ∀ᶠ m : ℕ in atTop, f m ≤ 6
      filter_upwards [eventually_gt_atTop 0] with m hm
      have H := D_le_fairLong m x
      have he := fairLongDensity_le_tilted (r := 1/2) (by norm_num) (by norm_num) m x
      norm_num [cylDensity] at he
      have hh : D m x ≤ (6:ℝ)^m := by
        calc
          _ ≤ (3:ℝ)^m := by
            have hmass := (cylMass_mem_Icc (r := 1/2) (by norm_num) (by norm_num) m x).2
            nlinarith only [H,he,mul_le_mul_of_nonneg_left hmass (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) m)]
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      simpa [f,one_div,Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 6) hm.ne'] using
        Real.rpow_le_rpow (D_nonneg _ _) hh (by positivity : 0 ≤ 1/(m:ℝ))
    have hev := eventually_lt_of_limsup_lt ((le_max_left _ _).trans_lt hq) hb
    have hcomp : ∀ᶠ m : ℕ in atTop, minLongDensity m ≤ (6*(m:ℝ))*q^m := by
      filter_upwards [hev,eventually_gt_atTop 0] with m hm hm'
      have hD := pow_le_pow_left₀ (Real.rpow_nonneg (D_nonneg m x) _) hm.le m
      change (D m x ^ (1/(m:ℝ)))^m ≤ _ at hD
      rw [one_div,Real.rpow_inv_natCast_pow (D_nonneg _ _) hm'.ne'] at hD
      apply (minLong_le m x).trans ((fairLong_window_upper m x).trans ?_)
      have hw := mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ) ≤ 2/3*(4*m+1))
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64/81) ((le_max_right _ _).trans hq.le) m
      nlinarith only [hw,hh,mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm' : (1:ℝ) ≤ m)) (pow_nonneg hq0.le m), pow_nonneg hq0.le m]
    have ht : Tendsto (fun m : ℕ => (6:ℝ)^(1/(m:ℝ))*(m:ℝ)^(1/(m:ℝ))*q) atTop (𝓝 q) := by
      simpa using (((tendsto_const_nhds (x := (6:ℝ))).rpow tendsto_one_div_atTop_nhds_zero_nat
        (.inl (by norm_num))).mul (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop)).mul_const q
    have hf := minLong_root_limit
    rw [h] at hf
    apply hq'.not_ge
    apply le_of_tendsto_of_tendsto hf ht
    filter_upwards [hcomp,eventually_gt_atTop 0] with m hm hm'
    simpa [Real.mul_rpow (by positivity : 0 ≤ 6*(m:ℝ)) (pow_nonneg hq0.le m),
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) (Nat.cast_nonneg m),one_div,Real.pow_rpow_inv_natCast hq0.le hm'.ne']
      using Real.rpow_le_rpow (minLong_nonneg m) hm (by positivity : 0 ≤ 1/(m:ℝ))
  · intro H
    obtain ⟨x,hx⟩ := fixed_root_record
    apply le_antisymm L_H_le_one ((H x).trans ?_)
    apply limsup_root_le (C := 21/5) (by norm_num) L_H_pos.le (fun n => D_nonneg n x)
    filter_upwards [eventually_gt_atTop 0] with m hm
    linarith only [D_le_fairLong m x,(hx m hm).2]

set_option maxHeartbeats 400000 in
theorem fixed_root_implies_all_p_expansion (h : L_H = 1) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (meanWeight p)⁻¹ < L p := by
  rw [← (minDensity_root_limit p).liminf_eq]
  exact fair_rate_transfer (h ▸ minLong_root_limit) p hp hp'

/-- First-split component exponent corresponding to the geometric waiting law. -/
noncomputable def clockBeta (p : ℝ) : ℝ := Real.logb 2 (1+3^(p-1))

private lemma beta_pos (p : ℝ) : 0 < clockBeta p := Real.logb_pos (by norm_num)
  (lt_add_of_pos_right _ (by positivity))

private lemma beta_weight (p : ℝ) : 2^(-clockBeta p) = tiltRatio p := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),clockBeta,Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  simp [tiltRatio]

private lemma scale_split (p : ℝ) :
    3*(1-tiltRatio p)*3^(clockBeta p-p) = (3/2:ℝ)^clockBeta p := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<3),Real.div_rpow (by norm_num) (by norm_num)]
  rw [show (2:ℝ)^clockBeta p = 1+3^(p-1) from Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  simp only [tiltRatio,Real.rpow_sub (by norm_num : (0:ℝ)<3),Real.rpow_one]
  field_simp; ring

private lemma scale_inverse (p : ℝ) : ((3:ℝ)^(clockBeta p-p))⁻¹ =
    meanWeight p^(-Real.logb 2 3) := by
  have he : (2:ℝ)^(clockBeta p-p) = meanWeight p := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),div_eq_iff (by positivity : (2:ℝ)^p ≠ 0)]
    have h := mean_times_ratio p
    rw [← beta_weight,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h
    field_simp at h
    linarith
  rw [← he,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  calc
    _ = ((2:ℝ)^Real.logb 2 3)^(-(clockBeta p-p)) := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    _ = _ := by rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]; congr 1; ring

private lemma density_congr (r : ℝ) (n : ℕ) {x y : ℤ_[3]}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) : cylDensity r n x = cylDensity r n y := by
  have hc t : clockWords n t x = clockWords n t y := by ext a; simp [wordCompat,h]
  simp [cylDensity,cylMass,countClock,hc]

private lemma density_off_units (r : ℝ) {n : ℕ} (hn : 0 < n) {x : ℤ_[3]} (hx : ¬IsUnit x) :
    cylDensity r n x = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he t : clockWords (m+1) t x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hc := (mem_clockWords.mp ha).2.2
    have H := (wordCompat_iff_exists (List.ofFn a) x).mp (by simpa only [List.length_ofFn] using hc)
    obtain ⟨y,hy⟩ := H
    apply hx
    rw [hy,List.ofFn_succ]
    exact phi_isUnit _ _
  simp [cylDensity,cylMass,countClock,he]

open Classical in
/-- The density equation with the split restricted to its unit-carry domain. -/
theorem cylDensity_stationarity_unitCarry (p : ℝ) {m : ℕ} (hm : 0 < m) (x : ℤ_[3]) :
    meanWeight p * cylDensity (tiltRatio p) (m+1) x =
      2^(-p)*cylDensity (tiltRatio p) (m+1) (2*x) + (3/2:ℝ)^p *
        (if h : ∃ y : ℤ_[3], IsUnit y ∧ 2*x=1+3*y then cylDensity (tiltRatio p) m h.choose else 0) := by
  rw [cylDensity_stationarity]
  congr 2
  unfold splitAt
  split_ifs with h z z
  · congr 1
    have he := h.choose_spec.symm.trans z.choose_spec.2
    simpa only [add_right_inj,mul_right_inj' (by norm_num : (3:ℤ_[3])≠0)] using he
  · exact density_off_units _ hm (fun hu => z ⟨_,hu,h.choose_spec⟩)
  · exact False.elim (h ⟨_,z.choose_spec.2⟩)
  · rfl

open CartierComponentZeta in
private lemma splitAt_nat (r : ℝ) {n : ℕ} (hn : 0 < n) (b : ℕ) :
    splitAt (cylDensity r n) (b : ℤ_[3]) =
      if isSplit b then cylDensity r n (oddChild b) else 0 := by
  classical
  by_cases h : (2*b)%3=1
  · have he : 2*b = 1+3*oddChild b := by unfold oddChild; omega
    have hp : 2*(b:ℤ_[3]) = 1+3*(oddChild b : ℤ_[3]) := by exact_mod_cast he
    let H : ∃ z : ℤ_[3], 2*b = 1+3*z := ⟨_,hp⟩
    rw [splitAt,dif_pos H]
    have hc : H.choose = (oddChild b : ℤ_[3]) := by
      have h' := H.choose_spec.symm.trans hp
      simpa only [add_right_inj,mul_right_inj' (by norm_num : (3:ℤ_[3])≠0)] using h'
    rw [hc]
    split_ifs with hs
    · rfl
    · apply density_off_units r hn
      have hz : (oddChild b)%3=0 := by rw [isSplit_iff] at hs; unfold oddChild; omega
      rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
      simpa using Nat.dvd_of_mod_eq_zero hz
  · have hs : ¬isSplit b = true := by rw [isSplit_iff]; omega
    rw [if_neg hs,splitAt,dif_neg]
    rintro ⟨z,hz⟩
    have H := congrArg (PadicInt.toZModPow 1) hz
    have H' : (↑(2*b) : ZMod 3) = (↑(1:ℕ) : ZMod 3) := by
      simpa only [map_mul,map_ofNat,map_natCast,map_one,map_add, show (3:ZMod (3^1))=0 by decide,
        zero_mul,add_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using H
    exact h ((ZMod.natCast_eq_natCast_iff' _ _ _).mp H')

open ComponentDensity85 CartierComponentZeta in
/-- Exact change of clock. The level of the worst-lift certificate is existential. -/
theorem clock_equivalence_iff (p : ℝ) :
    meanWeight p ^ (-Real.logb 2 3) < L p ↔
      ∃ k : ℕ, 2 ≤ k ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ x < 3^k, x%3 ≠ 0 →
        1 < (worstLiftOp k (clockBeta p))^[n] (fun _ => (1:ℝ)) x := by
  let r := tiltRatio p
  let A : ℝ := 3^(clockBeta p-p)
  have hr := tilt_mem p
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  let F := fun n (x : ℕ) => A^n*cylDensity r n (x:ℤ_[3])
  let a := fun n => A^n*minDensity r n
  rw [← scale_inverse p,inv_lt_iff_one_lt_mul₀ hA,mul_comm (L p) A]
  apply renewal_expansion_iff (beta_pos p) F a
  · intro n x
    apply congrArg (A^n*·)
    apply density_congr
    simp [ZMod.natCast_mod]
  · intro n hn
    have H := retainedMinimum_attained hr.1 hr.2 0 n
    obtain ⟨u,hu⟩ := H
    dsimp [a,r]
    rw [minDensity_eq hr.1 hr.2,← hu]
    exact mul_pos (pow_pos hA _) (mul_pos (by positivity) (retained_pos hr.1 hr.2 (by decide) _ u.isUnit))
  · intro n _ x hx
    have hu : IsUnit (x:ℤ_[3]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by simpa [Nat.dvd_iff_mod_eq_zero] using hx)))
    exact mul_le_mul_of_nonneg_left (by simpa using minDensity_le hr.1 hr.2 n hu.unit) (pow_nonneg hA.le n)
  · intro n hn
    obtain ⟨u,hu⟩ := retainedMinimum_attained hr.1 hr.2 0 n
    let b := (PadicInt.toZModPow n (u:ℤ_[3])).val
    have hcop : b.Coprime (3^n) := by simpa [b] using ZMod.val_coe_unit_coprime ((u.isUnit.map (PadicInt.toZModPow n)).unit)
    refine ⟨b,?_,?_⟩
    · exact fun h => (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp
        ((hcop.of_dvd_right (dvd_pow_self 3 hn.ne')).symm) (Nat.dvd_of_mod_eq_zero h)
    · have he : cylDensity r n (b:ℤ_[3]) = cylDensity r n u := density_congr _ _ (by simp [b])
      dsimp [F,a]
      rw [he,minDensity_eq hr.1 hr.2,← hu,cylDensity,retainedMass_zero_cutoff hr.1 hr.2]
  · intro n hn x _
    have HM := cylMass_stationarity hr.1 hr.2 n (x:ℤ_[3])
    have he : splitAt (cylDensity r n) (x:ℤ_[3]) = 2/3*3^n*splitAt (cylMass r n) (x:ℤ_[3]) := by
      unfold splitAt; split <;> simp [cylDensity]
    have H : cylDensity r (n+1) x = r * cylDensity r (n+1) (2*(x:ℤ_[3])) +
        3*(1-r)*splitAt (cylDensity r n) x := by
      rw [he]; unfold cylDensity; rw [HM,pow_succ]; ring
    rw [splitAt_nat r hn x] at H
    dsimp only [F,oddTerm]
    push_cast
    rw [H,beta_weight]
    split_ifs <;> try simp only [mul_zero,add_zero]
    · rw [← scale_split p,pow_succ]
      dsimp [A,r]; ring
    · dsimp [r]; ring
  · have H := (minDensity_root_limit p).const_mul A
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [a,r,Real.mul_rpow (pow_nonneg hA.le n) (minDensity_nonneg hr.1 hr.2 n),one_div,
      Real.pow_rpow_inv_natCast hA.le hn.ne']

/-- Every slow eventually periodic admissible coding has an exponential surplus
at one of the two clocks, on every sufficiently large level. -/
theorem dense_rational_surplus_exclusion {x : ℤ_[3]} (hx : SlowPeriodic x) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ m : ℕ in atTop, c ≤
      (max (exactClockDensity m (2*m) x) (exactClockDensity m (2*m+1) x))^(1/(m:ℝ)) := by
  obtain ⟨K,hK⟩ := slowPeriodic_count hx
  let R : ℝ := 161/120
  let q : ℝ := 3/4 * R^(49/50:ℝ)
  let C : ℝ := R^((K:ℝ)/50)
  have hR : 1<R := by norm_num [R]
  have hR0 := zero_lt_one.trans hR
  have hC : 0<C := Real.rpow_pos_of_pos hR0 _
  have hq0 : 0<q := by dsimp [q]; positivity
  have hq : 1<q := by
    by_contra! h
    have H := pow_le_pow_left₀ hq0.le h 50
    have he : (R^(49/50:ℝ))^50 = R^(49:ℕ) := by
      rw [← Real.rpow_mul_natCast hR0.le]; norm_num
    norm_num [q,mul_pow,he,R] at H
  obtain ⟨c,hc,hcq⟩ := exists_between hq
  have hc0 := zero_lt_one.trans hc
  have hdec := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (R := ℝ) 2
    (r₁ := c) (r₂ := q) (by simpa [Real.norm_eq_abs,abs_of_pos hc0] using hcq)
  have hsmall := hdec.bound (show 0 < (18*C)⁻¹ by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [hK,hsmall,eventually_gt_atTop 0] with m hT hsm hm
  obtain ⟨T,hbudget,hnum⟩ := hT
  let M := max (exactClockDensity m (2*m) x) (exactClockDensity m (2*m+1) x)
  have h0 : exactClockDensity m (2*m) x = (3/4:ℝ)^m*countClock m (2*m) x := by
    rw [exactClockDensity,pow_mul,← mul_pow]; norm_num
  have h1 : exactClockDensity m (2*m+1) x = (3/4:ℝ)^m*(countClock m (2*m+1) x:ℝ)/2 := by
    rw [exactClockDensity,pow_succ,pow_mul,← mul_assoc,← mul_pow]; norm_num; ring
  have hM : 0 ≤ M := (by rw [h0]; positivity : 0 ≤ exactClockDensity m (2*m) x).trans (le_max_left ..)
  have hN : (3/4:ℝ)^m*((countClock m (2*m) x:ℝ)+countClock m (2*m+1) x) ≤ 3*M := by
    have ha : exactClockDensity m (2*m) x ≤ M := le_max_left ..
    have hb : exactClockDensity m (2*m+1) x ≤ M := le_max_right ..
    rw [h0] at ha; rw [h1] at hb
    linarith
  have hRT : (R^(49/50:ℝ))^m ≤ C*R^T := by
    dsimp only [C]
    rw [← Real.rpow_mul_natCast hR0.le,← Real.rpow_natCast R T, ← Real.rpow_add hR0]
    apply Real.rpow_le_rpow_of_exponent_le hR.le
    have H : (49:ℝ)*m ≤ 50*T+K := by exact_mod_cast hbudget
    linarith
  have hQ : q^m ≤ 18*C*(m:ℝ)^2*M := by
    dsimp [q]
    rw [mul_pow]
    calc
      _ ≤ (3/4:ℝ)^m*(C*((m+1)*(2*m+1)*(countClock m (2*m) x+countClock m (2*m+1) x))) := by
        apply mul_le_mul_of_nonneg_left (hRT.trans (mul_le_mul_of_nonneg_left hnum hC.le)) (by positivity)
      _ = C*((m:ℝ)+1)*(2*m+1)*((3/4:ℝ)^m*((countClock m (2*m) x:ℝ)+countClock m (2*m+1) x)) := by ring
      _ ≤ C*(m+1)*(2*m+1)*(3*M) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ 18*C*(m:ℝ)^2*M := by
        have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
        have hp : ((m:ℝ)+1)*(2*m+1) ≤ 6*(m:ℝ)^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (by positivity : 0 ≤ 4*(m:ℝ)+1)]
        nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤3*C*M by positivity)]
  have hsm' : (m:ℝ)^2*c^m ≤ (18*C)⁻¹*q^m := by
    simpa [Real.norm_eq_abs,abs_of_pos hc0,abs_of_pos hq0] using hsm
  have hcm : c^m ≤ M := by
    apply le_of_mul_le_mul_left (a := (18*C*(m:ℝ)^2)) _ (by positivity)
    calc
      _ = 18*C*((m:ℝ)^2*c^m) := by ring
      _ ≤ 18*C*((18*C)⁻¹*q^m) := mul_le_mul_of_nonneg_left hsm' (by positivity)
      _ = q^m := by field_simp
      _ ≤ _ := hQ
  simpa [M,one_div,Real.pow_rpow_inv_natCast hc0.le hm.ne'] using
    Real.rpow_le_rpow (pow_nonneg hc0.le m) hcm (by positivity : (0:ℝ) ≤ 1/(m:ℝ))

theorem slowPeriodic_not_record {x : ℤ_[3]} (hx : SlowPeriodic x) :
    ¬ ∀ j > 0, fairLongDensity j x ≤ (14/5:ℝ)*L_H^j := by
  intro h
  obtain ⟨c,hc,he⟩ := dense_rational_surplus_exclusion hx
  have hc0 := zero_lt_one.trans hc
  obtain ⟨m,⟨hm,hgap⟩,hm0⟩ := ((he.and ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop
    (21/5:ℝ))).and (eventually_gt_atTop 0)).exists
  let M := max (exactClockDensity m (2*m) x) (exactClockDensity m (2*m+1) x)
  have hnon : 0 ≤ M := (by unfold exactClockDensity; positivity : 0 ≤ exactClockDensity m (2*m) x).trans (le_max_left ..)
  have hwin₀ : 2*m ∈ clockWindow m := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hwin₁ : 2*m+1 ∈ clockWindow m := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hD : M ≤ D m x := max_le (Finset.le_sup' (fun t => exactClockDensity m t x) hwin₀)
    (Finset.le_sup' (fun t => exactClockDensity m t x) hwin₁)
  have H := pow_le_pow_left₀ hc0.le hm m
  change c^m ≤ (M^(1/(m:ℝ)))^m at H
  rw [one_div,Real.rpow_inv_natCast_pow hnon hm0.ne'] at H
  have hupper := pow_le_one₀ L_H_pos.le L_H_le_one (n := m)
  linarith only [H,hgap,hD,D_le_fairLong m x,h m hm0,hupper]

open ComponentDensity85 in
/-- The finite-level criterion can only hold strictly below the mean ceiling. -/
theorem expansion_implies_mean_gt_one {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∀ c < 3 ^ k, c % 3 ≠ 0 →
      1 < (worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c) :
    1 < (2 : ℝ)^(-p) + 1 / 3 * ((3 : ℝ)/2)^p := by
  obtain ⟨_, g, hl, hm, hp, he⟩ := (level_certificate_iff_uniform_expansion hk p).2 h
  exact hl.trans_le (subeigenfunction_eigenvalue_le_mean hk g hm hp he)

end Langlands.SyracuseMeasureBook
