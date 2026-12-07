import Langlands.SyracuseMeasureBook.Endpoint
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Cylinder local dimensions in the standard ternary metric -/

namespace Langlands.SyracuseMeasureBook

open Filter Set Topology

noncomputable def localExponent (r : ℝ) (m : ℕ) (x : ℤ_[3]) : ℝ :=
  -Real.log (cylMass r m x) / (m * Real.log 3)

noncomputable def lowerLocalDim (r : ℝ) (x : ℤ_[3]) : ℝ :=
  liminf (fun m => localExponent r m x) atTop

noncomputable def upperLocalDim (r : ℝ) (x : ℤ_[3]) : ℝ :=
  limsup (fun m => localExponent r m x) atTop

noncomputable def endpointExponent (r : ℝ) : ℝ := -Real.log (1-r) / Real.log 3

noncomputable def minEndpoint (r : ℝ) : Set ℤ_[3] :=
  {x | IsUnit x ∧ lowerLocalDim r x = endpointExponent r}

theorem cylMass_unit_floor {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) {x : ℤ_[3]} (hx : IsUnit x) :
    ((1-r)*r^5)^m ≤ cylMass r m x := by
  obtain ⟨w,hw,hb,y,_,hy⟩ := exists_bounded_word m hx
  have hp : Positive w := fun e he => by have := (hb e he).1; omega
  have hsum : w.sum ≤ 6*w.length := by
    clear hy hw hp
    induction w with
    | nil => simp
    | cons e w ih =>
      have := ih fun a ha => hb a (.tail _ ha)
      have := (hb e (.head _)).2
      simp only [List.length_cons, List.sum_cons]
      omega
  have hc := wordWeight_le_cylMass hr hr' hp ((wordCompat_iff_exists w x).mpr ⟨y,hy⟩)
  rw [hw] at hc hsum
  rw [mul_pow, ← pow_mul]
  apply le_trans _ hc
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le (by dsimp [wordClock]; omega)) (by positivity)

private theorem exponent_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    0 ≤ localExponent r m x := by
  have hm := cylMass_mem_Icc hr hr' m x
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hm.1 hm.2)) (by positivity)

private theorem exponent_le_of_lower {r A c : ℝ} {x : ℤ_[3]} (hA : 0 < A) (hc : 0 < c) {m : ℕ}
    (hm : 0 < m) (h : c*A^m ≤ cylMass r m x) :
    localExponent r m x ≤ -Real.log A / Real.log 3 - Real.log c / (m * Real.log 3) := by
  have H := Real.log_le_log (mul_pos hc (pow_pos hA _)) h
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hA.ne'),Real.log_pow] at H
  unfold localExponent
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  field_simp
  nlinarith

private theorem exponent_ge_of_upper {r A c : ℝ} {x : ℤ_[3]} (hA : 0 < A) (hc : 0 < c) {m : ℕ}
    (hm : 0 < m) (hpos : 0 < cylMass r m x) (h : cylMass r m x ≤ c*A^m) :
    -Real.log A / Real.log 3 - Real.log c / (m * Real.log 3) ≤ localExponent r m x := by
  have H := Real.log_le_log hpos h
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hA.ne'),Real.log_pow] at H
  unfold localExponent
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  field_simp
  nlinarith

private theorem correction_tendsto (a c : ℝ) :
    Tendsto (fun m : ℕ => a - Real.log c / (m * Real.log 3)) atTop (𝓝 a) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ)<3))
  simpa using (tendsto_const_nhds (x := a)).sub (tendsto_const_nhds.div_atTop ht (a := Real.log c))

private lemma exponent_bounded {r : ℝ} (hr : 0 < r) (hr' : r < 1) {x : ℤ_[3]} (hx : IsUnit x) :
    atTop.IsBoundedUnder (· ≤ ·) (fun m => localExponent r m x) := by
  let A := (1-r)*r^5
  refine ⟨-Real.log A / Real.log 3,?_⟩
  change ∀ᶠ m : ℕ in atTop, localExponent r m x ≤ _
  filter_upwards [eventually_gt_atTop 0] with m hm
  simpa [A] using exponent_le_of_lower (r := r) (A := A) (c := 1) (x := x)
    (by dsimp [A]; positivity) (by norm_num) hm (by simpa [A] using cylMass_unit_floor hr hr' m hx)

theorem endpointExponent_le_lowerLocalDim {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15)
    {x : ℤ_[3]} (hx : IsUnit x) : endpointExponent r ≤ lowerLocalDim r x := by
  have hr0 : 0 < r := by linarith
  have hrs : r < 1 := by linarith
  obtain ⟨C,hC,hmax⟩ := cylMass_max_asymp
  have ht := correction_tendsto (endpointExponent r) C
  rw [← ht.liminf_eq]
  apply liminf_le_liminf _ ht.isBoundedUnder_ge (exponent_bounded hr0 hrs hx).isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact exponent_ge_of_upper (sub_pos.mpr hrs) hC hm
    ((pow_pos (by positivity : (0:ℝ) < (1-r)*r^5) m).trans_le (cylMass_unit_floor hr0 hrs m hx)) ((hmax hr hr' m).2 x)

/-- Compare the lower dimension with any eventual exponential mass ceiling. -/
theorem dim_ge_of_eventual_ceiling {r A C : ℝ} {x : ℤ_[3]} (hr : 0 < r) (hr' : r < 1)
    (hx : IsUnit x) (hA : 0 < A) (hC : 0 < C) (h : ∀ᶠ m : ℕ in atTop, cylMass r m x ≤ C*A^m) :
    -Real.log A / Real.log 3 ≤ lowerLocalDim r x := by
  have ht := correction_tendsto (-Real.log A / Real.log 3) C
  rw [← ht.liminf_eq]
  apply liminf_le_liminf _ ht.isBoundedUnder_ge (exponent_bounded hr hr' hx).isCoboundedUnder_ge
  filter_upwards [h,eventually_gt_atTop 0] with m hm hm'
  exact exponent_ge_of_upper hA hC hm' ((pow_pos (by positivity : (0:ℝ)<(1-r)*r^5) _).trans_le
    (cylMass_unit_floor hr hr' m hx)) hm

private theorem orbit_mem_minEndpoint {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15)
    {x : ℤ_[3]} (hx : IsUnit x) (ho : x ∈ fixedPointOrbit) : x ∈ minEndpoint r := by
  obtain ⟨w,hp,rfl⟩ := ho
  have hr0 : 0 < r := by linarith
  have hrs : r < 1 := by linarith
  refine ⟨hx, le_antisymm ?_ (endpointExponent_le_lowerLocalDim hr hr' hx)⟩
  let c := r^(wordClock w-w.length)
  have ht := correction_tendsto (endpointExponent r) c
  rw [← ht.liminf_eq]
  apply liminf_le_liminf _ (isBoundedUnder_of_eventually_ge (a := 0) ?_) ht.isCoboundedUnder_ge
  · filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop w.length] with m hm hw
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hw
    apply exponent_le_of_lower (sub_pos.mpr hrs) (pow_pos hr0 _) hm
    simpa [c, mul_comm] using orbit_cylMass_lower hr0 hrs hp n
  · exact .of_forall fun m => exponent_nonneg hr0 hrs m _

private lemma exponent_continuous (r : ℝ) (m : ℕ) : Continuous (localExponent r m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_const (y := localExponent r m x)).congr_of_eventuallyEq
  have hrad : 0 < (3 : ℝ)^(-(m : ℤ)) := by positivity
  filter_upwards [Metric.ball_mem_nhds x hrad] with y hy
  have hnorm := (Metric.mem_ball.mp hy).le
  rw [dist_eq_norm] at hnorm
  have hh := (PadicInt.norm_le_pow_iff_mem_span_pow (y-x) m).mp hnorm
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker,map_sub,sub_eq_zero] at hh
  have hc (t : ℕ) : clockWords m t y = clockWords m t x := by
    ext a; simp [wordCompat,hh]
  simp [localExponent,cylMass,countClock,hc]

/-- The minimum lower local dimension is attained on a dense, residual set of units. -/
theorem thick_endpoint_dense_isGδ {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15) :
    Dense {x : Z3Units | x.val ∈ minEndpoint r} ∧ IsGδ (minEndpoint r) := by
  have hr0 : 0 < r := by linarith
  have hrs : r < 1 := by linarith
  constructor
  · apply fixed_point_orbit_dense.mono
    exact fun x hx => orbit_mem_minEndpoint hr hr' x.property hx
  · let U := fun k N : ℕ => ⋃ m ≥ N, {x | localExponent r m x < endpointExponent r + 1/((k:ℝ)+1)}
    have hU k N : IsOpen (U k N) := isOpen_iUnion fun m => isOpen_iUnion fun _ =>
      isOpen_lt (exponent_continuous r m) continuous_const
    have heq : minEndpoint r = Z3Units ∩ ⋂ k, ⋂ N, U k N := by
      ext x
      change (IsUnit x ∧ _) ↔ (IsUnit x ∧ _)
      by_cases hx : IsUnit x
      · simp only [hx,true_and,mem_iInter,U,mem_iUnion,mem_ofPred_eq]
        rw [le_antisymm_iff]
        simp only [endpointExponent_le_lowerLocalDim hr hr' hx, and_true]
        rw [lowerLocalDim, liminf_le_iff (exponent_bounded hr0 hrs hx).isCoboundedUnder_ge
          (show atTop.IsBoundedUnder (· ≥ ·) _ from ⟨0, show ∀ᶠ m : ℕ in atTop, _ from
            .of_forall fun m => exponent_nonneg hr0 hrs m x⟩)]
        constructor
        · intro h k N
          obtain ⟨m,hm,hx'⟩ := frequently_atTop.mp (h (endpointExponent r + 1/((k:ℝ)+1))
            (lt_add_of_pos_right _ (by positivity))) N
          exact ⟨m,hm,hx'⟩
        · intro h b hb
          obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
          exact frequently_atTop.mpr fun N => by
            obtain ⟨m,hm,he⟩ := h k N
            exact ⟨m,hm,by linarith⟩
      · simp [hx]
    rw [heq]
    have hu : IsClosed Z3Units := by
      simpa [Z3Units,PadicInt.isUnit_iff] using (isClosed_eq continuous_norm (continuous_const (y := (1:ℝ))))
    exact hu.isGδ.inter (IsGδ.iInter fun k => IsGδ.iInter_of_isOpen (hU k))

end Langlands.SyracuseMeasureBook
