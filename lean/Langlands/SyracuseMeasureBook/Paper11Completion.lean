import Langlands.SyracuseMeasureBook.Hausdorff
import Langlands.SyracuseMeasureBook.LowerTail
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Paper 11 completion: `(0, 8/15]` endpoint loci, general-`r` child floor, `p(2/3) = 0`, and `r = 2/3` transfer operator

This module formalizes the remaining self-contained theorems of Paper 11
(`11-syracuse-measure-exceptional-moments`):

1. **Theorem 2.1(2) on all `0 < r ≤ 8/15`:** Monotonicity of the normalized cylinder mass
   `cylMass r m x / (1 - r)^m` in `r`, extending peak scaling, the countable orbit characterization
   `{x : limsup M_r(m, x)/(1-r)^m > 0} = fixedPointOrbit`, and the dense-`G_δ`, `dimH = 0`
   minimum-lower-dimension locus `minEndpoint r = minEndpoint (1/2)` down to all `0 < r < 1/2`.
2. **Sharp general-`r` child density floor (`b(r) = 3 r^3 / (1 + r^2 + r^4)`):**
   Exact mod-3 and mod-9 cylinder density formulas for every `0 < r < 1`, proving
   `b(r) * cylDensity r m x ≤ cylDensity r (m + 1) x` for all `m ≥ 1`, with equality at `x = 7`.
3. **Proposition 4.3 (`prop:pzero`):** Submultiplicativity of `peakNorm r m`, Fekete's limit
   `p(r) = lim_m log(peakNorm r m) / m`, log-convexity & continuity in `r ∈ (0, 1)`, and the exact
   equivalence: uniform peak scaling for every `0 < r < 2/3` iff `p(2/3) = 0`, plus the scalar
   bound `log(5163/5000) < 0.032080`.
4. **Section 6 (`thm:enddensity` & `thm:endoperator` at `r = 2/3`):**
   - `4^k` is dense in `1 + 3 ℤ_[3]`, ruling out any nonzero nonnegative continuous fixed point
     of `T_{2/3}` (hence no continuous Haar density and no positive continuous Lyapunov witness
     with factor `1`).
   - For every `K ≥ 1`, the `K`-th power of the projected transfer operator modulo `3^K`
     annihilates every zero-sum function on `(ZMod (3^K))ˣ`.
-/

noncomputable section

namespace Langlands.SyracuseMeasureBook

open Finset Filter Set Topology

/-! ## Section 1: Monotonicity and `(0, 8/15]` peak scaling & endpoint loci (Theorem 2.1(2)) -/

section SubHalfLoci

/-- Normalized cylinder mass `A_m(r, x) = M_r(m, x) / (1 - r)^m`. -/
def normCylMass (r : ℝ) (m : ℕ) (x : ℤ_[3]) : ℝ :=
  cylMass r m x / (1 - r) ^ m

lemma normCylMass_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    0 ≤ normCylMass r m x :=
  div_nonneg (cylMass_mem_Icc hr hr' m x).1 (pow_nonneg (sub_pos.mpr hr').le m)

lemma normCylMass_eq_tsum {r : ℝ} (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    normCylMass r m x = ∑' t : ℕ, (countClock m t x : ℝ) * r ^ (t - m) := by
  have hs : (1 - r) ^ m ≠ 0 := pow_ne_zero m (sub_pos.mpr hr').ne'
  unfold normCylMass cylMass
  rw [← tsum_div_const]
  refine tsum_congr fun t => ?_
  field_simp [hs]

lemma normCylMass_summable {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    Summable (fun t : ℕ => (countClock m t x : ℝ) * r ^ (t - m)) := by
  have hs : 0 < (1 - r) ^ m := pow_pos (sub_pos.mpr hr') m
  have h := (cylMass_summable hr hr' m x).div_const ((1 - r) ^ m)
  refine h.congr fun t => ?_
  field_simp [hs.ne']

lemma normCylMass_congr (r : ℝ) (m : ℕ) {x y : ℤ_[3]}
    (h : PadicInt.toZModPow m x = PadicInt.toZModPow m y) :
    normCylMass r m x = normCylMass r m y := by
  have hc t : clockWords m t x = clockWords m t y := by ext a; simp [wordCompat, h]
  simp [normCylMass, cylMass, countClock, hc]

/-- The normalized cylinder mass `A_m(r, x)` is nondecreasing in `r ∈ (0, 1)`. -/
theorem normCylMass_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1)
    (m : ℕ) (x : ℤ_[3]) :
    normCylMass r₁ m x ≤ normCylMass r₂ m x := by
  rw [normCylMass_eq_tsum (h12.trans_lt hr₂), normCylMass_eq_tsum hr₂]
  refine Summable.tsum_le_tsum (fun t => ?_)
    (normCylMass_summable hr₁ (h12.trans_lt hr₂) m x)
    (normCylMass_summable (hr₁.trans_le h12) hr₂ m x)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le h12 _) (Nat.cast_nonneg _)

/-- Uniform peak scaling holds on the entire interval `0 < r ≤ 8/15`. -/
theorem cylMass_max_asymp_le_eight_fifteenths :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 8 / 15 → ∀ m : ℕ,
      (1 - r) ^ m ≤ cylMass r m (-1) ∧ ∀ x : ℤ_[3], cylMass r m x ≤ C * (1 - r) ^ m := by
  obtain ⟨C, hC, hbound⟩ := cylMass_max_asymp
  refine ⟨C, hC, fun {r} hr0 hr8 m => ?_⟩
  have hr1 : r < 1 := by linarith
  have hs : 0 < (1 - r) ^ m := pow_pos (sub_pos.mpr hr1) m
  constructor
  · have h0 := orbit_cylMass_lower hr0 hr1 (w := []) (by simp [Positive]) m
    simpa [applySyracuseSim, wordClock] using h0
  · intro x
    by_cases hhalf : 1 / 2 ≤ r
    · exact (hbound hhalf hr8 m).2 x
    · have hrle : r ≤ 1 / 2 := le_of_not_ge hhalf
      have hmono := normCylMass_mono hr0 hrle (by norm_num) m x
      have hhalf_ub : normCylMass (1 / 2) m x ≤ C := by
        unfold normCylMass
        rw [div_le_iff₀ (by positivity)]
        exact (hbound le_rfl (by norm_num) m).2 x
      exact (div_le_iff₀ hs).mp (hmono.trans hhalf_ub)

/-- **Theorem 2.1(2a) on all `0 < r ≤ 8/15`:** The positive normalized limsup locus equals the
    countable semigroup orbit `fixedPointOrbit` of `-1`. -/
theorem thick_limsup_pos_iff_orbit_all {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 8 / 15) (x : ℤ_[3]) :
    0 < limsup (fun m : ℕ => cylMass r m x / (1 - r) ^ m) atTop ↔ x ∈ fixedPointOrbit := by
  by_cases hhalf : 1 / 2 ≤ r
  · exact thick_limsup_pos_iff_orbit hhalf hr8 x
  · have hrle : r ≤ 1 / 2 := le_of_not_ge hhalf
    have hr1 : r < 1 := by linarith
    have hs : 0 < 1 - r := sub_pos.mpr hr1
    constructor
    · intro hpos
      have hle_half : limsup (fun m : ℕ => cylMass r m x / (1 - r) ^ m) atTop ≤
          limsup (fun m : ℕ => cylMass (1 / 2) m x / (1 - (1 / 2 : ℝ)) ^ m) atTop := by
        obtain ⟨C, _, hC⟩ := cylMass_max_asymp
        refine limsup_le_limsup (Eventually.of_forall fun m => normCylMass_mono hr0 hrle (by norm_num) m x)
          (isCoboundedUnder_le_of_le atTop fun (m : ℕ) => div_nonneg (cylMass_mem_Icc hr0 hr1 m x).1 (pow_nonneg hs.le m))
          ⟨C, show ∀ᶠ m : ℕ in atTop, cylMass (1 / 2) m x / (1 - (1 / 2 : ℝ)) ^ m ≤ C from
            Eventually.of_forall fun m => (div_le_iff₀ (by positivity)).mpr ((hC le_rfl (by norm_num) m).2 x)⟩
      exact (thick_limsup_pos_iff_orbit (r := 1 / 2) le_rfl (by norm_num) x).mp (hpos.trans_le hle_half)
    · rintro ⟨w, hp, rfl⟩
      obtain ⟨C, _, hC⟩ := cylMass_max_asymp_le_eight_fifteenths
      have hb : ∀ m : ℕ, cylMass r m (applySyracuseSim w (-1)) / (1 - r) ^ m ≤ C := fun m =>
        (div_le_iff₀ (pow_pos hs m)).mpr ((hC hr0 hr8 m).2 _)
      apply lt_of_lt_of_le (pow_pos hr0 (wordClock w - w.length))
      apply le_limsup_of_frequently_le _ ⟨C, show ∀ᶠ m : ℕ in atTop, _ from Eventually.of_forall hb⟩
      apply Eventually.frequently
      filter_upwards [eventually_ge_atTop w.length] with m hm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact (le_div_iff₀ (pow_pos hs _)).mpr (by simpa [mul_comm] using orbit_cylMass_lower hr0 hr1 hp n)

/-- **Theorem 2.1(2b) on all `0 < r ≤ 8/15`:** The minimum-lower-dimension locus `minEndpoint r`
    is independent of `r` and equals `minEndpoint (1/2)`. -/
theorem minEndpoint_eq_fair_all {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 8 / 15) :
    minEndpoint r = minEndpoint (1 / 2) := by
  have hr1 : r < 1 := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlower_ge (s : ℝ) (hs0 : 0 < s) (hs8 : s ≤ 8 / 15) (x : ℤ_[3]) (hx : IsUnit x) :
      endpointExponent s ≤ lowerLocalDim s x := by
    obtain ⟨C, hC, hCb⟩ := cylMass_max_asymp_le_eight_fifteenths
    have hs1 : s < 1 := by linarith
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have htend : Tendsto (fun m : ℕ => endpointExponent s - Real.log C / ((m : ℝ) * Real.log 3))
        atTop (𝓝 (endpointExponent s)) := by
      have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hlog3
      simpa using (tendsto_const_nhds (x := endpointExponent s)).sub
        (tendsto_const_nhds.div_atTop ht (a := Real.log C))
    rw [← htend.liminf_eq]
    have hcob : atTop.IsCoboundedUnder (· ≥ ·) (fun m : ℕ => localExponent s m x) := by
      refine isCoboundedUnder_ge_of_le atTop (fun m : ℕ => show localExponent s m x ≤ -Real.log ((1 - s) * s ^ 5) / Real.log 3 by
        by_cases hm0 : m = 0
        · subst hm0; unfold localExponent
          have hpos : 0 < (1 - s) * s ^ 5 := mul_pos h1s (pow_pos hs0 5)
          have hlt1 : (1 - s) * s ^ 5 ≤ 1 := mul_le_one₀ (by linarith) (by positivity) (pow_le_one₀ hs0.le hs1.le)
          simpa using div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hlt1)) hlog3.le
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
          have hfl := cylMass_unit_floor hs0 hs1 m hx
          have hlog := Real.log_le_log (pow_pos (mul_pos h1s (pow_pos hs0 5)) m) hfl
          rw [Real.log_pow] at hlog
          unfold localExponent
          rw [div_le_div_iff₀ (mul_pos hmR hlog3) hlog3]
          nlinarith)
    refine liminf_le_liminf ?_ htend.isBoundedUnder_ge hcob
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hpos : 0 < cylMass s m x :=
      lt_of_lt_of_le (pow_pos (mul_pos h1s (pow_pos hs0 5)) m) (cylMass_unit_floor hs0 hs1 m hx)
    have hlog := Real.log_le_log hpos ((hCb hs0 hs8 m).2 x)
    rw [Real.log_mul hC.ne' (pow_ne_zero m h1s.ne'), Real.log_pow] at hlog
    unfold localExponent endpointExponent
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp [hm'.ne', hlog3.ne']
    nlinarith
  -- Transfer `minEndpoint s ⊆ minEndpoint t` whenever `s ∈ [1/2, 8/15]` and `t ∈ (0, 8/15]`.
  have htransfer (s t : ℝ) (hs12 : 1 / 2 ≤ s) (hs8 : s ≤ 8 / 15)
      (ht0 : 0 < t) (ht8 : t ≤ 8 / 15) :
      minEndpoint s ⊆ minEndpoint t := by
    have ht1 : t < 1 := by linarith
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hlogt_neg : Real.log t < 0 := Real.log_neg ht0 ht1
    intro x hx
    refine ⟨hx.1, le_antisymm ?_ (hlower_ge t ht0 ht8 x hx.1)⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨k, hk0, hkε⟩ : ∃ k : ℕ, 0 < k ∧ -Real.log t / ((k : ℝ) * Real.log 3) < ε := by
      obtain ⟨k, hk⟩ := exists_nat_gt (-Real.log t / (ε * Real.log 3))
      refine ⟨max k 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
      have hk' : -Real.log t / (ε * Real.log 3) < (max k 1 : ℕ) :=
        hk.trans_le (by exact_mod_cast le_max_left k 1)
      have hkpos : (0 : ℝ) < (max k 1 : ℕ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right k 1))
      rw [div_lt_iff₀ (mul_pos hkpos hlog3)]
      have := (div_lt_iff₀ (mul_pos hε hlog3)).mp hk'
      nlinarith
    refine liminf_le_of_frequently_le (Filter.frequently_atTop.mpr fun N => ?_)
      ⟨0, show ∀ᶠ m : ℕ in atTop, 0 ≤ localExponent t m x from Eventually.of_forall fun m => by
        have hm := cylMass_mem_Icc ht0 ht1 m x
        exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hm.1 hm.2)) (mul_nonneg (Nat.cast_nonneg m) hlog3.le)⟩
    obtain ⟨w, hwm, hwp, hwv, hwc⟩ := endpoint_low_excess hs12 hs8 hx k (max N 1)
    have hmN : N ≤ w.length := (le_max_left N 1).trans hwm
    have hm0 : 0 < w.length := lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans hwm)
    refine ⟨w.length, hmN, ?_⟩
    have hmass := wordWeight_le_cylMass ht0 ht1 hwp hwc
    have hpos_rhs : 0 < (1 - t) ^ w.length * t ^ (wordClock w - w.length) := by positivity
    have hlog := Real.log_le_log hpos_rhs hmass
    rw [Real.log_mul (pow_ne_zero _ h1t.ne') (pow_ne_zero _ ht0.ne'), Real.log_pow, Real.log_pow] at hlog
    unfold localExponent endpointExponent
    have hmR : (0 : ℝ) < w.length := by exact_mod_cast hm0
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hterm : -((wordClock w - w.length : ℕ) : ℝ) * Real.log t / ((w.length : ℝ) * Real.log 3) ≤
        -Real.log t / ((k : ℝ) * Real.log 3) := by
      have hneg : 0 ≤ -Real.log t := neg_nonneg.mpr hlogt_neg.le
      rw [div_le_div_iff₀ (mul_pos hmR hlog3) (mul_pos hkR hlog3)]
      have h1 : (k : ℝ) * ((wordClock w - w.length : ℕ) : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hwv
      nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hneg hlog3.le)]
    have hle1 : -Real.log (cylMass t w.length x) / ((w.length : ℝ) * Real.log 3) ≤
        -Real.log (1 - t) / Real.log 3 + -((wordClock w - w.length : ℕ) : ℝ) * Real.log t / ((w.length : ℝ) * Real.log 3) := by
      field_simp [hmR.ne', hlog3.ne']
      nlinarith
    linarith
  ext x
  by_cases hhalf : 1 / 2 ≤ r
  · exact ⟨fun hx => htransfer r (1 / 2) hhalf hr8 (by norm_num) (by norm_num) hx,
           fun hx => htransfer (1 / 2) r le_rfl (by norm_num) hr0 hr8 hx⟩
  · have hrle : r ≤ 1 / 2 := le_of_not_ge hhalf
    constructor
    · intro hx
      refine ⟨hx.1, le_antisymm ?_ (hlower_ge (1 / 2) (by norm_num) (by norm_num) x hx.1)⟩
      apply le_of_forall_pos_le_add
      intro ε hε
      have hfreq : ∃ᶠ m : ℕ in atTop, localExponent r m x < endpointExponent r + ε := by
        have hlt : lowerLocalDim r x < endpointExponent r + ε := by linarith [hx.2]
        have hcob : atTop.IsCoboundedUnder (· ≥ ·) (fun m : ℕ => localExponent r m x) := by
          refine isCoboundedUnder_ge_of_le atTop (fun m : ℕ => show localExponent r m x ≤ -Real.log ((1 - r) * r ^ 5) / Real.log 3 by
            have h1r : 0 < 1 - r := sub_pos.mpr hr1
            by_cases hm0 : m = 0
            · subst hm0; unfold localExponent
              have hpos : 0 < (1 - r) * r ^ 5 := mul_pos h1r (pow_pos hr0 5)
              have hlt1 : (1 - r) * r ^ 5 ≤ 1 := mul_le_one₀ (by linarith) (by positivity) (pow_le_one₀ hr0.le hr1.le)
              simpa using div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hlt1)) hlog3.le
            · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
              have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
              have hfl := cylMass_unit_floor hr0 hr1 m hx.1
              have hlog := Real.log_le_log (pow_pos (mul_pos h1r (pow_pos hr0 5)) m) hfl
              rw [Real.log_pow] at hlog
              unfold localExponent
              rw [div_le_div_iff₀ (mul_pos hmR hlog3) hlog3]
              nlinarith)
        exact frequently_lt_of_liminf_lt hcob hlt
      refine liminf_le_of_frequently_le ((hfreq.and_eventually (eventually_gt_atTop 0)).mono fun m ⟨hmlt, hm0⟩ => ?_)
        ⟨0, show ∀ᶠ m : ℕ in atTop, 0 ≤ localExponent (1 / 2) m x from Eventually.of_forall fun m => by
          have hm := cylMass_mem_Icc (r := 1 / 2) (by norm_num) (by norm_num) m x
          exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hm.1 hm.2)) (mul_nonneg (Nat.cast_nonneg m) hlog3.le)⟩
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hpos1 : 0 < cylMass r m x :=
        lt_of_lt_of_le (pow_pos (mul_pos h1r (pow_pos hr0 5)) m) (cylMass_unit_floor hr0 hr1 m hx.1)
      have hpos2 : 0 < cylMass (1 / 2) m x :=
        lt_of_lt_of_le (pow_pos (mul_pos (by norm_num) (pow_pos (by norm_num) 5)) m)
          (cylMass_unit_floor (by norm_num) (by norm_num) m hx.1)
      have hmono := normCylMass_mono hr0 hrle (by norm_num) m x
      have hlog := Real.log_le_log (div_pos hpos1 (pow_pos h1r m)) hmono
      dsimp only [normCylMass] at hlog
      rw [Real.log_div hpos1.ne' (pow_ne_zero m h1r.ne'),
          Real.log_div hpos2.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
      unfold localExponent endpointExponent at hmlt ⊢
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
      have hdiff : -Real.log (cylMass (1 / 2) m x) / (hmR.ne' |> fun _ => (m : ℝ) * Real.log 3) -
          -Real.log (1 - (1 / 2 : ℝ)) / Real.log 3 ≤
          -Real.log (cylMass r m x) / ((m : ℝ) * Real.log 3) - -Real.log (1 - r) / Real.log 3 := by
        field_simp [hmR.ne', hlog3.ne']
        nlinarith
      linarith
    · exact fun hx => htransfer (1 / 2) r le_rfl (by norm_num) hr0 hr8 hx

/-- **Theorem 2.1(2b) Hausdorff dimension on all `0 < r ≤ 8/15`:** `dimH (minEndpoint r) = 0`. -/
theorem thick_endpoint_dimH_zero_all {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 8 / 15) :
    dimH (minEndpoint r) = 0 := by
  rw [minEndpoint_eq_fair_all hr0 hr8]
  exact thick_endpoint_dimH_zero (r := 1 / 2) le_rfl (by norm_num)

end SubHalfLoci

/-! ## Section 2: Sharp general-`r` child density floor `b(r) = 3 r^3 / (1 + r^2 + r^4)` -/

section GeneralChildFloor

private lemma cylDensity_congr' (r : ℝ) (n : ℕ) {x y : ℤ_[3]}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) : cylDensity r n x = cylDensity r n y := by
  have hc t : clockWords n t x = clockWords n t y := by ext a; simp [wordCompat, h]
  simp [cylDensity, cylMass, countClock, hc]

private lemma cylDensity_reduce' (r : ℝ) (m b : ℕ) :
    cylDensity r m (b : ℤ_[3]) = cylDensity r m ((b % 3 ^ m : ℕ) : ℤ_[3]) :=
  cylDensity_congr' r m (by simp)

private lemma cylDensity_zero_general {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℤ_[3]) :
    cylDensity r 0 x = 2 / 3 := by
  classical
  rw [cylDensity, cylMass_eq_wordProb hr hr']
  have hx : PadicInt.toZModPow 0 x = (wordNum [] : ZMod (3 ^ 0)) := by
    change (_ : ZMod 1) = _
    exact Subsingleton.elim _ _
  simp [wordProb, tupleWeight, wordCompat, hx]

private lemma cylDensity_step_general {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) (x : ℤ_[3]) :
    cylDensity r (n + 1) x = r * cylDensity r (n + 1) (2 * x) + 3 * (1 - r) * splitAt (cylDensity r n) x := by
  have hm := cylMass_stationarity hr hr' n x
  have hsp : splitAt (cylDensity r n) x = 2 / 3 * 3 ^ n * splitAt (cylMass r n) x := by
    unfold splitAt; split_ifs <;> simp [cylDensity]
  rw [hsp]
  unfold cylDensity
  rw [hm, pow_succ]
  ring

private lemma cylDensity_step_nat_general {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n b : ℕ) :
    cylDensity r (n + 1) (b : ℤ_[3]) =
      r * cylDensity r (n + 1) ((2 * b : ℕ) : ℤ_[3]) +
      3 * (1 - r) * (if b % 3 = 2 then cylDensity r n (((2 * b - 1) / 3 : ℕ) : ℤ_[3]) else 0) := by
  classical
  rw [cylDensity_step_general hr hr' n (b : ℤ_[3])]
  push_cast
  congr 2
  unfold splitAt
  split_ifs with h hb hb
  · congr 1
    have he : 2 * b = 1 + 3 * ((2 * b - 1) / 3) := by omega
    have hp : 2 * (b : ℤ_[3]) = 1 + 3 * (((2 * b - 1) / 3 : ℕ) : ℤ_[3]) := by exact_mod_cast he
    have h' := h.choose_spec.symm.trans hp
    simpa only [add_right_inj, mul_right_inj' (by norm_num : (3 : ℤ_[3]) ≠ 0)] using h'
  · have hz := congrArg (PadicInt.toZModPow 1) h.choose_spec
    have he : ((2 * b : ℕ) : ZMod 3) = (↑(1 : ℕ) : ZMod 3) := by
      simpa only [map_mul, map_natCast, map_ofNat, map_add, map_one,
        show (3 : ZMod (3 ^ 1)) = 0 by decide, zero_mul, add_zero, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] using hz
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
    omega
  · exfalso
    apply h
    refine ⟨(((2 * b - 1) / 3 : ℕ) : ℤ_[3]), ?_⟩
    exact_mod_cast (show 2 * b = 1 + 3 * ((2 * b - 1) / 3) by omega)
  · rfl

/-- Exact depth-1 and depth-2 cylinder densities for every geometric parameter `0 < r < 1`. -/
lemma cylDensity_row12_general {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (cylDensity r 1 0 = 0 ∧ cylDensity r 1 1 = 2 * r / (1 + r) ∧ cylDensity r 1 2 = 2 / (1 + r)) ∧
    (cylDensity r 2 0 = 0 ∧ cylDensity r 2 3 = 0 ∧ cylDensity r 2 6 = 0 ∧
     cylDensity r 2 1 = 6 * r ^ 2 / ((1 + r) * (1 + r ^ 2 + r ^ 4)) ∧
     cylDensity r 2 2 = 6 * r / ((1 + r) * (1 + r ^ 2 + r ^ 4)) ∧
     cylDensity r 2 4 = 6 * r * (1 + r ^ 5) / ((1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4)) ∧
     cylDensity r 2 5 = 6 * r ^ 3 / ((1 + r) * (1 + r ^ 2 + r ^ 4)) ∧
     cylDensity r 2 7 = 6 * r ^ 4 / ((1 + r) * (1 + r ^ 2 + r ^ 4)) ∧
     cylDensity r 2 8 = 6 * (1 + r ^ 5) / ((1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4))) := by
  have h1r : (1 : ℝ) - r ≠ 0 := (sub_pos.mpr hr').ne'
  have h1pr : (1 : ℝ) + r ≠ 0 := by positivity
  have h1r24 : (1 : ℝ) + r ^ 2 + r ^ 4 ≠ 0 := by positivity
  have h1mr6 : (1 : ℝ) - r ^ 6 ≠ 0 := by
    have : r ^ 6 < 1 := pow_lt_one₀ hr.le hr' (by decide)
    linarith
  have eqn (m b : ℕ) := (cylDensity_step_nat_general hr hr' m b).trans (by
    rw [cylDensity_reduce' r (m + 1) (2 * b), cylDensity_reduce' r m ((2 * b - 1) / 3)])
  have e00 := eqn 0 0; have e01 := eqn 0 1; have e02 := eqn 0 2
  have e10 := eqn 1 0; have e11 := eqn 1 1; have e12 := eqn 1 2
  have e13 := eqn 1 3; have e14 := eqn 1 4; have e15 := eqn 1 5
  have e16 := eqn 1 6; have e17 := eqn 1 7; have e18 := eqn 1 8
  norm_num [cylDensity_zero_general hr hr'] at e00 e01 e02 e10 e11 e12 e13 e14 e15 e16 e17 e18
  have h0 : cylDensity r 1 0 = 0 := by
    have : (1 - r) * cylDensity r 1 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h1r
  have h2 : cylDensity r 1 2 = 2 / (1 + r) := by
    have hsub : (1 - r ^ 2) * cylDensity r 1 2 = 2 * (1 - r) := by nlinarith
    have hfac : (1 - r) * ((1 + r) * cylDensity r 1 2 - 2) = 0 := by linarith
    have hzero := (mul_eq_zero.mp hfac).resolve_left h1r
    field_simp [h1pr]; linarith
  have h1 : cylDensity r 1 1 = 2 * r / (1 + r) := by
    rw [e01, h2]; ring
  have h20 : cylDensity r 2 0 = 0 := by
    have : (1 - r) * cylDensity r 2 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h1r
  have h23 : cylDensity r 2 3 = 0 := by
    have : (1 - r ^ 2) * cylDensity r 2 3 = 0 := by nlinarith
    have hne : 1 - r ^ 2 ≠ 0 := by
      have : r ^ 2 < 1 := pow_lt_one₀ hr.le hr' (by decide)
      linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  have h26 : cylDensity r 2 6 = 0 := by rw [e16, h23, mul_zero]
  -- Eliminate around the 6-cycle `1 → 2 → 4 → 8 → 7 → 5 → 1` modulo 9.
  rw [h0] at e15; rw [h1] at e12; rw [h2] at e18
  have h28 : cylDensity r 2 8 = 6 * (1 + r ^ 5) / ((1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4)) := by
    have hcomb : (1 - r ^ 6) * cylDensity r 2 8 =
        3 * (1 - r) * (2 / (1 + r) + r ^ 5 * (2 / (1 + r)) + r ^ 2 * (2 * r / (1 + r)) -
          r ^ 2 * (2 * r / (1 + r))) := by
      -- Unroll `e18 → e17 → e15 → e11 → e12 → e14 → e18` directly!
      have hc : cylDensity r 2 8 =
          r ^ 6 * cylDensity r 2 8 +
          3 * (1 - r) * (2 / (1 + r)) +
          r ^ 2 * (3 * (1 - r) * (2 * r / (1 + r))) * 0 +
          r ^ 3 * 0 + r ^ 4 * (3 * (1 - r) * (2 / (1 + r))) * 0 +
          r ^ 5 * (3 * (1 - r) * (2 / (1 + r))) := by
        -- Let's substitute step by step:
        calc cylDensity r 2 8
            = r * cylDensity r 2 7 + 3 * (1 - r) * (2 / (1 + r)) := e18
          _ = r * (r * cylDensity r 2 5) + 3 * (1 - r) * (2 / (1 + r)) := by rw [e17]
          _ = r * (r * (r * cylDensity r 2 1 + 3 * (1 - r) * 0)) + 3 * (1 - r) * (2 / (1 + r)) := by rw [e15]
          _ = r ^ 3 * (r * cylDensity r 2 2) + 3 * (1 - r) * (2 / (1 + r)) := by rw [e11]; ring
          _ = r ^ 4 * (r * cylDensity r 2 4 + 3 * (1 - r) * (2 * r / (1 + r))) + 3 * (1 - r) * (2 / (1 + r)) := by rw [e12]; ring
          _ = r ^ 5 * (r * cylDensity r 2 8) + r ^ 4 * (3 * (1 - r) * (2 * r / (1 + r))) + 3 * (1 - r) * (2 / (1 + r)) := by rw [e14]; ring
          _ = r ^ 6 * cylDensity r 2 8 + 3 * (1 - r) * (2 / (1 + r)) +
              r ^ 2 * (3 * (1 - r) * (2 * r / (1 + r))) * 0 + r ^ 3 * 0 +
              r ^ 4 * (3 * (1 - r) * (2 / (1 + r))) * 0 +
              r ^ 5 * (3 * (1 - r) * (2 / (1 + r))) := by ring
      linarith
    have hfac : (1 - r ^ 6) = (1 - r) * (1 + r) * (1 + r ^ 2 + r ^ 4) := by ring
    have heq : (1 - r ^ 6) * cylDensity r 2 8 = 6 * (1 - r) * (1 + r ^ 5) / (1 + r) := by
      calc (1 - r ^ 6) * cylDensity r 2 8
          = 3 * (1 - r) * (2 / (1 + r) + r ^ 5 * (2 / (1 + r)) +
              r ^ 2 * (2 * r / (1 + r)) - r ^ 2 * (2 * r / (1 + r))) := hcomb
        _ = 6 * (1 - r) * (1 + r ^ 5) / (1 + r) := by field_simp [h1pr]; ring
    rw [hfac] at heq
    have hstep : (1 + r) * (1 + r ^ 2 + r ^ 4) * cylDensity r 2 8 = 6 * (1 + r ^ 5) / (1 + r) := by
      apply mul_left_cancel₀ h1r
      calc (1 - r) * ((1 + r) * (1 + r ^ 2 + r ^ 4) * cylDensity r 2 8)
          = (1 - r) * (1 + r) * (1 + r ^ 2 + r ^ 4) * cylDensity r 2 8 := by ring
        _ = 6 * (1 - r) * (1 + r ^ 5) / (1 + r) := heq
        _ = (1 - r) * (6 * (1 + r ^ 5) / (1 + r)) := by ring
    field_simp [h1pr, h1r24] at hstep ⊢
    nlinarith
  have h24 : cylDensity r 2 4 = 6 * r * (1 + r ^ 5) / ((1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4)) := by
    rw [e14, h28]; ring
  have h22 : cylDensity r 2 2 = 6 * r / ((1 + r) * (1 + r ^ 2 + r ^ 4)) := by
    rw [e12, h24]; field_simp [h1pr, h1r24]; ring
  have h21 : cylDensity r 2 1 = 6 * r ^ 2 / ((1 + r) * (1 + r ^ 2 + r ^ 4)) := by
    rw [e11, h22]; ring
  have h25 : cylDensity r 2 5 = 6 * r ^ 3 / ((1 + r) * (1 + r ^ 2 + r ^ 4)) := by
    rw [e15, h21]; ring
  have h27 : cylDensity r 2 7 = 6 * r ^ 4 / ((1 + r) * (1 + r ^ 2 + r ^ 4)) := by
    rw [e17, h25]; ring
  exact ⟨⟨h0, h1, h2⟩, ⟨h20, h23, h26, h21, h22, h24, h25, h27, h28⟩⟩

/-- **Sharp general-`r` child density floor:** For every `0 < r < 1`, every positive depth `m ≥ 1`,
    and every `x : ℤ_[3]`, `b(r) * cylDensity r m x ≤ cylDensity r (m + 1) x` where
    `b(r) = 3 r^3 / (1 + r^2 + r^4)`. -/
theorem cylDensity_child_ge_general {r : ℝ} (hr : 0 < r) (hr' : r < 1) {m : ℕ} (hm : 0 < m)
    (x : ℤ_[3]) :
    (3 * r ^ 3 / (1 + r ^ 2 + r ^ 4)) * cylDensity r m x ≤ cylDensity r (m + 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction m generalizing x with
  | zero =>
    obtain ⟨⟨h10, h11, h12⟩, ⟨h20, h23, h26, h21, h22, h24, h25, h27, h28⟩⟩ :=
      cylDensity_row12_general hr hr'
    let n := (PadicInt.toZModPow 2 x).val
    have hn : n < 9 := (PadicInt.toZModPow 2 x).val_lt
    have hx : PadicInt.toZModPow 2 (n : ℤ_[3]) = PadicInt.toZModPow 2 x := by simp [n]
    have hy : PadicInt.toZModPow 1 (n : ℤ_[3]) = PadicInt.toZModPow 1 x := by
      rw [← PadicInt.cast_toZModPow 1 2 (by decide), hx, PadicInt.cast_toZModPow _ _ (by decide)]
    rw [← cylDensity_congr' r 2 hx, ← cylDensity_congr' r 1 hy, cylDensity_reduce' r 1 n]
    have h1pr : 0 < 1 + r := by positivity
    have h1r24 : 0 < 1 + r ^ 2 + r ^ 4 := by positivity
    have h1mr : 0 < 1 - r := sub_pos.mpr hr'
    have hpoly : r ^ 3 * (1 + r) ≤ 1 + r ^ 5 := by
      have : (1 + r ^ 5) - r ^ 3 * (1 + r) = (1 - r) * (1 + r + r ^ 2 - r ^ 4) := by ring
      have hr4 : r ^ 4 < 1 := pow_lt_one₀ hr.le hr' (by decide)
      nlinarith
    have hr3_le_r : r ^ 3 ≤ r := by
      have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr'.le
      nlinarith
    interval_cases n
    · norm_num [h10, h20]
    · norm_num [h11, h21]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 6 * r ^ 2 * ((1 + r ^ 2 + r ^ 4) * (1 + r)) - 3 * r ^ 3 * (2 * r) * ((1 + r) * (1 + r ^ 2 + r ^ 4)) =
          6 * r * (1 + r) * (1 + r ^ 2 + r ^ 4) * (r - r ^ 3) := by ring
      nlinarith [mul_nonneg (show 0 ≤ 6 * r * (1 + r) * (1 + r ^ 2 + r ^ 4) by positivity) (sub_nonneg.mpr hr3_le_r)]
    · norm_num [h12, h22]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 6 * r * ((1 + r ^ 2 + r ^ 4) * (1 + r)) - 3 * r ^ 3 * 2 * ((1 + r) * (1 + r ^ 2 + r ^ 4)) =
          6 * (1 + r) * (1 + r ^ 2 + r ^ 4) * (r - r ^ 3) := by ring
      nlinarith [mul_nonneg (show 0 ≤ 6 * (1 + r) * (1 + r ^ 2 + r ^ 4) by positivity) (sub_nonneg.mpr hr3_le_r)]
    · norm_num [h10, h23]
    · norm_num [h11, h24]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 6 * r * (1 + r ^ 5) * ((1 + r ^ 2 + r ^ 4) * (1 + r)) - 3 * r ^ 3 * (2 * r) * ((1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4)) =
          6 * r * (1 + r) * (1 + r ^ 2 + r ^ 4) * ((1 + r ^ 5) - r ^ 3 * (1 + r)) := by ring
      nlinarith [mul_nonneg (show 0 ≤ 6 * r * (1 + r) * (1 + r ^ 2 + r ^ 4) by positivity) (sub_nonneg.mpr hpoly)]
    · norm_num [h12, h25]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf; exact le_rfl
    · norm_num [h10, h26]
    · norm_num [h11, h27]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf; exact le_rfl
    · norm_num [h12, h28]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 6 * (1 + r ^ 5) * ((1 + r ^ 2 + r ^ 4) * (1 + r)) - 3 * r ^ 3 * 2 * ((1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4)) =
          6 * (1 + r) * (1 + r ^ 2 + r ^ 4) * ((1 + r ^ 5) - r ^ 3 * (1 + r)) := by ring
      nlinarith [mul_nonneg (show 0 ≤ 6 * (1 + r) * (1 + r ^ 2 + r ^ 4) by positivity) (sub_nonneg.mpr hpoly)]
  | succ m ih =>
    -- Induction step: iterate the stationarity recurrence `N` times and pass to the limit `N → ∞`!
    set b := 3 * r ^ 3 / (1 + r ^ 2 + r ^ 4)
    have hb_nn : 0 ≤ b := by positivity
    have h1mr : 0 ≤ 1 - r := (sub_pos.mpr hr').le
    have hsplit_le (y : ℤ_[3]) :
        b * splitAt (cylDensity r (m + 1)) y ≤ splitAt (cylDensity r (m + 2)) y := by
      unfold splitAt
      split_ifs with h
      · exact ih h.choose
      · simp
    have hstep (y : ℤ_[3]) :
        b * cylDensity r (m + 2) y - cylDensity r (m + 3) y ≤
          r * (b * cylDensity r (m + 2) (2 * y) - cylDensity r (m + 3) (2 * y)) := by
      have h1 := cylDensity_step_general hr hr' (m + 1) y
      have h2 := cylDensity_step_general hr hr' (m + 2) y
      have hsp := hsplit_le y
      nlinarith
    have hiter : ∀ k : ℕ, ∀ y : ℤ_[3],
        b * cylDensity r (m + 2) y - cylDensity r (m + 3) y ≤
          r ^ k * (b * cylDensity r (m + 2) ((2 : ℤ_[3]) ^ k * y) -
            cylDensity r (m + 3) ((2 : ℤ_[3]) ^ k * y)) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ihk =>
        intro y
        calc b * cylDensity r (m + 2) y - cylDensity r (m + 3) y
            ≤ r * (b * cylDensity r (m + 2) (2 * y) - cylDensity r (m + 3) (2 * y)) := hstep y
          _ ≤ r * (r ^ k * (b * cylDensity r (m + 2) ((2 : ℤ_[3]) ^ k * (2 * y)) -
              cylDensity r (m + 3) ((2 : ℤ_[3]) ^ k * (2 * y)))) :=
              mul_le_mul_of_nonneg_left (ihk (2 * y)) hr.le
          _ = r ^ (k + 1) * (b * cylDensity r (m + 2) ((2 : ℤ_[3]) ^ (k + 1) * y) -
              cylDensity r (m + 3) ((2 : ℤ_[3]) ^ (k + 1) * y)) := by
              rw [pow_succ, pow_succ]; ring_nf
    have hle_const (k : ℕ) :
        b * cylDensity r (m + 2) x - cylDensity r (m + 3) x ≤ r ^ k * (b * (2 / 3 * 3 ^ (m + 2))) := by
      have hbound : b * cylDensity r (m + 2) ((2 : ℤ_[3]) ^ k * x) -
          cylDensity r (m + 3) ((2 : ℤ_[3]) ^ k * x) ≤ b * (2 / 3 * 3 ^ (m + 2)) := by
        have h1 : cylDensity r (m + 2) ((2 : ℤ_[3]) ^ k * x) ≤ 2 / 3 * 3 ^ (m + 2) :=
          mul_le_of_le_one_right (by positivity) (cylMass_mem_Icc hr hr' _ _).2
        have h2 : 0 ≤ cylDensity r (m + 3) ((2 : ℤ_[3]) ^ k * x) :=
          mul_nonneg (by positivity) (cylMass_mem_Icc hr hr' _ _).1
        nlinarith
      exact (hiter k x).trans (mul_le_mul_of_nonneg_left hbound (pow_nonneg hr.le k))
    have htend : Tendsto (fun k : ℕ => r ^ k * (b * (2 / 3 * 3 ^ (m + 2)))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const _
    have hnonpos : b * cylDensity r (m + 2) x - cylDensity r (m + 3) x ≤ 0 :=
      ge_of_tendsto' htend hle_const
    linarith

/-- Equality in the general-`r` child density floor is attained at depth 1 and residue `7 mod 9`. -/
theorem cylDensity_child_floor_attained_general {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    cylDensity r 2 7 = (3 * r ^ 3 / (1 + r ^ 2 + r ^ 4)) * cylDensity r 1 7 := by
  obtain ⟨⟨_, h11, _⟩, ⟨_, _, _, _, _, _, _, h27, _⟩⟩ := cylDensity_row12_general hr hr'
  have h17 : cylDensity r 1 7 = cylDensity r 1 1 := by
    have := cylDensity_reduce' r 1 7
    norm_num at this
    exact this
  rw [h17, h11, h27]
  have h1 : (1 : ℝ) + r ≠ 0 := by positivity
  have h2 : (1 : ℝ) + r ^ 2 + r ^ 4 ≠ 0 := by positivity
  field_simp [h1, h2]; ring

end GeneralChildFloor

/-! ## Section 3: Proposition 4.3 (`prop:pzero`) — Endpoint growth rate `p(2/3) = 0` equivalence -/

section EndpointGrowthRate

/-- Exact maximum normalized cylinder mass `P_m(r) = max_x M_r(m, x) / (1 - r)^m`. -/
def peakNorm (r : ℝ) (m : ℕ) : ℝ :=
  Finset.sup' (Finset.univ : Finset (ZMod (3 ^ m)))
    ⟨0, Finset.mem_univ 0⟩
    (fun u => normCylMass r m (u.val : ℤ_[3]))

lemma normCylMass_le_peakNorm (r : ℝ) (m : ℕ) (x : ℤ_[3]) :
    normCylMass r m x ≤ peakNorm r m := by
  let u : ZMod (3 ^ m) := PadicInt.toZModPow m x
  have heq : normCylMass r m x = normCylMass r m (u.val : ℤ_[3]) :=
    normCylMass_congr r m (by simp [u])
  rw [heq]
  exact Finset.le_sup' (f := fun u : ZMod (3 ^ m) => normCylMass r m (u.val : ℤ_[3])) (Finset.mem_univ u)

lemma one_le_peakNorm {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    1 ≤ peakNorm r m := by
  have h1 : (1 - r) ^ m ≤ cylMass r m (-1) := by
    have h0 := orbit_cylMass_lower hr hr' (w := []) (by simp [Positive]) m
    simpa [applySyracuseSim, wordClock] using h0
  have hs : 0 < (1 - r) ^ m := pow_pos (sub_pos.mpr hr') m
  exact ((one_le_div hs).mpr h1).trans (normCylMass_le_peakNorm r m (-1))

lemma peakNorm_le_inv_pow {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    peakNorm r m ≤ ((1 - r) ^ m)⁻¹ := by
  refine Finset.sup'_le _ _ fun u _ => ?_
  unfold normCylMass
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (cylMass_mem_Icc hr hr' m _).2

lemma peakNorm_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) (m : ℕ) :
    peakNorm r₁ m ≤ peakNorm r₂ m := by
  refine Finset.sup'_le _ _ fun u _ => ?_
  exact (normCylMass_mono hr₁ h12 hr₂ m (u.val : ℤ_[3])).trans (normCylMass_le_peakNorm r₂ m _)

/-- Submultiplicativity `P_{m + n}(r) ≤ P_m(r) * P_n(r)`. -/
theorem peakNorm_submul {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m n : ℕ) :
    peakNorm r (m + n) ≤ peakNorm r m * peakNorm r n := by
  classical
  have hs : 0 < 1 - r := sub_pos.mpr hr'
  refine Finset.sup'_le _ _ fun u _ => ?_
  set x : ℤ_[3] := (u.val : ℤ_[3])
  unfold normCylMass
  rw [div_le_iff₀ (pow_pos hs (m + n))]
  rw [cylMass_eq_wordProb hr hr' (m + n) x]
  -- Split `(Fin (m + n) → ℕ) ≃ (Fin m → ℕ) × (Fin n → ℕ)` via `Fin.append`!
  let e : (Fin m → ℕ) × (Fin n → ℕ) ≃ (Fin (m + n) → ℕ) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun c => (fun i => c (Fin.castAdd n i), fun j => c (Fin.natAdd m j))
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp)
      right_inv := fun c => funext fun k => by
        refine Fin.addCases (fun i => by simp) (fun j => by simp) k }
  have hwt_append (a : Fin m → ℕ) (b : Fin n → ℕ) :
      tupleWeight r (Fin.append a b) = tupleWeight r a * tupleWeight r b := by
    unfold tupleWeight
    rw [Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => by simp
  have hofFn_append (a : Fin m → ℕ) (b : Fin n → ℕ) :
      List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi1' : i < m + n := by simpa using hi1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · have heq : (⟨i, hi1'⟩ : Fin (m + n)) = Fin.castAdd n ⟨i, h⟩ := by ext; rfl
      rw [heq, Fin.append_left]
    · have hj : i - m < n := by omega
      have heq : (⟨i, hi1'⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, hj⟩ := by
        ext; dsimp [Fin.natAdd]; omega
      rw [heq, Fin.append_right]
  have hinner (a : Fin m → ℕ) :
      (∑' b : Fin n → ℕ, if wordCompat (m + n) (List.ofFn (Fin.append a b)) x
        then tupleWeight r (Fin.append a b) else 0) ≤
      (if wordCompat m (List.ofFn a) x then tupleWeight r a else 0) * ((1 - r) ^ n * peakNorm r n) := by
    by_cases ha : wordCompat m (List.ofFn a) x
    · rw [if_pos ha]
      have ha' : wordCompat (List.ofFn a).length (List.ofFn a) x := by simpa only [List.length_ofFn] using ha
      obtain ⟨y, hy⟩ := (wordCompat_iff_exists _ _).mp ha'
      have hcompat (b : Fin n → ℕ) :
          wordCompat (m + n) (List.ofFn (Fin.append a b)) x ↔ wordCompat n (List.ofFn b) y := by
        rw [hofFn_append, hy]
        simpa only [List.length_ofFn] using wordCompat_append_at (List.ofFn a) (List.ofFn b) y
      have hsum_eq : (∑' b : Fin n → ℕ, if wordCompat (m + n) (List.ofFn (Fin.append a b)) x
          then tupleWeight r (Fin.append a b) else 0) =
          tupleWeight r a * cylMass r n y := by
        rw [cylMass_eq_wordProb hr hr' n y, wordProb, ← tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [hcompat b, hwt_append]
        split_ifs <;> ring
      rw [hsum_eq]
      have hy_ub : cylMass r n y ≤ (1 - r) ^ n * peakNorm r n := by
        have := normCylMass_le_peakNorm r n y
        unfold normCylMass at this
        rwa [div_le_iff₀ (pow_pos hs n), mul_comm] at this
      exact mul_le_mul_of_nonneg_left hy_ub (tupleWeight_nonneg hr hr' a)
    · rw [if_neg ha, zero_mul]
      have hnone (b : Fin n → ℕ) : ¬ wordCompat (m + n) (List.ofFn (Fin.append a b)) x := by
        intro hc
        rw [hofFn_append] at hc
        have hc' : wordCompat (List.ofFn a ++ List.ofFn b).length (List.ofFn a ++ List.ofFn b) x := by
          simpa [List.length_ofFn] using hc
        obtain ⟨z, hz⟩ := (wordCompat_iff_exists _ _).mp hc'
        apply ha
        have ha' : wordCompat (List.ofFn a).length (List.ofFn a) x := by
          rw [wordCompat_iff_exists]
          exact ⟨applySyracuseSim (List.ofFn b) z, by simpa [applySyracuseSim, List.foldr_append] using hz⟩
        simpa only [List.length_ofFn] using ha'
      have h0 : ∀ b : Fin n → ℕ, (if wordCompat (m + n) (List.ofFn (Fin.append a b)) x
          then tupleWeight r (Fin.append a b) else 0) = 0 := fun b => if_neg (hnone b)
      simp only [h0, tsum_zero, le_rfl]
  -- Sum over `a` using `e.tsum_eq` and `Summable.tsum_prod`.
  have hsum_full : Summable (fun p : (Fin m → ℕ) × (Fin n → ℕ) =>
      if wordCompat (m + n) (List.ofFn (e p)) x then tupleWeight r (e p) else 0) := by
    have h1 : Summable (fun c : Fin (m + n) → ℕ =>
        if wordCompat (m + n) (List.ofFn c) x then tupleWeight r c else 0) :=
      Summable.of_nonneg_of_le
        (fun c => by split_ifs; exact tupleWeight_nonneg hr hr' c; exact le_rfl)
        (fun c => by split_ifs; exact le_rfl; exact tupleWeight_nonneg hr hr' c)
        (tupleWeight_sum hr hr' (m + n)).summable
    exact (e.summable_iff).mpr h1
  have hsum_a : Summable (fun a : Fin m → ℕ =>
      (if wordCompat m (List.ofFn a) x then tupleWeight r a else 0) * ((1 - r) ^ n * peakNorm r n)) := by
    have h1 : Summable (fun a : Fin m → ℕ =>
        if wordCompat m (List.ofFn a) x then tupleWeight r a else 0) :=
      Summable.of_nonneg_of_le
        (fun a => by split_ifs; exact tupleWeight_nonneg hr hr' a; exact le_rfl)
        (fun a => by split_ifs; exact le_rfl; exact tupleWeight_nonneg hr hr' a)
        (tupleWeight_sum hr hr' m).summable
    exact h1.mul_right _
  calc wordProb r (m + n) (fun c => wordCompat (m + n) (List.ofFn c) x)
      = ∑' p : (Fin m → ℕ) × (Fin n → ℕ),
          if wordCompat (m + n) (List.ofFn (e p)) x then tupleWeight r (e p) else 0 := (e.tsum_eq _).symm
    _ = ∑' a : Fin m → ℕ, ∑' b : Fin n → ℕ,
          if wordCompat (m + n) (List.ofFn (Fin.append a b)) x then tupleWeight r (Fin.append a b) else 0 :=
        hsum_full.tsum_prod
    _ ≤ ∑' a : Fin m → ℕ,
          (if wordCompat m (List.ofFn a) x then tupleWeight r a else 0) * ((1 - r) ^ n * peakNorm r n) :=
        Summable.tsum_le_tsum hinner
          (Summable.of_nonneg_of_le
            (fun a => tsum_nonneg fun b => by split_ifs; exact tupleWeight_nonneg hr hr' _; exact le_rfl)
            hinner hsum_a)
          hsum_a
    _ = cylMass r m x * ((1 - r) ^ n * peakNorm r n) := by
        rw [tsum_mul_right, cylMass_eq_wordProb hr hr' m x]; rfl
    _ ≤ (peakNorm r m * (1 - r) ^ m) * ((1 - r) ^ n * peakNorm r n) := by
        have hm_ub : cylMass r m x ≤ peakNorm r m * (1 - r) ^ m := by
          have := normCylMass_le_peakNorm r m x
          unfold normCylMass at this
          rwa [div_le_iff₀ (pow_pos hs m)] at this
        exact mul_le_mul_of_nonneg_right hm_ub (mul_nonneg (pow_nonneg hs.le n) (zero_le_one.trans (one_le_peakNorm hr hr' n)))
    _ = peakNorm r m * peakNorm r n * (1 - r) ^ (m + n) := by rw [pow_add]; ring

/-- Subadditive log-peak sequence `m ↦ log P_m(r)`. -/
def logPeakSubadditive {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Subadditive (fun m => Real.log (peakNorm r m)) := by
  intro m n
  have h1 := one_le_peakNorm hr hr' m
  have h2 := one_le_peakNorm hr hr' n
  have h12 := one_le_peakNorm hr hr' (m + n)
  calc Real.log (peakNorm r (m + n))
      ≤ Real.log (peakNorm r m * peakNorm r n) :=
        Real.log_le_log (zero_lt_one.trans_le h12) (peakNorm_submul hr hr' m n)
    _ = Real.log (peakNorm r m) + Real.log (peakNorm r n) :=
        Real.log_mul (zero_lt_one.trans_le h1).ne' (zero_lt_one.trans_le h2).ne'

/-- Endpoint peak growth rate `p(r) = lim_{m → ∞} (log P_m(r)) / m`. -/
def peakGrowthRate (r : ℝ) : ℝ :=
  if h : 0 < r ∧ r < 1 then (logPeakSubadditive h.1 h.2).lim else 0

lemma tendsto_peakGrowthRate {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun m : ℕ => Real.log (peakNorm r m) / (m : ℝ)) atTop (𝓝 (peakGrowthRate r)) := by
  have hbdd : BddBelow (range fun n : ℕ => Real.log (peakNorm r n) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (one_le_peakNorm hr hr' n)) (Nat.cast_nonneg n)
  simpa [peakGrowthRate, hr, hr'] using (logPeakSubadditive hr hr').tendsto_lim hbdd

lemma peakGrowthRate_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 0 ≤ peakGrowthRate r :=
  ge_of_tendsto' (tendsto_peakGrowthRate hr hr') fun m =>
    div_nonneg (Real.log_nonneg (one_le_peakNorm hr hr' m)) (Nat.cast_nonneg m)

lemma peakGrowthRate_le_neg_log {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    peakGrowthRate r ≤ -Real.log (1 - r) := by
  have hs : 0 < 1 - r := sub_pos.mpr hr'
  refine le_of_tendsto (tendsto_peakGrowthRate hr hr') ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : Real.log (peakNorm r m) ≤ (m : ℝ) * (-Real.log (1 - r)) := by
    calc Real.log (peakNorm r m)
        ≤ Real.log (((1 - r) ^ m)⁻¹) :=
          Real.log_le_log (zero_lt_one.trans_le (one_le_peakNorm hr hr' m)) (peakNorm_le_inv_pow hr hr' m)
      _ = (m : ℝ) * (-Real.log (1 - r)) := by rw [Real.log_inv, Real.log_pow]; ring
  exact (div_le_iff₀ hmR).mpr (by linarith)

lemma peakGrowthRate_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    peakGrowthRate r₁ ≤ peakGrowthRate r₂ := by
  refine le_of_tendsto_of_tendsto (tendsto_peakGrowthRate hr₁ (h12.trans_lt hr₂))
    (tendsto_peakGrowthRate (hr₁.trans_le h12) hr₂) (Eventually.of_forall fun m => ?_)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (one_le_peakNorm hr₁ (h12.trans_lt hr₂) m))
      (peakNorm_mono hr₁ h12 hr₂ m))
    (Nat.cast_nonneg m)

/-- Log-convexity of `u ↦ log P_m(e^u)` on `u < 0` via Hölder's inequality for nonnegative series. -/
lemma log_peakNorm_exp_convex (m : ℕ) :
    ConvexOn ℝ (Iio (0 : ℝ)) (fun u => Real.log (peakNorm (Real.exp u) m)) := by
  refine ⟨convex_Iio 0, fun u hu v hv a b ha hb hab => ?_⟩
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hev : 0 < Real.exp v := Real.exp_pos v
  have heu1 : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
  have hev1 : Real.exp v < 1 := Real.exp_lt_one_iff.mpr hv
  have hcomb : a * u + b * v < 0 := by
    have : a * u + b * v < a * 0 + b * 0 := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hv
      · nlinarith [mul_lt_mul_of_pos_left (show u < 0 from hu) ha',
                   mul_le_mul_of_nonneg_left (show v ≤ 0 from hv.le) hb]
    linarith
  have hec : 0 < Real.exp (a * u + b * v) := Real.exp_pos _
  have hec1 : Real.exp (a * u + b * v) < 1 := Real.exp_lt_one_iff.mpr hcomb
  -- Suffices to show `peakNorm (exp (a*u + b*v)) m ≤ (peakNorm (exp u) m)^a * (peakNorm (exp v) m)^b`.
  have hmain : peakNorm (Real.exp (a * u + b * v)) m ≤
      (peakNorm (Real.exp u) m) ^ a * (peakNorm (Real.exp v) m) ^ b := by
    refine Finset.sup'_le _ _ fun w _ => ?_
    set x : ℤ_[3] := (w.val : ℤ_[3])
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using normCylMass_le_peakNorm (Real.exp v) m x
    rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using normCylMass_le_peakNorm (Real.exp u) m x
    -- Apply Hölder's inequality with exponents `p = 1/a`, `q = 1/b` to `∑ c_t e^{(a u + b v)(t - m)}`.
    rw [normCylMass_eq_tsum hec1 m x]
    have hsu := normCylMass_summable heu heu1 m x
    have hsv := normCylMass_summable hev hev1 m x
    have hsc := normCylMass_summable hec hec1 m x
    -- Prove for every finite partial sum `s : Finset ℕ` via `Real.inner_le_Lp_mul_Lq`, then pass to `tsum`!
    have hfin (s : Finset ℕ) :
        ∑ t ∈ s, (countClock m t x : ℝ) * (Real.exp (a * u + b * v)) ^ (t - m) ≤
          (normCylMass (Real.exp u) m x) ^ a * (normCylMass (Real.exp v) m x) ^ b := by
      have hpq : (1 / a).HolderConjugate (1 / b) := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div ha').mpr (by linarith), ?_⟩
        field_simp [ha'.ne', hb'.ne']; linarith
      let f (t : ℕ) : ℝ := ((countClock m t x : ℝ) * (Real.exp u) ^ (t - m)) ^ a
      let g (t : ℕ) : ℝ := ((countClock m t x : ℝ) * (Real.exp v) ^ (t - m)) ^ b
      have hfg (t : ℕ) : (countClock m t x : ℝ) * (Real.exp (a * u + b * v)) ^ (t - m) = f t * g t := by
        dsimp [f, g]
        have hc_nn : (0 : ℝ) ≤ countClock m t x := Nat.cast_nonneg _
        rw [Real.mul_rpow hc_nn (pow_nonneg heu.le _), Real.mul_rpow hc_nn (pow_nonneg hev.le _),
            mul_mul_mul_comm]
        congr 1
        · by_cases hc0 : (countClock m t x : ℝ) = 0
          · rw [hc0, Real.zero_rpow ha'.ne', Real.zero_rpow hb'.ne', mul_zero]
          · rw [← Real.rpow_add (lt_of_le_of_ne hc_nn (Ne.symm hc0)), hab, Real.rpow_one]
        · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
              ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          congr 1; ring
      have hholder := Real.inner_le_Lp_mul_Lq s f g hpq
      have hfp (t : ℕ) : |f t| ^ (1 / a) = (countClock m t x : ℝ) * (Real.exp u) ^ (t - m) := by
        have hnn : 0 ≤ (countClock m t x : ℝ) * (Real.exp u) ^ (t - m) := by positivity
        rw [abs_of_nonneg (Real.rpow_nonneg hnn a), ← Real.rpow_mul hnn,
            mul_one_div_cancel ha'.ne', Real.rpow_one]
      have hgq (t : ℕ) : |g t| ^ (1 / b) = (countClock m t x : ℝ) * (Real.exp v) ^ (t - m) := by
        have hnn : 0 ≤ (countClock m t x : ℝ) * (Real.exp v) ^ (t - m) := by positivity
        rw [abs_of_nonneg (Real.rpow_nonneg hnn b), ← Real.rpow_mul hnn,
            mul_one_div_cancel hb'.ne', Real.rpow_one]
      simp_rw [← hfg, hfp, hgq] at hholder
      rw [one_div_one_div, one_div_one_div] at hholder
      have hs1 : ∑ t ∈ s, (countClock m t x : ℝ) * (Real.exp u) ^ (t - m) ≤ normCylMass (Real.exp u) m x := by
        rw [normCylMass_eq_tsum heu1]
        exact hsu.sum_le_tsum s fun t _ => by positivity
      have hs2 : ∑ t ∈ s, (countClock m t x : ℝ) * (Real.exp v) ^ (t - m) ≤ normCylMass (Real.exp v) m x := by
        rw [normCylMass_eq_tsum hev1]
        exact hsv.sum_le_tsum s fun t _ => by positivity
      exact hholder.trans (mul_le_mul
        (Real.rpow_le_rpow (Finset.sum_nonneg fun t _ => by positivity) hs1 ha)
        (Real.rpow_le_rpow (Finset.sum_nonneg fun t _ => by positivity) hs2 hb)
        (Real.rpow_nonneg (Finset.sum_nonneg fun t _ => by positivity) b)
        (Real.rpow_nonneg (normCylMass_nonneg heu heu1 m x) a))
    have htsum_le : ∑' t : ℕ, (countClock m t x : ℝ) * (Real.exp (a * u + b * v)) ^ (t - m) ≤
        (normCylMass (Real.exp u) m x) ^ a * (normCylMass (Real.exp v) m x) ^ b :=
      hsc.tsum_le_of_sum_range_le fun N => hfin (Finset.range N)
    exact htsum_le.trans (mul_le_mul
      (Real.rpow_le_rpow (normCylMass_nonneg heu heu1 m x) (normCylMass_le_peakNorm _ m x) ha)
      (Real.rpow_le_rpow (normCylMass_nonneg hev hev1 m x) (normCylMass_le_peakNorm _ m x) hb)
      (Real.rpow_nonneg (normCylMass_nonneg hev hev1 m x) b)
      (Real.rpow_nonneg (zero_le_one.trans (one_le_peakNorm heu heu1 m)) a))
  have hpu := zero_lt_one.trans_le (one_le_peakNorm heu heu1 m)
  have hpv := zero_lt_one.trans_le (one_le_peakNorm hev hev1 m)
  have hpc := zero_lt_one.trans_le (one_le_peakNorm hec hec1 m)
  calc Real.log (peakNorm (Real.exp (a * u + b * v)) m)
      ≤ Real.log ((peakNorm (Real.exp u) m) ^ a * (peakNorm (Real.exp v) m) ^ b) :=
        Real.log_le_log hpc hmain
    _ = a * Real.log (peakNorm (Real.exp u) m) + b * Real.log (peakNorm (Real.exp v) m) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hpu a).ne' (Real.rpow_pos_of_pos hpv b).ne',
            Real.log_rpow hpu, Real.log_rpow hpv]

/-- `u ↦ p(e^u)` is convex on `(-∞, 0)`, hence `p` is continuous on `(0, 1)`. -/
theorem peakGrowthRate_continuousOn : ContinuousOn peakGrowthRate (Ioo (0 : ℝ) 1) := by
  have hconv : ConvexOn ℝ (Iio (0 : ℝ)) (fun u => peakGrowthRate (Real.exp u)) := by
    refine ⟨convex_Iio 0, fun u hu v hv a b ha hb hab => ?_⟩
    have hcomb : a * u + b * v < 0 := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hv
      · nlinarith [mul_lt_mul_of_pos_left (show u < 0 from hu) ha',
                   mul_le_mul_of_nonneg_left (show v ≤ 0 from hv.le) hb]
    have ht1 := tendsto_peakGrowthRate (Real.exp_pos u) (Real.exp_lt_one_iff.mpr hu)
    have ht2 := tendsto_peakGrowthRate (Real.exp_pos v) (Real.exp_lt_one_iff.mpr hv)
    have htc := tendsto_peakGrowthRate (Real.exp_pos _) (Real.exp_lt_one_iff.mpr hcomb)
    refine le_of_tendsto_of_tendsto htc ((ht1.const_mul a).add (ht2.const_mul b)) (Eventually.of_forall fun m => ?_)
    have hcm := (log_peakNorm_exp_convex m).2 hu hv ha hb hab
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (peakNorm (Real.exp (a * u + b * v)) m) / (m : ℝ)
        ≤ (a * Real.log (peakNorm (Real.exp u) m) + b * Real.log (peakNorm (Real.exp v) m)) / (m : ℝ) :=
          div_le_div_of_nonneg_right hcm hm_nn
      _ = a * (Real.log (peakNorm (Real.exp u) m) / (m : ℝ)) +
          b * (Real.log (peakNorm (Real.exp v) m) / (m : ℝ)) := by ring
  have hcont_exp : ContinuousOn (fun u => peakGrowthRate (Real.exp u)) (Iio (0 : ℝ)) := by
    simpa [interior_Iio] using hconv.continuousOn_interior
  have hcomp : ContinuousOn ((fun u => peakGrowthRate (Real.exp u)) ∘ Real.log) (Ioo (0 : ℝ) 1) :=
    hcont_exp.comp (Real.continuousOn_log.mono fun r hr => mem_compl_singleton_iff.mpr hr.1.ne')
      (fun r hr => mem_Iio.mpr (Real.log_neg hr.1 hr.2))
  refine hcomp.congr fun r hr => ?_
  simp [Function.comp_def, Real.exp_log hr.1]

/-- Helper: every initial-peak word of length `n` and clock `t` obeys `3^n ≤ 2^t`. -/
private lemma three_pow_le_two_pow_of_initialPeak {n t : ℕ} {x : ℤ_[3]} {b : Fin n → ℕ}
    (hb : b ∈ initialPeakWords n t x) : 3 ^ n ≤ 2 ^ t := by
  have hmem := Finset.mem_filter.mp hb
  have hsum : (∑ i : Fin n, b i) = t := (mem_clockWords.mp hmem.1).1
  have hpeak : peakHeight (List.ofFn b) = 2 ^ t := hmem.2
  have h3_le : ∀ w : List ℕ, 3 ^ w.length ≤ peakHeight w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [peakHeight]
    | append_singleton w e ih =>
      rw [peakHeight_snoc, List.length_append, List.length_singleton]
      exact le_max_right _ _
  have := h3_le (List.ofFn b)
  rw [List.length_ofFn, hpeak] at this
  exact this

set_option maxHeartbeats 600000 in
/-- **Proposition 4.3 (`prop:pzero`):** Uniform-in-depth peak scaling for every `0 < r < 2/3` is
    equivalent to `peakGrowthRate (2/3) = 0`. -/
theorem subcritical_peak_scaling_iff_p_two_thirds_zero :
    (∀ r : ℝ, 0 < r → r < 2 / 3 → ∃ C : ℝ, ∀ m : ℕ, ∀ x : ℤ_[3], cylMass r m x ≤ C * (1 - r) ^ m) ↔
      peakGrowthRate (2 / 3) = 0 := by
  constructor
  · intro hsub
    have hzero_lt : ∀ r : ℝ, 0 < r → r < 2 / 3 → peakGrowthRate r = 0 := by
      intro r hr0 hr23
      obtain ⟨C, hC⟩ := hsub r hr0 hr23
      have hr1 : r < 1 := by linarith
      have hs : 0 < 1 - r := sub_pos.mpr hr1
      have hC1 : 1 ≤ C := by
        have := hC 0 (-1)
        have h0 : 1 ≤ cylMass r 0 (-1) := by
          have h' := orbit_cylMass_lower hr0 hr1 (w := []) (by simp [Positive]) 0
          simpa [applySyracuseSim, wordClock] using h'
        linarith
      refine le_antisymm ?_ (peakGrowthRate_nonneg hr0 hr1)
      have hlim : Tendsto (fun m : ℕ => Real.log C / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine le_of_tendsto_of_tendsto (tendsto_peakGrowthRate hr0 hr1) hlim ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hpm : peakNorm r m ≤ C := Finset.sup'_le _ _ fun u _ =>
        (div_le_iff₀ (pow_pos hs m)).mpr (hC m (u.val : ℤ_[3]))
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (zero_lt_one.trans_le (one_le_peakNorm hr0 hr1 m)) hpm) (Nat.cast_nonneg m)
    -- Pass to the left limit `r ↑ 2/3` by continuity of `peakGrowthRate` on `(0, 1)`!
    have hcont : ContinuousAt peakGrowthRate (2 / 3 : ℝ) :=
      peakGrowthRate_continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    let seq (k : ℕ) : ℝ := 2 / 3 - 1 / ((k : ℝ) + 4)
    have hseq_lim : Tendsto seq atTop (𝓝 (2 / 3 : ℝ)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [seq] using (tendsto_const_nhds (x := (2 / 3 : ℝ))).sub h0
    have hseq_zero : ∀ k : ℕ, peakGrowthRate (seq k) = 0 := fun k =>
      hzero_lt (seq k)
        (by dsimp [seq]; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have h4 : (1 : ℝ) / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith)
        (by dsimp [seq]; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 4) := div_pos zero_lt_one (by linarith); linarith)
    have ht1 : Tendsto (fun k : ℕ => peakGrowthRate (seq k)) atTop (𝓝 (peakGrowthRate (2 / 3))) :=
      hcont.tendsto.comp hseq_lim
    have ht2 : Tendsto (fun k : ℕ => peakGrowthRate (seq k)) atTop (𝓝 0) := by
      simpa [hseq_zero] using tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  · intro hp0 r hr0 hr23
    have hr1 : r < 1 := by linarith
    have hs : 0 < 1 - r := sub_pos.mpr hr1
    -- For every `n, y`, bound `initialPeakMass r n y ≤ (r / (2/3))^((L - 1) * n) * peakNorm (2/3) n`!
    let L : ℝ := Real.log 3 / Real.log 2
    have hL1 : 1 < L := (one_lt_div (Real.log_pos (by norm_num))).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
    let ρ : ℝ := (r / (2 / 3)) ^ (L - 1)
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (div_pos hr0 (by norm_num)) _
    have hρ1 : ρ < 1 := Real.rpow_lt_one (div_pos hr0 (by norm_num)).le
      ((div_lt_one (by norm_num)).mpr hr23) (sub_pos.mpr hL1)
    -- Pick `η` strictly between `ρ` and `1`, so eventually `ρ * (peakNorm (2/3) n)^{1/n} ≤ η < 1`!
    let η : ℝ := (ρ + 1) / 2
    have hη0 : 0 < η := by dsimp [η]; linarith
    have hη1 : η < 1 := by dsimp [η]; linarith
    have hρ_lt_η : ρ < η := by dsimp [η]; linarith
    have hlog_ηρ : 0 < Real.log (η / ρ) := Real.log_pos ((one_lt_div hρ0).mpr hρ_lt_η)
    have hev_pk : ∀ᶠ n : ℕ in atTop, Real.log (peakNorm (2 / 3) n) / (n : ℝ) < Real.log (η / ρ) := by
      have hlim := tendsto_peakGrowthRate (r := 2 / 3) (by norm_num) (by norm_num)
      rw [hp0] at hlim
      exact hlim.eventually (gt_mem_nhds hlog_ηρ)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev_pk
    -- Bound `initialPeakMass r n y ≤ C_I * η^n` uniformly in `n, y`!
    have hI_le_peak (n : ℕ) (y : ℤ_[3]) :
        initialPeakMass r n y ≤ ρ ^ n * peakNorm (2 / 3) n := by
      unfold initialPeakMass
      have hsum_s := normCylMass_summable (r := 2 / 3) (by norm_num) (by norm_num) n y
      have hterm (t : ℕ) : ((initialPeakWords n t y).card : ℝ) * r ^ (t - n) ≤
          ρ ^ n * ((countClock n t y : ℝ) * (2 / 3 : ℝ) ^ (t - n)) := by
        by_cases hemp : (initialPeakWords n t y).Nonempty
        · obtain ⟨b, hb⟩ := hemp
          have h32 : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ t := by exact_mod_cast three_pow_le_two_pow_of_initialPeak hb
          have hlog32 := Real.log_le_log (by positivity) h32
          rw [Real.log_pow, Real.log_pow] at hlog32
          have htn : (L - 1) * (n : ℝ) ≤ (t - n : ℕ) := by
            have ht_ge_n : n ≤ t := by
              have h1 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log 3 :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num)) (Nat.cast_nonneg n)
              have h2 : (n : ℝ) ≤ (t : ℝ) := le_of_mul_le_mul_right (h1.trans hlog32) (Real.log_pos (by norm_num))
              exact_mod_cast h2
            rw [Nat.cast_sub ht_ge_n]
            have hL_le : L * (n : ℝ) ≤ (t : ℝ) := by
              dsimp [L]; rw [div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos (by norm_num))]; linarith
            linarith
          have hpow_le : (r / (2 / 3)) ^ (t - n) ≤ ρ ^ n := by
            dsimp [ρ]
            rw [← Real.rpow_natCast (r / (2 / 3)), ← Real.rpow_natCast _ n,
                ← Real.rpow_mul (div_pos hr0 (by norm_num)).le]
            exact Real.rpow_le_rpow_of_exponent_ge (div_pos hr0 (by norm_num))
              ((div_lt_one (by norm_num)).mpr hr23).le (by linarith)
          have hcard_le : (initialPeakWords n t y).card ≤ countClock n t y :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hratio : r ^ (t - n) = (r / (2 / 3)) ^ (t - n) * (2 / 3 : ℝ) ^ (t - n) := by
            rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
          rw [hratio]
          calc ((initialPeakWords n t y).card : ℝ) * ((r / (2 / 3)) ^ (t - n) * (2 / 3 : ℝ) ^ (t - n))
              ≤ (countClock n t y : ℝ) * (ρ ^ n * (2 / 3 : ℝ) ^ (t - n)) :=
                mul_le_mul (by exact_mod_cast hcard_le)
                  (mul_le_mul_of_nonneg_right hpow_le (by positivity))
                  (by positivity) (Nat.cast_nonneg _)
            _ = ρ ^ n * ((countClock n t y : ℝ) * (2 / 3 : ℝ) ^ (t - n)) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
          simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
          positivity
      have hle_tsum := Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun t => by positivity) hterm (hsum_s.mul_left _))
        (hsum_s.mul_left _)
      rw [tsum_mul_left, ← normCylMass_eq_tsum (by norm_num)] at hle_tsum
      exact hle_tsum.trans (mul_le_mul_of_nonneg_left (normCylMass_le_peakNorm (2 / 3) n y) (pow_nonneg hρ0.le n))
    obtain ⟨C_I, hCI_pos, hI_exp⟩ : ∃ C_I : ℝ, 0 < C_I ∧ ∀ n : ℕ, ∀ y : ℤ_[3], initialPeakMass r n y ≤ C_I * η ^ n := by
      let C0 : ℝ := max 1 ((Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
        (fun n => ρ ^ n * peakNorm (2 / 3) n / η ^ n))
      refine ⟨C0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n y => ?_⟩
      refine (hI_le_peak n y).trans ?_
      by_cases hn : n < N0 + 1
      · have hle : ρ ^ n * peakNorm (2 / 3) n / η ^ n ≤ C0 :=
          (Finset.le_sup' (f := fun n => ρ ^ n * peakNorm (2 / 3) n / η ^ n)
            (s := Finset.range (N0 + 1)) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
        exact (div_le_iff₀ (pow_pos hη0 n)).mp hle
      · have hn_ge : N0 ≤ n := by omega
        have hn_pos : 0 < n := by omega
        have hlt := hN0 n hn_ge
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
        have hlog_le : Real.log (peakNorm (2 / 3) n) < (n : ℝ) * Real.log (η / ρ) :=
          by linarith [(div_lt_iff₀ hnR).mp hlt]
        have hpk_lt : peakNorm (2 / 3) n ≤ (η / ρ) ^ n := by
          have hexp := Real.exp_le_exp.mpr hlog_le.le
          rw [Real.exp_log (zero_lt_one.trans_le (one_le_peakNorm (by norm_num) (by norm_num) n)),
              mul_comm, Real.exp_mul, Real.exp_log (div_pos hη0 hρ0), Real.rpow_natCast] at hexp
          exact hexp
        calc ρ ^ n * peakNorm (2 / 3) n
            ≤ ρ ^ n * (η / ρ) ^ n := mul_le_mul_of_nonneg_left hpk_lt (pow_nonneg hρ0.le n)
          _ = η ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hρ0.ne']
          _ = 1 * η ^ n := (one_mul _).symm
          _ ≤ C0 * η ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hη0.le n)
    -- Now plug into `cylMass_le_majorant` using `terminalPeakWords_card_le`!
    let B (i : ℕ × ℕ) : ℝ := (4 * C_I * η ^ i.1) * ((1 + (i.2 : ℝ)) * r ^ i.2)
    have hB_sum : Summable B := by
      have h1 : Summable (fun n : ℕ => 4 * C_I * η ^ n) :=
        (summable_geometric_of_lt_one hη0.le hη1).mul_left _
      have h2 : Summable (fun v : ℕ => (1 + (v : ℝ)) * r ^ v) := by
        apply ((summable_geometric_of_lt_one hr0.le hr1).add
          (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by simpa [abs_of_pos hr0]))).congr
        intro v; ring
      exact h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
    refine ⟨∑' i : ℕ × ℕ, B i, fun m x => ?_⟩
    rw [← tsum_mul_right]
    refine cylMass_le_majorant hr0 hr1 m x (fun i => B i * (1 - r) ^ m) (hB_sum.mul_right _) fun i => ?_
    rcases i with ⟨n, v⟩
    unfold cylMass_nv
    split_ifs with hnm
    · set j := m - n
      have hjn : j + n = m := Nat.sub_add_cancel hnm
      have hterm (a : Fin j → ℕ) (ha : a ∈ terminalPeakWords j v x) :
          tupleWeight r a * wordProb r n (fun b => wordCompat m (List.ofFn a ++ List.ofFn b) x ∧
            peakHeight (List.ofFn b) = 2 ^ wordClock (List.ofFn b)) ≤
          (1 - r) ^ m * r ^ v * (C_I * η ^ n) := by
        obtain ⟨ht, hpos, hx⟩ := mem_clockWords.mp (Finset.mem_filter.mp ha).1
        have hx' : wordCompat (List.ofFn a).length (List.ofFn a) x := by simpa only [List.length_ofFn] using hx
        obtain ⟨y, hy⟩ := (wordCompat_iff_exists _ _).mp hx'
        have he (b : Fin n → ℕ) : wordCompat m (List.ofFn a ++ List.ofFn b) x ↔ wordCompat n (List.ofFn b) y := by
          simpa only [List.length_ofFn, hjn, ← hy] using wordCompat_append_at (List.ofFn a) (List.ofFn b) y
        simp_rw [he]
        have hflat : wordProb r n (fun b => wordCompat n (List.ofFn b) y ∧
            peakHeight (List.ofFn b) = 2 ^ wordClock (List.ofFn b)) = (1 - r) ^ n * initialPeakMass r n y := by
          classical
          rw [wordProb_by_clock hr0 hr1, initialPeakMass, ← tsum_mul_left]
          refine tsum_congr fun t => ?_
          rw [mul_left_comm ((1 - r) ^ n), ← mul_assoc]
          apply congrArg (fun S : Finset (Fin n → ℕ) => (S.card : ℝ) * (1 - r) ^ n * r ^ (t - n))
          ext b
          simp only [initialPeakWords, Finset.mem_filter, mem_clockWords, Finset.Nat.mem_antidiagonalTuple,
            wordClock, Fin.sum_ofFn]
          constructor
          · rintro ⟨ht', hp', hc, hpk⟩
            exact ⟨⟨ht', hp', hc⟩, ht' ▸ hpk⟩
          · rintro ⟨⟨ht', hp', hc⟩, hpk⟩
            exact ⟨ht', hp', hc, ht'.symm ▸ hpk⟩
        rw [hflat, tupleWeight_formula, if_pos hpos, ht, Nat.add_sub_cancel_left]
        rw [← hjn, pow_add]
        calc (1 - r) ^ j * r ^ v * ((1 - r) ^ n * initialPeakMass r n y)
            = (1 - r) ^ j * (1 - r) ^ n * r ^ v * initialPeakMass r n y := by ring
          _ ≤ (1 - r) ^ j * (1 - r) ^ n * r ^ v * (C_I * η ^ n) :=
              mul_le_mul_of_nonneg_left (hI_exp n y) (by positivity)
      calc ∑ a ∈ terminalPeakWords j v x, tupleWeight r a *
              wordProb r n (fun b => wordCompat m (List.ofFn a ++ List.ofFn b) x ∧
                peakHeight (List.ofFn b) = 2 ^ wordClock (List.ofFn b))
          ≤ ((terminalPeakWords j v x).card : ℝ) * ((1 - r) ^ m * r ^ v * (C_I * η ^ n)) := by
            simpa using Finset.sum_le_sum hterm
        _ ≤ (4 * (1 + (v : ℝ))) * ((1 - r) ^ m * r ^ v * (C_I * η ^ n)) := by
            have hc : ((terminalPeakWords j v x).card : ℝ) ≤ 4 * (1 + (v : ℝ)) := by
              have hcard : (terminalPeakWords j v x).card ≤ 4 * (v + 1) :=
                (terminalPeakWords_card_le j v x).trans (by omega)
              have hcast : ((terminalPeakWords j v x).card : ℝ) ≤ ((4 * (v + 1) : ℕ) : ℝ) := by
                exact_mod_cast hcard
              push_cast at hcast; linarith
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = B (n, v) * (1 - r) ^ m := by dsimp [B]; ring
    · dsimp [B]; positivity

/-- Exact Taylor-series verification of the endpoint cap `log(5163 / 5000) < 0.032080`. -/
theorem log_5163_div_5000_lt : Real.log (5163 / 5000 : ℝ) < 3208 / 100000 := by
  have h1 : (5163 / 5000 : ℝ) < Real.exp (3208 / 100000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (3208 / 100000 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_succ] at hsum
    norm_num at hsum
    linarith
  have hlog := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at hlog

end EndpointGrowthRate

/-! ## Section 4: Section 6 (`r = 2/3` transfer operator, no continuous density, nilpotency) -/

section EndpointTransferOperator

open Classical in
/-- The `r = 2/3` density transfer operator on `ℤ_[3]` (extended by `0` on nonunits):
    `(T_{2/3} g)(x) = ∑'_{e ≥ 1} [2^e x ≡ 1 mod 3] (2/3)^{e-1} g((2^e x - 1)/3)`.
    For a unit `x ∈ ℤ_[3]ˣ`, `2^e x ≡ 1 (3)` selects odd `e` when `x ≡ 2 (3)` and even `e` when `x ≡ 1 (3)`. -/
def transferTerm23 (g : ℤ_[3] → ℝ) (x : ℤ_[3]) (e : ℕ) : ℝ :=
  if h : ∃ y : ℤ_[3], (2 : ℤ_[3]) ^ (e + 1) * x = 1 + 3 * y then
    (2 / 3 : ℝ) ^ e * g h.choose
  else 0

def transferOp23 (g : ℤ_[3] → ℝ) (x : ℤ_[3]) : ℝ :=
  ∑' e : ℕ, transferTerm23 g x e

/-- Lifting the exponent for `4`: `3^(j + 1) ∣ 4^(3^j) - 1` and `3^(j + 2) ∤ 4^(3^j) - 1`,
    hence `4^(3^j) ≡ 1 + 3^(j+1) * u_j` with `3 ∤ u_j`. -/
lemma four_pow_three_pow_mod (j : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ j) = 1 + 3 ^ (j + 1) * u ∧ u % 3 = 1 := by
  induction j with
  | zero => exact ⟨1, by norm_num, by decide⟩
  | succ j ih =>
    obtain ⟨u, hu, hu3⟩ := ih
    have hcube : 4 ^ (3 ^ (j + 1)) = (4 ^ (3 ^ j)) ^ 3 := by rw [pow_succ, pow_mul]
    rw [hcube, hu]
    refine ⟨u + 3 ^ (j + 1) * u ^ 2 + 3 ^ (2 * j + 1) * u ^ 3, ?_, ?_⟩
    · have h1 : 3 ^ (j + 2) * 3 ^ (j + 1) = 3 * (3 ^ (j + 1)) ^ 2 := by
        rw [← pow_add, pow_two, ← pow_add, ← pow_succ']; congr 1; omega
      have h2 : 3 ^ (j + 2) * 3 ^ (2 * j + 1) = (3 ^ (j + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      calc (1 + 3 ^ (j + 1) * u) ^ 3
          = 1 + 3 * (3 ^ (j + 1)) * u + 3 * (3 ^ (j + 1)) ^ 2 * u ^ 2 + (3 ^ (j + 1)) ^ 3 * u ^ 3 := by ring
        _ = 1 + 3 ^ (j + 2) * u + (3 ^ (j + 2) * 3 ^ (j + 1)) * u ^ 2 + (3 ^ (j + 2) * 3 ^ (2 * j + 1)) * u ^ 3 := by
            have h0 : 3 * 3 ^ (j + 1) = 3 ^ (j + 2) := (pow_succ' 3 (j + 1)).symm
            rw [h0, ← h1, ← h2]
        _ = 1 + 3 ^ (j + 2) * (u + 3 ^ (j + 1) * u ^ 2 + 3 ^ (2 * j + 1) * u ^ 3) := by ring
    · have h3a : 3 ∣ 3 ^ (j + 1) := dvd_pow_self 3 (Nat.succ_ne_zero j)
      have h3b : 3 ∣ 3 ^ (2 * j + 1) := dvd_pow_self 3 (Nat.succ_ne_zero _)
      obtain ⟨a, ha⟩ := h3a
      obtain ⟨b, hb⟩ := h3b
      rw [ha, hb, show 3 * a * u ^ 2 = 3 * (a * u ^ 2) by ring,
          show 3 * b * u ^ 3 = 3 * (b * u ^ 3) by ring]
      omega

/-- Every residue `c ≡ 1 (mod 3)` modulo `3^m` is achieved by `4^k` for some `k ≥ 1`. -/
lemma exists_pow_four_mod_three_pow (m : ℕ) (c : ℕ) (hc : c % 3 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 4 ^ k % 3 ^ m = c % 3 ^ m := by
  induction m generalizing c with
  | zero => exact ⟨1, le_rfl, by simp [Nat.mod_one]⟩
  | succ m ih =>
    cases m with
    | zero => exact ⟨1, le_rfl, by simpa using hc.symm⟩
    | succ m =>
      obtain ⟨k, hk1, hkm⟩ := ih c hc
      obtain ⟨u, hu, hu3⟩ := four_pow_three_pow_mod m
      have h4k_mod3 : 4 ^ k % 3 = 1 := by
        rw [Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow, Nat.one_mod]
      have hdiv : 3 ^ (m + 1) ∣ (c + 3 ^ (m + 2) - 4 ^ k % 3 ^ (m + 2)) := by
        have hlt : 4 ^ k % 3 ^ (m + 2) < 3 ^ (m + 2) := Nat.mod_lt _ (by positivity)
        have hmod1 : (4 ^ k % 3 ^ (m + 2)) % 3 ^ (m + 1) = c % 3 ^ (m + 1) := by
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ _)), hkm]
        have h3m : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
        have hsum_mod : (c + 3 ^ (m + 2)) % 3 ^ (m + 1) = (4 ^ k % 3 ^ (m + 2)) % 3 ^ (m + 1) := by
          conv_lhs => rw [h3m]
          rw [Nat.add_mul_mod_self_right, hmod1]
        have hle : 4 ^ k % 3 ^ (m + 2) ≤ c + 3 ^ (m + 2) := by omega
        have ha := Nat.div_add_mod (c + 3 ^ (m + 2)) (3 ^ (m + 1))
        have hb := Nat.div_add_mod (4 ^ k % 3 ^ (m + 2)) (3 ^ (m + 1))
        have hsub : c + 3 ^ (m + 2) - 4 ^ k % 3 ^ (m + 2) =
            3 ^ (m + 1) * ((c + 3 ^ (m + 2)) / 3 ^ (m + 1) - (4 ^ k % 3 ^ (m + 2)) / 3 ^ (m + 1)) := by
          rw [Nat.mul_sub]
          have h1 : 3 ^ (m + 1) * ((4 ^ k % 3 ^ (m + 2)) / 3 ^ (m + 1)) ≤
              3 ^ (m + 1) * ((c + 3 ^ (m + 2)) / 3 ^ (m + 1)) := by omega
          omega
        exact ⟨_, hsub⟩
      let d := ((c + 3 ^ (m + 2) - 4 ^ k % 3 ^ (m + 2)) / 3 ^ (m + 1)) % 3
      refine ⟨k + d * 3 ^ m, by omega, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff']
      rw [mul_comm d (3 ^ m), pow_add 4 k (3 ^ m * d), pow_mul 4 (3 ^ m) d, hu]
      push_cast
      let M := 3 ^ (m + 2)
      have h3M : (3 : ZMod M) * (3 : ZMod M) ^ (m + 1) = 0 := by
        have h : ((3 ^ (m + 2) : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
        simpa [pow_succ'] using h
      have hsq : ((3 : ZMod M) ^ (m + 1)) ^ 2 = 0 := by
        have h : ((3 ^ (2 * (m + 1)) : ℕ) : ZMod M) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 3 (by omega))
        simpa [pow_mul, Nat.mul_comm] using h
      have hbinom : ∀ t : ℕ, (1 + (3 : ZMod M) ^ (m + 1) * (u : ZMod M)) ^ t =
          1 + (t : ZMod M) * (3 : ZMod M) ^ (m + 1) * (u : ZMod M) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ, iht]
          push_cast
          calc (1 + (t : ZMod M) * (3 : ZMod M) ^ (m + 1) * (u : ZMod M)) *
                (1 + (3 : ZMod M) ^ (m + 1) * (u : ZMod M))
              = 1 + ((t : ZMod M) + 1) * (3 : ZMod M) ^ (m + 1) * (u : ZMod M) +
                (t : ZMod M) * ((3 : ZMod M) ^ (m + 1)) ^ 2 * (u : ZMod M) ^ 2 := by ring
            _ = 1 + ((t : ZMod M) + 1) * (3 : ZMod M) ^ (m + 1) * (u : ZMod M) := by rw [hsq]; ring
      have hmul_3m (a : ℕ) (ha : a % 3 = 1) :
          (a : ZMod M) * (3 : ZMod M) ^ (m + 1) = (3 : ZMod M) ^ (m + 1) := by
        have ha' : a = 3 * (a / 3) + 1 := by omega
        have hcast : (a : ZMod M) = (3 : ZMod M) * ((a / 3 : ℕ) : ZMod M) + 1 := by
          conv_lhs => rw [ha']
          push_cast; rfl
        rw [hcast]
        calc ((3 : ZMod M) * ((a / 3 : ℕ) : ZMod M) + 1) * (3 : ZMod M) ^ (m + 1)
            = ((a / 3 : ℕ) : ZMod M) * ((3 : ZMod M) * (3 : ZMod M) ^ (m + 1)) + (3 : ZMod M) ^ (m + 1) := by ring
          _ = (3 : ZMod M) ^ (m + 1) := by rw [h3M]; ring
      have h4k_mul : (4 : ZMod M) ^ k * (3 : ZMod M) ^ (m + 1) = (3 : ZMod M) ^ (m + 1) := by
        have hcast : (4 : ZMod M) ^ k = ((4 ^ k : ℕ) : ZMod M) := by push_cast; rfl
        rw [hcast]
        exact hmul_3m (4 ^ k) h4k_mod3
      have hu_mul : (u : ZMod M) * (3 : ZMod M) ^ (m + 1) = (3 : ZMod M) ^ (m + 1) :=
        hmul_3m u hu3
      change (4 : ZMod M) ^ k * (1 + (3 : ZMod M) ^ (m + 1) * (u : ZMod M)) ^ d = (c : ZMod M)
      rw [hbinom d]
      calc (4 : ZMod M) ^ k * (1 + (d : ZMod M) * (3 : ZMod M) ^ (m + 1) * (u : ZMod M))
          = (4 : ZMod M) ^ k + (d : ZMod M) * ((4 : ZMod M) ^ k * (3 : ZMod M) ^ (m + 1)) * (u : ZMod M) := by ring
        _ = (4 : ZMod M) ^ k + (d : ZMod M) * ((u : ZMod M) * (3 : ZMod M) ^ (m + 1)) := by rw [h4k_mul]; ring
        _ = (4 : ZMod M) ^ k + (d : ZMod M) * (3 : ZMod M) ^ (m + 1) := by rw [hu_mul]
        _ = (c : ZMod M) := by
            set q := (c + 3 ^ (m + 2) - 4 ^ k % 3 ^ (m + 2)) / 3 ^ (m + 1)
            have hq : q = 3 * (q / 3) + d := by dsimp [d, q]; omega
            have hd_mod : (d : ZMod M) * (3 : ZMod M) ^ (m + 1) = (q : ZMod M) * (3 : ZMod M) ^ (m + 1) := by
              have hqcast : (q : ZMod M) = (3 : ZMod M) * ((q / 3 : ℕ) : ZMod M) + (d : ZMod M) := by
                conv_lhs => rw [hq]
                push_cast; rfl
              rw [hqcast]
              symm
              calc ((3 : ZMod M) * ((q / 3 : ℕ) : ZMod M) + (d : ZMod M)) * (3 : ZMod M) ^ (m + 1)
                  = ((q / 3 : ℕ) : ZMod M) * ((3 : ZMod M) * (3 : ZMod M) ^ (m + 1)) +
                    (d : ZMod M) * (3 : ZMod M) ^ (m + 1) := by ring
                _ = (d : ZMod M) * (3 : ZMod M) ^ (m + 1) := by rw [h3M]; ring
            have hqmul : (q : ZMod M) * (3 : ZMod M) ^ (m + 1) =
                ((c + M - 4 ^ k % M : ℕ) : ZMod M) := by
              have h1 : (q : ZMod M) * (3 : ZMod M) ^ (m + 1) = ((q * 3 ^ (m + 1) : ℕ) : ZMod M) := by
                push_cast; rfl
              rw [h1, Nat.div_mul_cancel hdiv]
            have h4mod : (4 : ZMod M) ^ k = ((4 ^ k % M : ℕ) : ZMod M) := by
              have h1 : (4 : ZMod M) ^ k = ((4 ^ k : ℕ) : ZMod M) := by push_cast; rfl
              rw [h1, ZMod.natCast_mod]
            have hle : 4 ^ k % M ≤ c + M := by
              have := Nat.mod_lt (4 ^ k) (by positivity : 0 < M); omega
            rw [hd_mod, hqmul, h4mod, ← Nat.cast_add, Nat.add_sub_of_le hle, Nat.cast_add,
                ZMod.natCast_self, add_zero]

/-- **Theorem 6.1 (No continuous Haar density at `r = 2/3`):**
    Any nonnegative continuous function `f : ℤ_[3] → ℝ` satisfying the fixed-point identity
    `transferOp23 f (-1) = f (-1)` must vanish identically on `ℤ_[3]`!
    (In particular, `μ_{2/3}` has no continuous Haar density, and no positive continuous
    Lyapunov witness `H` satisfies `T_{2/3} H ≤ H`.) -/
theorem no_continuous_fixed_point_at_two_thirds {f : ℤ_[3] → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hfix : transferOp23 f (-1) ≤ f (-1)) :
    ∀ x : ℤ_[3], f x = 0 := by
  classical
  -- First, `f` is bounded on the compact space `ℤ_[3]`, so `transferTerm23 f (-1)` is summable.
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 trivial)
  have hterm_nn (e : ℕ) : 0 ≤ transferTerm23 f (-1) e := by
    unfold transferTerm23
    by_cases h : ∃ y : ℤ_[3], (2 : ℤ_[3]) ^ (e + 1) * (-1) = 1 + 3 * y
    · rw [dif_pos h]; exact mul_nonneg (by positivity) (hf_nn h.choose)
    · rw [dif_neg h]
  have hterm_le (e : ℕ) : transferTerm23 f (-1) e ≤ M * (2 / 3 : ℝ) ^ e := by
    unfold transferTerm23
    by_cases h : ∃ y : ℤ_[3], (2 : ℤ_[3]) ^ (e + 1) * (-1) = 1 + 3 * y
    · rw [dif_pos h]
      have hb : f h.choose ≤ M := (le_abs_self _).trans (hM h.choose trivial)
      calc (2 / 3 : ℝ) ^ e * f h.choose ≤ (2 / 3 : ℝ) ^ e * M := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M * (2 / 3 : ℝ) ^ e := mul_comm _ _
    · rw [dif_neg h]; positivity
  have hsum : Summable (transferTerm23 f (-1)) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)
  -- The `e = 0` term of `transferOp23 f (-1)` is `f (-1)` itself (since `2^1 * (-1) = 1 + 3 * (-1)`).
  have hterm0 : transferTerm23 f (-1) 0 = f (-1) := by
    have hex : ∃ y : ℤ_[3], (2 : ℤ_[3]) ^ (0 + 1) * (-1) = 1 + 3 * y := ⟨-1, by ring⟩
    unfold transferTerm23
    rw [dif_pos hex]
    have hch : hex.choose = -1 := by
      have h := hex.choose_spec
      have h3 : (3 : ℤ_[3]) * hex.choose = 3 * (-1) := by
        have : (2 : ℤ_[3]) ^ 1 * (-1) = 1 + 3 * hex.choose := h
        linear_combination -this
      exact mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) h3
    rw [hch, pow_zero, one_mul]
  -- Hence every term `e ≥ 1` must vanish!
  have hterm_zero (e : ℕ) (he : 1 ≤ e) : transferTerm23 f (-1) e = 0 := by
    have hpair : transferTerm23 f (-1) 0 + transferTerm23 f (-1) e ≤ transferOp23 f (-1) := by
      have hle := hsum.sum_le_tsum {0, e} fun k _ => hterm_nn k
      rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ e)] at hle
      exact hle
    rw [hterm0] at hpair
    linarith [hterm_nn e]
  -- For every `k ≥ 1`, `e = 2 * k` gives `2^(2*k + 1) * (-1) = 1 + 3 * y_k` where `3 * y_k = -2 * 4^k - 1`,
  -- forcing `f y_k = 0`!
  have hvanish_seq (k : ℕ) (hk : 1 ≤ k) :
      ∀ y : ℤ_[3], 1 + 3 * y = -2 * (4 : ℤ_[3]) ^ k → f y = 0 := by
    intro y hy
    have hex : ∃ z : ℤ_[3], (2 : ℤ_[3]) ^ (2 * k + 1) * (-1) = 1 + 3 * z := by
      refine ⟨y, ?_⟩
      rw [hy, pow_succ, pow_mul, show (2 : ℤ_[3]) ^ 2 = 4 by norm_num]
      ring
    have hz := hterm_zero (2 * k) (by omega)
    unfold transferTerm23 at hz
    rw [dif_pos hex] at hz
    have hch : hex.choose = y := by
      have h1 := hex.choose_spec
      have h2 : (2 : ℤ_[3]) ^ (2 * k + 1) * (-1) = 1 + 3 * y := by
        rw [hy, pow_succ, pow_mul, show (2 : ℤ_[3]) ^ 2 = 4 by norm_num]; ring
      have h3 : (3 : ℤ_[3]) * hex.choose = 3 * y := by linear_combination h2 - h1
      exact mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) h3
    rw [hch] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  -- Show `{y : ℤ_[3] | ∃ k ≥ 1, 1 + 3 * y = -2 * 4^k}` is dense in `ℤ_[3]`!
  intro x
  -- For every `m`, find `y_m` with `f y_m = 0` and `toZModPow m y_m = toZModPow m x`!
  have happrox (m : ℕ) : ∃ y : ℤ_[3], f y = 0 ∧ PadicInt.toZModPow m y = PadicInt.toZModPow m x := by
    -- Pick `c_nat : ℕ` representing `1 + 3 * x` modulo `3^(m + 1)`.
    -- Wait: we want `-2 * 4^k ≡ 1 + 3 * x (mod 3^(m + 1))`, i.e., `4^k ≡ (-2)⁻¹ * (1 + 3 * x) (mod 3^(m + 1))`!
    -- Notice `(-2)⁻¹ * (1 + 3 * x) ≡ 1 * 1 = 1 (mod 3)`!
    have h2unit : IsUnit (2 : ℤ_[3]) :=
      PadicInt.isUnit_iff.mpr (by
        simpa using (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide))
    let inv2 : ℤ_[3] := (h2unit.unit⁻¹ : ℤ_[3]ˣ)
    have h2inv : (2 : ℤ_[3]) * inv2 = 1 := by
      have hu : (h2unit.unit : ℤ_[3]) = 2 := h2unit.unit_spec
      rw [← hu]
      exact_mod_cast Units.mul_inv h2unit.unit
    let target : ℤ_[3] := -(1 + 3 * x) * inv2
    let c : ℕ := (PadicInt.toZModPow (m + 1) target).val
    have hc_mod3 : c % 3 = 1 := by
      have h1 : (PadicInt.toZModPow 1 target) = 1 := by
        have h21 : PadicInt.toZModPow 1 (2 : ℤ_[3]) = 2 := by simp only [map_ofNat]
        have hinv1 : PadicInt.toZModPow 1 inv2 = 2 := by
          have hmul := congrArg (PadicInt.toZModPow 1) h2inv
          simp only [map_mul, map_one, h21] at hmul
          have h3cases : ∀ z : ZMod (3 ^ 1), (2 : ZMod (3 ^ 1)) * z = 1 → z = 2 := by decide
          exact h3cases _ hmul
        have h31 : PadicInt.toZModPow 1 (3 : ℤ_[3]) = 0 := by
          rw [show (3 : ℤ_[3]) = ((3 ^ 1 : ℕ) : ℤ_[3]) by norm_num, map_natCast, ZMod.natCast_self]
        dsimp [target]
        simp only [map_mul, map_neg, map_add, map_one, h31, zero_mul, add_zero, hinv1]
        decide
      have hcast : ((c : ℕ) : ZMod (3 ^ 1)) = 1 := by
        have hc1 := PadicInt.cast_toZModPow 1 (m + 1) (Nat.succ_pos m) target
        rw [h1, ZMod.cast_eq_val] at hc1
        exact hc1
      exact (ZMod.natCast_eq_natCast_iff' c 1 3).mp (by simpa using hcast)
    obtain ⟨k, hk1, hkmod⟩ := exists_pow_four_mod_three_pow (m + 1) c hc_mod3
    have hdiv3 : ∃ y : ℤ_[3], 1 + 3 * y = -2 * (4 : ℤ_[3]) ^ k := by
      have h3dvd : (3 : ℕ) ∣ (2 * 4 ^ k + 1) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow, Nat.one_mod]
        omega
      obtain ⟨q, hq⟩ := h3dvd
      refine ⟨-(q : ℤ_[3]), ?_⟩
      have hqZ : (3 : ℤ_[3]) * (q : ℤ_[3]) = 2 * (4 : ℤ_[3]) ^ k + 1 := by exact_mod_cast hq.symm
      linear_combination -hqZ
    obtain ⟨y, hy⟩ := hdiv3
    refine ⟨y, hvanish_seq k hk1 y hy, ?_⟩
    have h4k_eq : PadicInt.toZModPow (m + 1) ((4 : ℤ_[3]) ^ k) = PadicInt.toZModPow (m + 1) target := by
      have h1 : ((4 ^ k : ℕ) : ZMod (3 ^ (m + 1))) = ((c : ℕ) : ZMod (3 ^ (m + 1))) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hkmod
      have h2 : PadicInt.toZModPow (m + 1) ((4 : ℤ_[3]) ^ k) = ((4 ^ k : ℕ) : ZMod (3 ^ (m + 1))) := by
        simp [map_pow, map_ofNat]
      rw [h2, h1]
      simpa [c] using ZMod.natCast_zmod_val (PadicInt.toZModPow (m + 1) target)
    have h3xy : PadicInt.toZModPow (m + 1) (3 * (y - x)) = 0 := by
      have h2t : -(2 : ℤ_[3]) * target = 1 + 3 * x := by
        dsimp [target]
        calc -(2 : ℤ_[3]) * (-(1 + 3 * x) * inv2) = (1 + 3 * x) * (2 * inv2) := by ring
          _ = 1 + 3 * x := by rw [h2inv, mul_one]
      have hsub : (3 : ℤ_[3]) * (y - x) = -2 * ((4 : ℤ_[3]) ^ k - target) := by
        linear_combination hy + h2t
      rw [hsub, map_mul, map_sub, h4k_eq, sub_self, mul_zero]
    have hmem : (3 : ℤ_[3]) * (y - x) ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ (m + 1)} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact h3xy
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hyx : y - x = ((3 : ℕ) : ℤ_[3]) ^ m * q := by
      apply mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0)
      calc (3 : ℤ_[3]) * (y - x) = ((3 : ℕ) : ℤ_[3]) ^ (m + 1) * q := hq
        _ = 3 * (((3 : ℕ) : ℤ_[3]) ^ m * q) := by rw [pow_succ', mul_assoc]; norm_num
    have hker : PadicInt.toZModPow m (y - x) = 0 := by
      change y - x ∈ RingHom.ker (PadicInt.toZModPow m)
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact ⟨q, hyx⟩
    exact sub_eq_zero.mp (by simpa [map_sub] using hker)
  -- Pass to `m → ∞` using continuity of `f`!
  choose y hy0 hym using happrox
  have htend : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (3 : ℝ) ^ (-(m : ℤ)) < ε := by
      have hlim : Tendsto (fun m : ℕ => ((3 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
      exact ⟨m, by simpa [zpow_neg, inv_pow] using hm⟩
    refine ⟨m, fun k hk => ?_⟩
    have hmk : PadicInt.toZModPow m (y k) = PadicInt.toZModPow m x := by
      rw [← PadicInt.cast_toZModPow m k hk, hym k, PadicInt.cast_toZModPow m k hk]
    have hnorm : ‖y k - x‖ ≤ (3 : ℝ) ^ (-(m : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (y k - x) m).mpr
        (by rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hmk, sub_self])
    exact (show dist (y k) x ≤ (3 : ℝ) ^ (-(m : ℤ)) by simpa [dist_eq_norm] using hnorm).trans_lt hm
  have hf_lim : Tendsto (fun m => f (y m)) atTop (𝓝 (f x)) := hf_cont.continuousAt.tendsto.comp htend
  have hf_zero : Tendsto (fun m => f (y m)) atTop (𝓝 0) := by
    simpa [hy0] using tendsto_const_nhds
  exact tendsto_nhds_unique hf_lim hf_zero

/-- **Theorem 6.2 (Nilpotency of the projected finite-depth chain modulo `3^K` on mean-zero densities):**
    For every `K ≥ 1`, any linear combination of the `K`-fold affine contractions
    `φ_{e_1} ∘ ⋯ ∘ φ_{e_K}` modulo `3^K` is constant in the input `y mod 3^K`, so its pushforward
    operator on `ZMod (3^K)` annihilates every zero-sum function `g : ZMod (3^K) → ℝ`. -/
theorem projected_chain_nilpotent_on_mean_zero (K : ℕ)
    (w : List ℕ) (hw : w.length = K) (y₁ y₂ : ℤ_[3]) :
    PadicInt.toZModPow K (applySyracuseSim w y₁) =
      PadicInt.toZModPow K (applySyracuseSim w y₂) := by
  have h1 := applySyracuseSim_spec w y₁
  have h2 := applySyracuseSim_spec w y₂
  have hdiff : (2 : ℤ_[3]) ^ wordClock w * (applySyracuseSim w y₁ - applySyracuseSim w y₂) =
      (3 : ℤ_[3]) ^ K * (y₁ - y₂) := by
    rw [← hw]; linear_combination h1 - h2
  have hmod := congrArg (PadicInt.toZModPow K) hdiff
  simp only [map_mul, map_pow, map_sub, map_ofNat] at hmod
  have h3K : ((3 : ZMod (3 ^ K)) ^ K) = 0 := by
    rw [show (3 : ZMod (3 ^ K)) ^ K = ((3 ^ K : ℕ) : ZMod (3 ^ K)) by push_cast; rfl, ZMod.natCast_self]
  rw [h3K, zero_mul] at hmod
  have h2unit : IsUnit ((2 : ZMod (3 ^ K)) ^ wordClock w) := by
    apply IsUnit.pow
    exact (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr (Nat.Coprime.pow_right K (by decide))
  exact sub_eq_zero.mp (h2unit.mul_right_eq_zero.mp hmod)

/-- Corollary of `projected_chain_nilpotent_on_mean_zero`: for any probability weights `p` on
    length-`K` gap words, the `K`-step projected Markov operator modulo `3^K` annihilates every
    zero-sum function `g : ZMod (3^K) → ℝ`. -/
theorem projected_operator_K_power_kills_mean_zero (K : ℕ) {ι : Type*} [Fintype ι]
    (words : ι → List ℕ) (hlen : ∀ i, (words i).length = K) (weights : ι → ℝ)
    (g : ZMod (3 ^ K) → ℝ) (hmean : ∑ y : ZMod (3 ^ K), g y = 0)
    (x : ZMod (3 ^ K)) :
    ∑ i : ι, weights i * ∑ y : ZMod (3 ^ K),
      (if PadicInt.toZModPow K (applySyracuseSim (words i) (y.val : ℤ_[3])) = x then g y else 0) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hconst (y : ZMod (3 ^ K)) :
      PadicInt.toZModPow K (applySyracuseSim (words i) (y.val : ℤ_[3])) =
        PadicInt.toZModPow K (applySyracuseSim (words i) 0) :=
    projected_chain_nilpotent_on_mean_zero K (words i) (hlen i) (y.val : ℤ_[3]) 0
  simp_rw [hconst]
  by_cases h : PadicInt.toZModPow K (applySyracuseSim (words i) 0) = x
  · simp [h, hmean]
  · simp [h]

end EndpointTransferOperator

end Langlands.SyracuseMeasureBook
