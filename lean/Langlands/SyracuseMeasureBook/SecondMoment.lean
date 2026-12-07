import Langlands.SyracuseMeasureBook
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fixed-clock moments of the fair Syracuse cylinders

The carry floors of the words in one clock cell are distinct. Their suffix
products give a sum over split positions, and the coefficient bound for two
geometric laws controls this sum uniformly in the clock. Opposite Hölder
tilts then separate short clocks. On the long tail a single positive tilt
makes the row norms geometrically summable.

The increment identity follows from the stationary equation on the two first-gap
residue classes. On the first class its two-step recurrence has multiplier `1/4`
and affine parent map `x ↦ 4*x+1`. Iterating the correlation recurrence gives
the exact series on unit Haar at every positive depth.
-/

namespace Langlands.SyracuseMeasureBook

open Finset PowerSeries
open scoped PowerSeries
noncomputable section

/-- Probability generating function of one positive geometric gap. -/
def geomGapSeries (r : ℝ) : PowerSeries ℝ := PowerSeries.mk (gapWeight r)

private def tails (r : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => r ^ n

private def cumulative : PowerSeries ℝ := PowerSeries.mk 1

private lemma denom_tails (r : ℝ) : (1 - C r * X) * tails r = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [tails, coeff_zero_eq_constantCoeff_apply, constantCoeff_mk]
  | succ n => simp [tails, coeff_mk, coeff_one, pow_succ, mul_comm]

private lemma geom_eq (r : ℝ) : geomGapSeries r = C (1-r) * (X * tails r) := by
  ext n
  cases n with
  | zero => simp [geomGapSeries, gapWeight, coeff_zero_eq_constantCoeff_apply]
  | succ n => simp only [geomGapSeries, tails, gapWeight, coeff_mk, coeff_C_mul, coeff_succ_X_mul]

private lemma tail_eq (r : ℝ) : (1 - geomGapSeries r) * cumulative = tails r := by
  have h : 1 - geomGapSeries r = (1-X) * tails r := by
    rw [geom_eq, map_sub, map_one]
    linear_combination -(denom_tails r)
  rw [h, mul_right_comm, mul_comm (1-X), cumulative, mk_one_mul_one_sub_eq_one, one_mul]

private abbrev mixed (u v : ℝ) (m : ℕ) : PowerSeries ℝ :=
  ∑ j ∈ range m, geomGapSeries u ^ j * geomGapSeries v ^ (m-1-j)

private lemma diff_eq (u v : ℝ) (m : ℕ) :
    (geomGapSeries v ^ m - geomGapSeries u ^ m) * cumulative =
      mixed u v m * (tails u - tails v) := by
  have h := geom_sum₂_mul (geomGapSeries u) (geomGapSeries v) m
  change mixed u v m * _ = _ at h
  rw [← tail_eq u, ← tail_eq v]
  linear_combination cumulative * h

private abbrev PosCoeffs (F : PowerSeries ℝ) := ∀ n, 0 ≤ coeff n F

private lemma pos_mul {F G : PowerSeries ℝ} (hF : PosCoeffs F) (hG : PosCoeffs G) :
    PosCoeffs (F*G) := fun n => (coeff_mul n F G) ▸
      sum_nonneg fun a _ => mul_nonneg (hF a.1) (hG a.2)

private lemma pos_pow {F : PowerSeries ℝ} (hF : PosCoeffs F) (m : ℕ) : PosCoeffs (F^m) := by
  induction m with
  | zero => intro n; simp [coeff_one]; split <;> norm_num
  | succ m ih => rw [pow_succ]; exact pos_mul ih hF

private lemma geom_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) : PosCoeffs (geomGapSeries r) :=
  fun n => by simpa [geomGapSeries, coeff_mk] using gapWeight_nonneg hr hr' n

private lemma cdf_le_one {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m t : ℕ) :
    coeff t (geomGapSeries r ^ m * cumulative) ≤ 1 := by
  induction m with
  | zero => simp [cumulative, coeff_mk]
  | succ m ih =>
    have h := pos_mul (pos_pow (geom_pos hr hr') m)
      (F := geomGapSeries r ^ m) (G := tails r)
      (fun n => by simpa [tails, coeff_mk] using pow_nonneg hr.le n) t
    rw [← tail_eq, ← mul_assoc, mul_sub, mul_one, ← pow_succ, sub_mul, map_sub] at h
    linarith

/-- The difference of the two cumulative probabilities lies in the unit interval.
The larger continuation probability gives the stochastically larger clock. -/
theorem twoGeom_cumulative_order {u v : ℝ} (hv : 0 < v) (hvu : v < u) (hu : u < 1)
    (m t : ℕ) : coeff t ((geomGapSeries v ^ m - geomGapSeries u ^ m) * PowerSeries.mk (1 : ℕ → ℝ))
      ∈ Set.Icc 0 1 := by
  change coeff t ((geomGapSeries v ^ m - geomGapSeries u ^ m) * cumulative) ∈ _
  constructor
  · rw [diff_eq]
    apply pos_mul _ _ t
    · intro n
      simp only [mixed, map_sum]
      exact sum_nonneg fun j _ => pos_mul (pos_pow (geom_pos (hv.trans hvu) hu) j)
        (pos_pow (geom_pos hv (hvu.trans hu)) _) n
    · intro n
      simpa [tails, coeff_mk] using sub_nonneg.mpr (pow_le_pow_left₀ hv.le hvu.le n)
  · rw [sub_mul, map_sub]
    have h := pos_mul (pos_pow (geom_pos (hv.trans hvu) hu) m)
      (G := cumulative) (fun _ => zero_le_one) t
    linarith [cdf_le_one hv (hvu.trans hu) m t]

/-- The finite sum of mixed generating series, with the cumulative operator
`mk 1` representing division by `1-X` in the ring of formal power series. -/
theorem twoGeom_sum_series_eq {u v : ℝ} (hvu : v < u) (m : ℕ) :
    (∑ j ∈ range m, geomGapSeries u ^ j * geomGapSeries v ^ (m-j)) =
      C ((1-v)/(u-v)) * ((1-C u*X) *
        ((geomGapSeries v ^ m - geomGapSeries u ^ m) * PowerSeries.mk (1 : ℕ → ℝ))) := by
  have hg : (1-C u*X) * (tails u - tails v) = C (u-v) * (X * tails v) := by
    rw [mul_sub, denom_tails u, map_sub]
    linear_combination -(denom_tails v)
  have hc : C ((1-v)/(u-v)) * C (u-v) = (C (1-v) : PowerSeries ℝ) := by
    rw [← map_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hvu.ne')]
  have hsum : (∑ j ∈ range m, geomGapSeries u ^ j * geomGapSeries v ^ (m-j)) =
      mixed u v m * geomGapSeries v := by
    rw [mixed, sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [mul_assoc, ← pow_succ, show m-1-j+1 = m-j by have := mem_range.mp hj; omega]
  rw [hsum, ← show cumulative = PowerSeries.mk (1 : ℕ → ℝ) from rfl, diff_eq, mul_left_comm (1-C u*X),
    hg, mul_left_comm (C _), ← mul_assoc (C _) (C _), hc, ← geom_eq]

/-- At every fixed clock the entire sum over split positions costs a constant
independent of both the depth and the clock. -/
theorem twoGeom_sum_coeff_le {u v : ℝ} (hv : 0 < v) (hvu : v < u) (hu : u < 1)
    (m t : ℕ) :
    coeff t (∑ j ∈ range m, geomGapSeries u ^ j * geomGapSeries v ^ (m-j)) ≤
      (1-v)/(u-v) := by
  let D := (geomGapSeries v ^ m - geomGapSeries u ^ m) * PowerSeries.mk (1 : ℕ → ℝ)
  have hD n : coeff n D ∈ Set.Icc 0 1 := twoGeom_cumulative_order hv hvu hu m n
  have hX := pos_mul (F := X) (G := D) (fun n => by simp [coeff_X]; split <;> norm_num)
    (fun n => (hD n).1) t
  rw [twoGeom_sum_series_eq hvu, coeff_C_mul, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
  change (1-v)/(u-v) * (coeff t D - u * coeff t (X * D)) ≤ _
  have h := mul_nonneg (hv.trans hvu).le hX
  exact mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) (by linarith [(hD t).2])

/-! ## Packing the words in one clock cell -/

/-- Contribution of one total gap clock to the density relative to all residues. -/
def singleClockDensity (m t : ℕ) (x : ZMod (3^m)) : ℝ :=
  3^m * (1/2 : ℝ)^t * countClock m t (x.val : ℤ_[3])

private def floorIndex {m : ℕ} (a : Fin m → ℕ) : ℕ := wordNum (List.ofFn a) / 3^m

private lemma floors_inj (m t : ℕ) (x : ℤ_[3]) :
    Set.InjOn (floorIndex (m := m)) (↑(clockWords m t x) : Set _) := by
  intro a ha b hb he
  obtain ⟨hat, hap, hax⟩ := mem_clockWords.mp ha
  obtain ⟨hbt, hbp, hbx⟩ := mem_clockWords.mp hb
  simp only [wordCompat, wordClock, Fin.sum_ofFn, hat, hbt] at hax hbx
  exact List.ofFn_injective (wordNum_injective_of_length_and_clock
    (List.forall_mem_ofFn_iff.mpr hap) (List.forall_mem_ofFn_iff.mpr hbp) (by simp)
    (by simp [wordClock, Fin.sum_ofFn, hat, hbt])
    (Nat.ext_div_modEq he ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hax.symm.trans hbx))))

/-- At least half the words have a carry floor at least half the cell size
rounded down. This loses only an absolute factor for exponents near two. -/
private lemma cell_count_le {q : ℝ} (hq : 1 < q) (hq' : q ≤ 3)
    (m t : ℕ) (x : ℤ_[3]) :
    (countClock m t x : ℝ)^q ≤ 8 * ∑ a ∈ clockWords m t x,
      (1 + (wordNum (List.ofFn a) : ℝ)/3^m)^(q-1) := by
  classical
  let S := clockWords m t x
  let N := S.card
  let T := S.filter fun a => floorIndex a < N/2
  let U := S \ T
  have hT : T.card ≤ N/2 := by
    have hsub : T.image floorIndex ⊆ range (N/2) := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (mem_filter.mp ha).2
    have hinj : Set.InjOn floorIndex (↑T : Set _) :=
      (floors_inj m t x).mono (filter_subset _ _)
    simpa only [card_image_of_injOn hinj, card_range] using card_le_card hsub
  have hN : N ≤ 2 * U.card := by
    have h := card_sdiff_add_card_eq_card (filter_subset (fun a => floorIndex a < N/2) S)
    change U.card + T.card = N at h
    omega
  let F := fun a : Fin m → ℕ => (1 + (wordNum (List.ofFn a) : ℝ)/3^m)^(q-1)
  have hF a : 0 ≤ F a := Real.rpow_nonneg (by positivity) _
  have hword (a) (ha : a ∈ U) : (N:ℝ)^(q-1) ≤ 4 * F a := by
    obtain ⟨has, hnt⟩ := mem_sdiff.mp ha
    have hfloor : N/2 ≤ floorIndex a := le_of_not_gt fun h => hnt (mem_filter.mpr ⟨has,h⟩)
    have hnat : N ≤ 2*(1 + floorIndex a) := by omega
    have hdiv := Nat.cast_div_le (α := ℝ) (m := wordNum (List.ofFn a)) (n := 3^m)
    push_cast at hdiv
    have hsize : (N:ℝ) ≤ 2*(1 + (wordNum (List.ofFn a):ℝ)/3^m) := by
      have hh : (N:ℝ) ≤ 2*(1 + (floorIndex a:ℝ)) := by exact_mod_cast hnat
      unfold floorIndex at hh
      linarith
    have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : q-1 ≤ 2)
    norm_num at hc
    exact (Real.rpow_le_rpow (by positivity) hsize (by linarith : 0 ≤ q-1)).trans
      (by rw [Real.mul_rpow (by norm_num) (by positivity)]; exact mul_le_mul_of_nonneg_right hc (hF a))
  have hsum := sum_le_sum hword
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  change (N:ℝ)^q ≤ 8 * ∑ a ∈ S, F a
  have hsize : (N:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast hN
  have hp : 0 ≤ (N:ℝ)^(q-1) := Real.rpow_nonneg (by positivity) _
  have he : (N:ℝ)^q = (N:ℝ)^(q-1) * N := by
    simpa only [sub_add_cancel] using Real.rpow_add_one' (Nat.cast_nonneg N)
      (show q-1+1 ≠ 0 by linarith)
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hsize hp, hsum,
    sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := S) (t := T)) (fun a _ _ => hF a)]

private def suffixProduct {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : ℝ :=
  ∏ i, if j < i then (2:ℝ)^(a i)/3 else 1

private lemma suffix_nonneg {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : 0 ≤ suffixProduct a j :=
  prod_nonneg fun _ _ => by split <;> positivity

private lemma carry_suffix {m : ℕ} (a : Fin m → ℕ) :
    (wordNum (List.ofFn a) : ℝ)/3^m = (∑ j, suffixProduct a j)/3 := by
  induction a using Fin.consInduction with
  | elim0 => simp [wordNum]
  | @cons m e a ih =>
    have h0 : suffixProduct (Fin.cons e a) 0 = (2:ℝ)^(∑ i, a i)/3^m := by
      simp [suffixProduct, Fin.prod_univ_succ, prod_div_distrib, prod_pow_eq_pow_sum]
    have hs (j : Fin m) : suffixProduct (Fin.cons e a) j.succ = suffixProduct a j := by
      simp [suffixProduct, Fin.prod_univ_succ]
    rw [Fin.sum_univ_succ, h0]
    simp only [hs, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordNum, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, wordClock, Fin.sum_ofFn, pow_succ]
    field_simp at ih ⊢
    linarith

private lemma sum_power {ι : Type*} [Fintype ι] (F : ι → ℝ) (hF : ∀ i, 0 ≤ F i)
    {p : ℝ} (hp : 0 < p) : (∑ i, F i)^p ≤
      (Fintype.card ι : ℝ) ^ max (p-1) 0 * ∑ i, F i ^ p := by
  by_cases h : 1 ≤ p
  · simpa [max_eq_left (sub_nonneg.mpr h)] using
      Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ h (fun i _ => hF i)
  · rw [max_eq_right (by linarith), Real.rpow_zero, one_mul]
    suffices H : ∀ s : Finset ι, (∑ i ∈ s, F i)^p ≤ ∑ i ∈ s, F i ^ p from H _
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Real.zero_rpow hp.ne']
    | cons a s ha ih =>
      simp only [sum_cons]
      exact (Real.rpow_add_le_add_rpow (hF a) (sum_nonneg fun i _ => hF i) hp.le
        (by linarith)).trans (add_le_add_right ih _)

private lemma carry_rpow_le {q : ℝ} (hq : 1 < q) {m : ℕ} (a : Fin m → ℕ) :
    (1 + (wordNum (List.ofFn a) : ℝ)/3^m)^(q-1) ≤
      ((m:ℝ)+1)^max (q-2) 0 * (1 + ∑ j, suffixProduct a j ^ (q-1)) := by
  have h := sum_power (Fin.cons (1:ℝ) (suffixProduct a)) (by
    intro i; cases i using Fin.cases <;> simp [suffix_nonneg]) (sub_pos.mpr hq)
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.one_rpow, Fintype.card_fin,
    Nat.cast_succ, show q-1-1 = q-2 by ring] at h
  apply le_trans _ h
  rw [carry_suffix]
  have hn : 0 ≤ ∑ j, suffixProduct a j := sum_nonneg fun j _ => suffix_nonneg a j
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

private lemma coeff_tuple {m : ℕ} (r : Fin m → ℝ) (t : ℕ) :
    coeff t (∏ i, geomGapSeries (r i)) =
      ∑ a ∈ Finset.Nat.antidiagonalTuple m t, ∏ i, gapWeight (r i) (a i) := by
  classical
  rw [coeff_prod]
  apply sum_equiv Finsupp.equivFunOnFinite
  · intro a
    simp [Finset.Nat.mem_antidiagonalTuple]
  · intro a _
    simp [geomGapSeries, coeff_mk]

private lemma atom_le_one {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m t : ℕ) :
    coeff t (geomGapSeries r ^ m) ≤ 1 := by
  apply le_trans _ (cdf_le_one hr hr' m t)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (geomGapSeries r ^ m) * coeff j cumulative)]
  simpa [cumulative, coeff_mk] using single_le_sum (s := range (t+1))
    (fun i _ => pos_pow (geom_pos hr hr') m i) (by simp : t ∈ range (t+1))

private lemma sum_cells_le {m t : ℕ} (F : (Fin m → ℕ) → ℝ) (hF : ∀ a, 0 ≤ F a) :
    ∑ x : ZMod (3^m), ∑ a ∈ clockWords m t (x.val : ℤ_[3]), F a ≤
      ∑ a ∈ Finset.Nat.antidiagonalTuple m t, F a := by
  classical
  let out := fun a : Fin m → ℕ => PadicInt.toZModPow m (applySyracuseSim (List.ofFn a) 0)
  rw [← sum_fiberwise _ out F]
  apply sum_le_sum
  intro x _
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hF a)
  intro a ha
  obtain ⟨hs, _, hc⟩ := mem_clockWords.mp ha
  refine mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr hs, ?_⟩
  have h := wordCompat_iff_residue (List.ofFn a) (x.val : ℤ_[3]) 0
  rw [List.length_ofFn] at h
  simpa [out] using (h.mp hc).symm

private lemma mixed_suffix_row {u v p : ℝ}
    (htilt : ∀ e : ℕ, gapWeight v e * ((2:ℝ)^e/3)^p = gapWeight u e)
    (m t : ℕ) (j : Fin m) :
    ∑ a ∈ Finset.Nat.antidiagonalTuple m t, tupleWeight v a * suffixProduct a j ^ p =
      coeff t (geomGapSeries u ^ (m-1-j) * geomGapSeries v ^ (j.val+1)) := by
  classical
  let r := fun i : Fin m => if j < i then u else v
  have hprod : (∏ i, geomGapSeries (r i)) =
      geomGapSeries u ^ (m-1-j) * geomGapSeries v ^ (j.val+1) := by
    simp only [r, apply_ite geomGapSeries, prod_ite, prod_const]
    congr 2
    · rw [show univ.filter (j < ·) = Ioi j by ext; simp, Fin.card_Ioi]
    · rw [show univ.filter (fun i => ¬j < i) = Iic j by ext; simp, Fin.card_Iic]
  rw [← hprod, coeff_tuple]
  apply sum_congr rfl
  intro a _
  rw [tupleWeight, suffixProduct, ← Real.finsetProd_rpow _ _ (by intro i _; split <;> positivity),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : j < i <;> simp [r, hi, htilt]

private lemma row_budget {u v p : ℝ} (hv : 0 < v) (hvu : v < u) (hu : u < 1)
    (htilt : ∀ e : ℕ, gapWeight v e * ((2:ℝ)^e/3)^p = gapWeight u e) (m t : ℕ) :
    ∑ a ∈ Finset.Nat.antidiagonalTuple m t,
      tupleWeight v a * (1 + ∑ j, suffixProduct a j ^ p) ≤ 1 + (1-v)/(u-v) := by
  simp_rw [mul_add, mul_one, mul_sum, sum_add_distrib]
  apply add_le_add
  · unfold tupleWeight
    rw [← coeff_tuple (fun _ : Fin m => v) t]
    simpa using atom_le_one hv (hvu.trans hu) m t
  · rw [sum_comm]
    simp_rw [mixed_suffix_row htilt]
    rw [Fin.sum_univ_eq_sum_range (fun j => coeff t
      (geomGapSeries u ^ (m-1-j) * geomGapSeries v ^ (j+1)))]
    have h := twoGeom_sum_coeff_le hv hvu hu m t
    rw [map_sum, ← sum_range_reflect _ m] at h
    apply le_trans (le_of_eq _) h
    apply sum_congr rfl
    intro i hi
    rw [show m-(m-1-i) = i+1 by have := mem_range.mp hi; omega]

/-! ## Balancing the two geometric laws -/

/-- Clock tilt which makes the two one-gap normalizing masses agree. -/
def momentTilt (q : ℝ) : ℝ := (2 * (3:ℝ)^(q-1) - (2:ℝ)^q) / ((3:ℝ)^(q-1) - 1)

/-- Common one-gap mass at the moment tilt. -/
def momentGapMass (q : ℝ) : ℝ := momentTilt q / (2-momentTilt q)

private lemma pow_rpow_swap {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x^n)^p = (x^p)^n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

private lemma balanced_weights {q : ℝ} (hq : 1 < q) {z : ℝ} (hz : z = momentTilt q)
    {u v A : ℝ} (hU : u = z/2) (hV : v = z/(2:ℝ)^q) (hA : A = z/(2-z))
    (hu : u < 1) :
    (∀ e : ℕ, 0 < e → A * gapWeight v e = (3:ℝ)^(q-1) * v^e) ∧
    (∀ e : ℕ, gapWeight v e * ((2:ℝ)^e/3)^(q-1) = gapWeight u e) := by
  let B := (3:ℝ)^(q-1)
  let K := (2:ℝ)^q
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (by linarith)
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hbal : z*(B-1) = 2*B-K := by
    rw [hz]; exact div_mul_cancel₀ _ (by linarith)
  have hKz : v*K = z := by rw [hV]; exact div_mul_cancel₀ _ hK.ne'
  have hnz : 2-z ≠ 0 := by linarith
  have hAv : A*(1-v) = B*v := by
    rw [hA]
    field_simp [hnz]
    nlinarith [congrArg (· * v) hbal]
  have hp : (2:ℝ)^(q-1) = K/2 := by rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have hb : v*(2:ℝ)^(q-1) = u := by rw [hp]; linarith
  have hconst : (1-v)*(2:ℝ)^(q-1) = (1-u)*B := by
    rw [hp]; nlinarith [hbal,hKz]
  constructor
  · intro e he
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [gapWeight, pow_succ, ← mul_assoc, hAv]; ring
  · intro e
    cases e with
    | zero => simp [gapWeight]
    | succ n =>
      rw [gapWeight, gapWeight, Real.div_rpow (by positivity) (by norm_num),
        pow_rpow_swap (by norm_num), pow_succ]
      change _ * (_ / B) = _
      have hn := congrArg (· ^ n) hb
      rw [mul_pow] at hn
      field_simp [show B ≠ 0 by linarith]
      linear_combination (v^n * ((2:ℝ)^(q-1))^n) * hconst + ((1-u)*B) * hn

private lemma scaled_clock (q z : ℝ) (m t : ℕ) :
    (3^m : ℝ)⁻¹ * z^t * ((3:ℝ)^m * (1/2:ℝ)^t)^q =
      ((3:ℝ)^(q-1))^m * (z/(2:ℝ)^q)^t := by
  rw [Real.mul_rpow (by positivity) (by positivity), pow_rpow_swap (by norm_num),
    pow_rpow_swap (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one,
    one_div, Real.inv_rpow (by norm_num), div_pow, div_pow, inv_pow]
  ring

private lemma clock_moment {q : ℝ} (hq : 1 < q) (hq' : q ≤ 3)
    {u v : ℝ} (hU : u = momentTilt q/2) (hV : v = momentTilt q/(2:ℝ)^q)
    (hv : 0 < v) (hvu : v < u) (hu : u < 1) (m t : ℕ) :
    (3^m : ℝ)⁻¹ * (∑ x, singleClockDensity m t x ^ q) ≤
      (8 * (1 + (1-v)/(u-v))) * ((m:ℝ)+1)^max (q-2) 0 *
      momentGapMass q ^ m / momentTilt q ^ t := by
  classical
  let z := momentTilt q
  let A := momentGapMass q
  let B := (3:ℝ)^(q-1)
  let L := ((m:ℝ)+1)^max (q-2) 0
  let R := fun a : Fin m → ℕ => 1 + ∑ j, suffixProduct a j ^ (q-1)
  have hR a : 0 ≤ R a := by
    have := sum_nonneg (s := univ) (fun j _ => Real.rpow_nonneg (suffix_nonneg a j) (q-1))
    dsimp [R]; linarith
  have hz : 0 < z := by change 0 < momentTilt q; linarith
  have hA : 0 < A := div_pos hz (by change 0 < 2-momentTilt q; linarith)
  have hL : 0 ≤ L := by positivity
  obtain ⟨hw, hr⟩ := balanced_weights hq rfl hU hV (A := A) rfl hu
  have hword {x : ℤ_[3]} {a : Fin m → ℕ} (ha : a ∈ clockWords m t x) :
      B^m * v^t = A^m * tupleWeight v a := by
    obtain ⟨hs, hp, _⟩ := mem_clockWords.mp ha
    have hh := prod_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => hw (a i) (hp i))
    simpa [tupleWeight, prod_mul_distrib, prod_pow_eq_pow_sum, hs, B] using hh.symm
  let scale := (3^m : ℝ)⁻¹ * z^t
  have hcell (x : ZMod (3^m)) : scale * singleClockDensity m t x ^ q ≤
      (8*L*A^m) * ∑ a ∈ clockWords m t (x.val : ℤ_[3]), tupleWeight v a * R a := by
    rw [singleClockDensity, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
    change ((3^m : ℝ)⁻¹ * z^t * _) * _ ≤ _
    rw [scaled_clock q z, ← hV]
    change (B^m * v^t) * _ ≤ _
    have hBV : 0 ≤ B^m*v^t := by dsimp [B]; positivity
    apply (mul_le_mul_of_nonneg_left (cell_count_le hq hq' m t _) hBV).trans
    rw [mul_left_comm, mul_sum, mul_assoc 8, mul_sum, ← mul_sum, mul_assoc 8]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    rw [hword ha]
    have h := mul_le_mul_of_nonneg_left (carry_rpow_le hq a)
      (mul_nonneg (pow_nonneg hA.le m) (tupleWeight_nonneg hv (hvu.trans hu) a))
    dsimp only [L, R] at *
    linarith only [h]
  have hbudget := (sum_cells_le (fun a : Fin m → ℕ => tupleWeight v a * R a)
    (fun a => mul_nonneg (tupleWeight_nonneg hv (hvu.trans hu) a) (hR a)) (t := t)).trans
    (row_budget hv hvu hu hr m t)
  have htotal := (sum_le_sum (s := univ) (fun x _ => hcell x))
  rw [← mul_sum, ← mul_sum] at htotal
  apply (le_div_iff₀ (pow_pos hz t)).mpr
  have H := htotal.trans (mul_le_mul_of_nonneg_left hbudget
    (mul_nonneg (mul_nonneg (by norm_num) hL) (pow_nonneg hA.le _)))
  dsimp only [scale, z, L, A] at H
  linarith only [H]

private def slopeB : ℝ := 3*Real.log 3-4*Real.log 2

private lemma slope_bounds : 1/2 ≤ slopeB ∧ slopeB ≤ 1 := by
  dsimp [slopeB]
  constructor <;> linarith only [Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma log_remainder {y : ℝ} (hy : |y| ≤ 1/2) :
    |Real.log (1+y)-y| ≤ 2*y^2 := by
  have hl := (abs_le.mp hy).1
  have hp : 0 < 1+y := by linarith
  have hi := Real.one_sub_inv_le_log_of_pos hp
  have hu := Real.log_le_sub_one_of_pos hp
  rw [abs_of_nonpos (by linarith)]
  apply le_trans (b := y^2/(1+y))
  · apply (le_div_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi hp.le,inv_mul_cancel₀ hp.ne']
  · apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg y)]

/-- Uniform exponential remainder for `a^r`, together with its Lipschitz
bound. The later quotient uses both bounds to control its denominator. -/
private lemma exp_remainder {a r L : ℝ} (ha : 0 < a) (hlog : |Real.log a| ≤ L)
    (hr : L*|r| ≤ 1) :
    |a^r-1| ≤ 2*L*|r| ∧ |a^r-1-Real.log a*r| ≤ L^2*r^2 := by
  have hx : |Real.log a*r| ≤ L*|r| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
  rw [Real.rpow_def_of_pos ha]
  constructor
  · linarith only [Real.abs_exp_sub_one_le (hx.trans hr),hx]
  · apply (Real.abs_exp_sub_one_sub_id_le (hx.trans hr)).trans
    simpa [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

private lemma tilt_estimates {q : ℝ} (hq : |q-2| ≤ 1/100) :
    0 < momentTilt q ∧ momentTilt q < 2 ∧
    1/8 ≤ momentTilt q/2 - momentTilt q/(2:ℝ)^q ∧
    |Real.log (momentTilt q) - slopeB*(q-2)/2| ≤ 32*(q-2)^2 ∧
    |Real.log (momentGapMass q) - slopeB*(q-2)| ≤ 64*(q-2)^2 := by
  let r := q-2
  let U := (3:ℝ)^r
  let V := (2:ℝ)^r
  let y := momentTilt q-1
  have h3 : |Real.log 3| ≤ 2 := by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]; linarith only [Real.log_three_lt_d9]
  have h2 : |Real.log 2| ≤ 1 := by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]; linarith only [Real.log_two_lt_d9]
  change |r| ≤ 1/100 at hq
  obtain ⟨hU,hE⟩ := exp_remainder (r := r) (by norm_num : (0:ℝ)<3) h3 (by linarith)
  obtain ⟨hV,hF⟩ := exp_remainder (r := r) (by norm_num : (0:ℝ)<2) h2 (by linarith)
  change |U-1| ≤ _ at hU
  change |V-1| ≤ _ at hV
  change |U-1-Real.log 3*r| ≤ _ at hE
  change |V-1-Real.log 2*r| ≤ _ at hF
  have hB : (3:ℝ)^(q-1) = 3*U := by
    rw [show q-1 = r+1 by dsimp [r]; ring,Real.rpow_add_one (by norm_num),mul_comm]
  have hK : (2:ℝ)^q = 4*V := by
    rw [show q = r+2 by dsimp [r]; ring,Real.rpow_add (by norm_num)]
    norm_num; ring
  have hd : 1 ≤ 3*U-1 := by linarith [(abs_le.mp hU).1]
  have hz : y*(3*U-1) = 3*U+1-4*V := by
    dsimp only [y,momentTilt]; rw [hB,hK]
    field_simp [show 3*U-1 ≠ 0 by linarith]; ring
  have hlin : (y-slopeB*r/2)*(3*U-1) =
      3*(U-1-Real.log 3*r)-4*(V-1-Real.log 2*r)-(3/2)*slopeB*r*(U-1) := by
    dsimp only [slopeB]; linear_combination hz
  have hs₀ : 0 ≤ slopeB := by linarith only [slope_bounds.1]
  have hrest : |(3/2)*slopeB*r*(U-1)| ≤ 6*r^2 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hs₀,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
    calc
      _ ≤ (3/2)*1*|r| * (2*2*|r|) := by gcongr; exact slope_bounds.2
      _ = _ := by rw [← sq_abs r]; ring
  have herr : |y-slopeB*r/2| ≤ 22*r^2 := by
    apply (le_mul_of_one_le_right (abs_nonneg _) hd).trans
    rw [← abs_of_nonneg (by linarith : 0 ≤ 3*U-1),← abs_mul,hlin]
    have h := abs_sub (3*(U-1-Real.log 3*r)-4*(V-1-Real.log 2*r)) ((3/2)*slopeB*r*(U-1))
    have h' := abs_sub (3*(U-1-Real.log 3*r)) (4*(V-1-Real.log 2*r))
    rw [abs_mul,abs_mul (4:ℝ)] at h'
    norm_num at h'
    linarith only [h,h',hrest,hE,hF]
  have hbr : |slopeB*r/2| ≤ |r|/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg hs₀,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) slope_bounds.2) (by norm_num)
  have hy : |y| ≤ |r| := by
    have h := abs_add_le (y-slopeB*r/2) (slopeB*r/2)
    rw [sub_add_cancel] at h
    nlinarith only [h,herr,hbr,mul_le_mul_of_nonneg_right hq (abs_nonneg r),sq_abs r]
  have hysq : y^2 ≤ r^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hy' : |y| ≤ 1/2 := by linarith
  have hplus := log_remainder hy'
  have hminus := log_remainder (y := -y) (by simpa only [abs_neg] using hy')
  have hZ : momentTilt q = 1+y := by dsimp [y]; ring
  have hlo := (abs_le.mp hy).1
  have hhi := (abs_le.mp hy).2
  have pos : 0 < momentTilt q := by rw [hZ]; linarith
  have lt : momentTilt q < 2 := by rw [hZ]; linarith
  refine ⟨pos,lt,?_,?_,?_⟩
  · rw [hK,hZ]
    have hvlo : 9/10 ≤ V := by linarith [(abs_le.mp hV).1]
    rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < 4*V)]
    nlinarith only [mul_le_mul_of_nonneg_right hvlo (by linarith : 0 ≤ (1+y)/2-1/8),hlo,hq]
  · rw [hZ]
    change |Real.log (1+y)-slopeB*r/2| ≤ 32*r^2
    apply (abs_sub_le _ y _).trans
    linarith only [hplus,herr,hysq,sq_nonneg r]
  · rw [momentGapMass, Real.log_div pos.ne' (sub_pos.mpr lt).ne',hZ,show 2-(1+y) = 1+(-y) by ring]
    have ha := abs_le.mp hplus
    have hb := abs_le.mp hminus
    have he := abs_le.mp herr
    apply abs_le.mpr
    constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2,he.1,he.2,hysq,sq_nonneg r]

/-- Uniform real moments on a fixed closed neighborhood of two. The factor
depending on the depth is present only on the upper side of the critical exponent. -/
theorem singleClock_rpow_moment_le {q : ℝ} (hq : q ∈ Set.Icc (2-1/100) (2+1/100)) (m t : ℕ) :
    (3^m : ℝ)⁻¹ * (∑ x, singleClockDensity m t x ^ q) ≤
      72 * ((m:ℝ)+1)^max (q-2) 0 * momentGapMass q ^ m / momentTilt q ^ t := by
  let u := momentTilt q/2
  let v := momentTilt q/(2:ℝ)^q
  obtain ⟨hz,hz',hgap,_,_⟩ := tilt_estimates (q := q) (abs_le.mpr (by
    constructor <;> linarith [hq.1,hq.2]))
  change 1/8 ≤ u-v at hgap
  have hv : 0 < v := div_pos hz (Real.rpow_pos_of_pos (by norm_num) _)
  have hu : u < 1 := by dsimp [u]; linarith
  have hC : (1-v)/(u-v) ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  apply (clock_moment (by linarith [hq.1] : 1 < q) (by linarith [hq.2]) (u := u) (v := v)
    rfl rfl hv (by linarith) hu m t).trans
  have hA : 0 < momentGapMass q := div_pos hz (sub_pos.mpr hz')
  gcongr
  linarith

open Filter Topology

/-! ## Pairing conjugate moments -/

private abbrev recip (h : ℝ) : ℝ := 1/2-h
private def tiltLog (h : ℝ) := recip h * Real.log (momentTilt (recip h)⁻¹)
private def massLog (h : ℝ) := recip h * Real.log (momentGapMass (recip h)⁻¹)
private abbrev radius : ℝ := 1/100000
private abbrev curvature : ℝ := 6002

private lemma recip_bounds {h : ℝ} (hh : |h| ≤ radius) :
    2/5 ≤ recip h ∧ recip h ≤ 1 ∧ |(recip h)⁻¹-2| ≤ 5*|h| := by
  have hb := abs_le.mp hh
  dsimp only [radius] at hb
  have ha : 2/5 ≤ recip h := by dsimp [recip]; linarith
  refine ⟨ha,by dsimp [recip]; linarith,?_⟩
  have hr : ((recip h)⁻¹-2)*recip h = 2*h := by
    rw [sub_mul,inv_mul_cancel₀ (by linarith : recip h ≠ 0)]
    dsimp [recip]; ring
  have H := congrArg abs hr
  rw [abs_mul,abs_of_pos (by linarith : 0 < recip h),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  nlinarith only [H,mul_le_mul_of_nonneg_left ha (abs_nonneg ((recip h)⁻¹-2))]

private lemma log_controls {h : ℝ} (hh : |h| ≤ radius) :
    |tiltLog h - slopeB*h| ≤ 2000*h^2 ∧ |massLog h - 2*slopeB*h| ≤ 2000*h^2 := by
  let a := recip h
  let r := a⁻¹-2
  obtain ⟨ha,ha',hr⟩ := recip_bounds hh
  change |r| ≤ 5*|h| at hr
  have hnear : |r| ≤ 1/100 := by dsimp [radius] at hh; linarith
  obtain ⟨_,_,_,hz,hA⟩ := tilt_estimates hnear
  have hab : a*r = 2*h := by
    dsimp only [r]; rw [mul_sub,mul_inv_cancel₀ (by change recip h ≠ 0; linarith)]
    dsimp [a,recip]; ring
  have hr' : r^2 ≤ 25*h^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [mul_pow,sq_abs,sq_abs] at H
    linarith only [H]
  have h₁ : tiltLog h - slopeB*h = a*(Real.log (momentTilt a⁻¹)-slopeB*r/2) := by
    dsimp only [tiltLog]; change a*_ - _ = _
    linear_combination (slopeB/2)*hab
  have h₂ : massLog h - 2*slopeB*h = a*(Real.log (momentGapMass a⁻¹)-slopeB*r) := by
    dsimp only [massLog]; change a*_ - _ = _
    linear_combination slopeB*hab
  rw [h₁,h₂,abs_mul,abs_mul,abs_of_pos (by change 0 < recip h; linarith : 0 < a)]
  constructor
  · apply (mul_le_of_le_one_left (abs_nonneg _) ha').trans
    nlinarith only [hz,hr',sq_nonneg h]
  · apply (mul_le_of_le_one_left (abs_nonneg _) ha').trans
    nlinarith only [hA,hr',sq_nonneg h]

private def mean {m : ℕ} (f : ZMod (3^m) → ℝ) := (3^m : ℝ)⁻¹ * ∑ x, f x

private def momentNorm {m : ℕ} (a : ℝ) (f : ZMod (3^m) → ℝ) :=
  (mean fun x => f x ^ a⁻¹)^a

private lemma norm_holder {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (f g : ZMod (3^m) → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    mean (fun x => f x*g x) ≤ momentNorm a f * momentNorm b g := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := f) (g := g)
    (Real.HolderConjugate.inv_inv ha hb hab) (fun x _ => hf x) (fun x _ => hg x)
  simp only [one_div, inv_inv] at h
  have hF := sum_nonneg (s := univ) fun i _ => Real.rpow_nonneg (hf i) a⁻¹
  have hG := sum_nonneg (s := univ) fun i _ => Real.rpow_nonneg (hg i) b⁻¹
  unfold mean momentNorm
  dsimp only [mean]
  rw [Real.mul_rpow (by positivity) hF, Real.mul_rpow (by positivity) hG]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3^m:ℝ)⁻¹)).trans_eq
  conv_lhs => lhs; rw [← Real.rpow_one ((3^m:ℝ)⁻¹), ← hab, Real.rpow_add (by positivity)]
  ring

private lemma log_cost {h : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    2*|h| *Real.log ((m:ℝ)+1) ≤ 4 + 2*m*h^2 := by
  let s := Real.sqrt ((m:ℝ)+1)
  have hs : s^2 = (m:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hlog := Real.log_le_rpow_div (show 0 ≤ (m:ℝ)+1 by positivity) (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at hlog
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (|h| *s)^2 = h^2*((m:ℝ)+1) := by rw [mul_pow, sq_abs,hs]
  nlinarith only [sq_nonneg (|h| *s-2), h₁,
    mul_le_mul_of_nonneg_right (show Real.log ((m:ℝ)+1) ≤ 2*s by dsimp [s]; linarith) (abs_nonneg h),
    mul_le_mul_of_nonneg_right hM (sq_nonneg h)]

private lemma norm_envelope {h : ℝ} (hh : |h| ≤ radius) (m t : ℕ) (hm : 1 ≤ m) :
    momentNorm (recip h) (singleClockDensity m t) ≤
      Real.exp (Real.log 72 + 4 + 2*m*h^2 + m*massLog h - t*tiltLog h) := by
  let a := recip h
  let q := a⁻¹
  obtain ⟨halo,ha1,hr⟩ := recip_bounds hh
  have ha : 0 < a := by change 0 < recip h; linarith
  have hnear : |q-2| ≤ 1/100 := by dsimp only [radius] at hh; change |q-2| ≤ _ at hr; linarith
  obtain ⟨hz',hZ,_,_,_⟩ := tilt_estimates hnear
  have hA : 0 < momentGapMass q := div_pos hz' (sub_pos.mpr hZ)
  have hqa : q*a=1 := inv_mul_cancel₀ ha.ne'
  have hN : 0 ≤ mean (fun x => singleClockDensity m t x ^ q) := by
    apply mul_nonneg (by positivity); apply sum_nonneg; intro x _
    exact Real.rpow_nonneg (by dsimp [singleClockDensity]; positivity) _
  have hnorm := Real.rpow_le_rpow hN (singleClock_rpow_moment_le (q := q) (by
    constructor <;> linarith [(abs_le.mp hnear).1,(abs_le.mp hnear).2]) m t) ha.le
  apply hnorm.trans
  have hM : 0 < (m:ℝ)+1 := by positivity
  have hlog := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m:ℝ)+1)
  have hex : max (q-2) 0 * a ≤ 2*|h| := by
    rw [max_mul_of_nonneg _ _ ha.le]
    apply max_le
    · dsimp only [a,recip] at hqa ⊢
      nlinarith only [hqa, le_abs_self h]
    · rw [zero_mul]; positivity
  rw [Real.rpow_def_of_pos (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hM,Real.log_pow,Real.log_pow,Real.exp_le_exp]
  change _ ≤ _ + _ + _ + m*(a*Real.log (momentGapMass q)) - t*(a*Real.log (momentTilt q))
  nlinarith only [mul_le_mul_of_nonneg_right hex hlog,log_cost (h := h) hm,
    mul_le_mul_of_nonneg_right ha1 (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 72))]

private abbrev logC : ℝ := Real.log 72 + 4

private lemma clock_norm_bounds (h : ℝ) (hh : |h| ≤ radius) :
      0 < recip h ∧ (∀ m t : ℕ, 1 ≤ m → t ≤ 2*m →
        momentNorm (recip h) (singleClockDensity m t) ≤
          Real.exp (logC + curvature*m*h^2 + (2*m-t)*slopeB*h)) ∧
      (∀ m t : ℕ, 1 ≤ m → 2*m ≤ t → 0 ≤ h →
        momentNorm (recip h) (singleClockDensity m t) ≤
          Real.exp (logC + curvature*m*h^2 - (t-2*m)*(slopeB/2)*h)) := by
  obtain ⟨hz,ha⟩ := log_controls hh
  have hn := norm_envelope hh
  have hk : (0:ℝ) < 2000 := by norm_num
  have hz₁ := (abs_le.mp hz).1
  have ha₂ := (abs_le.mp ha).2
  refine ⟨by linarith [(recip_bounds hh).1], ?_, ?_⟩
  · intro m t hm ht
    apply (hn m t hm).trans
    apply Real.exp_le_exp.mpr
    have ht' : (t:ℝ) ≤ 2*m := by exact_mod_cast ht
    nlinarith only [mul_le_mul_of_nonneg_left ha₂ (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hz₁ (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right ht' (mul_nonneg hk.le (sq_nonneg h))]
  · intro m t hm ht hh₀
    apply (hn m t hm).trans
    apply Real.exp_le_exp.mpr
    have ht' : (2:ℝ)*m ≤ t := by exact_mod_cast ht
    have hsmall : h*4000 ≤ slopeB := by
      rw [abs_of_nonneg hh₀] at hh
      dsimp only [radius] at hh
      linarith only [hh,slope_bounds.1]
    have hlow : slopeB/2*h ≤ tiltLog h := by nlinarith [mul_le_mul_of_nonneg_right hsmall hh₀]
    nlinarith only [mul_le_mul_of_nonneg_left ha₂ (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hz₁ (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr ht')]

private lemma single_nonneg (m t : ℕ) (x : ZMod (3^m)) : 0 ≤ singleClockDensity m t x := by
  unfold singleClockDensity
  positivity

/-- Gaussian decay of short-clock overlaps with rate `1/400000`. -/
theorem shortClock_inner_le_exp_neg :
    ∀ m s t : ℕ, 1 ≤ m → m ≤ s → s ≤ 2*m → m ≤ t → t ≤ 2*m →
      (3^m : ℝ)⁻¹ * (∑ x, singleClockDensity m s x * singleClockDensity m t x) ≤
        Real.exp (2*(Real.log 72 + 4)) * Real.exp (-(1/400000)*((t-s:ℝ)^2/m)) := by
  have hε : 0 < radius := by norm_num [radius]
  intro m s t hm hs hs' ht ht'
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let d := (t:ℝ)-s
  let h := radius*d/m
  have hd : |d| ≤ (m:ℝ) := by
    apply abs_le.mpr
    dsimp [d]
    have hs₁ : (m:ℝ) ≤ s := by exact_mod_cast hs
    have ht₁ : (m:ℝ) ≤ t := by exact_mod_cast ht
    have hs₂ : (s:ℝ) ≤ 2*m := by exact_mod_cast hs'
    have ht₂ : (t:ℝ) ≤ 2*m := by exact_mod_cast ht'
    constructor <;> linarith
  have hh : |h| ≤ radius := by
    rw [abs_div,abs_mul,abs_of_pos hε,abs_of_pos hm₀]
    apply (div_le_iff₀ hm₀).mpr
    exact mul_le_mul_of_nonneg_left hd hε.le
  obtain ⟨hp, hp', _⟩ := clock_norm_bounds h hh
  obtain ⟨hn, hn', _⟩ := clock_norm_bounds (-h) (by simpa using hh)
  have hmul := norm_holder hn hp (by unfold recip; ring) _ _ (single_nonneg m s) (single_nonneg m t)
  apply (hmul.trans (mul_le_mul (hn' m s hm hs') (hp' m t hm ht')
    (Real.rpow_nonneg (mul_nonneg (by positivity) (sum_nonneg fun x _ => Real.rpow_nonneg
      (single_nonneg m t x) _)) _) (Real.exp_pos _).le)).trans
  rw [← Real.exp_add, ← Real.exp_add,Real.exp_le_exp]
  have hscale : h*(m:ℝ) = radius*d := div_mul_cancel₀ _ hm₀.ne'
  dsimp only [logC]
  rw [show -(1/400000:ℝ)*((t-s:ℝ)^2/m) = -(1/400000)*d^2/m by ring,
    ← sub_le_iff_le_add', le_div_iff₀ hm₀]
  have hsq := congrArg (· ^ 2) hscale
  have hb := congrArg (· * (slopeB*d)) hscale
  dsimp only [radius,d,curvature] at hsq hb ⊢
  nlinarith only [hsq,hb,mul_le_mul_of_nonneg_right slope_bounds.1 (sq_nonneg ((t:ℝ)-s))]

/-! ## Summing the short and long clock rows -/

private lemma geom_budget {c M : ℝ} (hc : 0 < c) (hM : 1 ≤ M) (S : Finset ℕ) :
    ∑ n ∈ S, Real.exp (-c*(n:ℝ)/M) ≤ (1+1/c)*M := by
  let a := Real.exp (-c/M)
  have hM₀ : 0 < M := by linarith
  have ha : a < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hM₀)
  have he (n : ℕ) : Real.exp (-c*(n:ℝ)/M) = a^n := by
    rw [show -c*(n:ℝ)/M = (n:ℝ)*(-c/M) by ring, Real.exp_nat_mul]
  simp_rw [he]
  apply (sum_le_hasSum S (fun n _ => pow_nonneg (Real.exp_pos _).le n)
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le ha)).trans
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr ha)]
  have h := Real.add_one_le_exp (c/M)
  have hprod : Real.exp (c/M)*a = 1 := by rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  have ha₀ : 0 < a := Real.exp_pos _
  have H := mul_le_mul_of_nonneg_right h ha₀.le
  rw [hprod] at H
  have hscale : (c/M)*M=c := div_mul_cancel₀ _ hM₀.ne'
  have hh : c ≤ (M+c)*(1-a) := by
    nlinarith [mul_le_mul_of_nonneg_right H hM₀.le,
      congrArg (· * a) hscale]
  apply (le_of_mul_le_mul_right (a := c) _ hc)
  field_simp [hc.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr hM) (mul_nonneg hc.le (sub_nonneg.mpr ha.le))]

private lemma gaussian_row {c : ℝ} (hc : 0 < c) (m s : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) :
    ∑ t ∈ S, Real.exp (-c*((t-s:ℝ)^2/m)) ≤
      2 * Real.exp c * (1+1/c) * Real.sqrt m := by
  let M := Real.sqrt (m:ℝ)
  have hM : 1 ≤ M := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hM₀ : 0 < M := by linarith
  have hsq : M^2 = (m:ℝ) := Real.sq_sqrt (by positivity)
  let F := fun t : ℕ => Real.exp (-c*((t-s:ℝ)^2/m))
  have side (T : Finset ℕ) (f : ℕ → ℕ) (hinj : Set.InjOn f T)
      (he : ∀ t ∈ T, ((f t:ℝ))^2 = ((t:ℝ)-s)^2) :
      ∑ t ∈ T, F t ≤ Real.exp c*((1+1/c)*M) := by
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (geom_budget hc hM (T.image f)) (Real.exp_pos _).le)
    rw [sum_image hinj,sum_mul]
    apply sum_le_sum
    intro t ht
    dsimp only [F]
    rw [← Real.exp_add,Real.exp_le_exp, ← he t ht, ← hsq]
    field_simp [hM₀.ne']
    nlinarith only [mul_nonneg hc.le (sq_nonneg ((f t:ℝ)-M/2)), mul_nonneg hc.le (sq_nonneg M)]
  let L := S.filter (· ≤ s)
  let R := S.filter (¬ · ≤ s)
  have hl := side L (fun t => s-t) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    dsimp at he; omega) (by
      intro t ht; rw [Nat.cast_sub (mem_filter.mp ht).2]; ring)
  have hr := side R (fun t => t-s) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    dsimp at he; omega) (by
      intro t ht; rw [Nat.cast_sub (by have := (mem_filter.mp ht).2; omega)])
  change ∑ t ∈ S, F t ≤ _
  rw [← sum_filter_add_sum_filter_not S (· ≤ s)]
  change ∑ t ∈ L, F t + ∑ t ∈ R, F t ≤ _
  dsimp only [M] at hl hr
  linarith only [hl,hr]

private lemma energy_sum {m : ℕ} (S : Finset ℕ) (V : ℕ → ZMod (3^m) → ℝ) :
    mean (fun x => (∑ t ∈ S, V t x)^2) =
      ∑ s ∈ S, ∑ t ∈ S, mean (fun x => V s x * V t x) := by
  unfold mean
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]

private lemma short_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      mean (fun x => (∑ t ∈ Ico m (2*m), singleClockDensity m t x)^2) ≤
        C * (m:ℝ)^(3/2:ℝ) := by
  let c : ℝ := 1/400000
  have hc : 0 < c := by norm_num [c]
  have H := shortClock_inner_le_exp_neg
  let D := Real.exp (2*logC)
  have hD : 0 < D := Real.exp_pos _
  refine ⟨D*(2*Real.exp c*(1+1/c)),by positivity,?_⟩
  intro m hm
  rw [energy_sum]
  let S := Ico m (2*m)
  have row (s : ℕ) (hs : s ∈ S) : (∑ t ∈ S, mean fun x => singleClockDensity m s x *
      singleClockDensity m t x) ≤ D*(2*Real.exp c*(1+1/c)*Real.sqrt m) := by
    apply (sum_le_sum fun t ht => H m s t hm (mem_Ico.mp hs).1 (mem_Ico.mp hs).2.le
      (mem_Ico.mp ht).1 (mem_Ico.mp ht).2.le).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (gaussian_row hc m s hm S) hD.le
  apply (sum_le_sum row).trans_eq
  have hn : S.card = m := by simp [S,Nat.card_Ico]; omega
  rw [sum_const, nsmul_eq_mul, hn,show (3/2:ℝ) = 1/2+1 by norm_num,
    Real.rpow_add_one' (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  ring

private lemma l2_le_norm {m : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (f : ZMod (3^m) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    momentNorm (1/2) f ≤ momentNorm a f := by
  let w := (3^m:ℝ)⁻¹
  have hw : 0 < w := by positivity
  have hsum : (∑ _ : ZMod (3^m), w) = 1 := by simp [w,ZMod.card]
  have hp : 1 ≤ a⁻¹/2 := by rw [le_div_iff₀ (by norm_num), le_inv_comm₀ (by norm_num) ha]; linarith
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ => w) (fun x => f x ^ (2:ℝ))
    (fun _ _ => hw.le) hsum (fun x _ => Real.rpow_nonneg (hf x) _) hp
  have hF : 0 ≤ ∑ x, w*f x^(2:ℝ) := sum_nonneg fun x _ => mul_nonneg hw.le (Real.rpow_nonneg (hf x) _)
  have H := Real.rpow_le_rpow (Real.rpow_nonneg hF _) h ha.le
  rw [← Real.rpow_mul hF,show a⁻¹/2*a = 1/2 by field_simp] at H
  simp_rw [← Real.rpow_mul (hf _), show 2*(a⁻¹/2) = a⁻¹ by ring] at H
  simpa only [momentNorm,mean,one_div,inv_inv,← mul_sum] using H

private lemma long_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ S : Finset ℕ,
      mean (fun x => (∑ n ∈ S, singleClockDensity m (n+2*m) x)^2) ≤ C*m := by
  let η := radius
  let K := curvature
  have hη : 0 < η := by norm_num [η,radius]
  let c := slopeB/2*η
  let D := Real.exp (logC + K*η^2)
  have hc : 0 < c := mul_pos (by linarith only [slope_bounds.1]) hη
  have hD : 0 < D := Real.exp_pos _
  refine ⟨(D*(1+1/c))^2,by positivity,?_⟩
  intro m hm S
  let M := Real.sqrt (m:ℝ)
  have hM : 1 ≤ M := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hM₀ : 0 < M := by linarith
  have hsq : M^2 = (m:ℝ) := Real.sq_sqrt (by positivity)
  let h := η/M
  have hh : 0 < h := div_pos hη hM₀
  have hh' : |h| ≤ η := by rw [abs_of_pos hh]; exact div_le_self hη.le hM
  obtain ⟨ha,_,hl⟩ := clock_norm_bounds h hh'
  let w := fun n : ℕ => D * Real.exp (-c*n/M)
  let V := fun n => singleClockDensity m (n+2*m)
  have hnorm (n : ℕ) : momentNorm (1/2) (V n) ≤ w n := by
    apply (l2_le_norm ha (by dsimp [recip]; linarith) _ (single_nonneg m (n+2*m))).trans
    apply (hl m (n+2*m) hm (by omega) hh.le).trans_eq
    dsimp only [w,D,c,h]
    rw [← Real.exp_add]
    push_cast
    rw [← hsq]
    congr 1
    field_simp
    ring
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg hD.le (Real.exp_pos _).le
  have hpair (s t : ℕ) : mean (fun x => V s x * V t x) ≤ w s * w t := by
    apply (norm_holder (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (1/2:ℝ))
      (by norm_num) _ _ (single_nonneg m (s+2*m)) (single_nonneg m (t+2*m))).trans
    exact mul_le_mul (hnorm s) (hnorm t) (Real.rpow_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun x _ => Real.rpow_nonneg (single_nonneg _ _ x) _)) _) (hw s)
  change mean (fun x => (∑ n ∈ S, V n x)^2) ≤ _
  rw [energy_sum]
  apply (sum_le_sum fun s _ => sum_le_sum fun t _ => hpair s t).trans
  simp_rw [← mul_sum]
  rw [← sum_mul, ← sq]
  have hsum := mul_le_mul_of_nonneg_left (geom_budget hc hM S) hD.le
  rw [mul_sum] at hsum
  apply (pow_le_pow_left₀ (sum_nonneg fun n _ => hw n) hsum 2).trans_eq
  rw [← hsq]; ring

private lemma no_early_words {m t : ℕ} (ht : t < m) (x : ℤ_[3]) :
    countClock m t x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hs,hp,_⟩ := mem_clockWords.mp ha
  apply (not_le_of_gt ht)
  simpa [wordClock,Fin.sum_ofFn,hs] using length_le_wordClock (List.forall_mem_ofFn_iff.mpr hp)

private lemma fair_clock_sum (m : ℕ) (x : ZMod (3^m)) :
    HasSum (fun t => singleClockDensity m t x)
      (3^m*cylMass (1/2) m (x.val : ℤ_[3])) := by
  apply ((cylMass_summable (by norm_num : (0:ℝ)<1/2) (by norm_num) m
    (x.val : ℤ_[3])).hasSum.mul_left ((3:ℝ)^m)).congr_fun
  intro t
  by_cases ht : m ≤ t
  · simp only [singleClockDensity,show 1-(1/2:ℝ) = 1/2 by norm_num]
    rw [mul_assoc _ ((1/2:ℝ)^m), ← pow_add, Nat.add_sub_of_le ht]
    ring
  · simp [singleClockDensity,no_early_words (lt_of_not_ge ht)]

private def longRows (m : ℕ) (x : ZMod (3^m)) :=
  ∑' n, singleClockDensity m (n+2*m) x

private lemma longRows_sum (m : ℕ) (x : ZMod (3^m)) :
    HasSum (fun n => singleClockDensity m (n+2*m) x) (longRows m x) :=
  ((summable_nat_add_iff (2*m)).mpr (fair_clock_sum m x).summable).hasSum

private lemma fairLong_eq_rows (m : ℕ) (x : ZMod (3^m)) :
    fairLongDensity m (x.val : ℤ_[3]) = (2/3)*longRows m x := by
  rw [fairLongDensity, mul_assoc, ← tsum_mul_left]
  congr 1
  let W := fun t => if 2*m ≤ t then singleClockDensity m t x else 0
  have hW : Summable W := by
    apply Summable.of_nonneg_of_le _ _ (fair_clock_sum m x).summable
    · intro n; dsimp [W]; split <;> first | rfl | exact single_nonneg ..
    · intro n; dsimp [W]; split <;> first | rfl | exact single_nonneg ..
  have h := hW.sum_add_tsum_nat_add (2*m)
  have he : ∑ i ∈ range (2*m), W i = 0 := sum_eq_zero fun n hn => if_neg (not_le.mpr (mem_range.mp hn))
  rw [he,zero_add] at h
  calc
    _ = ∑' n, W n := by
      apply tsum_congr
      intro n
      dsimp [W,singleClockDensity]
      split_ifs <;> ring
    _ = _ := by simpa [longRows,W] using h.symm

private lemma full_eq_rows (m : ℕ) (x : ZMod (3^m)) :
    cylDensity (1/2) m (x.val : ℤ_[3]) =
      (2/3)*((∑ t ∈ Ico m (2*m), singleClockDensity m t x) + longRows m x) := by
  rw [cylDensity,mul_assoc,← (fair_clock_sum m x).tsum_eq,
    ← (fair_clock_sum m x).summable.sum_add_tsum_nat_add (2*m)]
  congr 2
  symm
  apply sum_subset_zero_on_sdiff (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) _ (fun _ _ => rfl)
  intro i hi
  obtain ⟨hir,hic⟩ := mem_sdiff.mp hi
  have hlow : i < m := by have := mem_range.mp hir; simp_all
  simp [singleClockDensity,no_early_words hlow]

private lemma limit_long_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → mean (fun x => longRows m x ^ 2) ≤ C*m := by
  obtain ⟨C,hC,H⟩ := long_energy
  refine ⟨C,hC,fun m hm => ?_⟩
  apply le_of_tendsto (tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ =>
    ((longRows_sum m x).pow 2))) (Eventually.of_forall (H m hm))

/-- Unit-Haar average of a product, using the canonical natural representatives
of the units of the finite quotient. The second factor can therefore be a
translate whose argument lies outside the units. -/
def unitInner (m : ℕ) (f g : ℤ_[3] → ℝ) : ℝ :=
  (2*3^(m-1) : ℝ)⁻¹ * ∑ x : (ZMod (3^m))ˣ, f (x.val.val : ℤ_[3]) * g (x.val.val : ℤ_[3])

private lemma unit_energy_le {m : ℕ} (hm : 1 ≤ m) (f : ℤ_[3] → ℝ) (F : ZMod (3^m) → ℝ)
    (h : ∀ x : ZMod (3^m), f (x.val : ℤ_[3]) = 2/3*F x) :
    unitInner m f f ≤ mean (fun x => F x ^ 2) := by
  classical
  have hsum : (∑ u : (ZMod (3^m))ˣ, F u.val ^ 2) ≤ ∑ x, F x ^ 2 := by
    rw [← sum_image (f := fun x : ZMod (3^m) => F x ^ 2) Units.val_injective.injOn]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [unitInner,h,show ∀ x : ℝ, 2/3*x*(2/3*x) = (4/9)*x^2 by intro x; ring,
    ← mul_sum,mean]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one,pow_succ]
  have hp : (0:ℝ) < 3^k := by positivity
  field_simp
  linarith only [hsum,sum_nonneg (s := univ) (fun x _ => sq_nonneg (F x))]

/-- The retained long-clock density has at most linear second moment with
respect to unit Haar, with the original mass of every retained word. -/
theorem fairLongDensity_secondMoment_le_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (2*3^(m-1) : ℝ)⁻¹ * (∑ x : (ZMod (3^m))ˣ, fairLongDensity m (x.val.val : ℤ_[3])^2)
        ≤ C*m := by
  obtain ⟨C,hC,H⟩ := limit_long_energy
  refine ⟨C,hC,fun m hm => ?_⟩
  simpa only [unitInner,sq] using
    (unit_energy_le hm _ _ (fairLong_eq_rows m)).trans (H m hm)

/-- The unrestricted fair cylinder density has second moment at most a
constant times the depth to the three-halves power. -/
theorem cylDensity_secondMoment_le_rpow_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (2*3^(m-1) : ℝ)⁻¹ * (∑ x : (ZMod (3^m))ˣ, cylDensity (1/2) m (x.val.val : ℤ_[3])^2)
        ≤ C*(m:ℝ)^(3/2:ℝ) := by
  obtain ⟨C,hC,H⟩ := limit_long_energy
  obtain ⟨D,hD,G⟩ := short_energy
  refine ⟨2*(D+C),by positivity,fun m hm => ?_⟩
  let S := fun x => ∑ t ∈ Ico m (2*m), singleClockDensity m t x
  have point (x) : (S x + longRows m x)^2 ≤ 2*(S x)^2+2*(longRows m x)^2 := by
    nlinarith [sq_nonneg (S x-longRows m x)]
  have hh := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => point x)
    (by positivity : (0:ℝ) ≤ (3^m:ℝ)⁻¹)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hs : mean (fun x => S x ^ 2) ≤ D*(m:ℝ)^(3/2:ℝ) := G m hm
  have hc := H m hm
  have hM : (m:ℝ) ≤ (m:ℝ)^(3/2:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1:ℝ) ≤ m)
      (by norm_num : (1:ℝ) ≤ 3/2)
  have H' := unit_energy_le hm _ _ (full_eq_rows m)
  simp only [unitInner,← sq] at H'
  apply H'.trans
  change mean (fun x => (S x + longRows m x)^2) ≤ _
  unfold mean at *
  nlinarith only [hh,hs,hc,mul_le_mul_of_nonneg_left hM hC.le]

/-! ## The exact increment on unit Haar -/

private abbrev π (m : ℕ) := PadicInt.toZModPow (p := 3) m
private abbrev fair := cylDensity (1/2)
private abbrev R (m : ℕ) := ZMod (3^m)

private lemma fair_residue {m : ℕ} {x y : ℤ_[3]} (h : π m x = π m y) :
    fair m x = fair m y := by
  have hc t : clockWords m t x = clockWords m t y := by ext; simp [wordCompat,← h]
  simp [fair,cylDensity,cylMass,countClock,hc]

private lemma branch_residue (m e : ℕ) (x y : ℤ_[3]) :
    π (m+1) (phi e x) = π (m+1) (phi e y) ↔ π m x = π m y := by
  have eq_dvd (n : ℕ) (a b : ℤ_[3]) : π n a = π n b ↔ (3:ℤ_[3])^n ∣ a-b := by
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    rfl
  have ht : IsUnit (2:ℤ_[3]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_p_sub_one (p := 3))
  have hsub : (2:ℤ_[3])^e*(phi e x-phi e y) = 3*(x-y) := by
    linear_combination phi_spec e x - phi_spec e y
  rw [eq_dvd,eq_dvd,← (ht.pow e).dvd_mul_left,hsub,pow_succ',mul_dvd_mul_iff_left (by norm_num)]

private lemma branch_digit (y : ℤ_[3]) : π 1 (phi 1 y) = 2 ∧ π 1 (phi 2 y) = 1 := by
  have H (e : ℕ) := congrArg (π 1) (phi_spec e y)
  simp only [map_mul,map_pow,map_ofNat,map_one,map_add,show (3:ZMod (3^1)) = 0 by decide,
    zero_mul,add_zero] at H
  constructor
  · have h := H 1
    revert h
    generalize π 1 (phi 1 y) = x
    revert x; decide
  · have h := H 2
    revert h
    generalize π 1 (phi 2 y) = x
    revert x; decide

private def branchUnit (m e : ℕ) (x : R m) : (R (m+1))ˣ :=
  ((phi_isUnit e (x.val : ℤ_[3])).map (π (m+1))).unit

private lemma unit_branch_sum (m : ℕ) (F : R (m+1) → ℝ) :
    ∑ x : (R (m+1))ˣ, F x.val =
      (∑ y : R m, F (branchUnit m 1 y).val) + ∑ y : R m, F (branchUnit m 2 y).val := by
  classical
  let B := fun z : Fin 2 × R m => branchUnit m (z.1.val+1) z.2
  have inj : Function.Injective B := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have h := congrArg Units.val he
    change π (m+1) (phi (i.val+1) (x.val : ℤ_[3])) =
      π (m+1) (phi (j.val+1) (y.val : ℤ_[3])) at h
    have hd := congrArg (fun a : R (m+1) => (a.cast : ZMod (3^1))) h
    simp only [PadicInt.cast_toZModPow 1 (m+1) (by omega)] at hd
    have hij : i = j := by
      have hne : (2 : ZMod 3) ≠ 1 := by decide
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | norm_num [branch_digit] at hd; exact (hne hd).elim
        | norm_num [branch_digit] at hd; exact (hne hd.symm).elim
    subst j
    exact Prod.ext rfl (by simpa using (branch_residue m _ _ _).mp h)
  have hc : Fintype.card (Fin 2 × R m) = Fintype.card (R (m+1))ˣ := by
    simp [R,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),mul_comm]
  let E := Equiv.ofBijective B ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,hc⟩)
  rw [← E.sum_comp (fun x => F x.val), Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private lemma fair_nonunit {m : ℕ} (hm : 1 ≤ m) {x : R m} (hx : ¬IsUnit x) :
    fair m (x.val : ℤ_[3]) = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have he t : clockWords (m+1) t (x.val : ℤ_[3]) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have h := (mem_clockWords.mp ha).2.2
    obtain ⟨y,hy⟩ := (wordCompat_iff_exists (List.ofFn a) (x.val : ℤ_[3])).mp (by simpa using h)
    apply hx
    have hu : IsUnit (x.val : ℤ_[3]) := by rw [hy,List.ofFn_succ]; exact phi_isUnit _ _
    simpa using hu.map (π (m+1))
  simp only [fair,cylDensity,cylMass,countClock,he,card_empty,Nat.cast_zero,zero_mul,tsum_zero,mul_zero]

private lemma fair_unit_inner {m : ℕ} (hm : 1 ≤ m) (g : ℤ_[3] → ℝ) :
    unitInner m (fair m) g = 3/2 * mean (fun x : R m => fair m (x.val : ℤ_[3])*g (x.val : ℤ_[3])) := by
  classical
  let F := fun x : R m => fair m (x.val : ℤ_[3]) * g (x.val : ℤ_[3])
  have hh : (∑ x : (R m)ˣ, F x.val) = ∑ x, F x := by
    rw [← sum_image (f := F) Units.val_injective.injOn]
    apply sum_subset_zero_on_sdiff (subset_univ _) _ (fun _ _ => rfl)
    intro x hx
    have h : ¬IsUnit x := by
      rintro ⟨u,rfl⟩
      exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨u,mem_univ _,rfl⟩)
    exact mul_eq_zero_of_left (fair_nonunit hm h) _
  change (2*3^(m-1) : ℝ)⁻¹ * (∑ x : (R m)ˣ, F x.val) = 3/2*((3^m : ℝ)⁻¹ * ∑ x, F x)
  rw [hh]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one,pow_succ]
  ring

private lemma fair_step_sym (m : ℕ) (x : ℤ_[3]) :
    fair (m+1) x = 1/2*fair (m+1) (2*x) + 3/2*splitAt (fair m) x := by
  have h := cylDensity_stationarity 1 m x
  norm_num [meanWeight] at h
  exact h

private lemma fair_second_branch (m : ℕ) (x : ℤ_[3]) :
    fair (m+1) (phi 2 x) = 1/2*fair (m+1) (phi 1 x) := by
  have h : 2*phi 2 x = phi 1 x := by
    apply mul_left_cancel₀ (a := (2:ℤ_[3])) (by norm_num)
    linear_combination phi_spec 2 x - phi_spec 1 x
  have hn : ¬ ∃ y : ℤ_[3], 2*phi 2 x = 1+3*y := by
    rintro ⟨y,hy⟩
    have HH := congrArg (π 1) (h.symm.trans hy)
    simp only [map_add,map_one,map_mul,map_ofNat,(branch_digit x).1,
      show (3 : ZMod (3^1)) = 0 by decide,zero_mul,add_zero] at HH
    exact (by decide : (2 : ZMod (3^1)) ≠ 1) HH
  rw [fair_step_sym, h, splitAt, dif_neg hn]; ring

private lemma fair_first_branch (m : ℕ) (x : ℤ_[3]) :
    fair (m+1) (phi 1 x) = 1/4*fair (m+1) (phi 1 (4*x+1)) + 3/2*fair m x := by
  have h : 2*phi 1 x = 1+3*x := by simpa using phi_spec 1 x
  have H : ∃ y : ℤ_[3], 2*phi 1 x = 1+3*y := ⟨x,h⟩
  have hy : H.choose = x := by
    have he := H.choose_spec.symm.trans h
    simpa only [add_right_inj,mul_right_inj' (by norm_num : (3:ℤ_[3]) ≠ 0)] using he
  have hb : 1+3*x = phi 2 (4*x+1) := by
    apply mul_left_cancel₀ (a := (4:ℤ_[3])) (by norm_num)
    linear_combination -(phi_spec 2 (4*x+1))
  rw [fair_step_sym, h, splitAt, dif_pos H,hy,hb,fair_second_branch]
  ring

/-- The affine descendant of a first gap difference of twice `d`. The integer
quotient is formed before embedding in the ternary integers. -/
def momentShift (d : ℕ) (x : ℤ_[3]) : ℤ_[3] := 4^d*x + (((4^d-1)/3 : ℕ) : ℤ_[3])

private lemma shift_succ (d : ℕ) (x : ℤ_[3]) :
    momentShift (d+1) x = 4*momentShift d x+1 := by
  have hmod : 4^d % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hstep : (4^(d+1)-1)/3 = 4*((4^d-1)/3)+1 := by rw [pow_succ]; omega
  unfold momentShift
  rw [hstep,pow_succ]
  push_cast
  ring

private def firstValue (m : ℕ) (x : ℤ_[3]) := fair (m+1) (phi 1 x)

private lemma first_residue {m : ℕ} {x y : ℤ_[3]} (h : π m x = π m y) :
    firstValue m x = firstValue m y := fair_residue ((branch_residue m 1 x y).mpr h)

private lemma first_energy (m : ℕ) :
    unitInner (m+1) (fair (m+1)) (fair (m+1)) =
      5/8*mean (fun x : R m => firstValue m (x.val : ℤ_[3])^2) := by
  let G := fun x : R (m+1) => (fair (m+1) (x.val : ℤ_[3]))^2
  have hx (e : ℕ) (x : R m) : G (branchUnit m e x).val = fair (m+1) (phi e (x.val : ℤ_[3]))^2 := by
    dsimp only [G]
    congr 1
    apply fair_residue
    simp only [π,map_natCast,ZMod.natCast_zmod_val]
    rfl
  change _ * (∑ x : (R (m+1))ˣ, _ * _) = _
  simp only [← sq]
  change (2*3^(m+1-1):ℝ)⁻¹ * (∑ x : (R (m+1))ˣ, G x.val) = _
  rw [unit_branch_sum]
  simp only [hx, fair_second_branch, mul_pow, ← mul_sum, mean,firstValue,Nat.add_sub_cancel]
  ring

private lemma mean_shift_one (m : ℕ) (f : ℤ_[3] → ℝ)
    (hf : ∀ ⦃x y⦄, π m x = π m y → f x = f y) :
    mean (fun x : R m => f (4*(x.val : ℤ_[3])+1)) = mean (fun x : R m => f (x.val : ℤ_[3])) := by
  let T := fun x : R m => 4*x+1
  have hinj : Function.Injective T := by
    intro x y he
    exact ((ZMod.isUnit_iff_coprime 4 (3^m)).mpr ((by decide : Nat.Coprime 4 3).pow_right m)).mul_right_inj.mp
      (add_right_cancel he)
  let E := Equiv.ofBijective T ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,rfl⟩)
  unfold mean
  congr 1
  rw [← E.sum_comp (fun x : R m => f (x.val : ℤ_[3]))]
  apply sum_congr rfl
  intro x _
  apply hf
  simp only [π,map_add,map_mul,map_ofNat,map_one,map_natCast,ZMod.natCast_zmod_val]; rfl

private lemma fair_bounds (m : ℕ) (x : ℤ_[3]) : 0 ≤ fair m x ∧ fair m x ≤ (3:ℝ)^m := by
  have h := cylMass_mem_Icc (r := 1/2) (by norm_num) (by norm_num) m x
  unfold fair cylDensity
  constructor
  · exact mul_nonneg (by positivity) h.1
  · nlinarith only [mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ) ≤ 3^m),
      mul_nonneg (show (0:ℝ) ≤ 3^m by positivity) h.1]

private lemma mean_const (m : ℕ) (b : ℝ) : mean (fun _ : R m => b) = b := by
  simp [mean,ZMod.card]

private lemma mean_mono' {m : ℕ} {f g : R m → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

private lemma mean_nonneg' {m : ℕ} {f : R m → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  mul_nonneg (by positivity) (sum_nonneg fun x _ => h x)

/-- Resolving the two first-gap classes gives the exact increase in the
unit-Haar second moment as a sum of affine translates at the previous depth.
The index `n+1` ranges over the strictly positive shifts. -/
theorem cylDensity_secondMoment_diff_eq_shift_sum (m : ℕ) (hm : 1 ≤ m) :
    unitInner (m+1) (cylDensity (1/2) (m+1)) (cylDensity (1/2) (m+1)) -
      unitInner m (cylDensity (1/2) m) (cylDensity (1/2) m) =
      2 * ∑' n : ℕ, (1/4:ℝ)^(n+1) * unitInner m (cylDensity (1/2) m)
        (fun x => cylDensity (1/2) m (momentShift (n+1) x)) := by
  let f := fair m
  let S := firstValue m
  let P := fun d => mean (fun x : R m => f (x.val : ℤ_[3])*S (momentShift d (x.val : ℤ_[3])))
  let Q := fun d => mean (fun x : R m => f (x.val : ℤ_[3])*f (momentShift d (x.val : ℤ_[3])))
  let E := mean (fun x : R m => S (x.val : ℤ_[3])^2)
  have step (x : ℤ_[3]) : S x = 1/4*S (4*x+1)+3/2*f x := fair_first_branch m x
  have zeroShift (x : ℤ_[3]) : momentShift 0 x = x := by norm_num [momentShift]
  have recP d : P d = 1/4*P (d+1)+3/2*Q d := by
    dsimp only [P,Q,mean]
    simp_rw [shift_succ,step (momentShift d _),mul_add,sum_add_distrib]
    simp_rw [mul_left_comm (f _ : ℝ) (1/4),mul_left_comm (f _ : ℝ) (3/2),← mul_sum]
    ring
  have hPQ (d : ℕ) : 0 ≤ P d ∧ P d ≤ (3:ℝ)^m*3^(m+1) := by
    refine ⟨mean_nonneg' (fun x => mul_nonneg (fair_bounds _ _).1 (fair_bounds _ _).1),?_⟩
    apply (mean_mono' (g := fun _ : R m => (3:ℝ)^m*3^(m+1)) _).trans_eq (mean_const ..)
    intro x
    exact mul_le_mul (fair_bounds _ _).2 (fair_bounds _ _).2 (fair_bounds _ _).1 (by positivity)
  let W := fun d => (1/4:ℝ)^d * P d
  let V := fun d => (1/4:ℝ)^d * Q d
  have hW : Summable W := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (hPQ n).1)
    (fun n => mul_le_mul_of_nonneg_left (hPQ n).2 (by positivity))
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right _)
  have hV : Summable V := by
    refine Summable.of_nonneg_of_le (fun d => mul_nonneg (by positivity)
      (mean_nonneg' (fun x => mul_nonneg (fair_bounds _ _).1 (fair_bounds _ _).1))) ?_ hW
    intro d
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn : 0 ≤ Q d := mean_nonneg' (fun x => mul_nonneg (fair_bounds _ _).1 (fair_bounds _ _).1)
    linarith [recP d,(hPQ (d+1)).1]
  have sumP : P 0 = 3/2*(Q 0+∑' n, V (n+1)) := by
    have hs (d : ℕ) : W d = W (d+1)+3/2*V d := by
      dsimp only [W,V]; rw [pow_succ,recP d]; ring
    have h : (∑' d, W d) = ∑' d, (W (d+1)+3/2*V d) := tsum_congr hs
    rw [Summable.tsum_add ((summable_nat_add_iff 1).mpr hW) (hV.mul_left _),tsum_mul_left,
      hW.tsum_eq_zero_add,hV.tsum_eq_zero_add] at h
    simp only [W,V,pow_zero,one_mul] at h ⊢
    linarith only [h]
  have hE : (15/16)*E = 3*P 0 - 9/4*Q 0 := by
    have he (x : ℤ_[3]) : S x ^ 2 - 3*(f x*S x) + 9/4*(f x*f x) =
        1/16 * S (4*x+1)^2 := by
      linear_combination (S x - 3/2*f x + 1/4*S (4*x+1)) * step x
    have hs := congrArg (fun F : R m → ℝ => mean F) (funext (fun x : R m => he (x.val : ℤ_[3])))
    have hi := mean_shift_one m (fun y => S y ^ 2) (fun {_ _} h => congrArg (·^2) (first_residue h))
    dsimp only [E,P,Q,mean] at hs hi ⊢
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,zeroShift] at hs ⊢
    linarith only [hs,hi]
  have hU d : unitInner m f (fun x => f (momentShift d x)) = 3/2*Q d := fair_unit_inner hm _
  have h0 : unitInner m f f = 3/2*Q 0 := by simpa only [zeroShift] using hU 0
  change _ - unitInner m f f = 2 * ∑' n : ℕ, (1/4:ℝ)^(n+1) * unitInner m f (fun x => f (momentShift (n+1) x))
  rw [h0,first_energy]
  simp only [hU]
  simp_rw [mul_left_comm ((1/4:ℝ)^(_+1)) (3/2),tsum_mul_left]
  change 5/8*E - 3/2*Q 0 = 2*(3/2*∑' n, V (n+1))
  linarith only [sumP,hE]

end
end Langlands.SyracuseMeasureBook
