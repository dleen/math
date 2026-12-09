import Langlands.TwoSidedCycleSieve
import Langlands.FareyOpenDescent
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort

/-!
# Minimum-neighborhood bounds for positive signed shortcut cycles

The first two proper prefixes at a strict odd minimum expand. Longer distinct blocks
have a telescoping upper bound, which localizes a contracting prefix by Rhin's
inequality. The whole lap also bounds the shifted minimum by convexity.
-/

namespace Langlands.UniversalCycleBounds

open Finset TwoSidedCycleSieve

private theorem runSlope_pos (r : Run) : 0 < runSlope r := by
  unfold runSlope
  positivity

private theorem positive_run_join {r : Run} {x y : ℤ}
    (hr : RealizesRun 1 r x y) (hx : 1 ≤ x) :
    ∃ u : ℤ, 0 < u ∧ x + 1 = 2 ^ r.a * u ∧ 2 ^ r.b * y + 1 = 3 ^ r.a * u := by
  obtain ⟨u, hu, _, hPos⟩ := signed_run_cofactor (Or.inl rfl) (by omega) hr
  have hJoin := signed_run_join_eq (aNext := 0) (Or.inl rfl) hr hu
    (show y + 1 = (2 : ℤ) ^ 0 * (y + 1) by simp)
  simp only [zero_add, one_mul] at hJoin
  exact ⟨u, hPos, hu, by linear_combination hJoin⟩

private theorem realizesRun_affine {r : Run} {x y : ℤ}
    (hr : RealizesRun 1 r x y) (hx : 1 ≤ x) :
    (y : ℚ) = runSlope r * ((x : ℚ) + 1) - 1 / 2 ^ r.b := by
  obtain ⟨u, _, hu, hJoin⟩ := positive_run_join hr hx
  have hInt : (2 : ℤ) ^ (r.a + r.b) * y =
      3 ^ r.a * (x + 1) - (2 : ℤ) ^ r.a := by
    rw [hu, pow_add]
    linear_combination (2 : ℤ) ^ r.a * hJoin
  have hRat : (2 : ℚ) ^ (r.a + r.b) * (y : ℚ) =
      3 ^ r.a * ((x : ℚ) + 1) - (2 : ℚ) ^ r.a := by exact_mod_cast hInt
  rw [pow_add] at hRat
  rw [runSlope, pow_add]
  field_simp
  linear_combination hRat

private theorem run_end_pos {r : Run} {x y : ℤ}
    (hr : RealizesRun 1 r x y) (hx : 1 ≤ x) : 0 < y := by
  obtain ⟨u, hu, _, hJoin⟩ := positive_run_join hr hx
  have hPow : (3 : ℤ) ≤ 3 ^ r.a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3)
      (show 1 ≤ r.a from hr.1)
  have hProd := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) (show (0 : ℤ) ≤ 3 ^ r.a by positivity)
  rw [mul_one] at hProd
  have hY : 0 < (2 : ℤ) ^ r.b * y := by linarith
  exact pos_of_mul_pos_right hY (by positivity)

/-- The positive-offset affine run has a strictly negative unshifted correction. -/
theorem realizesRun_pos_lt_mul {r : Run} {x y : ℤ}
    (hr : RealizesRun 1 r x y) (hx : 1 ≤ x) :
    (y : ℚ) < runSlope r * ((x : ℚ) + 1) := by
  rw [realizesRun_affine hr hx]
  exact sub_lt_self _ (by positivity)

/-- The odd block divides the shifted start by its full power of two. -/
theorem realizesRun_pow_two_le {r : Run} {x y : ℤ}
    (hr : RealizesRun 1 r x y) (hx : 1 ≤ x) : (2 : ℤ) ^ r.a ≤ x + 1 := by
  obtain ⟨u, hu, _, _⟩ := signed_run_cofactor (Or.inl rfl) (by omega) hr
  exact Int.le_of_dvd (by omega) ⟨u, hu⟩

private theorem start_odd {r : Run} {x y : ℤ} (hr : RealizesRun 1 r x y) : Odd x := by
  have h := hr.2.2.1 ⟨0, by have := hr.1; omega⟩
  simpa [Int.odd_iff, hr.1] using h

private theorem odd_add_two_le {x y : ℤ} (hx : Odd x) (hy : Odd y) (hxy : x < y) :
    x + 2 ≤ y := by
  have hx' := Int.odd_iff.mp hx
  have hy' := Int.odd_iff.mp hy
  omega

/-- A first run above a strict odd minimum expands with a quantified margin. -/
theorem one_run_prefix_expands {r₀ : Run} {x₀ x₁ : ℤ}
    (hr : RealizesRun 1 r₀ x₀ x₁) (hx₀ : 1 ≤ x₀) (h₁ : x₀ < x₁)
    (hodd : Odd x₀ ∧ Odd x₁) :
    ((x₀ : ℚ) + 2) / ((x₀ : ℚ) + 1) < runSlope r₀ ∧
      1 < runSlope r₀ ∧ (2 : ℕ) ^ (r₀.a + r₀.b) < 3 ^ r₀.a := by
  have hx : (1 : ℚ) ≤ x₀ := by exact_mod_cast hx₀
  have hGap : (x₀ : ℚ) + 2 ≤ x₁ := by exact_mod_cast odd_add_two_le hodd.1 hodd.2 h₁
  have hDen : 0 < (x₀ : ℚ) + 1 := by linarith
  have hMargin := (div_lt_iff₀ hDen).2 (hGap.trans_lt (realizesRun_pos_lt_mul hr hx₀))
  have hOne : 1 < runSlope r₀ :=
    ((lt_div_iff₀ hDen).2 (by linarith : 1 * ((x₀ : ℚ) + 1) < (x₀ : ℚ) + 2)).trans hMargin
  refine ⟨hMargin, hOne, ?_⟩
  rw [runSlope, lt_div_iff₀ (by positivity), one_mul] at hOne
  exact_mod_cast hOne

/-- Two proper runs above a strict odd minimum have a uniform positive margin. -/
theorem two_run_prefix_quantitative_margin {r₀ r₁ : Run} {x₀ x₁ x₂ : ℤ}
    (hr₀ : RealizesRun 1 r₀ x₀ x₁) (hr₁ : RealizesRun 1 r₁ x₁ x₂)
    (hx₀ : 1 ≤ x₀) (h₁ : x₀ < x₁) (h₂ : x₀ < x₂)
    (hodd : Odd x₀ ∧ Odd x₁ ∧ Odd x₂) :
    1 + 1 / (((x₀ : ℚ) + 1) * ((x₀ : ℚ) + 3)) < runSlope r₀ * runSlope r₁ := by
  have h₁' : (x₀ : ℚ) + 2 ≤ x₁ :=
    by exact_mod_cast odd_add_two_le hodd.1 hodd.2.1 h₁
  have h₂' : (x₀ : ℚ) + 2 ≤ x₂ :=
    by exact_mod_cast odd_add_two_le hodd.1 hodd.2.2 h₂
  have hx : (1 : ℚ) ≤ x₀ := by exact_mod_cast hx₀
  have hx₁ : (1 : ℚ) ≤ x₁ := by linarith
  have hDen₀ : 0 < (x₀ : ℚ) + 1 := by linarith
  have hDen₁ : 0 < (x₁ : ℚ) + 1 := by linarith
  have hDen₃ : 0 < (x₀ : ℚ) + 3 := by linarith
  have hSlope₀ := (div_lt_iff₀ hDen₀).2 (realizesRun_pos_lt_mul hr₀ hx₀)
  have hSlope₁ := (div_lt_iff₀ hDen₁).2 (realizesRun_pos_lt_mul hr₁ (by omega))
  have hFrac : ((x₀ : ℚ) + 2) / ((x₀ : ℚ) + 3) ≤ (x₁ : ℚ) / ((x₁ : ℚ) + 1) := by
    apply (div_le_div_iff₀ hDen₃ hDen₁).2
    linear_combination h₁'
  calc
    _ = (((x₀ : ℚ) + 2) / ((x₀ : ℚ) + 3)) * (((x₀ : ℚ) + 2) / ((x₀ : ℚ) + 1)) := by
      field_simp
      ring
    _ ≤ ((x₁ : ℚ) / ((x₁ : ℚ) + 1)) * ((x₂ : ℚ) / ((x₀ : ℚ) + 1)) :=
      mul_le_mul hFrac ((div_le_div_iff_of_pos_right hDen₀).2 h₂')
        (div_nonneg (by linarith) hDen₀.le) (div_nonneg (by linarith) hDen₁.le)
    _ = ((x₁ : ℚ) / ((x₀ : ℚ) + 1)) * ((x₂ : ℚ) / ((x₁ : ℚ) + 1)) := by ring
    _ < _ := mul_lt_mul_of_pos' hSlope₀ hSlope₁
      (div_pos (by linarith) hDen₁) (runSlope_pos _)

/-- Clearing the positive denominators in the two-run margin gives the clock inequality. -/
theorem two_run_prefix_expands {r₀ r₁ : Run} {x₀ x₁ x₂ : ℤ}
    (hr₀ : RealizesRun 1 r₀ x₀ x₁) (hr₁ : RealizesRun 1 r₁ x₁ x₂)
    (hx₀ : 1 ≤ x₀) (h₁ : x₀ < x₁) (h₂ : x₀ < x₂)
    (hodd : Odd x₀ ∧ Odd x₁ ∧ Odd x₂) :
    (2 : ℕ) ^ (r₀.a + r₀.b + r₁.a + r₁.b) < 3 ^ (r₀.a + r₁.a) := by
  have hx : (1 : ℚ) ≤ x₀ := by exact_mod_cast hx₀
  have hPos : 0 < (1 : ℚ) / (((x₀ : ℚ) + 1) * ((x₀ : ℚ) + 3)) :=
    div_pos one_pos (mul_pos (by linarith) (by linarith))
  have hOne : 1 < runSlope r₀ * runSlope r₁ :=
    (lt_add_of_pos_right _ hPos).trans
      (two_run_prefix_quantitative_margin hr₀ hr₁ hx₀ h₁ h₂ hodd)
  simp only [runSlope, div_mul_div_comm, ← pow_add] at hOne
  rw [lt_div_iff₀ (by positivity), one_mul] at hOne
  rw [add_assoc (r₀.a + r₀.b)]
  exact_mod_cast hOne

/-- The first two prefixes expand whenever their endpoints precede closure. -/
theorem cycle_first_two_prefixes_expand {s : ℕ → Run} {q : ℕ} {x : ℕ → ℤ}
    (hc : SignedCycle 1 s q x) (hmin : ∀ i, 1 ≤ i → i < q → x 0 < x i) :
    (2 ≤ q → (2 : ℕ) ^ ((s 0).a + (s 0).b) < 3 ^ (s 0).a) ∧
      (3 ≤ q → (2 : ℕ) ^ ((s 0).a + (s 0).b + (s 1).a + (s 1).b) <
        3 ^ ((s 0).a + (s 1).a)) := by
  have hx : 1 ≤ x 0 := by have := hc.positive 0 (Nat.zero_le q); omega
  constructor
  · intro hq
    have hr := hc.run 0 (by omega)
    exact (one_run_prefix_expands hr hx (hmin 1 le_rfl (by omega))
      ⟨start_odd hr, Int.odd_iff.mpr hr.2.2.2.2⟩).2.2
  · intro hq
    have hr₀ := hc.run 0 (by omega)
    have hr₁ := hc.run 1 (by omega)
    exact two_run_prefix_expands hr₀ hr₁ hx (hmin 1 le_rfl (by omega))
      (hmin 2 (by omega) (by omega))
      ⟨start_odd hr₀, start_odd hr₁, Int.odd_iff.mpr hr₁.2.2.2.2⟩

/-- Repeating the unit orbit gives a three-run cycle with two contracting prefixes. -/
theorem repeated_unit_cycle_control :
    SignedCycle 1 (fun _ => (⟨1, 1⟩ : Run)) 3 (fun _ => 1) ∧
      (runSlope ⟨1, 1⟩ = 3 / 4 ∧ runSlope ⟨1, 1⟩ < 1) ∧
      (runSlope ⟨1, 1⟩ * runSlope ⟨1, 1⟩ = 9 / 16 ∧
        runSlope ⟨1, 1⟩ * runSlope ⟨1, 1⟩ < 1) := by
  have hr : RealizesRun 1 ⟨1, 1⟩ 1 1 := by
    unfold RealizesRun
    decide
  refine ⟨⟨rfl, fun _ _ => by decide, fun _ _ => hr⟩, ?_⟩
  norm_num [runSlope]

private theorem consecutive_product (a : ℚ) (ha : 0 < a) (n : ℕ) :
    (∏ i ∈ range n, ((a + i + 1) / (a + i))) = (a + n) / a := by
  induction n with
  | zero => simp [ha.ne']
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.cast_succ]
    have hn : 0 < a + n := by positivity
    field_simp
    ring

/-- Distinct odd starts above a positive minimum are dominated by consecutive integers. -/
theorem distinct_odd_prod_le {h : ℕ} {x : ℕ → ℤ}
    (_hh : 1 ≤ h) (hx : 1 ≤ x 0) (hodd : ∀ i < h, Odd (x i))
    (hmin : ∀ i < h, x 0 ≤ x i)
    (hdist : ∀ i < h, ∀ j < h, i ≠ j → x i ≠ x j) :
    (∏ i ∈ range h, (1 + 1 / (x i : ℚ))) ≤ ((x 0 : ℚ) + h) / (x 0 : ℚ) := by
  let S := (range h).image x
  have hInj : Set.InjOn x (range h : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    exact hdist i (mem_range.mp hi) j (mem_range.mp hj) hne hij
  have hCard : S.card = h := by rw [card_image_of_injOn hInj, card_range]
  let u := S.orderEmbOfFin hCard
  have hMem (i : Fin h) : u i ∈ S := S.orderEmbOfFin_mem hCard i
  have hMin (i : Fin h) : x 0 ≤ u i := by
    obtain ⟨j, hj, he⟩ := mem_image.mp (hMem i)
    exact he ▸ hmin j (mem_range.mp hj)
  have hOdd (i : Fin h) : Odd (u i) := by
    obtain ⟨j, hj, he⟩ := mem_image.mp (hMem i)
    exact he ▸ hodd j (mem_range.mp hj)
  have hRank (k : ℕ) (hk : k < h) : x 0 + 2 * (k : ℤ) ≤ u ⟨k, hk⟩ := by
    induction k with
    | zero => simpa using hMin ⟨0, hk⟩
    | succ k ih =>
      have hk' : k < h := by omega
      have hStep := odd_add_two_le (hOdd ⟨k, hk'⟩) (hOdd ⟨k + 1, hk⟩)
        (u.strictMono (show (⟨k, hk'⟩ : Fin h) < ⟨k + 1, hk⟩ by exact Nat.lt_succ_self k))
      have := ih hk'
      omega
  have hPos : 0 < (x 0 : ℚ) := by exact_mod_cast (show 0 < x 0 by omega)
  calc
    _ = ∏ z ∈ S, (1 + 1 / (z : ℚ)) := (prod_image hInj).symm
    _ = ∏ i : Fin h, (1 + 1 / (u i : ℚ)) := by
      rw [← S.map_orderEmbOfFin_univ hCard, prod_map]
      rfl
    _ ≤ ∏ i : Fin h, (((x 0 : ℚ) + (i : ℕ) + 1) / ((x 0 : ℚ) + (i : ℕ))) := by
      have hTerm : ∀ i : Fin h, 0 ≤ 1 + 1 / (u i : ℚ) ∧
          1 + 1 / (u i : ℚ) ≤ ((x 0 : ℚ) + (i : ℕ) + 1) / ((x 0 : ℚ) + (i : ℕ)) := by
        intro i
        have hUiPos : (0 : ℚ) < u i := by exact_mod_cast (show 0 < u i from
          (show 0 < x 0 by omega).trans_le (hMin i))
        have hUi : (x 0 : ℚ) + (i : ℕ) ≤ u i := by
          exact_mod_cast (show x 0 + (i.val : ℤ) ≤ u i by
            have h := hRank i.val i.isLt
            change x 0 + 2 * (i.val : ℤ) ≤ u i at h
            omega)
        have hDen : 0 < (x 0 : ℚ) + (i : ℕ) := by positivity
        refine ⟨by positivity, ?_⟩
        rw [add_div, div_self hDen.ne']
        exact add_le_add_right (one_div_le_one_div_of_le hDen hUi) 1
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin h)) (by simp) (fun a s ha ih => ?_)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hs0 : 0 ≤ ∏ i ∈ s, (1 + 1 / (u i : ℚ)) := Finset.prod_nonneg (fun i _ => (hTerm i).1)
      have ha' := hTerm a
      exact mul_le_mul ha'.2 ih hs0 (ha'.1.trans ha'.2)
    _ = _ := (Fin.prod_univ_eq_prod_range (fun i => ((x 0 : ℚ) + i + 1) / ((x 0 : ℚ) + i)) h).trans
      (consecutive_product _ hPos h)

private theorem runSlope_product (s : ℕ → Run) (h : ℕ) :
    (∏ i ∈ range h, runSlope (s i)) = (3 : ℚ) ^ oddTotal s h / 2 ^ stepTotal s h := by
  simp only [runSlope, oddTotal, stepTotal, prod_div_distrib, prod_pow_eq_pow_sum]

private theorem block_upper {h : ℕ} {s : ℕ → Run} {x : ℕ → ℤ}
    (hh : 1 ≤ h) (hx : 1 ≤ x 0)
    (hr : ∀ i < h, RealizesRun 1 (s i) (x i) (x (i + 1)))
    (hmin : ∀ i < h, x 0 ≤ x i)
    (hdist : ∀ i < h, ∀ j < h, i ≠ j → x i ≠ x j) :
    (x h : ℚ) < (∏ i ∈ range h, runSlope (s i)) * ((x 0 : ℚ) + h) := by
  let f : ℕ → ℚ := fun i => 1 + 1 / (x i : ℚ)
  have hPos (i : ℕ) (hi : i < h) : 0 < (x i : ℚ) := by
    exact_mod_cast (show 0 < x i from (show 0 < x 0 by omega).trans_le (hmin i hi))
  have hStep (i : ℕ) (hi : i < h) : (x (i + 1) : ℚ) < (runSlope (s i) * f i) * x i := by
    have hf : f i * (x i : ℚ) = (x i : ℚ) + 1 := by
      dsimp [f]
      rw [add_mul, one_mul, div_mul_cancel₀ _ (hPos i hi).ne']
    rw [mul_assoc, hf]
    exact realizesRun_pos_lt_mul (hr i hi) (hx.trans (hmin i hi))
  have hNext (n : ℕ) (hn : n < h)
      (hPrev : (x n : ℚ) ≤ (∏ i ∈ range n, runSlope (s i) * f i) * x 0) :
      (x (n + 1) : ℚ) < (∏ i ∈ range (n + 1), runSlope (s i) * f i) * x 0 := by
    have hf : 0 ≤ f n := (add_pos one_pos (one_div_pos.mpr (hPos n hn))).le
    calc
      _ < (runSlope (s n) * f n) * x n := hStep n hn
      _ ≤ (runSlope (s n) * f n) * ((∏ i ∈ range n, runSlope (s i) * f i) * x 0) :=
        mul_le_mul_of_nonneg_left hPrev (mul_nonneg (runSlope_pos _).le hf)
      _ = _ := by rw [prod_range_succ]; ac_rfl
  have hPrefix (n : ℕ) (hn : n ≤ h) :
      (x n : ℚ) ≤ (∏ i ∈ range n, runSlope (s i) * f i) * x 0 := by
    induction n with
    | zero => simp
    | succ n ih => exact (hNext n (by omega) (ih (by omega))).le
  have hStrict : (x h : ℚ) < (∏ i ∈ range h, runSlope (s i) * f i) * x 0 := by
    have hLast := hNext (h - 1) (by omega) (hPrefix (h - 1) (by omega))
    rwa [show h - 1 + 1 = h by omega] at hLast
  have hProd := distinct_odd_prod_le hh hx (fun i hi => start_odd (hr i hi)) hmin hdist
  change (∏ i ∈ range h, f i) ≤ _ at hProd
  have hX := hPos 0 (by omega)
  have hTel := (le_div_iff₀ hX).1 hProd
  rw [prod_mul_distrib, mul_assoc] at hStrict
  exact hStrict.trans_le
    (mul_le_mul_of_nonneg_left hTel (prod_nonneg fun _ _ => (runSlope_pos _).le))

/-- A consecutive block controls both its endpoint and the height of the following run. -/
theorem consecutive_block_upper_bound {h : ℕ} {s : ℕ → Run} {x : ℕ → ℤ}
    (hh : 1 ≤ h) (hx : 1 ≤ x 0)
    (hr : ∀ i < h, RealizesRun 1 (s i) (x i) (x (i + 1)))
    (hmin : ∀ i < h, x 0 ≤ x i)
    (hdist : ∀ i < h, ∀ j < h, i ≠ j → x i ≠ x j) :
    (x h : ℚ) < (∏ i ∈ range h, runSlope (s i)) * ((x 0 : ℚ) + h) ∧
      (∀ y : ℤ, RealizesRun 1 (s h) (x h) y →
        (2 : ℤ) ^ stepTotal s h * ((2 : ℤ) ^ (s h).a - 1) <
          (3 : ℤ) ^ oddTotal s h * (x 0 + h)) := by
  have hUpper := block_upper hh hx hr hmin hdist
  refine ⟨hUpper, fun y hy => ?_⟩
  have hPos : 0 < x h := by
    have hi : h - 1 < h := by omega
    have hLast := run_end_pos (hr (h - 1) hi) (hx.trans (hmin (h - 1) hi))
    rwa [show h - 1 + 1 = h by omega] at hLast
  have hPow : (2 : ℚ) ^ (s h).a ≤ (x h : ℚ) + 1 := by
    exact_mod_cast realizesRun_pow_two_le hy (by omega)
  have hHeight : (2 : ℚ) ^ (s h).a - 1 ≤ x h := by linarith
  rw [runSlope_product, div_mul_eq_mul_div] at hUpper
  have hBound := (lt_div_iff₀ (by positivity)).1 (hHeight.trans_lt hUpper)
  rw [mul_comm _ ((2 : ℚ) ^ stepTotal s h)] at hBound
  exact_mod_cast hBound

/-- Above the minimum by two, a prefix can contract only by this much. -/
theorem prefix_drop_gap_bound {h : ℕ} {s : ℕ → Run} {x : ℕ → ℤ}
    (hh : 3 ≤ h) (hx : 1 ≤ x 0)
    (hr : ∀ i < h, RealizesRun 1 (s i) (x i) (x (i + 1)))
    (hmin : ∀ i < h, x 0 ≤ x i)
    (hdist : ∀ i < h, ∀ j < h, i ≠ j → x i ≠ x j)
    (hEnd : x 0 + 2 ≤ x h) :
    1 - (∏ i ∈ range h, runSlope (s i)) < ((h : ℚ) - 2) / ((x 0 : ℚ) + h) := by
  have hPos : 0 < (x 0 : ℚ) := by exact_mod_cast (show 0 < x 0 by omega)
  have hEnd' : (x 0 : ℚ) + 2 ≤ x h := by exact_mod_cast hEnd
  apply (lt_div_iff₀ (by positivity)).2
  linarith [hEnd'.trans_lt (block_upper (by omega) hx hr hmin hdist)]

/-- A contracting prefix above the minimum by two has a polynomial height cap. -/
theorem prefix_drop_rhin_height_bound {h : ℕ} {s : ℕ → Run} {x : ℕ → ℤ}
    (hh : 3 ≤ h) (hx : 1 ≤ x 0)
    (hr : ∀ i < h, RealizesRun 1 (s i) (x i) (x (i + 1)))
    (hmin : ∀ i < h, x 0 ≤ x i)
    (hdist : ∀ i < h, ∀ j < h, i ≠ j → x i ≠ x j)
    (hEnd : x 0 + 2 ≤ x h) (hDrop : (3 : ℕ) ^ oddTotal s h < 2 ^ stepTotal s h) :
    (x 0 : ℚ) + h < 2 ^ 824 * ((h : ℚ) - 2) * (oddTotal s h : ℚ) ^ 10 := by
  have hA : 1 ≤ oddTotal s h := by
    exact (Nat.succ_le_iff.mpr (hr 0 (by omega)).1).trans (single_le_sum (f := fun i => (s i).a)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < h)))
  have hRhin := Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive
    1 le_rfl (oddTotal s h) (stepTotal s h) hA hDrop
  have hForm : (2 : ℚ) ^ stepTotal s h ≤
      2 ^ 824 * (oddTotal s h : ℚ) ^ 10 * (2 ^ stepTotal s h - 3 ^ oddTotal s h) := by
    have hCast := (Nat.cast_le (α := ℚ)).mpr hRhin
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hDrop.le] using hCast
  have hPow : (0 : ℚ) < 2 ^ stepTotal s h := by positivity
  have hX : 0 < (x 0 : ℚ) := by exact_mod_cast (show 0 < x 0 by omega)
  have hDen : 0 < (x 0 : ℚ) + h := by positivity
  have hGap := prefix_drop_gap_bound hh hx hr hmin hdist hEnd
  rw [runSlope_product, ← div_self hPow.ne', ← sub_div] at hGap
  have hScaled := mul_lt_mul_of_pos_left ((lt_div_iff₀ hDen).1 hGap)
    (show (0 : ℚ) < 2 ^ 824 * (oddTotal s h : ℚ) ^ 10 by
      have : (0 : ℚ) < oddTotal s h := by exact_mod_cast hA
      positivity)
  calc
    _ = (2 ^ stepTotal s h / 2 ^ stepTotal s h) * ((x 0 : ℚ) + h) := by
      rw [div_self hPow.ne', one_mul]
    _ ≤ (2 ^ 824 * (oddTotal s h : ℚ) ^ 10 *
        ((2 ^ stepTotal s h - 3 ^ oddTotal s h) / 2 ^ stepTotal s h)) * ((x 0 : ℚ) + h) := by
      apply mul_le_mul_of_nonneg_right _ hDen.le
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hPow).2 hForm
    _ < 2 ^ 824 * (oddTotal s h : ℚ) ^ 10 * ((h : ℚ) - 2) := by
      simpa only [mul_assoc] using hScaled
    _ = _ := mul_right_comm _ _ _

/-- The logarithm of a positive constant plus a decaying exponential is convex. -/
theorem log_affine_exp_convexOn {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (A + C * Real.exp (-t))) := by
  let g : ℝ → ℝ := fun t => C * Real.exp (-t)
  have hgPos (t : ℝ) : 0 < g t := by dsimp [g]; positivity
  have hDen (t : ℝ) : 0 < A + g t := add_pos hA (hgPos t)
  have hg (t : ℝ) : HasDerivAt g (-g t) t := by
    simpa [g] using (((hasDerivAt_id t).neg.exp).const_mul C)
  have hLog (t : ℝ) : HasDerivAt (fun u => Real.log (A + g u)) (-g t / (A + g t)) t := by
    exact ((hg t).const_add A).log (hDen t).ne'
  have hSecond (t : ℝ) :
      HasDerivAt (fun u => -g u / (A + g u)) (A * g t / (A + g t) ^ 2) t := by
    have hNumerator : -(-g t) * (A + g t) - (-g t) * (-g t) = A * g t := by ring
    rw [← hNumerator]
    exact (hg t).neg.fun_div ((hg t).const_add A) (hDen t).ne'
  change ConvexOn ℝ Set.univ (fun t => Real.log (A + g t))
  have hDeriv : deriv (fun t => Real.log (A + g t)) = fun t => -g t / (A + g t) :=
    funext fun t => (hLog t).deriv
  apply convexOn_univ_of_deriv2_nonneg (fun t => (hLog t).differentiableAt)
  · rw [hDeriv]
    exact fun t => (hSecond t).differentiableAt
  · intro t
    rw [Function.iterate_succ_apply', Function.iterate_one, hDeriv, (hSecond t).deriv]
    exact div_nonneg (mul_nonneg hA.le (hgPos t).le) (sq_nonneg _)

private theorem minimum_polarity {s : ℕ → Run} {q : ℕ} {x : ℕ → ℤ}
    (hc : SignedCycle 1 s q x) (hq : 1 ≤ q) (hmin : ∀ i < q, x 0 ≤ x i) :
    0 < cycleGap s q ∧ (x 0 : ℚ) + 1 < (q : ℚ) / cycleGap s q := by
  have hlast : q - 1 + 1 = q := by omega
  have hMin (j : ℕ) (hj : j ≤ q) : x (q - 1 + 1) ≤ x j := by
    rw [hlast, hc.closes]
    rcases hj.eq_or_lt with rfl | hj
    · rw [hc.closes]
    · exact hmin j hj
  have h := cycle_min_polarity_bounds hc (show q - 1 < q by omega) hMin
  exact ⟨h.1, by simpa only [hlast, hc.closes] using h.2.2⟩

private theorem root_sub_pos {q : ℕ} {d : ℝ} (hq : 1 ≤ q) (hd : 0 < d) (hd' : d < 1) :
    0 < 1 - (1 - d) ^ ((1 : ℝ) / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact sub_pos.mpr (Real.rpow_lt_one (by linarith) (by linarith) (by positivity))

/-- The geometric mean of the lap factors bounds the shifted minimum. -/
theorem cycle_min_jensen_bound {s : ℕ → Run} {q : ℕ} {x : ℕ → ℤ}
    (hc : SignedCycle 1 s q x) (hq : 1 ≤ q) (hmin : ∀ i < q, x 0 ≤ x i)
    (hx : 1 ≤ x 0) :
    let V : ℝ := (x 0 : ℝ) + 1
    let B : ℕ := ∑ i ∈ range q, (s i).b
    let d : ℝ := (cycleGap s q : ℝ)
    V ≤ (1 - (2 : ℝ) ^ (-(B : ℝ) / q)) / (1 - (1 - d) ^ ((1 : ℝ) / q)) := by
  dsimp only
  let V : ℝ := (x 0 : ℝ) + 1
  let B : ℕ := ∑ i ∈ range q, (s i).b
  let d : ℝ := (cycleGap s q : ℝ)
  let p : ℝ := 1 / (q : ℝ)
  let A : ℝ := 1 - 1 / V
  let C : ℝ := 1 / V
  let t : ℕ → ℝ := fun i => ((s i).b : ℝ) * Real.log 2
  let F : ℕ → ℝ := fun i => 1 - (runCorrection (s i) : ℝ) / ((x (i + 1) : ℝ) + 1)
  change V ≤ (1 - (2 : ℝ) ^ (-(B : ℝ) / q)) / (1 - (1 - d) ^ p)
  have hV : 1 < V := by
    have hx' : (1 : ℝ) ≤ x 0 := by exact_mod_cast hx
    dsimp [V]
    linarith
  have hV₀ : 0 < V := zero_lt_one.trans hV
  have hA : 0 < A := sub_pos.mpr ((div_lt_one hV₀).2 hV)
  have hC : 0 < C := one_div_pos.mpr hV₀
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := one_div_pos.mpr hq'
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (minimum_polarity hc hq hmin).1
  have hd' : d < 1 := by
    have : cycleGap s q < 1 := by
      unfold cycleGap
      exact sub_lt_self _ (by positivity)
    dsimp [d]
    exact_mod_cast this
  have hExp (i : ℕ) : Real.exp (-t i) = 1 / (2 : ℝ) ^ (s i).b := by
    rw [Real.exp_neg, show t i = Real.log 2 * ((s i).b : ℝ) by simp [t, mul_comm],
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, one_div]
  have hComp (i : ℕ) (hi : i < q) : A + C * Real.exp (-t i) ≤ F i := by
    have hmin' : x 0 ≤ x (i + 1) := by
      by_cases h : i + 1 = q
      · rw [h, hc.closes]
      · exact hmin _ (by omega)
    have hDen : V ≤ (x (i + 1) : ℝ) + 1 :=
      add_le_add_left (show (x 0 : ℝ) ≤ (x (i + 1) : ℝ) by exact_mod_cast hmin') 1
    have hCorrection : (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (s i).b :=
      sub_nonneg.mpr ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
    rw [hExp]
    have hEq : A + C * (1 / (2 : ℝ) ^ (s i).b) = 1 - (1 - 1 / (2 : ℝ) ^ (s i).b) / V := by
      dsimp [A, C]
      ring
    rw [hEq]
    dsimp [F, runCorrection]
    push_cast
    exact sub_le_sub_left (div_le_div_of_nonneg_left hCorrection hV₀ hDen) _
  have hF (i : ℕ) (hi : i ∈ range q) : 0 < F i :=
    (add_pos hA (mul_pos hC (Real.exp_pos _))).trans_le (hComp i (mem_range.mp hi))
  have hProd : 1 - d = ∏ i ∈ range q, F i := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) (polarity_cycle_product hc)
    simpa only [d, F, Rat.cast_sub, Rat.cast_one, Rat.cast_prod, Rat.cast_div, Rat.cast_add,
      Rat.cast_intCast] using h
  have hWeights : (∑ _i ∈ range q, p) = 1 := by
    simp [p, nsmul_eq_mul, hq'.ne']
  have hAverage : ∑ i ∈ range q, p * t i = (B : ℝ) / q * Real.log 2 := by
    simp only [t, ← mul_sum, ← sum_mul, B, Nat.cast_sum, p]
    ring
  have hJ := (log_affine_exp_convexOn hA hC).map_sum_le
    (t := range q) (w := fun _ => p) (p := t) (fun _ _ => hp.le) hWeights
      (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, hAverage] at hJ
  have hLogs : (∑ i ∈ range q, p * Real.log (A + C * Real.exp (-t i))) ≤
      Real.log ((1 - d) ^ p) := by
    rw [Real.log_rpow (sub_pos.mpr hd'), hProd, Real.log_prod (fun i hi => (hF i hi).ne'),
      mul_sum]
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (add_pos hA (mul_pos hC (Real.exp_pos _))) (hComp i (mem_range.mp hi))) hp.le
  have hMid : A + C * (2 : ℝ) ^ (-(B : ℝ) / q) ≤ (1 - d) ^ p := by
    have hE : Real.exp (-((B : ℝ) / q * Real.log 2)) = (2 : ℝ) ^ (-(B : ℝ) / q) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hE] at hJ
    exact (Real.log_le_log_iff (add_pos hA (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)))
      (Real.rpow_pos_of_pos (sub_pos.mpr hd') p)).mp (hJ.trans hLogs)
  apply (le_div_iff₀ (root_sub_pos hq hd hd')).2
  change V * (1 - (1 - d) ^ p) ≤ 1 - (2 : ℝ) ^ (-(B : ℝ) / q)
  rw [neg_div]
  have hMul := mul_le_mul_of_nonneg_right hMid hV₀.le
  dsimp [A, C] at hMul
  field_simp at hMul
  nlinarith

/-- The Jensen cap is strictly smaller than the linear cap. -/
theorem jensen_strictly_improves_linear {q B : ℕ} {d : ℝ}
    (hq : 1 ≤ q) (_hB : 1 ≤ B) (hd : 0 < d) (hd' : d < 1) :
    (1 - (2 : ℝ) ^ (-(B : ℝ) / q)) / (1 - (1 - d) ^ ((1 : ℝ) / q)) < (q : ℝ) / d := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := zero_lt_one.trans_le hq'
  have hDen := root_sub_pos hq hd hd'
  have hBern : (1 - d) ^ ((1 : ℝ) / q) ≤ 1 - d / q := by
    have h := rpow_one_add_le_one_add_mul_self (s := -d) (by linarith)
      (show (0 : ℝ) ≤ 1 / q by positivity) ((div_le_one hq₀).2 hq')
    simpa only [mul_neg, one_div_mul_eq_div, ← sub_eq_add_neg] using h
  calc
    _ < 1 / (1 - (1 - d) ^ ((1 : ℝ) / q)) :=
      (div_lt_div_iff_of_pos_right hDen).2 (sub_lt_self _ (Real.rpow_pos_of_pos (by norm_num) _))
    _ ≤ 1 / (d / q) :=
      one_div_le_one_div_of_le (div_pos hd hq₀) (by linarith)
    _ = _ := by rw [one_div_div]

/-- The minimum bounds the outgoing odd block and its successor's odd block. -/
theorem outgoing_run_height_bounds {s : ℕ → Run} {q : ℕ} {x : ℕ → ℤ}
    (hc : SignedCycle 1 s q x) (hq : 1 ≤ q) (hmin : ∀ i < q, x 0 ≤ x i)
    (hx : 1 ≤ x 0) :
    ((2 : ℚ) ^ (s 0).a - 1) ≤ (x 0 : ℚ) ∧
      cycleGap s q * ((2 : ℚ) ^ (s 0).a - 1) < (q : ℚ) ∧
      ((2 : ℝ) ^ (s 0).a ≤
        (1 - (2 : ℝ) ^ (-((∑ i ∈ range q, (s i).b : ℕ) : ℝ) / q)) /
          (1 - (1 - (cycleGap s q : ℝ)) ^ ((1 : ℝ) / q))) ∧
      (2 ≤ q → (2 : ℤ) ^ ((s 0).a + (s 0).b) * ((2 : ℤ) ^ (s 1).a - 1) <
        (3 : ℤ) ^ (s 0).a * (x 0 + 1)) := by
  have hr := hc.run 0 (by omega)
  have hPow := realizesRun_pow_two_le hr hx
  have hPowRat : (2 : ℚ) ^ (s 0).a ≤ (x 0 : ℚ) + 1 := by exact_mod_cast hPow
  have hPowReal : (2 : ℝ) ^ (s 0).a ≤ (x 0 : ℝ) + 1 := by exact_mod_cast hPow
  obtain ⟨hd, hLinear⟩ := minimum_polarity hc hq hmin
  refine ⟨by linarith, ?_, hPowReal.trans (cycle_min_jensen_bound hc hq hmin hx), ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hd).1 ((by linarith : (2 : ℚ) ^ (s 0).a - 1 ≤ (x 0 : ℚ) + 1).trans_lt hLinear)
  · intro hq₂
    have hBlock := consecutive_block_upper_bound (h := 1) (s := s) (x := x) le_rfl hx
      (fun i hi => hc.run i (by omega)) (fun i hi => hmin i (by omega))
      (fun i hi j hj hij => by omega)
    simpa [stepTotal, oddTotal] using hBlock.2 (x 2) (hc.run 1 (by omega))


private theorem farey_820_L :
    50508 ≤ (FareyOpenDescent.dyadicPow3Lo 20 31867).2 ∧
    FareyOpenDescent.dyadicOne < (FareyOpenDescent.dyadicPow3Lo 20 31867).1 := by decide

private theorem farey_820_U :
    (FareyOpenDescent.dyadicPow3Hi 20 15601).2 + 1 = 24727 ∧
    (FareyOpenDescent.dyadicPow3Hi 20 15601).1 < 2 * FareyOpenDescent.dyadicOne := by decide

private theorem farey_820_C :
    2 * FareyOpenDescent.dyadicOne ≤
      54962 * (2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 15601).1) := by decide

/-- **Sharpened all-positive Rhin linear-form bound (`2^820 * R^10` for all `R ≥ 1`):**
Combines `Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm` on `R ≥ 2^15 = 32768` with the
unimodular tail Farey bracket `(50508/31867, 24727/15601)` (`q_L + q_U = 47468 > 32767`) on
`1 ≤ R ≤ 32767`. -/
theorem linFormHyp_rhin10_820_all_positive :
    Collatz.MussonGap.LinFormHyp 1 820 10 := by
  intro R K hR hlt
  by_cases hbig : 2 ^ 15 ≤ R
  · exact Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm (2 ^ 15) le_rfl R K hbig hlt
  · have hR_le : R ≤ 32767 := by omega
    have hL : 2 ^ 50508 < 3 ^ 31867 :=
      FareyOpenDescent.pow2_lt_pow3_of_dyadic (fuel := 20) (by norm_num) farey_820_L
    have hU := FareyOpenDescent.pow3_lt_pow2_and_gap_of_dyadic (fuel := 20) (by norm_num) farey_820_U
    have hU_gap : 2 ^ 24727 ≤ 54962 * (2 ^ 24727 - 3 ^ 15601) := by
      have hdy : 0 < 2 * FareyOpenDescent.dyadicOne := by unfold FareyOpenDescent.dyadicOne; positivity
      have hmul : 2 * FareyOpenDescent.dyadicOne * 2 ^ 24727 ≤
          2 * FareyOpenDescent.dyadicOne * (54962 * (2 ^ 24727 - 3 ^ 15601)) := by
        calc 2 * FareyOpenDescent.dyadicOne * 2 ^ 24727
            ≤ 54962 * (2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 15601).1) *
                2 ^ 24727 := Nat.mul_le_mul_right _ farey_820_C
          _ = 54962 * ((2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 15601).1) *
                2 ^ 24727) := by ring
          _ ≤ 54962 * (2 * FareyOpenDescent.dyadicOne * (2 ^ 24727 - 3 ^ 15601)) :=
              Nat.mul_le_mul_left 54962 hU.2
          _ = 2 * FareyOpenDescent.dyadicOne * (54962 * (2 ^ 24727 - 3 ^ 15601)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hdy
    have hgap := FareyOpenDescent.farey_normalized_gap
      (pL := 50508) (qL := 31867) (pU := 24727) (qU := 15601) (B := 32767)
      (by norm_num) hL hU.1 hR hR_le (by norm_num) hlt
    have h54962 : 2 ^ K ≤ 54962 * (2 ^ K - 3 ^ R) := by
      have hmul : 2 ^ 24727 * 2 ^ K ≤ 2 ^ 24727 * (54962 * (2 ^ K - 3 ^ R)) := by
        calc 2 ^ 24727 * 2 ^ K
            ≤ 54962 * ((2 ^ 24727 - 3 ^ 15601) * 2 ^ K) := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_right (2 ^ K) hU_gap
          _ ≤ 54962 * (2 ^ 24727 * (2 ^ K - 3 ^ R)) :=
              Nat.mul_le_mul_left 54962 hgap
          _ = 2 ^ 24727 * (54962 * (2 ^ K - 3 ^ R)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hR10 : 1 ≤ R ^ 10 := Nat.one_le_pow 10 R (by omega)
    have h54962_le : 54962 ≤ 2 ^ 820 * R ^ 10 := by
      have h2_16 : 54962 ≤ 2 ^ 16 := by norm_num
      have h16_820 : 2 ^ 16 ≤ 2 ^ 820 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      exact (h2_16.trans h16_820).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact h54962.trans (Nat.mul_le_mul_right _ h54962_le)

/-- **Sharpened telescoping Rhin height cap (`2^820`, Paper 12 Theorem 3(3)):**
Every contracting prefix above the minimum by two satisfies `(x 0 : ℚ) + h < 2^820 * (h - 2) * A^10`. -/
theorem prefix_drop_rhin_height_bound_820 {h : ℕ} {s : ℕ → Run} {x : ℕ → ℤ}
    (hh : 3 ≤ h) (hx : 1 ≤ x 0)
    (hr : ∀ i < h, RealizesRun 1 (s i) (x i) (x (i + 1)))
    (hmin : ∀ i < h, x 0 ≤ x i)
    (hdist : ∀ i < h, ∀ j < h, i ≠ j → x i ≠ x j)
    (hEnd : x 0 + 2 ≤ x h) (hDrop : (3 : ℕ) ^ oddTotal s h < 2 ^ stepTotal s h) :
    (x 0 : ℚ) + h < 2 ^ 820 * ((h : ℚ) - 2) * (oddTotal s h : ℚ) ^ 10 := by
  have hA : 1 ≤ oddTotal s h := by
    exact (Nat.succ_le_iff.mpr (hr 0 (by omega)).1).trans (single_le_sum (f := fun i => (s i).a)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < h)))
  have hRhin := linFormHyp_rhin10_820_all_positive (oddTotal s h) (stepTotal s h) hA hDrop
  have hForm : (2 : ℚ) ^ stepTotal s h ≤
      2 ^ 820 * (oddTotal s h : ℚ) ^ 10 * (2 ^ stepTotal s h - 3 ^ oddTotal s h) := by
    have hCast := (Nat.cast_le (α := ℚ)).mpr hRhin
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hDrop.le] using hCast
  have hPow : (0 : ℚ) < 2 ^ stepTotal s h := by positivity
  have hX : 0 < (x 0 : ℚ) := by exact_mod_cast (show 0 < x 0 by omega)
  have hDen : 0 < (x 0 : ℚ) + h := by positivity
  have hGap := prefix_drop_gap_bound hh hx hr hmin hdist hEnd
  rw [runSlope_product, ← div_self hPow.ne', ← sub_div] at hGap
  have hScaled := mul_lt_mul_of_pos_left ((lt_div_iff₀ hDen).1 hGap)
    (show (0 : ℚ) < 2 ^ 820 * (oddTotal s h : ℚ) ^ 10 by
      have : (0 : ℚ) < oddTotal s h := by exact_mod_cast hA
      positivity)
  calc
    _ = (2 ^ stepTotal s h / 2 ^ stepTotal s h) * ((x 0 : ℚ) + h) := by
      rw [div_self hPow.ne', one_mul]
    _ ≤ (2 ^ 820 * (oddTotal s h : ℚ) ^ 10 *
        ((2 ^ stepTotal s h - 3 ^ oddTotal s h) / 2 ^ stepTotal s h)) * ((x 0 : ℚ) + h) := by
      apply mul_le_mul_of_nonneg_right _ hDen.le
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hPow).2 hForm
    _ < 2 ^ 820 * (oddTotal s h : ℚ) ^ 10 * ((h : ℚ) - 2) := by
      simpa only [mul_assoc] using hScaled
    _ = _ := mul_right_comm _ _ _

end Langlands.UniversalCycleBounds
