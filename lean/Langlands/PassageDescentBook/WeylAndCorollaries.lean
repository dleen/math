import Langlands.PassageDescentBook
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Quantitative Weyl bounds and descent on dyadic height ladders -/

open scoped BigOperators Topology

namespace Langlands.PassageDescentBook

/-! ## Dirichlet spacing and reciprocal sums -/

/-- The reciprocal of twice the distance to the nearest integer, capped by
the interval length. At an integer the cap itself is the bound. -/
noncomputable def cappedReciprocal (N : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then N else min (N : ℝ) (1 / (2 * x))

private lemma cappedReciprocal_nonneg (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cappedReciprocal N x := by
  unfold cappedReciprocal
  split <;> positivity

private lemma cappedReciprocal_le_cap (N : ℕ) (x : ℝ) :
    cappedReciprocal N x ≤ N := by
  unfold cappedReciprocal
  split
  · exact le_rfl
  · exact min_le_left _ _

private lemma linearPhaseBound_le_cap (N : ℕ) (β : ℝ) :
    linearPhaseBound N β ≤ N := by
  classical
  unfold linearPhaseBound
  split
  · exact le_rfl
  · exact min_le_left _ _

private lemma linearPhaseBound_le_cappedReciprocal {M N : ℕ} (hMN : M ≤ N) (β : ℝ) :
    linearPhaseBound M β ≤ cappedReciprocal N |β - (round β : ℝ)| := by
  have hcap := (linearPhaseBound_le_cap M β).trans (Nat.cast_le.mpr hMN)
  unfold cappedReciprocal
  split_ifs with h
  · exact hcap
  · exact le_min hcap (linearPhaseBound_le_reciprocal M β
      (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)))

private lemma separated_near_rational {α : ℝ} {u : ℤ} {v Q : ℕ} (hv : 0 < v)
    (hvQ : v ≤ Q) (huv : Nat.Coprime u.natAbs v)
    (hα : |α - (u : ℝ) / v| ≤ 1 / ((v : ℝ) * Q))
    {i j : ℕ} (hij : i < j) (hshort : 2 * (j - i) ≤ v) (k : ℤ) :
    1 / (2 * (v : ℝ)) ≤ |α * ((j : ℝ) - i) - (k : ℝ)| := by
  let m := j - i
  have hm : 0 < m := Nat.sub_pos_of_lt hij
  have hmv : m < v := by omega
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hv.trans_le hvQ
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hmR : (m : ℝ) = (j : ℝ) - i := by exact Nat.cast_sub hij.le
  let z : ℤ := u * (m : ℤ) - (v : ℤ) * k
  have hz : z ≠ 0 := by
    intro hzero
    have hu : IsUnit (u : ZMod v) :=
      (ZMod.coe_int_isUnit_iff_isCoprime u v).mpr
        ((Nat.isCoprime_iff_coprime.mpr huv.symm).of_isCoprime_of_dvd_right Int.dvd_natAbs_self)
    have hprod : (u : ZMod v) * (m : ZMod v) = 0 := by
      have h := congrArg (fun t : ℤ => (t : ZMod v)) hzero
      simpa [z, Int.cast_sub, Int.cast_mul] using h
    have hm0 : (m : ZMod v) = 0 := hu.mul_left_cancel (by simpa using hprod)
    have hmod := (ZMod.natCast_eq_natCast_iff m 0 v).mp (by simpa using hm0)
    exact hm.ne' (hmod.eq_of_lt_of_lt hmv hv)
  have hlarge : 1 ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have hsmall : |(α - (u : ℝ) / v) * m| ≤ 1 / (2 * (v : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)]
    refine (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg m)).trans ?_
    have hmQ : (2 : ℝ) * m ≤ Q := by
      exact_mod_cast (show 2 * m ≤ Q from hshort.trans hvQ)
    apply (le_div_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mpr
    have he : 1 / ((v : ℝ) * Q) * m * (2 * v) = (2 * m) / (Q : ℝ) := by
      field_simp
    rw [he, div_le_iff₀ hQ, one_mul]
    exact hmQ
  have hdiff : (z : ℝ) / v =
      (α * ((j : ℝ) - i) - k) - (α - (u : ℝ) / v) * m := by
    push_cast [z]
    rw [← hmR]
    field_simp
    ring
  have hlower : 1 / (v : ℝ) ≤ |(z : ℝ) / v| := by
    rw [abs_div, abs_of_pos hvR]
    exact div_le_div_of_nonneg_right hlarge hvR.le
  have htriangle := abs_sub (α * ((j : ℝ) - i) - (k : ℝ)) ((α - (u : ℝ) / v) * m)
  rw [← hdiff] at htriangle
  have he : 1 / (v : ℝ) = 2 * (1 / (2 * (v : ℝ))) := by ring
  linarith only [hlower, htriangle, hsmall, he]

private lemma reciprocal_sum_on_one_side (S : Finset ℕ) (N v : ℕ) (hv : 0 < v)
    (f : ℕ → ℝ) (hspan : ∀ h ∈ S, 0 ≤ f h ∧ f h ≤ 1 / 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (2 * (v : ℝ)) ≤ |f i - f j|) :
    ∑ h ∈ S, cappedReciprocal N (f h) ≤ N + (v : ℝ) * (harmonic v : ℝ) := by
  classical
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  let bucket (h : ℕ) : ℕ := ⌊2 * (v : ℝ) * f h⌋₊
  have hlow (h) (hh : h ∈ S) : (bucket h : ℝ) ≤ 2 * (v : ℝ) * f h :=
    Nat.floor_le (by positivity [(hspan h hh).1])
  have hhigh (h) : 2 * (v : ℝ) * f h < (bucket h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmap (h) (hh : h ∈ S) : bucket h ∈ Finset.range (v + 1) := by
    have hb : (bucket h : ℝ) ≤ v := (hlow h hh).trans (by
      nlinarith only [(hspan h hh).2, mul_le_mul_of_nonneg_left (hspan h hh).2 hvR.le])
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hb))
  have hfiber (b : ℕ) : (S.filter (fun h => bucket h = b)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hib⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hjb⟩ := Finset.mem_filter.mp hj
    by_contra hne
    have hi' := hlow i hi
    have hj' := hlow j hj
    have hi'' := hhigh i
    have hj'' := hhigh j
    rw [hib] at hi' hi''
    rw [hjb] at hj' hj''
    have hab : |2 * (v : ℝ) * (f i - f j)| < 1 := by
      apply abs_lt.mpr
      constructor <;> linarith only [hi', hi'', hj', hj'']
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (v : ℝ))] at hab
    exact (not_lt_of_ge ((div_le_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mp
      (hsep i hi j hj hne))) (by rwa [mul_comm] at hab)
  let cost (b : ℕ) : ℝ := if b = 0 then N else v / (b : ℝ)
  have hcost (b) : 0 ≤ cost b := by
    dsimp [cost]
    split <;> positivity
  have hbound (b) (h) (hh : h ∈ S.filter (fun h => bucket h = b)) :
      cappedReciprocal N (f h) ≤ cost b := by
    obtain ⟨hh, hb⟩ := Finset.mem_filter.mp hh
    by_cases hb0 : b = 0
    · simpa [cost, hb0] using cappedReciprocal_le_cap N (f h)
    have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
    have hbf := hlow h hh
    rw [hb] at hbf
    have hfpos : 0 < f h := by
      by_contra! hf
      exact hbpos.not_ge (hbf.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hf))
    change cappedReciprocal N (f h) ≤ if b = 0 then (N : ℝ) else v / (b : ℝ)
    rw [if_neg hb0, cappedReciprocal, if_neg hfpos.ne']
    refine (min_le_right _ _).trans ?_
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * f h) hbpos).mpr
    linarith only [hbf]
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun h => cappedReciprocal N (f h))]
  calc
    _ ≤ ∑ b ∈ Finset.range (v + 1), cost b := by
      apply Finset.sum_le_sum
      intro b _
      refine (Finset.sum_le_card_nsmul _ _ _ (hbound b)).trans ?_
      rw [nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber b)) (hcost b)
    _ = _ := by
      rw [Finset.sum_range_succ', harmonic, Rat.cast_sum, Finset.mul_sum, add_comm (N : ℝ)]
      rw [show cost 0 = (N : ℝ) from rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      simp [cost, div_eq_mul_inv]

private lemma reciprocal_sum_on_block {α : ℝ} {u : ℤ} {v Q : ℕ} (hv : 0 < v)
    (hvQ : v ≤ Q) (huv : Nat.Coprime u.natAbs v)
    (hα : |α - (u : ℝ) / v| ≤ 1 / ((v : ℝ) * Q))
    (S : Finset ℕ) (N : ℕ)
    (hshort : ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * (j - i) < v) :
    ∑ h ∈ S, cappedReciprocal N |α * h - (round (α * h) : ℝ)| ≤
      2 * ((N : ℝ) + (v : ℝ) * (harmonic v : ℝ)) := by
  classical
  let e (h : ℕ) : ℝ := α * h - (round (α * h) : ℝ)
  have hdist (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i < j) :
      1 / (2 * (v : ℝ)) ≤ |e j - e i| := by
    convert separated_near_rational hv hvQ huv hα hij (hshort i hi j hj hij).le
      (round (α * j) - round (α * i)) using 1
    dsimp [e]
    push_cast
    congr 1
    ring
  have hsep (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : i ≠ j) :
      1 / (2 * (v : ℝ)) ≤ |e i - e j| := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · rw [abs_sub_comm]
      exact hdist i hi j hj hij
    · exact hdist j hj i hi hji
  let f (h : ℕ) := |e h|
  have hspan (h : ℕ) : 0 ≤ f h ∧ f h ≤ 1 / 2 := ⟨abs_nonneg _, abs_sub_round _⟩
  change ∑ h ∈ S, cappedReciprocal N (f h) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun h => 0 ≤ e h)]
  have hp := reciprocal_sum_on_one_side (S.filter (fun h => 0 ≤ e h)) N v hv f
    (fun h _ => hspan h) (by
      intro i hi j hj hij
      obtain ⟨hi, hpi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hpj⟩ := Finset.mem_filter.mp hj
      simpa only [f, abs_of_nonneg hpi, abs_of_nonneg hpj] using hsep i hi j hj hij)
  have hn := reciprocal_sum_on_one_side (S.filter (fun h => ¬0 ≤ e h)) N v hv f
    (fun h _ => hspan h) (by
      intro i hi j hj hij
      obtain ⟨hi, hni⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, hnj⟩ := Finset.mem_filter.mp hj
      simpa only [f, abs_of_neg (lt_of_not_ge hni), abs_of_neg (lt_of_not_ge hnj),
        neg_sub_neg, abs_sub_comm (e j) (e i)] using hsep i hi j hj hij)
  linarith only [hp, hn]

/-- Dirichlet's reciprocal-distance sum, including integral phases. Break
the index interval into blocks of length `(v + 1) / 2` so that each block
has spacing at least `1 / (2 * v)` on the circle. -/
theorem sum_cappedReciprocal_le (N H : ℕ) (α : ℝ) (u : ℤ) (v Q : ℕ)
    (hv : 0 < v) (hvQ : v ≤ Q) (huv : Nat.Coprime u.natAbs v)
    (hα : |α - (u : ℝ) / v| ≤ 1 / ((v : ℝ) * Q)) :
    ∑ h ∈ Finset.Icc 1 H, cappedReciprocal N |α * h - (round (α * h) : ℝ)| ≤
      8 * ((H : ℝ) / v + 1) * ((N : ℝ) + v * Real.log (2 * v)) := by
  classical
  let b := (v + 1) / 2
  let T := Finset.Icc 1 H
  let f (h : ℕ) := cappedReciprocal N |α * h - (round (α * h) : ℝ)|
  have hb : 0 < b := by dsimp [b]; omega
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hmap (h) (hh : h ∈ T) : h / b ∈ Finset.range (H / b + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hh).2))
  have hshort (k i : ℕ) (hi : i ∈ T.filter (fun h => h / b = k))
      (j : ℕ) (hj : j ∈ T.filter (fun h => h / b = k)) (hij : i < j) :
      2 * (j - i) < v := by
    have hj' := Nat.mod_add_div j b
    have hi' := Nat.mod_add_div i b
    rw [(Finset.mem_filter.mp hj).2] at hj'
    rw [(Finset.mem_filter.mp hi).2] at hi'
    have hjb := Nat.mod_lt j hb
    have hib := Nat.mod_lt i hb
    dsimp [b] at *
    omega
  have hblocks : ((H / b + 1 : ℕ) : ℝ) ≤ 2 * ((H : ℝ) / v + 1) := by
    have hvb : (v : ℝ) ≤ 2 * (b : ℝ) := by
      exact_mod_cast (show v ≤ 2 * b from by dsimp [b]; omega)
    have hmul : ((H / b : ℕ) : ℝ) * (b : ℝ) ≤ H := by
      exact_mod_cast Nat.div_mul_le_self H b
    have hh : ((H / b : ℕ) : ℝ) ≤ 2 * ((H : ℝ) / v) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hvR).mpr
      calc
        _ ≤ ((H / b : ℕ) : ℝ) * (2 * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hvb (Nat.cast_nonneg _)
        _ ≤ _ := by linarith only [hmul]
    push_cast
    linarith only [hh]
  have hlog := harmonic_le_one_add_log v
  have hlogv : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast hv)
  have hlog2 := Real.log_two_gt_d9
  have hbnd : (harmonic v : ℝ) ≤ 2 * Real.log (2 * v) := by
    rw [Real.log_mul (by norm_num) hvR.ne']
    linarith only [hlog, hlogv, hlog2]
  have hcost : (N : ℝ) + (v : ℝ) * (harmonic v : ℝ) ≤
      2 * ((N : ℝ) + v * Real.log (2 * v)) := by
    linarith only [mul_le_mul_of_nonneg_left hbnd hvR.le, Nat.cast_nonneg (α := ℝ) N]
  change ∑ h ∈ T, f h ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]
  calc
    _ ≤ ∑ _k ∈ Finset.range (H / b + 1), 2 * ((N : ℝ) + (v : ℝ) * (harmonic v : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      exact reciprocal_sum_on_block hv hvQ huv hα _ N (hshort k)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hlogNonneg : 0 ≤ Real.log (2 * (v : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ v := by exact_mod_cast hv
        linarith)
      calc
        _ ≤ ((H / b + 1 : ℕ) : ℝ) * (2 * (2 * ((N : ℝ) + v * Real.log (2 * v)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (by norm_num)) (by positivity)
        _ ≤ (2 * ((H : ℝ) / v + 1)) * (2 * (2 * ((N : ℝ) + v * Real.log (2 * v)))) :=
          mul_le_mul_of_nonneg_right hblocks (by positivity)
        _ = _ := by ring

/-- The same reciprocal-distance estimate for the geometric majorants.
Individual overlaps may have different lengths up to `N`. -/
theorem sum_linearPhaseBound_le (L : ℕ → ℕ) (N H : ℕ) (α : ℝ) (u : ℤ) (v Q : ℕ)
    (hv : 0 < v) (hvQ : v ≤ Q) (huv : Nat.Coprime u.natAbs v)
    (hα : |α - (u : ℝ) / v| ≤ 1 / ((v : ℝ) * Q))
    (hL : ∀ h ∈ Finset.Icc 1 H, L h ≤ N) :
    ∑ h ∈ Finset.Icc 1 H, linearPhaseBound (L h) (α * h) ≤
      8 * ((H : ℝ) / v + 1) * ((N : ℝ) + v * Real.log (2 * v)) :=
  (Finset.sum_le_sum (fun h hh => linearPhaseBound_le_cappedReciprocal (hL h hh) _)).trans
    (sum_cappedReciprocal_le N H α u v Q hv hvQ huv hα)

/-! ## Quadratic and polynomial Weyl bounds -/

private lemma dirichlet_window_cost_le {n q δ : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {k : ℕ} (hk : 1 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hlo : n ^ δ ≤ q) (hhi : q ≤ n ^ ((k : ℝ) + 1 - δ)) :
    (n ^ k / q + 1) * (n + q * Real.log (2 * q)) ≤
      (4 + 4 * ((k : ℝ) + 1) / δ) * n ^ ((k : ℝ) + 1 - δ / 2) := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let A : ℝ := 1 + 2 * ((k : ℝ) + 1) / δ
  let e : ℝ := (k : ℝ) + 1 - δ / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlog : Real.log (2 * q) ≤ A * n ^ (δ / 2) := by
    have hq' : q ≤ n ^ ((k : ℝ) + 1) :=
      hhi.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    have hl := Real.log_le_log hq0 hq'
    rw [Real.log_rpow hn0] at hl
    rw [Real.log_mul (by norm_num) hq0.ne']
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hc : Real.log n ≤ n ^ (δ / 2) / (δ / 2) :=
      Real.log_le_rpow_div (by positivity) (by positivity)
    have hh : (1 : ℝ) ≤ n ^ (δ / 2) := Real.one_le_rpow hn (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (k : ℝ) + 1)
    dsimp [A]
    rw [add_mul, one_mul]
    linarith only [hl, h2, hh, hmul, show
      ((k : ℝ) + 1) * (n ^ (δ / 2) / (δ / 2)) =
        2 * ((k : ℝ) + 1) / δ * n ^ (δ / 2) by ring]
  have hre (a : ℝ) (ha : a ≤ e) : n ^ a ≤ n ^ e :=
    Real.rpow_le_rpow_of_exponent_le hn ha
  have h1 : n ^ k / q * n ≤ n ^ e := calc
    _ ≤ n ^ k / n ^ δ * n :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo) hn0.le
    _ = n ^ ((k : ℝ) - δ + 1) := by
      rw [Real.rpow_add hn0, Real.rpow_sub hn0, Real.rpow_natCast, Real.rpow_one]
    _ ≤ _ := hre _ (by dsimp [e]; linarith)
  have h2 : n ≤ n ^ e := calc
    n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
    _ ≤ _ := hre 1 (by dsimp [e]; linarith)
  have h3 : n ^ k * Real.log (2 * q) ≤ A * n ^ e := calc
    _ ≤ n ^ k * (A * n ^ (δ / 2)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = A * n ^ ((k : ℝ) + δ / 2) := by rw [Real.rpow_add hn0, Real.rpow_natCast]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hre _ (by dsimp [e]; linarith)) hA
  have h4 : q * Real.log (2 * q) ≤ A * n ^ e := calc
    _ ≤ q * (A * n ^ (δ / 2)) := mul_le_mul_of_nonneg_left hlog hq0.le
    _ ≤ n ^ ((k : ℝ) + 1 - δ) * (A * n ^ (δ / 2)) :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = _ := by
      rw [show e = ((k : ℝ) + 1 - δ) + δ / 2 by dsimp [e]; ring, Real.rpow_add hn0]
      ring
  calc
    _ = n ^ k / q * n + n + n ^ k * Real.log (2 * q) + q * Real.log (2 * q) := by
      field_simp
      ring
    _ ≤ n ^ e + n ^ e + A * n ^ e + A * n ^ e := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by dsimp [A, e]; ring

/-- A quadratic phase saves `δ / 4` in the exponent when twice its leading
coefficient has a reduced approximant in the denominator window. -/
theorem weyl_quadratic_power_saving (N : ℕ) (hN : 0 < N) (a b c : ℝ)
    (u : ℤ) (v Q : ℕ) (hv : 0 < v) (hvQ : v ≤ Q) (huv : Nat.Coprime u.natAbs v)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hα : |2 * a - (u : ℝ) / v| ≤ 1 / ((v : ℝ) * Q))
    (hlo : (N : ℝ) ^ δ ≤ v) (hhi : (v : ℝ) ≤ (N : ℝ) ^ (2 - δ)) :
    ‖∑ m ∈ Finset.range N, phase (a * (m : ℝ) ^ 2 + b * m + c)‖ ≤
      Real.sqrt (65 + 128 / δ) * (N : ℝ) ^ (1 - δ / 4) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by positivity
  let f (h : ℕ) := cappedReciprocal N |2 * a * h - (round (2 * a * h) : ℝ)|
  have hs : (∑ h ∈ Finset.Ico 1 N, linearPhaseBound (N - h) (2 * a * h)) ≤
      8 * ((N : ℝ) / v + 1) * ((N : ℝ) + v * Real.log (2 * v)) := calc
    _ ≤ ∑ h ∈ Finset.Ico 1 N, f h := Finset.sum_le_sum (fun _ _ =>
      linearPhaseBound_le_cappedReciprocal (Nat.sub_le _ _) _)
    _ ≤ ∑ h ∈ Finset.Icc 1 N, f h :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ h => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp h).1, (Finset.mem_Ico.mp h).2.le⟩)
        (fun _ _ _ => cappedReciprocal_nonneg _ (abs_nonneg _))
    _ ≤ _ := sum_cappedReciprocal_le N N (2 * a) u v Q hv hvQ huv hα
  have hc := dirichlet_window_cost_le hNR (show (1 : ℝ) ≤ v by exact_mod_cast hv)
    (k := 1) le_rfl hδ hδ' hlo (by norm_num; exact hhi)
  norm_num at hc
  have hsmall : (N : ℝ) ≤ (N : ℝ) ^ (2 - δ / 2) := calc
    _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  have hsq := weyl_ineq_quadratic N a b c
  have hscaled :
      ‖∑ m ∈ Finset.range N, phase (a * (m : ℝ) ^ 2 + b * m + c)‖ ^ 2 ≤
        (65 + 128 / δ) * (N : ℝ) ^ (2 - δ / 2) := by
    calc
      _ ≤ (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N, linearPhaseBound (N - h) (2 * a * h) := hsq
      _ ≤ (N : ℝ) ^ (2 - δ / 2) + 2 * (8 * (((N : ℝ) / v + 1) *
          ((N : ℝ) + v * Real.log (2 * v)))) := by
        refine add_le_add hsmall (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        simpa only [mul_assoc] using hs
      _ ≤ (N : ℝ) ^ (2 - δ / 2) + 2 * (8 * ((4 + 8 / δ) * (N : ℝ) ^ (2 - δ / 2))) := by
        gcongr
      _ = _ := by ring
  have hroot := Real.sqrt_le_sqrt hscaled
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((N : ℝ) ^ _),
    ← Real.rpow_mul hN0.le, show (2 - δ / 2) * (1 / 2 : ℝ) = 1 - δ / 4 by ring] at hroot
  exact hroot

/-- The linear case uses the nearest-integer distance of the coefficient
itself. A distance at least `N^(δ - 1)` saves `δ` in the exponent. -/
theorem weyl_linear_power_saving (P : Polynomial ℤ) (hP : P.natDegree = 1)
    (N : ℕ) (hN : 0 < N) (α δ : ℝ)
    (hα : (N : ℝ) ^ (δ - 1) ≤
      |α * (P.leadingCoeff : ℝ) - (round (α * (P.leadingCoeff : ℝ)) : ℝ)|) :
    ‖∑ m ∈ Finset.range N, phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))‖ ≤
      (N : ℝ) ^ (1 - δ) / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := weyl_recursive_poly_bound α 0 N P
  rw [polynomialWeylBound, if_pos hP.le, show P.coeff 1 = P.leadingCoeff by
    rw [Polynomial.leadingCoeff, hP]] at h
  refine h.trans ((linearPhaseBound_le_reciprocal N _ ((Real.rpow_pos_of_pos hN0 _).trans_le hα)).trans ?_)
  calc
    _ ≤ 1 / (2 * (N : ℝ) ^ (δ - 1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hα (by norm_num))
    _ = _ := by
      rw [show 1 - δ = -(δ - 1) by ring, Real.rpow_neg hN0.le]
      ring

private lemma polynomial_difference_leadingCoeff (P : Polynomial ℤ) (d : ℕ)
    (hP : P.natDegree = d + 1) {h : ℤ} (hh : h ≠ 0) :
    let D := P.comp (Polynomial.X + Polynomial.C h) - P
    D.natDegree = d ∧ D.leadingCoeff = (d + 1 : ℕ) * P.leadingCoeff * h := by
  let D := P.comp (Polynomial.X + Polynomial.C h) - P
  let R := P.hasseDeriv d
  have hR : R.natDegree ≤ 1 := by
    simpa [R, hP] using Polynomial.natDegree_hasseDeriv_le P d
  have hcoeff : D.coeff d = (d + 1 : ℕ) * P.leadingCoeff * h := by
    change (P.comp (Polynomial.X + Polynomial.C h) - P).coeff d = _
    rw [Polynomial.coeff_sub, ← Polynomial.taylor_apply, Polynomial.taylor_coeff]
    change R.eval h - P.coeff d = _
    conv_lhs => congr; rw [Polynomial.eq_X_add_C_of_natDegree_le_one hR]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, R,
      Polynomial.hasseDeriv_coeff, Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    rw [show 1 + d = d + 1 by omega, Nat.choose_succ_self_right, ← hP, ← Polynomial.leadingCoeff]
    ring
  have hd : D.natDegree = d := by
    have hle := polynomial_difference_natDegree_lt P h (by omega)
    have hne : P.leadingCoeff ≠ 0 := by
      have hP0 : P ≠ 0 := by intro hz; simp [hz] at hP
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hcoef : D.coeff d ≠ 0 := by rw [hcoeff]; exact mul_ne_zero (mul_ne_zero (by positivity) hne) hh
    have hge := Polynomial.le_natDegree_of_ne_zero hcoef
    change D.natDegree < P.natDegree at hle
    omega
  exact ⟨hd, by rw [Polynomial.leadingCoeff, hd, hcoeff]⟩

/-- A uniform power bound for the number of divisors. The finitely many
primes below `2^(1 / ε)` contribute a constant. For larger primes,
`a + 1 ≤ 2^a ≤ p^(ε * a)` for every exponent `a`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  classical
  let T := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let t : ℝ := (2 : ℝ) ^ ε - 1
  let B := 1 + 1 / t
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [one_div_pos.mpr ht]
  have hBt : 1 ≤ B * t := by
    have he : B * t = t + 1 := by dsimp only [B]; field_simp
    linarith only [he, ht]
  refine ⟨B ^ T, one_le_pow₀ hB, ?_⟩
  intro m hm
  let c (p : ℕ) := if p < T then B else 1
  have hterm (p : ℕ) (hp : p ∈ m.primeFactors) :
      (m.factorization p : ℝ) + 1 ≤ c p * ((p : ℝ) ^ m.factorization p) ^ ε := by
    let a := m.factorization p
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) ≤ p := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm (a : ℝ) ε, Real.rpow_mul hp0,
      Real.rpow_natCast]
    by_cases hpT : p < T
    · have hbern := one_add_mul_le_pow (a := t) (by linarith only [ht]) a
      have hbase : 1 + t ≤ (p : ℝ) ^ ε := by
        dsimp only [t]
        rw [add_sub_cancel]
        exact Real.rpow_le_rpow (by norm_num) hp2 hε.le
      have hmul := mul_le_mul_of_nonneg_right hBt (Nat.cast_nonneg (α := ℝ) a)
      calc
        _ ≤ B * (1 + (a : ℝ) * t) := by nlinarith only [hB, hmul]
        _ ≤ B * (1 + t) ^ a := mul_le_mul_of_nonneg_left hbern (by positivity)
        _ ≤ _ := by
          simp only [c, if_pos hpT]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [ht]) hbase _) (by positivity)
    · have hpT' : (2 : ℝ) ^ (1 / ε) ≤ p :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt hpT))
      have hbase : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hpT' hε.le
        rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
          Real.rpow_one] at hh
      have hbern := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) a
      calc
        _ ≤ (2 : ℝ) ^ a := by simpa [a, add_comm, one_add_one_eq_two] using hbern
        _ ≤ _ := by
          simp only [c, if_neg hpT, one_mul]
          exact pow_le_pow_left₀ (by norm_num) hbase _
  have hprimeProd : (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hm.ne'
  have hC : ∏ p ∈ m.primeFactors, c p ≤ B ^ T := by
    let S := m.primeFactors.filter (· < T)
    have hS : S ⊆ Finset.range T := fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hprod : (∏ p ∈ S, B) = ∏ p ∈ m.primeFactors, c p := by
      rw [Finset.prod_filter]
    rw [← hprod, Finset.prod_const]
    exact pow_le_pow_right₀ hB ((Finset.card_le_card hS).trans_eq (Finset.card_range T))
  rw [Nat.card_divisors hm.ne', Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ m.primeFactors, c p * ((p : ℝ) ^ m.factorization p) ^ ε := by
      have h0 : ∀ p ∈ m.primeFactors, (0 : ℝ) ≤ (m.factorization p : ℝ) + 1 := fun _ _ => by positivity
      generalize m.primeFactors = PF at hterm h0 ⊢
      induction PF using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 := hterm a (Finset.mem_insert_self a s)
          have h2 := ih (fun p hp => hterm p (Finset.mem_insert_of_mem hp))
            (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
          exact mul_le_mul h1 h2 (Finset.prod_nonneg fun p hp => h0 p (Finset.mem_insert_of_mem hp))
            ((h0 a (Finset.mem_insert_self a s)).trans h1)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity), hprimeProd]
      exact mul_le_mul_of_nonneg_right hC (by positivity)

private noncomputable def shiftProductSum (N : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => f m
  | k + 1, m => ∑ h ∈ Finset.Icc 1 N, shiftProductSum N f k (m * h)

private lemma shiftProductSum_nonneg (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (k m : ℕ) : 0 ≤ shiftProductSum N f k m := by
  induction k generalizing m with
  | zero => exact hf m
  | succ k ih => exact Finset.sum_nonneg (fun _ _ => ih _)

private lemma twoFactor_sum_le (N H : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (D : ℝ) (hD : ∀ t ∈ Finset.Icc 1 (N * H), (t.divisors.card : ℝ) ≤ D) :
    ∑ h ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 H, f (h * j) ≤
      D * ∑ t ∈ Finset.Icc 1 (N * H), f t := by
  classical
  let S := Finset.Icc 1 N ×ˢ Finset.Icc 1 H
  let product (p : ℕ × ℕ) := p.1 * p.2
  let T := Finset.Icc 1 (N * H)
  have hmap (p) (hp : p ∈ S) : product p ∈ T := by
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨h₁, hN⟩ := Finset.mem_Icc.mp hp₁
    obtain ⟨h₂, hH⟩ := Finset.mem_Icc.mp hp₂
    exact Finset.mem_Icc.mpr ⟨Nat.mul_le_mul h₁ h₂, Nat.mul_le_mul hN hH⟩
  have hcard (t) (ht : t ∈ T) : (S.filter (fun p => product p = t)).card ≤ t.divisors.card := by
    classical
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      have hprod := (Finset.mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, by have := (Finset.mem_Icc.mp ht).1; omega⟩
    · intro p hp q hq he
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hp0 : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1).1
      have heq : p.1 * p.2 = p.1 * q.2 := by
        change p.1 = q.1 at he
        calc
          _ = t := hp'.2
          _ = q.1 * q.2 := hq'.2.symm
          _ = _ := by rw [he]
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp0 heq)
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => f (p.1 * p.2))]
  change ∑ p ∈ S, f (product p) ≤ D * ∑ t ∈ T, f t
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun p => f (product p)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  calc
    _ = ∑ _p ∈ S.filter (fun p => product p = t), f t := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hcard t ht)).trans (hD t ht)) (hf t)

private lemma shiftProductSum_le (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (k m : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ t ∈ Finset.Icc 1 (N ^ k), (t.divisors.card : ℝ) ≤ D) :
    shiftProductSum N f k m ≤ D ^ k * ∑ t ∈ Finset.Icc 1 (N ^ k), f (m * t) := by
  induction k generalizing m with
  | zero => simp [shiftProductSum]
  | succ k ih =>
    have hdiv' (t) (ht : t ∈ Finset.Icc 1 (N ^ k)) : (t.divisors.card : ℝ) ≤ D := by
      have ht' := Finset.mem_Icc.mp ht
      apply hdiv t
      refine Finset.mem_Icc.mpr ⟨ht'.1, ?_⟩
      exact ht'.2.trans (Nat.pow_le_pow_right hN (Nat.le_succ _))
    rw [shiftProductSum]
    calc
      _ ≤ ∑ h ∈ Finset.Icc 1 N, D ^ k * ∑ t ∈ Finset.Icc 1 (N ^ k), f (m * (h * t)) := by
        apply Finset.sum_le_sum
        intro h _
        simpa only [Nat.mul_assoc] using ih (m * h) hdiv'
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ' N, pow_succ D, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (twoFactor_sum_le N (N ^ k) (fun t => f (m * t)) (fun t => hf _) D
            (by simpa only [pow_succ' N] using hdiv)) (by positivity)

private lemma average_pow_le (N : ℕ) (hN : 0 < N) (F : ℕ → ℝ)
    (hF : ∀ h ∈ Finset.Icc 1 N, 0 ≤ F h) (p : ℕ) :
    ((∑ h ∈ Finset.Icc 1 N, F h) / (N : ℝ)) ^ (p + 1) ≤
      (∑ h ∈ Finset.Icc 1 N, F h ^ (p + 1)) / (N : ℝ) := by
  have h := pow_sum_le_card_mul_sum_pow hF p
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [div_pow]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [pow_succ]
  field_simp

private lemma add_two_mul_pow_le {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) {p : ℕ} (hp : 0 < p) :
    (a + 2 * x) ^ p ≤ (3 : ℝ) ^ p * (a + x ^ p) := by
  have ham : a + 2 * x ≤ 3 * max a x :=
    calc
      _ ≤ max a x + 2 * max a x :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      _ = _ := by ring
  have hmax : (max a x) ^ p ≤ a + x ^ p := by
    rcases le_total a x with h | h
    · rw [max_eq_right h]
      linarith only [ha]
    · rw [max_eq_left h]
      have haa := pow_le_pow_of_le_one ha ha' (show 1 ≤ p from hp)
      rw [pow_one] at haa
      linarith only [haa, pow_nonneg hx p]
  exact (pow_le_pow_left₀ (by positivity) ham p).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hmax (by positivity))

private noncomputable def weylConstant : ℕ → ℝ
  | 0 => 1
  | k + 1 => 3 ^ (2 ^ k : ℕ) * (1 + weylConstant k)

private lemma weylConstant_pos (k : ℕ) : 0 < weylConstant k := by
  induction k with
  | zero => norm_num [weylConstant]
  | succ k ih => simp only [weylConstant]; positivity

private lemma polynomialWeylBound_normalized (α β : ℝ) (N : ℕ) (hN : 0 < N)
    (k : ℕ) (P : Polynomial ℤ) (hP : P.natDegree = k + 1) (L : ℕ) (hL : L ≤ N)
    (m : ℕ)
    (hβ : α * ((k + 1).factorial : ℝ) * (P.leadingCoeff : ℝ) = β * m) :
    let f := fun t : ℕ => cappedReciprocal N |β * t - (round (β * t) : ℝ)|
    (polynomialWeylBound α k P L / (N : ℝ)) ^ (2 ^ k : ℕ) ≤
      weylConstant k * (1 / (N : ℝ) + shiftProductSum N f k m / (N : ℝ) ^ (k + 1)) := by
  let f (t : ℕ) := cappedReciprocal N |β * t - (round (β * t) : ℝ)|
  change _ ≤ weylConstant k * (1 / (N : ℝ) + shiftProductSum N f k m / (N : ℝ) ^ (k + 1))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB0 (j : ℕ) (Q : Polynomial ℤ) (M : ℕ) : 0 ≤ polynomialWeylBound α j Q M :=
    (norm_nonneg _).trans (weyl_recursive_poly_bound α j M Q)
  induction k generalizing P L m with
  | zero =>
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one] at hβ
    simp only [pow_zero, pow_one, weylConstant, shiftProductSum, one_mul, Nat.zero_add]
    rw [polynomialWeylBound, if_pos (by omega), show P.coeff 1 = P.leadingCoeff by
      rw [Polynomial.leadingCoeff, hP], hβ]
    have hf : linearPhaseBound L (β * m) ≤ f m := linearPhaseBound_le_cappedReciprocal hL _
    linarith only [div_le_div_of_nonneg_right hf hN0.le, one_div_pos.mpr hN0]
  | succ k ih =>
    let S := Finset.Icc 1 N
    let Q (h : ℕ) := P.comp (Polynomial.X + Polynomial.C (h : ℤ)) - P
    let X (h : ℕ) := polynomialWeylBound α k (Q h) (L - h) / (N : ℝ)
    let G (h : ℕ) := 1 / (N : ℝ) + 2 * X h
    let p : ℕ := 2 ^ k
    have hp : 0 < p := by dsimp [p]; positivity
    have hX (h) : 0 ≤ X h := div_nonneg (hB0 _ _ _) hN0.le
    have hG (h) : 0 ≤ G h :=
      add_nonneg (one_div_nonneg.mpr hN0.le) (mul_nonneg (by norm_num) (hX h))
    have hnorm : (polynomialWeylBound α (k + 1) P L / (N : ℝ)) ^ 2 ≤
        (∑ h ∈ S, G h) / (N : ℝ) := by
      let K : ℝ := (L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 L, polynomialWeylBound α k (Q h) (L - h)
      have hK : 0 ≤ K := by
        have := Finset.sum_nonneg (s := Finset.Ico 1 L) fun h _ => hB0 k (Q h) (L - h)
        dsimp only [K]
        positivity
      have hB : polynomialWeylBound α (k + 1) P L ≤ Real.sqrt K := by
        rw [polynomialWeylBound, if_neg (by omega)]
        exact min_le_right _ _
      have hs := pow_le_pow_left₀ (hB0 (k + 1) P L) hB 2
      rw [Real.sq_sqrt hK] at hs
      have hpad : ∑ h ∈ Finset.Ico 1 L, polynomialWeylBound α k (Q h) (L - h) ≤
          ∑ h ∈ S, polynomialWeylBound α k (Q h) (L - h) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ h => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp h).1,
            (Finset.mem_Ico.mp h).2.le.trans hL⟩) (fun _ _ _ => hB0 _ _ _)
      rw [div_pow]
      refine (div_le_div_of_nonneg_right (hs.trans (add_le_add (Nat.cast_le.mpr hL)
        (mul_le_mul_of_nonneg_left hpad (by norm_num)))) (by positivity)).trans_eq ?_
      simp only [G, X, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.sum_div,
        S, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    have hJ : ((∑ h ∈ S, G h) / (N : ℝ)) ^ p ≤ (∑ h ∈ S, G h ^ p) / (N : ℝ) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [hj]
      exact average_pow_le N hN G (fun h _ => hG h) j
    have hstep (h : ℕ) (hh : h ∈ S) : G h ^ p ≤
        weylConstant (k + 1) *
          (1 / (N : ℝ) + shiftProductSum N f k (m * h) / (N : ℝ) ^ (k + 1)) := by
      have hh0 : 0 < h := (Finset.mem_Icc.mp hh).1
      have hd := polynomial_difference_leadingCoeff P (k + 1) hP
        (show (h : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr hh0.ne')
      have hshift : α * ((k + 1).factorial : ℝ) * ((Q h).leadingCoeff : ℝ) =
          β * ((m * h : ℕ) : ℝ) := by
        have hl : (Q h).leadingCoeff = _ := hd.2
        rw [hl]
        push_cast
        rw [show (k + 1 + 1).factorial = (k + 1 + 1) * (k + 1).factorial
          from Nat.factorial_succ (k + 1)] at hβ
        push_cast at hβ
        linear_combination (h : ℝ) * hβ
      have hx := ih (Q h) hd.1 (L - h) ((Nat.sub_le _ _).trans hL) (m * h) hshift
      have hz := shiftProductSum_nonneg N f (fun t => cappedReciprocal_nonneg _ (abs_nonneg _))
        k (m * h)
      refine (add_two_mul_pow_le (one_div_nonneg.mpr hN0.le)
        ((div_le_iff₀ hN0).mpr (by simpa only [one_mul] using hN1)) (hX h) hp).trans ?_
      rw [weylConstant, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hfirst : 1 / (N : ℝ) ≤ 1 / (N : ℝ) +
          shiftProductSum N f k (m * h) / (N : ℝ) ^ (k + 1) :=
        le_add_of_nonneg_right (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add hfirst hx
    rw [pow_succ' 2, pow_mul]
    refine ((pow_le_pow_left₀ (sq_nonneg _) hnorm p).trans hJ).trans ?_
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hstep) hN0.le).trans_eq ?_
    rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_div, shiftProductSum, pow_succ]
    simp only [S, Nat.card_Icc, Nat.add_sub_cancel]
    congr 1
    field_simp
    ring

/-- Quantitative Weyl saving in every positive degree `k + 1`. The
approximant is to the leading coefficient of the phase multiplied by
`(k + 1)!`, so it is the frequency left after `k` differences and
removal of the product of the shifts. The constant is uniform in the
polynomial and in the reduced rational approximant. -/
theorem weyl_poly_power_saving (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Polynomial ℤ), P.natDegree = k + 1 →
      ∀ (N : ℕ), 0 < N → ∀ (α : ℝ) (u : ℤ) (v Q : ℕ), 2 ≤ v → v ≤ Q →
      Nat.Coprime u.natAbs v →
      |α * ((k + 1).factorial : ℝ) * (P.leadingCoeff : ℝ) - (u : ℝ) / v| ≤
        1 / ((v : ℝ) * Q) →
      (N : ℝ) ^ δ ≤ v → (v : ℝ) ≤ (N : ℝ) ^ ((k : ℝ) + 1 - δ) →
      ‖∑ m ∈ Finset.range N, phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))‖ ≤
        C * (N : ℝ) ^ (1 - δ / (4 * (2 : ℝ) ^ k)) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, by norm_num, ?_⟩
    intro P hP N hN α u v Q hv hvQ huv hα _ hhi
    let β := α * (P.leadingCoeff : ℝ)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsep : 1 / (2 * (v : ℝ)) ≤ |β - (round β : ℝ)| := by
      have hh := separated_near_rational (α := β) (by omega : 0 < v) hvQ huv
        (by simpa [β] using hα) (i := 0) (j := 1) (by decide) (by simpa using hv) (round β)
      simpa using hh
    have hdist : 0 < |β - (round β : ℝ)| :=
      (show 0 < 1 / (2 * (v : ℝ)) by positivity).trans_le hsep
    have hs := weyl_recursive_poly_bound α 0 N P
    rw [polynomialWeylBound, if_pos hP.le, show P.coeff 1 = P.leadingCoeff by
      rw [Polynomial.leadingCoeff, hP]] at hs
    calc
      _ ≤ 1 / (2 * |β - (round β : ℝ)|) := hs.trans (linearPhaseBound_le_reciprocal N _ hdist)
      _ ≤ (v : ℝ) := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * |β - (round β : ℝ)|)).mpr
        linarith only [(div_le_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mp hsep]
      _ ≤ (N : ℝ) ^ (1 - δ) := by simpa using hhi
      _ ≤ _ := by
        simp only [pow_zero, mul_one, one_mul]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  by_cases hk1 : k = 1
  · subst k
    refine ⟨Real.sqrt (65 + 128 / δ), by positivity, ?_⟩
    intro P hP N hN α u v Q hv hvQ huv hα hlo hhi
    let a := α * (P.leadingCoeff : ℝ)
    let b := α * (P.coeff 1 : ℝ)
    let c := α * (P.coeff 0 : ℝ)
    have he (m : ℕ) : α * ((P.eval (m : ℤ) : ℤ) : ℝ) =
        a * (m : ℝ) ^ 2 + b * m + c := by
      rw [Polynomial.eval_eq_sum_range, hP]
      simp only [show 1 + 1 + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, pow_zero, pow_one, mul_one]
      push_cast
      simp only [a, b, c, Polynomial.leadingCoeff, hP]
      ring
    simp_rw [he]
    have hh := weyl_quadratic_power_saving N hN a b c u v Q (by omega) hvQ huv hδ hδ'
      (by simpa [a, mul_assoc, mul_left_comm, mul_comm, Nat.factorial] using hα)
      hlo (by norm_num at hhi; exact hhi)
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by
      rw [pow_one]
      linarith)
  have hk' : 1 ≤ k := Nat.pos_of_ne_zero hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk'
  let ε : ℝ := δ / (4 * (k : ℝ) ^ 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨D, hD, hdiv⟩ := card_divisors_le_rpow hε
  let A : ℝ := D ^ k * (8 * (4 + 4 * ((k : ℝ) + 1) / δ))
  let E : ℝ := weylConstant k * (1 + A)
  let p : ℝ := (2 : ℝ) ^ k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 < E := mul_pos (weylConstant_pos k) (by linarith only [hA])
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨E ^ (1 / p), Real.rpow_pos_of_pos hE _, ?_⟩
  intro P hP N hN α u v Q hv hvQ huv hα hlo hhi
  have hv' : 0 < v := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let β := α * ((k + 1).factorial : ℝ) * (P.leadingCoeff : ℝ)
  let f (m : ℕ) := cappedReciprocal N |β * m - (round (β * m) : ℝ)|
  have hf (m) : 0 ≤ f m := cappedReciprocal_nonneg _ (abs_nonneg _)
  have hdivs (m) (hm : m ∈ Finset.Icc 1 (N ^ k)) :
      (m.divisors.card : ℝ) ≤ D * (N : ℝ) ^ (δ / (4 * (k : ℝ))) := by
    have hm' := Finset.mem_Icc.mp hm
    calc
      _ ≤ D * (m : ℝ) ^ ε := hdiv m hm'.1
      _ ≤ D * ((N : ℝ) ^ k) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hm'.2) hε.le) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        congr 2
        dsimp only [ε]
        field_simp
  have hgroup := shiftProductSum_le N hN f hf k 1 (D * (N : ℝ) ^ (δ / (4 * (k : ℝ))))
    (by positivity) hdivs
  simp only [one_mul, mul_pow] at hgroup
  rw [← Real.rpow_natCast ((N : ℝ) ^ (δ / (4 * (k : ℝ)))) k,
    ← Real.rpow_mul hN0.le, show δ / (4 * (k : ℝ)) * (k : ℝ) = δ / 4 by field_simp] at hgroup
  have hrecip := sum_cappedReciprocal_le N (N ^ k) β u v Q hv' hvQ huv hα
  have hcost := dirichlet_window_cost_le hN1 (show (1 : ℝ) ≤ v by exact_mod_cast hv')
    hk' hδ hδ' hlo hhi
  have hs : ∑ t ∈ Finset.Icc 1 (N ^ k), f t ≤
      (8 * (4 + 4 * ((k : ℝ) + 1) / δ)) * (N : ℝ) ^ ((k : ℝ) + 1 - δ / 2) := by
    push_cast at hrecip
    rw [mul_assoc] at hrecip ⊢
    exact hrecip.trans (mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 8))
  have hprod : shiftProductSum N f k 1 ≤ A * (N : ℝ) ^ ((k : ℝ) + 1 - δ / 4) := calc
    _ ≤ D ^ k * (N : ℝ) ^ (δ / 4) * (∑ t ∈ Finset.Icc 1 (N ^ k), f t) := hgroup
    _ ≤ D ^ k * (N : ℝ) ^ (δ / 4) *
        ((8 * (4 + 4 * ((k : ℝ) + 1) / δ)) * (N : ℝ) ^ ((k : ℝ) + 1 - δ / 2)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [show (k : ℝ) + 1 - δ / 4 = δ / 4 + ((k : ℝ) + 1 - δ / 2) by ring,
        Real.rpow_add hN0]
      dsimp only [A]
      ring
  have hz : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-δ / 4) := calc
    _ = (N : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg hN0.le, Real.rpow_one, one_div]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hscaled : shiftProductSum N f k 1 / (N : ℝ) ^ (k + 1) ≤ A * (N : ℝ) ^ (-δ / 4) := calc
    _ ≤ A * (N : ℝ) ^ ((k : ℝ) + 1 - δ / 4) / (N : ℝ) ^ (k + 1) :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_natCast _ (k + 1), ← Real.rpow_sub hN0]
      push_cast
      congr 2
      ring
  have hw := polynomialWeylBound_normalized α β N hN k P hP N le_rfl 1 (by simp [β])
  have hbound : (polynomialWeylBound α k P N / (N : ℝ)) ^ (2 ^ k : ℕ) ≤
      E * (N : ℝ) ^ (-δ / 4) := calc
    _ ≤ weylConstant k * (1 / (N : ℝ) + shiftProductSum N f k 1 / (N : ℝ) ^ (k + 1)) := hw
    _ ≤ weylConstant k * ((N : ℝ) ^ (-δ / 4) + A * (N : ℝ) ^ (-δ / 4)) :=
      mul_le_mul_of_nonneg_left (add_le_add hz hscaled) (weylConstant_pos k).le
    _ = _ := by dsimp only [E]; ring
  let B := polynomialWeylBound α k P N / (N : ℝ)
  have hB : 0 ≤ B := div_nonneg ((norm_nonneg _).trans (weyl_recursive_poly_bound α k N P)) hN0.le
  have hroot := Real.rpow_le_rpow (pow_nonneg hB (2 ^ k)) hbound (show 0 ≤ 1 / p by positivity)
  change (B ^ (2 ^ k : ℕ)) ^ (1 / p) ≤ _ at hroot
  have hcast : ((2 ^ k : ℕ) : ℝ) = p := by simp [p]
  rw [← Real.rpow_natCast B, hcast, ← Real.rpow_mul hB, mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow hE.le (by positivity), ← Real.rpow_mul hN0.le] at hroot
  exact (weyl_recursive_poly_bound α k N P).trans (by
    have h := (div_le_iff₀ hN0).mp hroot
    refine h.trans_eq ?_
    rw [mul_assoc]
    congr 1
    calc
      _ = (N : ℝ) ^ (-δ / 4 * (1 / p)) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hN0]
        congr 1
        dsimp only [p]
        ring)

/-! ## Arc bounds for moving and separated phases -/

/-- The denominator window also follows from a size window on a positive
moving phase. This version removes the rational approximant from the
hypotheses of the power-saving estimate. -/
theorem weyl_poly_moving_phase_power_saving (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Polynomial ℤ), P.natDegree = k + 1 →
      ∀ (N : ℕ), 0 < N → 2 ≤ (N : ℝ) ^ δ → ∀ (α : ℝ),
      let β := α * ((k + 1).factorial : ℝ) * (P.leadingCoeff : ℝ)
      (N : ℝ) ^ (2 * δ - ((k : ℝ) + 1)) ≤ β → β ≤ (N : ℝ) ^ (-2 * δ) →
      ‖∑ m ∈ Finset.range N, phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))‖ ≤
        C * (N : ℝ) ^ (1 - δ / (4 * (2 : ℝ) ^ k)) := by
  obtain ⟨C, hC, hw⟩ := weyl_poly_power_saving k hδ hδ'
  refine ⟨C, hC, ?_⟩
  intro P hP N hN hNδ α β hβlo hβhi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ₀ : 0 < β := (Real.rpow_pos_of_pos hN0 _).trans_le hβlo
  let e : ℝ := (k : ℝ) + 1 - δ
  let Q := ⌊(N : ℝ) ^ e⌋₊
  have hQ0 : 0 < Q := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hN1 (by
    dsimp only [e]
    linarith only [hδ', Nat.cast_nonneg (α := ℝ) k]))
  have hQ : (Q : ℝ) ≤ (N : ℝ) ^ e := Nat.floor_le (by positivity)
  have hQ' : (N : ℝ) ^ e < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx : 1 / ((Q : ℝ) + 1) < β := by
    apply (div_lt_iff₀ (by positivity : 0 < (Q : ℝ) + 1)).mpr
    calc
      1 < (N : ℝ) ^ δ := by linarith only [hNδ]
      _ = (N : ℝ) ^ (2 * δ - ((k : ℝ) + 1)) * (N : ℝ) ^ e := by
        rw [← Real.rpow_add hN0]
        congr 1
        dsimp only [e]
        ring
      _ ≤ β * (N : ℝ) ^ e := mul_le_mul_of_nonneg_right hβlo (by positivity)
      _ < β * ((Q : ℝ) + 1) := mul_lt_mul_of_pos_left hQ' hβ₀
  obtain ⟨u, _, huQ, hu, hul⟩ := moving_phase_dirichlet β Q hQ0 hx
  have hden : (N : ℝ) ^ δ ≤ u.den := by
    refine le_trans ?_ hul
    have hsum : 0 < β + 1 / ((Q : ℝ) + 1) := by positivity
    apply (le_div_iff₀ hsum).mpr
    calc
      _ ≤ (N : ℝ) ^ δ * (2 * (N : ℝ) ^ (-2 * δ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx, hβhi]) (by positivity)
      _ = 2 * (N : ℝ) ^ (-δ) := by
        rw [mul_left_comm, ← Real.rpow_add hN0]
        congr 2
        ring
      _ ≤ _ := by
        rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
        exact hNδ
  have hden2 : 2 ≤ u.den := by exact_mod_cast hNδ.trans hden
  rw [Rat.cast_def] at hu
  have hu' : |β - (u.num : ℝ) / u.den| ≤ 1 / ((u.den : ℝ) * Q) :=
    hu.trans (one_div_le_one_div_of_le (by positivity)
      (by nlinarith only [Nat.cast_nonneg (α := ℝ) u.den]))
  exact hw P hP N hN α u.num u.den Q hden2 huQ u.reduced hu' hden
    ((Nat.cast_le.mpr huQ).trans hQ)

/-- Fejér transport for a polynomial whose first and last frequencies
are in the moving-phase window. The admissible radius is the reciprocal
of the Weyl saving. -/
theorem polynomial_moving_phase_arc_mass (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Polynomial ℤ), P.natDegree = k + 1 →
      ∀ (N R : ℕ), 0 < N → 0 < R → 2 ≤ (N : ℝ) ^ δ →
      (R : ℝ) ≤ (N : ℝ) ^ (δ / (4 * (2 : ℝ) ^ k)) → ∀ (γ : ℝ),
      let β := (γ / R) * ((k + 1).factorial : ℝ) * (P.leadingCoeff : ℝ)
      (N : ℝ) ^ (2 * δ - ((k : ℝ) + 1)) ≤ β → (R : ℝ) * β ≤ (N : ℝ) ^ (-2 * δ) →
      ∀ u : ℝ,
        mass (Finset.range N) (fun _ => 1)
          (fun m => Arc R u (γ * ((P.eval (m : ℤ) : ℤ) : ℝ))) ≤ C * N / R := by
  obtain ⟨D, hD, hweyl⟩ := weyl_poly_moving_phase_power_saving k hδ hδ'
  refine ⟨4 + 8 * D, by positivity, ?_⟩
  intro P hP N R hN hR hNδ hRN γ β hβlo hβhi u
  let ε := δ / (4 * (2 : ℝ) ^ k)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hβ₀ : 0 ≤ β := (Real.rpow_nonneg hN0.le _).trans hβlo
  let f (m : ℕ) := γ * ((P.eval (m : ℤ) : ℤ) : ℝ)
  have hfreq (j : ℕ) (hj : j ∈ Finset.Ico 1 R) :
      ‖exponentialSum (Finset.range N) (fun _ => 1) (fun m => f m / R) j‖ ≤
        D * (N : ℝ) ^ (1 - ε) := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hjR : (j : ℝ) ≤ R := by exact_mod_cast (Finset.mem_Ico.mp hj).2.le
    let α : ℝ := (j : ℝ) * (γ / R)
    have hb : α * ((k + 1).factorial : ℝ) * (P.leadingCoeff : ℝ) = (j : ℝ) * β := by
      dsimp only [α, β]
      ring
    have hlow : (N : ℝ) ^ (2 * δ - ((k : ℝ) + 1)) ≤ (j : ℝ) * β :=
      hβlo.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hj1 hβ₀)
    have hhi : (j : ℝ) * β ≤ (N : ℝ) ^ (-2 * δ) :=
      (mul_le_mul_of_nonneg_right hjR hβ₀).trans hβhi
    have h := hweyl P hP N hN hNδ α (by rwa [hb]) (by rwa [hb])
    simpa only [ε, exponentialSum, Complex.ofReal_one, one_mul, f, α, mul_div_assoc,
      div_mul_eq_mul_div, mul_assoc] using h
  have hsum : ∑ j ∈ Finset.Ico 1 R,
      ‖exponentialSum (Finset.range N) (fun _ => 1) (fun m => f m / R) j‖ ≤ D * N := calc
    _ ≤ ∑ _j ∈ Finset.Ico 1 R, D * (N : ℝ) ^ (1 - ε) := Finset.sum_le_sum hfreq
    _ ≤ (R : ℝ) * (D * (N : ℝ) ^ (1 - ε)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    _ ≤ (N : ℝ) ^ ε * (D * (N : ℝ) ^ (1 - ε)) := mul_le_mul_of_nonneg_right hRN (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hN0, add_sub_cancel, Real.rpow_one]
  refine (fejer_arc_mass_le (Finset.range N) (fun _ => 1) f (fun _ _ => zero_le_one) R hR u).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  apply div_le_div_of_nonneg_right _ hR0.le
  linarith only [hsum]

/-- If an ordered sample has spacing at least `Δ ≤ 1` and lies in a
real interval of length at most `Δ * N`, its periodic arcs have the
uniform cost `6 * N / R` throughout the resolved range `R ≤ Δ * N`. -/
theorem monotone_periodic_arc_uniform {Δ lo hi : ℝ} (S : Finset ℕ) (f : ℕ → ℝ)
    (N R : ℕ) (hR : 0 < R) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (hspan : lo ≤ hi) (hwidth : hi - lo ≤ Δ * N) (hresolve : (R : ℝ) ≤ Δ * N)
    (hrange : ∀ m ∈ S, lo ≤ f m ∧ f m ≤ hi)
    (hgap : ∀ m ∈ S, ∀ n ∈ S, m ≤ n → Δ * ((n : ℝ) - m) ≤ f n - f m)
    (u : ℝ) :
    mass S (fun _ => 1) (fun m => Arc R u (f m)) ≤ 6 * (N : ℝ) / R := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hfirst : 1 + (hi - lo + 1) / (R : ℝ) ≤ 3 * (Δ * N / (R : ℝ)) := by
    have h₁ := div_le_div_of_nonneg_right (add_le_add hwidth (hR1.trans hresolve)) hR0.le
    have h₂ := (le_div_iff₀ hR0).mpr (by simpa only [one_mul] using hresolve : 1 * (R : ℝ) ≤ Δ * N)
    simp only [add_div] at h₁ ⊢
    linarith only [h₁, h₂]
  have hsecond : 1 + 1 / Δ ≤ 2 / Δ := by
    apply (le_div_iff₀ hΔ).mpr
    calc
      _ = Δ + 1 := by field_simp
      _ ≤ _ := by linarith only [hΔ']
  simpa only [mass, Finset.sum_const, nsmul_eq_mul, mul_one] using
    (monotone_periodic_arc_bound S f R hR hspan hΔ hrange hgap u).trans
      ((mul_le_mul hfirst hsecond (by positivity) (by positivity)).trans_eq (by field_simp; ring))

/-! ## Dyadic height ladders and the two source conditions -/

/-- Entropy and the bounded endpoint ratio turn each first-passage cost
into an exponential in the current block length. The startup term is
the mass in the separate dyadic residue test on the original source. -/
theorem multiStage_passage_entropy_exception_mass {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (hw : ∀ m ∈ S, 0 ≤ w m)
    (Y r : ℕ → ℕ) (s rStart : ℕ) (cutoffStart : ℝ) (C : ℕ → ℝ)
    {θ lo hi : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) (hlo : 0 < lo) (hhi : 0 < hi)
    (hspan : ∀ m ∈ S, lo ≤ x m ∧ (x m : ℝ) ≤ hi)
    (hYpos : ∀ i ≤ s, 0 < Y i) (hY : ∀ i < s, Y (i + 1) ≤ Y i)
    (hstart : ∀ m ∈ S, Y 0 < x m)
    (hsizeStart : ∀ m ∈ S, cutoffStart * x m * Real.exp ((rStart : ℝ) / (3 * Y 0)) ≤ Y 0)
    (hsize : ∀ i < s, ((3 : ℝ) ^ (θ * r i) / 2 ^ r i) * Y i *
        Real.exp ((r i : ℝ) / (3 * Y (i + 1))) ≤ Y (i + 1))
    (hheight : ∀ i < s, ((rStart + ∑ j ∈ Finset.range i, r j : ℕ) : ℝ) / 3 ≤ (Y i : ℝ) / 4)
    (hC : ∀ i < s, 0 ≤ C i)
    (harc : ∀ i < s, ∀ c ∈ admissibleClocks (rStart + ∑ j ∈ Finset.range i, r j)
        (Y i / (4 * hi)) (Y i / lo), ∀ a : ℝ,
      mass S w (fun m => Arc (2 ^ r i) a (multiplier c.1 c.2 * x m)) ≤ C i / (2 ^ r i : ℕ)) :
    let T := fun i => rStart + ∑ j ∈ Finset.range i, r j
    let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
    let B := Nat.clog 3 ⌈4 * hi / lo⌉₊ + 1
    mass S w (fun m => ∀ k ≤ 2 * T s, Y s < Collatz.step^[k] (x m)) ≤
      mass S w (fun m => (x m : ZMod (2 ^ rStart)) ∈ badPrefixes rStart cutoffStart) +
        ∑ i ∈ Finset.range s, (T i : ℝ) * (B : ℝ) * ((T i : ℝ) / 3 + 2) * C i * ρ ^ r i := by
  open Collatz.Terras in
  let T := fun i => rStart + ∑ j ∈ Finset.range i, r j
  let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
  let B := Nat.clog 3 ⌈4 * hi / lo⌉₊ + 1
  let cutoff := fun i => (3 : ℝ) ^ (θ * r i) / 2 ^ r i
  let clocks := fun i => admissibleClocks (T i) (Y i / (4 * hi)) (Y i / lo)
  have hclock (i) (hi' : i < s) (m) (hm : m ∈ S) (t) (ht : t ≤ T i)
      (hp : FirstPassage (x m) (Y i) t) :
      (t, numOdd (parityPrefix t (x m))) ∈ clocks i :=
    firstPassage_mem_admissibleClocks ht hp hlo (hspan m hm).1 (hspan m hm).2 (hheight i hi')
  refine (multiStage_passage_exception_mass S w x hw Y r cutoff s rStart cutoffStart clocks C
    hYpos hY hstart hsizeStart (fun i hi' => ⟨by dsimp [cutoff]; positivity, hsize i hi'⟩)
    hC hclock harc).trans ?_
  refine add_le_add le_rfl ?_
  apply Finset.sum_le_sum
  intro i hi'
  have his := Finset.mem_range.mp hi'
  have hY0 : (0 : ℝ) < Y i := by exact_mod_cast hYpos i his.le
  have hratio : (Y i / lo : ℝ) / (Y i / (4 * hi) : ℝ) = 4 * hi / lo := by field_simp
  have hcardN : (clocks i).card ≤ T i * B := by
    simpa only [clocks, hratio, B] using admissibleClocks_card_le (T i)
      (U := Y i / lo) (show 0 < (Y i : ℝ) / (4 * hi) by positivity)
  have hcard : ((clocks i).card : ℝ) ≤ (T i : ℝ) * B := by exact_mod_cast hcardN
  have hb := card_badPrefix_le (r i) hθ hθ'
  have hmul : 0 ≤ C i / ((2 ^ r i : ℕ) : ℝ) := div_nonneg (hC i his) (by positivity)
  calc
    _ ≤ (T i : ℝ) * B * ((2 : ℝ) ^ r i * ρ ^ r i) *
        ((T i : ℝ) / 3 + 2) * (C i / ((2 ^ r i : ℕ) : ℝ)) := by
      gcongr
    _ = _ := by
      push_cast
      field_simp
      simp only [T, B, ρ]
      push_cast
      ring

private def dyadicLevel (q b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => dyadicLevel q b i - dyadicLevel q b i / q

private lemma dyadicLevel_antitone (q b : ℕ) : Antitone (dyadicLevel q b) :=
  antitone_nat_of_succ_le (fun _ => Nat.sub_le _ _)

private lemma dyadicLevel_sum (q b a s : ℕ) :
    ∑ i ∈ Finset.range s, a * (dyadicLevel q b i / q) = a * (b - dyadicLevel q b s) := by
  induction s with
  | zero => simp [dyadicLevel]
  | succ s ih =>
    have hle := dyadicLevel_antitone q b (Nat.zero_le s)
    change dyadicLevel q b s ≤ b at hle
    have hd := Nat.div_le_self (dyadicLevel q b s) q
    rw [Finset.sum_range_succ, ih, ← Nat.mul_add]
    apply congrArg (a * ·)
    have hadd (d l n : ℕ) (hd : d ≤ l) (hl : l ≤ n) :
        n - l + d = n - (l - d) := by omega
    exact hadd _ _ _ hd hle

private lemma dyadicLevel_target (q b ℓ : ℕ) (hq : 2 ≤ q) (hℓ : 2 * q ≤ ℓ) (hb : ℓ ≤ b) :
    ∃ s ≤ b, ℓ / 2 ≤ dyadicLevel q b s ∧ dyadicLevel q b s ≤ ℓ ∧
      (∀ i < s, ℓ < dyadicLevel q b i) ∧
      (s : ℝ) ≤ Real.log b / (-Real.log (1 - 1 / (2 * (q : ℝ)))) := by
  let L := dyadicLevel q b
  have hq0 : 0 < q := by omega
  have hex : ∃ s, L s ≤ ℓ := by
    by_contra! h
    have hg (s : ℕ) : L s + s ≤ b := by
      induction s with
      | zero => simp [L, dyadicLevel]
      | succ s ih =>
        have hdiv : 1 ≤ L s / q := (Nat.le_div_iff_mul_le hq0).mpr (by have := h s; omega)
        have hless := Nat.div_le_self (L s) q
        change L s - L s / q + (s + 1) ≤ b
        omega
    have hh := hg b
    have := h b
    omega
  let s := Nat.find hex
  have hs : L s ≤ ℓ := Nat.find_spec hex
  have hmin (i) (hi : i < s) : ℓ < L i := lt_of_not_ge (Nat.find_min hex hi)
  have hlower : ℓ / 2 ≤ L s := by
    cases hsj : s with
    | zero => change ℓ / 2 ≤ b; omega
    | succ j =>
      have hL := hmin j (hsj.symm ▸ Nat.lt_succ_self j)
      have hdiv : 2 * (L j / q) ≤ L j :=
        (Nat.mul_le_mul_right _ hq).trans (Nat.mul_comm (L j / q) q ▸ Nat.div_mul_le_self (L j) q)
      change ℓ / 2 ≤ L j - L j / q
      omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR0 : (0 : ℝ) < q := by positivity
  let γ : ℝ := 1 - 1 / (2 * (q : ℝ))
  have hγ₀ : 0 < γ := by
    dsimp [γ]
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mpr (by linarith : (1 : ℝ) < 1 * (2 * q))
    linarith
  have hγ₁ : γ < 1 := by dsimp [γ]; linarith only [one_div_pos.mpr (by positivity : 0 < 2 * (q : ℝ))]
  have hshrink (i) (hi : i < s) : (L (i + 1) : ℝ) ≤ (L i : ℝ) * γ := by
    have hL := hmin i hi
    have hdiv : 1 ≤ L i / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
    have hmod := Nat.mod_lt (L i) hq0
    have he := Nat.mod_add_div (L i) q
    have hqdiv : q ≤ q * (L i / q) := Nat.le_mul_of_pos_right q hdiv
    have hbound : L i ≤ 2 * q * (L i / q) := by rw [Nat.mul_assoc, two_mul]; omega
    have hboundR : (L i : ℝ) ≤ 2 * (q : ℝ) * ((L i / q : ℕ) : ℝ) := by exact_mod_cast hbound
    have hh : (L i : ℝ) / (2 * (q : ℝ)) ≤ ((L i / q : ℕ) : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mpr
      linarith only [hboundR]
    change ((L i - L i / q : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sub (Nat.div_le_self _ _)]
    dsimp only [γ]
    linarith only [hh, show (L i : ℝ) * (1 / (2 * (q : ℝ))) = (L i : ℝ) / (2 * q) by ring]
  have hpow (i) (hi : i ≤ s) : (L i : ℝ) ≤ (b : ℝ) * γ ^ i := by
    induction i with
    | zero => simp [L, dyadicLevel]
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hshrink i hi).trans (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi)) hγ₀.le)
  have hs1 : (1 : ℝ) ≤ L s := by exact_mod_cast (show 1 ≤ L s by omega)
  have hlog := Real.log_nonneg (hs1.trans (hpow s le_rfl))
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [Real.log_mul hb0.ne' (pow_ne_zero _ hγ₀.ne'), Real.log_pow] at hlog
  have hlogs := Real.log_neg hγ₀ hγ₁
  refine ⟨s, ?_, hlower, hs, hmin, ?_⟩
  · by_contra! h
    have hdecr (i : ℕ) (hi : i ≤ s) : L i + i ≤ b := by
      induction i with
      | zero => simp [L, dyadicLevel]
      | succ i ih =>
        have hL := hmin i hi
        have hdiv : 1 ≤ L i / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
        have hless := Nat.div_le_self (L i) q
        have hh := ih (Nat.le_of_succ_le hi)
        change L i - L i / q + (i + 1) ≤ b
        omega
    have hh := hdecr s le_rfl
    omega
  · apply (le_div_iff₀ (neg_pos.mpr hlogs)).mpr
    linarith only [hlog]

private lemma admissibleClocks_mono {T U : ℕ} (hTU : T ≤ U) (lo hi : ℝ) :
    admissibleClocks T lo hi ⊆ admissibleClocks U lo hi := by
  classical
  unfold admissibleClocks
  intro c hc
  obtain ⟨t, ht, hc⟩ := Finset.mem_biUnion.mp hc
  exact Finset.mem_biUnion.mpr ⟨t,
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans hTU⟩, hc⟩

private lemma mass_mono {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ m ∈ S, 0 ≤ w m) {P Q : ι → Prop} (h : ∀ m ∈ S, P m → Q m) :
    mass S w P ≤ mass S w Q := by
  classical
  unfold mass
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,
      h m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2⟩)
    (fun m hm _ => hw m (Finset.mem_filter.mp hm).1)

/-- The finite two-condition descent estimate on heights `unit * 2^e`. At level
`e` the block has length `a * (e / q)` and drops `e / q` levels.
The startup mass and the uniform arc cost are measured on the original
sample. The bound on the number of stages is logarithmic in the initial
level, while the sum of block lengths telescopes. -/
theorem collatz_twoCondition_dyadic_descent {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (hw : ∀ m ∈ S, 0 ≤ w m)
    (q a b ℓ rStart unit : ℕ) (cutoffStart C : ℝ) (hunit : 0 < unit)
    {θ lo hi : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) (hlo : 0 < lo) (hhi : 0 < hi)
    (hq : 2 ≤ q) (hℓ : 2 * q ≤ ℓ) (hb : ℓ ≤ b) (hC : 0 ≤ C)
    (hshrink : ((3 : ℝ) ^ θ / 2) ^ a ≤ 1 / 4)
    (hcarry : ((rStart + a * b : ℕ) : ℝ) / 3 ≤ (unit : ℝ) * (2 : ℝ) ^ (ℓ / 2) / 4)
    (hspan : ∀ m ∈ S, lo ≤ x m ∧ (x m : ℝ) ≤ hi)
    (hstart : ∀ m ∈ S, unit * 2 ^ b < x m)
    (hsizeStart : ∀ m ∈ S, cutoffStart * x m * Real.exp ((rStart : ℝ) / (3 * ((unit : ℝ) * (2 : ℝ) ^ b))) ≤
      (unit : ℝ) * (2 : ℝ) ^ b)
    (harc : ∀ e, ℓ < e → e ≤ b → ∀ c ∈
        admissibleClocks (rStart + a * b) ((unit : ℝ) * (2 : ℝ) ^ e / (4 * hi)) ((unit : ℝ) * (2 : ℝ) ^ e / lo),
        ∀ u : ℝ, mass S w (fun m => Arc (2 ^ (a * (e / q))) u (multiplier c.1 c.2 * x m)) ≤
          C / (2 ^ (a * (e / q)) : ℕ)) :
    let T := rStart + a * b
    let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
    let B := Nat.clog 3 ⌈4 * hi / lo⌉₊ + 1
    ∃ s ≤ b, (s : ℝ) ≤ Real.log b / (-Real.log (1 - 1 / (2 * (q : ℝ)))) ∧
      mass S w (fun m => ∀ k ≤ 2 * T, unit * 2 ^ ℓ < Collatz.step^[k] (x m)) ≤
        mass S w (fun m => (x m : ZMod (2 ^ rStart)) ∈ badPrefixes rStart cutoffStart) +
          (s : ℝ) * ((T : ℝ) * (B : ℝ) * ((T : ℝ) / 3 + 2) * C * ρ ^ (a * (ℓ / q))) := by
  classical
  let L := dyadicLevel q b
  let T := rStart + a * b
  let Y (i : ℕ) : ℕ := unit * 2 ^ L i
  let r (i : ℕ) : ℕ := a * (L i / q)
  let U (i : ℕ) : ℕ := rStart + ∑ j ∈ Finset.range i, r j
  let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
  let B := Nat.clog 3 ⌈4 * hi / lo⌉₊ + 1
  obtain ⟨s, hsb, hlow, hs, hmin, hlogs⟩ := dyadicLevel_target q b ℓ hq hℓ hb
  have hU (i : ℕ) : U i ≤ T := by
    dsimp only [U, r, L, T]
    rw [dyadicLevel_sum]
    gcongr
    exact Nat.sub_le _ _
  have hYlow (i) (hi : i ≤ s) : (unit : ℝ) * (2 : ℝ) ^ (ℓ / 2) ≤ (Y i : ℝ) := by
    change ℓ / 2 ≤ L s at hlow
    have hh := hlow.trans (dyadicLevel_antitone q b hi)
    push_cast [Y]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hh) (by positivity)
  have hheight (i) (hi : i ≤ s) : (T : ℝ) / 3 ≤ (Y i : ℝ) / 4 :=
    hcarry.trans (div_le_div_of_nonneg_right (hYlow i hi) (by norm_num))
  have hr (i) : r i ≤ T := by
    have ht := hU (i + 1)
    dsimp only [U] at ht
    rw [Finset.sum_range_succ] at ht
    omega
  have hsize (i : ℕ) (hi : i < s) : ((3 : ℝ) ^ (θ * r i) / 2 ^ r i) * (Y i : ℝ) *
      Real.exp ((r i : ℝ) / (3 * (Y (i + 1) : ℝ))) ≤ Y (i + 1) := by
    let d := L i / q
    have hd : 1 ≤ d := by
      have := hmin i hi
      exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by dsimp only [L] at *; omega)
    have hd' : d ≤ L i := Nat.div_le_self _ _
    have he : L i = L (i + 1) + d := by
      change L i = L i - d + d
      omega
    have hcutoff : ((3 : ℝ) ^ (θ * r i) / 2 ^ r i) ≤ (1 / 4 : ℝ) ^ d := calc
      _ = (((3 : ℝ) ^ θ / 2) ^ a) ^ d := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, ← div_pow, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hshrink _
    have hY0 : (0 : ℝ) < Y (i + 1) := by dsimp [Y]; positivity
    have hT := hheight (i + 1) hi
    have hre : (r i : ℝ) / (3 * (Y (i + 1) : ℝ)) ≤ 1 / 4 := by
      apply (div_le_iff₀ (by positivity : 0 < 3 * (Y (i + 1) : ℝ))).mpr
      linarith only [hT, (Nat.cast_le.mpr (hr i) : (r i : ℝ) ≤ T)]
    have hexp : Real.exp ((r i : ℝ) / (3 * (Y (i + 1) : ℝ))) ≤ 2 := by
      rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), Real.exp_le_exp]
      exact hre.trans (by linarith only [Real.log_two_gt_d9])
    have hp : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hd
    calc
      _ ≤ (1 / 4 : ℝ) ^ d * (Y i : ℝ) * 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hcutoff (by positivity)) hexp
          (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ d * (Y (i + 1) : ℝ) * 2 := by
        have hpow : (Y i : ℝ) = (Y (i + 1) : ℝ) * (2 : ℝ) ^ d := by
          simp only [Y, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [mul_assoc, ← pow_add, ← he]
        rw [hpow]
        calc
          _ = ((1 / 4 : ℝ) ^ d * 2 ^ d) * (Y (i + 1) : ℝ) * 2 := by ring
          _ = _ := by rw [← mul_pow]; norm_num
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hp hY0.le]
  have htransport := multiStage_passage_entropy_exception_mass S w x hw Y r s rStart cutoffStart
    (fun _ => C) hθ hθ' hlo hhi hspan (fun _ _ => by dsimp [Y]; positivity)
    (fun i _ => Nat.mul_le_mul_left unit
      (Nat.pow_le_pow_right (by decide) (dyadicLevel_antitone q b (Nat.le_succ i))))
    hstart (fun m hm => by simpa [Y, L, dyadicLevel] using hsizeStart m hm) hsize
    (fun i hi' => (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hU i)) (by norm_num)).trans
      (hheight i hi'.le)) (fun _ _ => hC)
    (fun i hi' c hc u => by
      have hmem := admissibleClocks_mono (hU i) _ _ hc
      have htop : L i ≤ b := dyadicLevel_antitone q b (Nat.zero_le i)
      have h := harc (L i) (hmin i hi') htop c (by simpa only [Y, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hmem) u
      simpa only [r] using h)
  refine ⟨s, hsb, hlogs, ?_⟩
  have hsubset : mass S w (fun m => ∀ k ≤ 2 * T, unit * 2 ^ ℓ < Collatz.step^[k] (x m)) ≤
      mass S w (fun m => ∀ k ≤ 2 * U s, Y s < Collatz.step^[k] (x m)) := by
    apply mass_mono S w hw
    intro m _ hm k hk
    exact (Nat.mul_le_mul_left unit (Nat.pow_le_pow_right (by decide) hs)).trans_lt
      (hm k (hk.trans (Nat.mul_le_mul_left _ (hU s))))
  refine (hsubset.trans htransport).trans (add_le_add le_rfl ?_)
  have hρ := badPrefix_entropy_factor_lt_one hθ hθ'
  have hρ₀ : 0 ≤ ρ := by
    have : 0 < θ := by linarith
    have : 0 < 1 - θ := sub_pos.mpr hθ'
    dsimp [ρ]
    positivity
  have hstage (i) (hi' : i ∈ Finset.range s) :
      (U i : ℝ) * (B : ℝ) * ((U i : ℝ) / 3 + 2) * C * ρ ^ r i ≤
        (T : ℝ) * (B : ℝ) * ((T : ℝ) / 3 + 2) * C * ρ ^ (a * (ℓ / q)) := by
    have hup : (U i : ℝ) ≤ T := Nat.cast_le.mpr (hU i)
    have hpow : ρ ^ r i ≤ ρ ^ (a * (ℓ / q)) := pow_le_pow_of_le_one hρ₀ hρ.le
      (Nat.mul_le_mul_left a (Nat.div_le_div_right (hmin i (Finset.mem_range.mp hi')).le))
    gcongr
  exact (Finset.sum_le_sum hstage).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- The source estimates at logarithmic scale `b` and terminal level `ℓ`.
The arc test is uniform in the center and clock on every dyadic level
that the ladder can visit before stopping. Both tests use the original
weighted sample. -/
structure TwoConditionSample (ι : Type*) (b ℓ q a D J : ℕ) (σ : ℝ) where
  indices : Finset ι
  weight : ι → ℝ
  value : ι → ℕ
  scale : ℝ
  startLength : ℕ
  startCutoff : ℝ
  lo : ℝ
  hi : ℝ
  weight_nonneg : ∀ m ∈ indices, 0 ≤ weight m
  scale_nonneg : 0 ≤ scale
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  span : ∀ m ∈ indices, lo ≤ value m ∧ (value m : ℝ) ≤ hi
  clock_budget : startLength + a * b ≤ D * b
  clock_ratio : Nat.clog 3 ⌈4 * hi / lo⌉₊ + 1 ≤ J
  starts_above : ∀ m ∈ indices, 2 ^ b < value m
  startup_size : ∀ m ∈ indices,
    startCutoff * value m * Real.exp ((startLength : ℝ) / (3 * (2 : ℝ) ^ b)) ≤ (2 : ℝ) ^ b
  startup_mass : mass indices weight
    (fun m => (value m : ZMod (2 ^ startLength)) ∈ badPrefixes startLength startCutoff) ≤ scale * σ ^ b
  arc_mass : ∀ e, ℓ < e → e ≤ b →
    ∀ c ∈ admissibleClocks (startLength + a * b) ((2 : ℝ) ^ e / (4 * hi)) ((2 : ℝ) ^ e / lo),
    ∀ u : ℝ, mass indices weight
      (fun m => Arc (2 ^ (a * (e / q))) u (multiplier c.1 c.2 * value m)) ≤
        scale / (2 ^ (a * (e / q)) : ℕ)

/-- The coefficient of the cubic clock and stage bound for budget `D * b`
and at most `J` odd counts at each clock. -/
noncomputable def descentClockCost (D J : ℕ) : ℝ :=
  (D : ℝ) * J * ((D : ℝ) / 3 + 2)

private lemma descentClockCost_nonneg (D J : ℕ) : 0 ≤ descentClockCost D J := by
  unfold descentClockCost
  positivity

private lemma TwoConditionSample.descent_bound {ι : Type*} {b ℓ q a D J : ℕ} {σ θ : ℝ}
    (S : TwoConditionSample ι b ℓ q a D J σ)
    (hθ : 1 / 2 < θ) (hθ' : θ < 1) (hq : 2 ≤ q) (hℓ : 2 * q ≤ ℓ) (hb : ℓ ≤ b)
    (hshrink : ((3 : ℝ) ^ θ / 2) ^ a ≤ 1 / 4)
    (hcarry : (D : ℝ) * b / 3 ≤ (2 : ℝ) ^ (ℓ / 2) / 4) :
    let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
    mass S.indices S.weight (fun m => ∀ k ≤ 2 * (D * b), 2 ^ ℓ < Collatz.step^[k] (S.value m)) ≤
      S.scale * (σ ^ b + descentClockCost D J * (b : ℝ) ^ 3 * ρ ^ (a * (ℓ / q))) := by
  let T := S.startLength + a * b
  let B := Nat.clog 3 ⌈4 * S.hi / S.lo⌉₊ + 1
  let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
  have hT : (T : ℝ) ≤ (D : ℝ) * b := by exact_mod_cast S.clock_budget
  have hJ : (B : ℝ) ≤ J := Nat.cast_le.mpr S.clock_ratio
  have hscale := S.scale_nonneg
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hfinite := collatz_twoCondition_dyadic_descent S.indices S.weight
    S.value S.weight_nonneg q a b ℓ S.startLength 1 S.startCutoff S.scale (by decide)
    hθ hθ' S.lo_pos S.hi_pos hq hℓ hb S.scale_nonneg hshrink
    (by
      change (T : ℝ) / 3 ≤ ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ / 2) / 4
      rw [Nat.cast_one, one_mul]
      exact (div_le_div_of_nonneg_right hT (by norm_num)).trans hcarry)
    S.span (by simpa using S.starts_above) (by simpa using S.startup_size)
    (by simpa using S.arc_mass)
  simp only [one_mul] at hfinite
  obtain ⟨s, hsb, _, hs⟩ := hfinite
  have hsubset : mass S.indices S.weight
      (fun m => ∀ k ≤ 2 * (D * b), 2 ^ ℓ < Collatz.step^[k] (S.value m)) ≤
      mass S.indices S.weight (fun m => ∀ k ≤ 2 * T, 2 ^ ℓ < Collatz.step^[k] (S.value m)) :=
    mass_mono _ _ S.weight_nonneg (fun _ _ h k hk => h k (hk.trans (Nat.mul_le_mul_left _ S.clock_budget)))
  refine (hsubset.trans hs).trans ?_
  have hT' : (T : ℝ) / 3 + 2 ≤ ((D : ℝ) / 3 + 2) * b := by
    nlinarith only [hT, hb1]
  calc
    _ ≤ S.scale * σ ^ b +
        (b : ℝ) * (((D : ℝ) * b) * J * (((D : ℝ) / 3 + 2) * b) *
          S.scale * ρ ^ (a * (ℓ / q))) := by
      refine add_le_add S.startup_mass ?_
      have hsR : (s : ℝ) ≤ b := Nat.cast_le.mpr hsb
      change (s : ℝ) * ((T : ℝ) * (B : ℝ) * ((T : ℝ) / 3 + 2) *
        S.scale * ρ ^ (a * (ℓ / q))) ≤ _
      gcongr
    _ = _ := by dsimp [descentClockCost, ρ]; ring

private lemma eventually_mul_log_le (E : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, E * Nat.log 2 b ≤ b := by
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((4 * E) ^ 2))] with b hb
  have hb0 : 0 < b := by omega
  have hb0R : (0 : ℝ) < b := by exact_mod_cast hb0
  have hpow : (2 : ℝ) ^ Nat.log 2 b ≤ b := by exact_mod_cast Nat.pow_log_le_self 2 hb0.ne'
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog := Real.log_le_rpow_div hb0R.le (by norm_num : (0 : ℝ) < 1 / 2)
  have hc : (4 * (E : ℝ)) ^ 2 ≤ b := by
    exact_mod_cast (show (4 * E) ^ 2 ≤ b from le_trans (le_max_right _ _) hb)
  have hh : 4 * (E : ℝ) ≤ Real.sqrt b := (Real.le_sqrt (by positivity) hb0R.le).mpr hc
  rw [← Real.sqrt_eq_rpow] at hlog
  have hlogNat : (Nat.log 2 b : ℝ) ≤ 4 * Real.sqrt b := by
    linarith only [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 b)), h, hlog]
  have hreal : (E : ℝ) * (Nat.log 2 b : ℝ) ≤ b := by
    have h₁ := mul_le_mul_of_nonneg_left hlogNat (Nat.cast_nonneg (α := ℝ) E)
    have h₂ := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (b : ℝ))
    nlinarith only [h₁, h₂, Real.sq_sqrt hb0R.le]
  exact_mod_cast hreal

/-- At logarithmic scale `b`, a polylogarithmic target costs an arbitrarily
high power of `1 / b` in exception mass. Here the arc hypothesis runs
above the explicit terminal level `K * Nat.log 2 b`. -/
theorem collatz_twoCondition_polylog_descent {ι : Type*} (q a D J A : ℕ)
    {θ σ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (hq : 2 ≤ q) (hshrink : ((3 : ℝ) ^ θ / 2) ^ a ≤ 1 / 4) :
    ∃ K b₀ : ℕ, 0 < K ∧ ∀ b ≥ b₀,
      ∀ S : TwoConditionSample ι b (K * Nat.log 2 b) q a D J σ,
        mass S.indices S.weight (fun m =>
          ∀ k ≤ 2 * (D * b), b ^ (K + 1) ≤ Collatz.step^[k] (S.value m)) ≤
            (1 + descentClockCost D J * 2 ^ (A + 3)) * S.scale / (b : ℝ) ^ A := by
  let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' := badPrefix_entropy_factor_lt_one hθ hθ'
  have ha : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hshrink
    norm_num at hshrink
  have hq0 : 0 < q := by omega
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (1 / 2 : ℝ) ^ (A + 3) by positivity) hρ'
  let k := c + 1
  let K := 2 * q * k
  have hK : 0 < K := by dsimp [K, k]; positivity
  have hρK : ρ ^ (a * (2 * k)) ≤ (1 / 2 : ℝ) ^ (A + 3) :=
    (pow_le_pow_of_le_one hρ hρ'.le
      ((show c ≤ 2 * k by dsimp [k]; omega).trans (Nat.le_mul_of_pos_left _ ha))).trans hc.le
  have hstartup : ∀ᶠ b : ℕ in Filter.atTop, (b : ℝ) ^ A * σ ^ b < 1 :=
    (tendsto_pow_const_mul_const_pow_of_lt_one A hσ hσ').eventually_lt_const zero_lt_one
  have H : ∀ᶠ b : ℕ in Filter.atTop,
      2 ≤ b ∧ 16 * D ≤ b ∧ K * Nat.log 2 b ≤ b ∧ (b : ℝ) ^ A * σ ^ b < 1 := by
    filter_upwards [Filter.eventually_ge_atTop (max 2 (16 * D)), eventually_mul_log_le K, hstartup]
      with b hb hlog hstart
    exact ⟨(le_max_left _ _).trans hb, (le_max_right _ _).trans hb, hlog, hstart⟩
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.mp H
  refine ⟨K, b₀, hK, ?_⟩
  intro b hb S
  obtain ⟨hb2, hbD, htop, hstart⟩ := hb₀ b hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let j := Nat.log 2 b
  let ℓ := K * j
  have hj : 1 ≤ j := Nat.log_pos (by decide) hb2
  have hℓ : 2 * q ≤ ℓ := by
    dsimp only [ℓ, K]
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by dsimp [k]; positivity)
  have hdivq : ℓ / q = 2 * k * j := by
    rw [show ℓ = q * (2 * k * j) by dsimp [ℓ, K]; ring, Nat.mul_div_cancel_left _ hq0]
  have hdiv2 : ℓ / 2 = q * k * j := by
    rw [show ℓ = 2 * (q * k * j) by dsimp [ℓ, K]; ring, Nat.mul_div_cancel_left _ (by decide)]
  have hlow : (b : ℝ) / 2 ≤ (2 : ℝ) ^ j := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
    rw [Nat.succ_eq_add_one, pow_succ] at h
    have h' : (b : ℝ) ≤ (2 : ℝ) ^ j * 2 := by exact_mod_cast h.le
    linarith only [h']
  have hcarry : (D : ℝ) * b / 3 ≤ (2 : ℝ) ^ (ℓ / 2) / 4 := by
    have hD : (16 : ℝ) * D ≤ b := by exact_mod_cast hbD
    have hqk : 2 ≤ q * k := hq.trans (Nat.le_mul_of_pos_right _ (by dsimp [k]; positivity))
    calc
      _ ≤ ((b : ℝ) / 2) ^ 2 / 4 := by nlinarith only [mul_le_mul_of_nonneg_right hD hb0.le]
      _ ≤ ((2 : ℝ) ^ j) ^ 2 / 4 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow _) (by norm_num)
      _ ≤ _ := by
        rw [hdiv2, Nat.mul_comm (q * k) j, pow_mul]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (show 1 ≤ (2 : ℝ) ^ j from one_le_pow₀ (by norm_num)) hqk) (by norm_num)
  have hhit : 2 ^ ℓ < b ^ (K + 1) := calc
    _ = (2 ^ j) ^ K := by rw [show ℓ = j * K by dsimp [ℓ]; ring, pow_mul]
    _ ≤ b ^ K := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
    _ < _ := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have htail : ρ ^ (a * (ℓ / q)) ≤ (2 / (b : ℝ)) ^ (A + 3) := calc
    _ = (ρ ^ (a * (2 * k))) ^ j := by rw [hdivq, ← Nat.mul_assoc, pow_mul]
    _ ≤ ((1 / 2 : ℝ) ^ (A + 3)) ^ j :=
      pow_le_pow_left₀ (pow_nonneg hρ _) hρK _
    _ = (1 / (2 : ℝ) ^ j) ^ (A + 3) := by
      rw [← pow_mul, Nat.mul_comm (A + 3) j, pow_mul, div_pow, one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow).trans_eq (by ring)) _
  have hdes := S.descent_bound hθ hθ' hq hℓ htop hshrink hcarry
  refine (mass_mono _ _ S.weight_nonneg (fun _ _ h t ht => hhit.trans_le (h t ht))).trans (hdes.trans ?_)
  have hstartup' : σ ^ b ≤ 1 / (b : ℝ) ^ A :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hstart.le])
  calc
    _ ≤ S.scale * (1 / (b : ℝ) ^ A + descentClockCost D J * (b : ℝ) ^ 3 * (2 / (b : ℝ)) ^ (A + 3)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hstartup' (mul_le_mul_of_nonneg_left htail
          (mul_nonneg (descentClockCost_nonneg _ _) (by positivity)))) S.scale_nonneg
    _ = _ := by rw [div_pow, pow_add (b : ℝ) A 3]; field_simp

/-- At dyadic scale `2^b`, descent below `(2^b)^ε` has a power-saving
exception mass. The terminal level is `2 * q * (b / R)` with `R` chosen
so that `2 * q / R < ε`. -/
theorem collatz_twoCondition_power_descent {ι : Type*} (q a D J : ℕ)
    {θ σ ε : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (hε : 0 < ε) (hq : 2 ≤ q) (hshrink : ((3 : ℝ) ^ θ / 2) ^ a ≤ 1 / 4) :
    ∃ (R b₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ b ≥ b₀,
      ∀ S : TwoConditionSample ι b (2 * q * (b / R)) q a D J σ,
        mass S.indices S.weight (fun m =>
          ∀ k ≤ 2 * (D * b), (2 : ℝ) ^ (ε * (b : ℝ)) ≤ (Collatz.step^[k] (S.value m) : ℝ)) ≤
            (1 + descentClockCost D J) * S.scale * (2 : ℝ) ^ (-c * (b : ℝ)) := by
  let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' := badPrefix_entropy_factor_lt_one hθ hθ'
  have ha : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hshrink
    norm_num at hshrink
  obtain ⟨R, hR⟩ := exists_nat_gt (max (2 * (q : ℝ)) (2 * (q : ℝ) / ε))
  have hRq : (2 : ℝ) * q < R := (le_max_left _ _).trans_lt hR
  have hRqNat : 2 * q ≤ R := by exact_mod_cast hRq.le
  have hR0 : 0 < R := by omega
  have hR0R : (0 : ℝ) < R := Nat.cast_pos.mpr hR0
  have hRε : 2 * (q : ℝ) < ε * R := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
    linarith only [h]
  let η : ℝ := ρ ^ ((a : ℝ) / R)
  have hη : 0 < η := Real.rpow_pos_of_pos hρ _
  have hη' : η < 1 := Real.rpow_lt_one hρ.le hρ' (by positivity)
  let ζ : ℝ := (1 + max σ η) / 2
  have hζ₀ : 0 < ζ := by
    dsimp only [ζ]
    linarith only [hη, le_max_right σ η]
  have hζη : η < ζ := by
    dsimp only [ζ]
    linarith only [max_lt hσ' hη', le_max_right σ η]
  have hζσ : σ ≤ ζ := by
    dsimp only [ζ]
    linarith only [max_lt hσ' hη', le_max_left σ η]
  have hζ₁ : ζ < 1 := by dsimp only [ζ]; linarith only [max_lt hσ' hη']
  let c := -Real.log ζ / Real.log 2
  have hc : 0 < c :=
    div_pos (neg_pos.mpr (Real.log_neg hζ₀ hζ₁)) (Real.log_pos (by norm_num))
  have hζ : (2 : ℝ) ^ (-c) = ζ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * (-c) = Real.log ζ by
        dsimp only [c]
        field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))],
      Real.exp_log hζ₀]
  have htail : ∀ᶠ b : ℕ in Filter.atTop, (b : ℝ) ^ 3 * (η / ζ) ^ b < 1 :=
    (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity)
      ((div_lt_iff₀ hζ₀).mpr (by simpa only [one_mul] using hζη))).eventually_lt_const zero_lt_one
  let τ : ℝ := (2 : ℝ) ^ ((q : ℝ) / (2 * R))
  have hτ : 1 < τ := Real.one_lt_rpow (by norm_num) (by positivity)
  have hτ₀ : 0 < τ := zero_lt_one.trans hτ
  have hsmall : ∀ᶠ b : ℕ in Filter.atTop, (b : ℝ) * (1 / τ) ^ b < 3 / (4 * ((D : ℝ) + 1)) :=
    (tendsto_self_mul_const_pow_of_lt_one (by positivity)
      ((div_lt_iff₀ hτ₀).mpr (by simpa only [one_mul] using hτ))).eventually_lt_const (by positivity)
  have H : ∀ᶠ b : ℕ in Filter.atTop, 2 * R ≤ b ∧
      (b : ℝ) ^ 3 * (η / ζ) ^ b < 1 ∧ (b : ℝ) * (1 / τ) ^ b < 3 / (4 * ((D : ℝ) + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 * R), htail, hsmall] with b hb htail hsmall
    exact ⟨hb, htail, hsmall⟩
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.mp H
  refine ⟨R, b₀, c, hc, ?_⟩
  intro b hb S
  obtain ⟨hbR, htail', hsmall'⟩ := hb₀ b hb
  let j := b / R
  let ℓ := 2 * q * j
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hj : 1 ≤ j := (Nat.le_div_iff_mul_le hR0).mpr (by omega)
  have hRj : b ≤ 2 * R * j := by
    have hm := Nat.mod_lt b hR0
    have he := Nat.mod_add_div b R
    have hj' := Nat.le_mul_of_pos_right R hj
    calc
      b = b % R + R * j := he.symm
      _ ≤ R * j + R * j := Nat.add_le_add_right (hm.le.trans hj') _
      _ = _ := by ring
  have hRjR : (b : ℝ) ≤ 2 * (R : ℝ) * j := by exact_mod_cast hRj
  have htj : R * j ≤ b := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have htjR : (R : ℝ) * j ≤ b := by exact_mod_cast htj
  have htop : ℓ ≤ b := (Nat.mul_le_mul_right j hRqNat).trans htj
  have hℓ : 2 * q ≤ ℓ := Nat.le_mul_of_pos_right _ hj
  have hdivq : ℓ / q = 2 * j := by
    rw [show ℓ = q * (2 * j) by dsimp [ℓ]; ring, Nat.mul_div_cancel_left _ (by omega : 0 < q)]
  have hdiv2 : ℓ / 2 = q * j := by
    rw [show ℓ = 2 * (q * j) by dsimp [ℓ]; ring, Nat.mul_div_cancel_left _ (by decide)]
  have hcarry : (D : ℝ) * b / 3 ≤ (2 : ℝ) ^ (ℓ / 2) / 4 := by
    have hh : τ ^ b ≤ (2 : ℝ) ^ (ℓ / 2) := by
      rw [hdiv2, ← Real.rpow_natCast τ, ← Real.rpow_natCast (2 : ℝ)]
      dsimp only [τ]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hh : (b : ℝ) / (2 * R) ≤ (j : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith only [hRjR])
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) q),
        show (q : ℝ) / (2 * R) * b = (q : ℝ) * ((b : ℝ) / (2 * R)) by ring]
    rw [div_pow, one_pow, mul_one_div] at hsmall'
    have hsmall'' := (div_lt_div_iff₀ (by positivity : 0 < τ ^ b)
      (by positivity : 0 < 4 * ((D : ℝ) + 1))).mp hsmall'
    have hsmallB : (D : ℝ) * b / 3 ≤ τ ^ b / 4 := by nlinarith only [hsmall'', hb0]
    exact hsmallB.trans (div_le_div_of_nonneg_right hh (by norm_num))
  have hhit : (2 : ℝ) ^ ℓ < (2 : ℝ) ^ (ε * (b : ℝ)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    change ((2 * q * j : ℕ) : ℝ) < ε * b
    push_cast
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    exact (mul_lt_mul_of_pos_right hRε hj0).trans_le
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htjR hε.le)
  have hηtail : ρ ^ (a * (ℓ / q)) ≤ η ^ b := by
    rw [hdivq, ← Real.rpow_natCast ρ, ← Real.rpow_natCast η]
    dsimp only [η]
    rw [← Real.rpow_mul hρ.le]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ'.le
    push_cast
    have hh : (b : ℝ) / R ≤ 2 * (j : ℝ) :=
      (div_le_iff₀ hR0R).mpr (by linarith only [hRjR])
    calc
      (a : ℝ) / R * b = (a : ℝ) * ((b : ℝ) / R) := by ring
      _ ≤ (a : ℝ) * (2 * (j : ℝ)) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ = _ := by ring
  have htailB : (b : ℝ) ^ 3 * η ^ b ≤ ζ ^ b := by
    rw [div_pow, ← mul_div_assoc] at htail'
    simpa only [one_mul] using ((div_lt_iff₀ (by positivity : 0 < ζ ^ b)).mp htail').le
  have hdes := S.descent_bound hθ hθ' hq hℓ htop hshrink hcarry
  refine (mass_mono _ _ S.weight_nonneg (fun m hm h t ht => ?_)).trans (hdes.trans ?_)
  · have hh := hhit.trans_le (h t ht)
    exact_mod_cast hh
  · calc
      _ ≤ S.scale * (ζ ^ b + descentClockCost D J * ζ ^ b) := by
        apply mul_le_mul_of_nonneg_left _ S.scale_nonneg
        refine add_le_add (pow_le_pow_left₀ hσ hζσ _) ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hηtail (by positivity)).trans htailB)
          (descentClockCost_nonneg _ _)
      _ = _ := by
        rw [← hζ, ← Real.rpow_natCast ((2 : ℝ) ^ (-c)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring

/-! ## Descent on a finite odd progression -/

private lemma oddProgression_startup_mass (x d N r : ℕ) (hd : Odd d)
    (hN : N ≤ 2 ^ r) (cutoff : ℝ) :
    mass (Finset.range N) (fun _ => 1)
        (fun m => ((x + d * m : ℕ) : ZMod (2 ^ r)) ∈ badPrefixes r cutoff) ≤
      ((badPrefixes r cutoff).card : ℝ) := by
  classical
  let _ : DecidablePred (fun m : ℕ => ((x + d * m : ℕ) : ZMod (2 ^ r)) ∈ badPrefixes r cutoff) :=
    fun _ => Classical.propDecidable _
  have hcop := hd.coprime_two_left.pow_left r
  have hh : ((Finset.range N).filter
      (fun m => ((x + d * m : ℕ) : ZMod (2 ^ r)) ∈ badPrefixes r cutoff)).card ≤
      (badPrefixes r cutoff).card := by
    refine Finset.card_le_card_of_injOn (fun m => ((x + d * m : ℕ) : ZMod (2 ^ r)))
      (fun _ hm => (Finset.mem_filter.mp hm).2) ?_
    intro m hm n hn he
    have hmN := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hnN := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ (2 ^ r)).mp he
    have hmul : d * m ≡ d * n [MOD 2 ^ r] := by
      simpa using hmod.sub (show x ≤ x + d * m by omega) (show x ≤ x + d * n by omega) (Nat.ModEq.refl x)
    exact (Nat.ModEq.cancel_left_of_coprime hcop hmul).eq_of_lt_of_lt (hmN.trans_le hN) (hnN.trans_le hN)
  simpa only [mass, Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Nat.cast_le.mpr hh : (_ : ℝ) ≤ ((badPrefixes r cutoff).card : ℝ))

/-- On a finite interval in an odd progression, the startup residues are
injective and all later passage arcs are controlled by real spacing.
The lower resolution is set by `unit * d * N ≥ 4 * (x + d * N)`.
The final height is `unit * 2^ℓ`, with the same logarithmic stage count
and telescoping time budget as in the abstract ladder. -/
theorem collatz_affine_shortInterval_dyadic_descent
    (x d N q a b ℓ rStart unit : ℕ) {θ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1)
    (hx : 0 < x) (hd : Odd d) (hN : N ≤ 2 ^ rStart) (hunit : 0 < unit)
    (hq : 2 ≤ q) (haq : a ≤ q) (hℓ : 2 * q ≤ ℓ) (hb : ℓ ≤ b)
    (hshrink : ((3 : ℝ) ^ θ / 2) ^ a ≤ 1 / 4)
    (hcarry : ((rStart + a * b : ℕ) : ℝ) / 3 ≤ (unit : ℝ) * (2 : ℝ) ^ (ℓ / 2) / 4)
    (hstart : unit * 2 ^ b < x) (hslope : unit * 2 ^ b * d ≤ x)
    (hresolve : 4 * (x + d * N) ≤ unit * d * N)
    (hstartSize : ((3 : ℝ) ^ (θ * rStart) / 2 ^ rStart) * (x + d * N : ℕ) *
      Real.exp ((rStart : ℝ) / (3 * ((unit : ℝ) * (2 : ℝ) ^ b))) ≤ (unit : ℝ) * (2 : ℝ) ^ b) :
    let T := rStart + a * b
    let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
    let B := Nat.clog 3 ⌈4 * ((x + d * N : ℕ) : ℝ) / (x : ℝ)⌉₊ + 1
    ∃ s ≤ b, (s : ℝ) ≤ Real.log b / (-Real.log (1 - 1 / (2 * (q : ℝ)))) ∧
      mass (Finset.range N) (fun _ => 1)
        (fun m => ∀ k ≤ 2 * T, unit * 2 ^ ℓ < Collatz.step^[k] (x + d * m)) ≤
          (2 : ℝ) ^ rStart * ρ ^ rStart +
            (s : ℝ) * ((T : ℝ) * (B : ℝ) * ((T : ℝ) / 3 + 2) * (6 * N) * ρ ^ (a * (ℓ / q))) := by
  let cutoffStart := (3 : ℝ) ^ (θ * rStart) / 2 ^ rStart
  let lo : ℝ := x
  let hi : ℝ := (x + d * N : ℕ)
  let f (m : ℕ) := x + d * m
  let S := Finset.range N
  let w (_ : ℕ) : ℝ := 1
  have hlo : 0 < lo := by dsimp [lo]; exact_mod_cast hx
  have hhi : 0 < hi := by dsimp [hi]; positivity
  have hd0 : 0 < d := by obtain ⟨j, hj⟩ := hd; omega
  have hspan (m) (hm : m ∈ S) : lo ≤ f m ∧ (f m : ℝ) ≤ hi := by
    constructor
    · dsimp [lo, f]
      exact_mod_cast (Nat.le_add_right x (d * m))
    · dsimp [hi, f]
      exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left d (Finset.mem_range.mp hm).le) x)
  have harc (e : ℕ) (_ : ℓ < e) (he : e ≤ b) (c : ℕ × ℕ)
      (hc : c ∈ admissibleClocks (rStart + a * b)
        ((unit : ℝ) * (2 : ℝ) ^ e / (4 * hi)) ((unit : ℝ) * (2 : ℝ) ^ e / lo)) (u : ℝ) :
      mass S w (fun m => Arc (2 ^ (a * (e / q))) u (multiplier c.1 c.2 * f m)) ≤
        (6 * (N : ℝ)) / (2 ^ (a * (e / q)) : ℕ) := by
    let R := 2 ^ (a * (e / q))
    let γ := multiplier c.1 c.2
    let Δ := γ * (d : ℝ)
    let Y := (unit : ℝ) * (2 : ℝ) ^ e
    have hclock : Y / (4 * hi) ≤ γ ∧ γ ≤ Y / lo := by
      unfold admissibleClocks at hc
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hj).2
    have hγ : 0 < γ := (show 0 < Y / (4 * hi) by dsimp [Y]; positivity).trans_le hclock.1
    have hΔ : 0 < Δ := by dsimp [Δ]; positivity
    have hΔ' : Δ ≤ 1 := by
      have hy : Y ≤ (unit : ℝ) * (2 : ℝ) ^ b := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (by positivity)
      have hds : ((unit : ℝ) * (2 : ℝ) ^ b) * d ≤ lo := by dsimp [lo]; exact_mod_cast hslope
      calc
        _ ≤ (Y / lo) * d := mul_le_mul_of_nonneg_right hclock.2 (by positivity)
        _ = Y * d / lo := by ring
        _ ≤ 1 := (div_le_iff₀ hlo).mpr (by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) d)).trans hds)
    have hR : (R : ℝ) ≤ Δ * N := by
      have hlen : a * (e / q) ≤ e := (Nat.mul_le_mul_right _ haq).trans (by
        rw [Nat.mul_comm q (e / q)]
        exact Nat.div_mul_le_self e q)
      have hres : 4 * hi ≤ (unit : ℝ) * d * N := by dsimp [hi]; exact_mod_cast hresolve
      have hres' := mul_le_mul_of_nonneg_right hres (show 0 ≤ (2 : ℝ) ^ e by positivity)
      calc
        _ ≤ (2 : ℝ) ^ e := by push_cast [R]; exact pow_le_pow_right₀ (by norm_num) hlen
        _ ≤ ((unit : ℝ) * d * N * 2 ^ e) / (4 * hi) :=
          (le_div_iff₀ (by positivity : 0 < 4 * hi)).mpr (by linarith only [hres'])
        _ = Y / (4 * hi) * d * N := by dsimp only [Y]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hclock.1 (by positivity))
          (by positivity)
    have hg (m : ℕ) : γ * (f m : ℝ) = γ * lo + Δ * m := by
      dsimp only [f, lo, Δ]
      push_cast
      ring
    refine monotone_periodic_arc_uniform S (fun m => γ * f m) N R (by dsimp [R]; positivity)
      hΔ hΔ' (show γ * lo ≤ γ * lo + Δ * N from le_add_of_nonneg_right (by positivity)) (by linarith) hR ?_ ?_ u
    · intro m hm
      rw [hg]
      refine ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_range.mp hm).le) hΔ.le)⟩
    · intro m _ n _ _
      rw [hg, hg, show γ * lo + Δ * (n : ℝ) - (γ * lo + Δ * (m : ℝ)) =
        Δ * ((n : ℝ) - m) by ring]
  obtain ⟨s, hsb, hlogs, hs⟩ := collatz_twoCondition_dyadic_descent S w f
    (fun _ _ => zero_le_one) q a b ℓ rStart unit cutoffStart (6 * N) hunit hθ hθ'
    hlo hhi hq hℓ hb (by positivity) hshrink hcarry hspan
    (fun m _ => hstart.trans_le (Nat.le_add_right x (d * m)))
    (fun m hm => (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hspan m hm).2
      (by dsimp [cutoffStart]; positivity)) (Real.exp_pos _).le).trans hstartSize) harc
  exact ⟨s, hsb, hlogs, hs.trans (add_le_add
    ((oddProgression_startup_mass x d N rStart hd hN cutoffStart).trans
      (card_badPrefix_le rStart hθ hθ')) le_rfl)⟩

/-! ## Polynomial startup -/

/-- The dyadic polynomial startup controls failure of the first block
on the literal Collatz clock. The size hypothesis is the carry-corrected
height that a good dyadic prefix can force. -/
theorem collatz_polynomial_dyadic_first_block (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    {θ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    let e := P.natDegree - 1
    let v := padicValInt 2 P.derivative.leadingCoeff
    ∃ q : ℕ, 0 < q ∧ ∀ j k M N Y : ℕ, N ≤ 2 ^ k → 0 < Y →
      4 * q * ((e + 1) * j + v + 1) ≤ k →
      (∀ m ∈ Finset.Ico M (M + N), 0 ≤ P.eval (m : ℤ)) →
      (∀ m ∈ Finset.Ico M (M + N), ((3 : ℝ) ^ (θ * k) / 2 ^ k) *
          (P.eval (m : ℤ) : ℤ).toNat * Real.exp ((k : ℝ) / (3 * Y)) ≤ Y) →
      mass (Finset.Ico M (M + N)) (fun _ => 1)
        (fun m => ∀ t ≤ 2 * k, Y < Collatz.step^[t] (P.eval (m : ℤ) : ℤ).toNat) ≤
          (e * (N / 2 ^ (j + 1) + 1) : ℕ) + (2 : ℝ) ^ k / 2 ^ (2 * j) := by
  classical
  obtain ⟨q, hq, hstartup⟩ := poly_dyadic_startup_power_bound P hP hθ hθ'
  refine ⟨q, hq, ?_⟩
  intro j k M N Y hN hY hk hnonneg hsize
  let S := Finset.Ico M (M + N)
  let B := badPrefixes k ((3 : ℝ) ^ (θ * k) / 2 ^ k)
  refine (mass_mono S (fun _ => 1) (fun _ _ => zero_le_one)
    (Q := fun m => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) ∈ B) ?_).trans ?_
  · intro m hm hmiss
    by_contra hbad
    have hgood : ((P.eval (m : ℤ)).toNat : ZMod (2 ^ k)) ∉ B := by
      have he : ((P.eval (m : ℤ)).toNat : ℤ) = P.eval (m : ℤ) := Int.toNat_of_nonneg (hnonneg m hm)
      have hcast : ((P.eval (m : ℤ)).toNat : ZMod (2 ^ k)) =
          ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) := calc
        _ = (((P.eval (m : ℤ)).toNat : ℤ) : ZMod (2 ^ k)) := by simp only [Int.cast_natCast]
        _ = _ := congrArg (fun z : ℤ => (z : ZMod (2 ^ k))) he
      rwa [hcast]
    obtain ⟨t, ht, hhit⟩ := goodPrefix_forces_passage hY hgood (hsize m hm)
    obtain ⟨u, hu, he⟩ := exists_collatz_step_iter_eq t (P.eval (m : ℤ)).toNat
    exact (hmiss u (hu.trans (Nat.mul_le_mul_left _ ht))).not_ge (he ▸ hhit)
  · simpa only [mass, Finset.sum_const, nsmul_eq_mul, mul_one, S, B] using hstartup j k M N hN hk

private lemma polynomial_eventually_leading_bounds (P : Polynomial ℝ) (hP : 0 < P.leadingCoeff) :
    ∀ᶠ x : ℝ in Filter.atTop,
      P.leadingCoeff / 2 * x ^ P.natDegree ≤ P.eval x ∧
        P.eval x ≤ 2 * P.leadingCoeff * x ^ P.natDegree := by
  have hpne := Polynomial.leadingCoeff_ne_zero.mp hP.ne'
  have hdeg : P.degree = (Polynomial.X ^ P.natDegree : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hpne]
  have ht : Filter.Tendsto (fun x => P.eval x / x ^ P.natDegree) Filter.atTop (𝓝 P.leadingCoeff) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.leadingCoeff_X_pow, div_one]
      using P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg
  filter_upwards [ht.eventually_const_le (show P.leadingCoeff / 2 < P.leadingCoeff by linarith),
    ht.eventually_le_const (show P.leadingCoeff < 2 * P.leadingCoeff by linarith),
    Filter.eventually_gt_atTop (0 : ℝ)] with x hlo hhi hx
  exact ⟨(le_div_iff₀ (by positivity)).mp hlo, (div_le_iff₀ (by positivity)).mp hhi⟩

/-- Uniform size and spacing of an eventually positive integer polynomial
on a dyadic parameter interval. The derivative estimate includes degree
one, where the derivative is constant. -/
theorem polynomial_dyadic_size_and_spacing (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ (L U G : ℝ) (M₀ : ℕ), 0 < L ∧ 0 < U ∧ 0 < G ∧ ∀ M ≥ M₀,
      (∀ m ∈ Finset.Ico M (2 * M),
        L * (M : ℝ) ^ P.natDegree ≤ ((P.eval (m : ℤ) : ℤ) : ℝ) ∧
          ((P.eval (m : ℤ) : ℤ) : ℝ) ≤ U * (M : ℝ) ^ P.natDegree) ∧
      (∀ m ∈ Finset.Ico M (2 * M), ∀ n ∈ Finset.Ico M (2 * M), m ≤ n →
        G * (M : ℝ) ^ (P.natDegree - 1) * ((n : ℝ) - m) ≤
          ((P.eval (n : ℤ) : ℤ) : ℝ) - ((P.eval (m : ℤ) : ℤ) : ℝ)) := by
  let Q := P.map (Int.castRingHom ℝ)
  have hdeg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hQ : 0 < Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    change 0 < (P.leadingCoeff : ℝ)
    exact_mod_cast hlc
  have hQ' : 0 < Q.derivative.leadingCoeff := by
    rw [Polynomial.leadingCoeff_derivative, hdeg]
    positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (polynomial_eventually_leading_bounds Q hQ)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (polynomial_eventually_leading_bounds Q.derivative hQ')
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 0 (max X₀ X₁))
  refine ⟨Q.leadingCoeff / 2, 2 * Q.leadingCoeff * 2 ^ P.natDegree, Q.derivative.leadingCoeff / 2,
    M₀, by positivity, by positivity, by positivity, ?_⟩
  intro M hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hMX : max 0 (max X₀ X₁) ≤ (M : ℝ) := hM₀.le.trans (Nat.cast_le.mpr hM)
  have hx₀ : X₀ ≤ (M : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hMX)
  have hx₁ : X₁ ≤ (M : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hMX)
  have heval (m : ℕ) : Q.eval (m : ℝ) = ((P.eval (m : ℤ) : ℤ) : ℝ) := by
    simp [Q]
  have hmem (m : ℕ) (hm : m ∈ Finset.Ico M (2 * M)) : (m : ℝ) ∈ Set.Icc (M : ℝ) (2 * M) := by
    have h := Finset.mem_Ico.mp hm
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.le⟩
  constructor
  · intro m hm
    have hh := hmem m hm
    have h := hX₀ m (hx₀.trans hh.1)
    rw [hdeg, heval] at h
    refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hh.1 _) (by positivity)).trans h.1,
      h.2.trans ?_⟩
    calc
      _ ≤ 2 * Q.leadingCoeff * (2 * (M : ℝ)) ^ P.natDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hM0.trans hh.1) hh.2 _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · intro m hm n hn hmn
    have hderiv (t : ℝ) (ht : t ∈ interior (Set.Icc (M : ℝ) (2 * M))) :
        Q.derivative.leadingCoeff / 2 * (M : ℝ) ^ (P.natDegree - 1) ≤
          deriv (fun y => Q.eval y) t := by
      have ht' := (interior_subset ht).1
      have h := (hX₁ t (hx₁.trans ht')).1
      rw [Polynomial.natDegree_derivative, hdeg] at h
      rw [Q.deriv]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 ht' _) (by positivity)).trans h
    have hh := (convex_Icc (M : ℝ) (2 * M)).mul_sub_le_image_sub_of_le_deriv
      Q.continuous.continuousOn Q.differentiable.differentiableOn hderiv
        m (hmem m hm) n (hmem n hn) (Nat.cast_le.mpr hmn)
    simpa only [heval] using hh

/-- The resolved low-height range can be handled on the original
polynomial sample by monotone spacing alone. The bound is uniform in
the arc center and the positive scaling of the phase. -/
theorem polynomial_dyadic_low_height_arc_mass (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ M ≥ M₀, ∀ (γ : ℝ), 0 < γ →
      ∀ (R : ℕ), 0 < R → (R : ℝ) ≤ γ * (M : ℝ) ^ P.natDegree →
      γ * (M : ℝ) ^ P.natDegree ≤ M → ∀ u : ℝ,
        mass (Finset.Ico M (2 * M)) (fun _ => 1)
          (fun m => Arc R u (γ * ((P.eval (m : ℤ) : ℤ) : ℝ))) ≤ C * M / R := by
  obtain ⟨L, U, G, M₀, hL, hU, hG, hbound⟩ := polynomial_dyadic_size_and_spacing P hP hlc
  refine ⟨(U + 2) * (1 + 1 / G), max 1 M₀, by positivity, ?_⟩
  intro M hM γ hγ R hR hres hheight u
  obtain ⟨hsize, hgap⟩ := hbound M ((le_max_right _ _).trans hM)
  let S := Finset.Ico M (2 * M)
  let f (m : ℕ) := γ * ((P.eval (m : ℤ) : ℤ) : ℝ)
  let Y : ℝ := γ * (M : ℝ) ^ P.natDegree
  let Δ : ℝ := γ * G * (M : ℝ) ^ (P.natDegree - 1)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 1 ≤ M from (le_max_left _ _).trans hM)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hir (m) (hm : m ∈ S) : 0 ≤ f m ∧ f m ≤ U * Y := by
    have h := hsize m hm
    refine ⟨mul_nonneg hγ.le ((show 0 ≤ L * (M : ℝ) ^ P.natDegree by positivity).trans h.1), ?_⟩
    dsimp only [f, Y]
    simpa only [mul_left_comm γ U] using mul_le_mul_of_nonneg_left h.2 hγ.le
  have hsep (m) (hm : m ∈ S) (n) (hn : n ∈ S) (hmn : m ≤ n) :
      Δ * ((n : ℝ) - m) ≤ f n - f m := by
    simpa only [Δ, f, mul_assoc, mul_sub] using mul_le_mul_of_nonneg_left (hgap m hm n hn hmn) hγ.le
  have hfirst : 1 + (U * Y - 0 + 1) / (R : ℝ) ≤ (U + 2) * (Y / (R : ℝ)) := by
    have hh : 1 ≤ Y := hR1.trans hres
    have hh' : 1 ≤ Y / (R : ℝ) := (le_div_iff₀ hR0).mpr (by simpa only [one_mul] using hres)
    have hthird : 1 / (R : ℝ) ≤ Y / (R : ℝ) := div_le_div_of_nonneg_right hh hR0.le
    simp only [sub_zero, add_div, add_mul, mul_div_assoc]
    linarith only [hh', hthird]
  have hDM : Δ * (M : ℝ) = G * Y := by
    dsimp only [Δ, Y]
    have hp : (M : ℝ) ^ P.natDegree = (M : ℝ) ^ (P.natDegree - 1) * M := by
      nth_rw 1 [show P.natDegree = P.natDegree - 1 + 1 by omega]
      rw [pow_succ]
    rw [hp]
    ring
  have hsecond : 1 + 1 / Δ ≤ (1 + 1 / G) * ((M : ℝ) / Y) := calc
    _ = 1 + 1 / G * ((M : ℝ) / Y) := by
      congr 1
      apply (div_eq_iff hΔ.ne').mpr
      symm
      have hh : Δ * (M : ℝ) / (G * Y) = 1 := by rw [hDM, div_self (by positivity)]
      calc
        1 / G * ((M : ℝ) / Y) * Δ = Δ * (M : ℝ) / (G * Y) := by ring
        _ = _ := hh
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add ((le_div_iff₀ hY).mpr (by simpa using hheight)) le_rfl
  have hb := monotone_periodic_arc_bound S f R hR (lo := 0) (hi := U * Y)
    (by positivity) hΔ hir hsep u
  have hmul := mul_le_mul hfirst hsecond (show 0 ≤ 1 + 1 / Δ by positivity)
    (show 0 ≤ (U + 2) * (Y / (R : ℝ)) by positivity)
  simpa only [mass, Finset.sum_const, nsmul_eq_mul, mul_one, S, f] using
    (hb.trans hmul).trans_eq (by field_simp)


/-- On the original dyadic polynomial interval, moving phases of height
at least `M^(1/2)` and multiplier at most `M^(-κ)` have uniform arc
mass at resolutions up to a fixed power of `M`. -/
theorem polynomial_dyadic_high_height_arc_mass (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (C ε : ℝ) (M₀ : ℕ), 0 < C ∧ 0 < ε ∧ ∀ M ≥ M₀, ∀ (γ : ℝ), 0 < γ →
      γ ≤ (M : ℝ) ^ (-κ) → (M : ℝ) ^ (1 / 2 : ℝ) ≤ γ * (M : ℝ) ^ P.natDegree →
      ∀ (R : ℕ), 0 < R → (R : ℝ) ≤ (M : ℝ) ^ ε → ∀ u : ℝ,
        mass (Finset.Ico M (2 * M)) (fun _ => 1)
          (fun m => Arc R u (γ * ((P.eval (m : ℤ) : ℤ) : ℝ))) ≤ C * M / R := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  change P.natDegree = k + 1 at hk
  let δ : ℝ := min (1 / 16) (κ / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 / 16 := min_le_left _ _
  have hδ₂ : δ ≤ κ / 4 := min_le_right _ _
  let ε : ℝ := δ / (4 * (2 : ℝ) ^ k)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε ≤ δ / 4 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by
    have h : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith only [h])
  obtain ⟨C, hC, hFourier⟩ := polynomial_moving_phase_arc_mass k hδ (by linarith only [hδ₁])
  let F := ((k + 1).factorial : ℝ) * (P.leadingCoeff : ℝ)
  have hF : 0 < F := mul_pos (by positivity) (by exact_mod_cast hlc)
  have hgrowth (s x : ℝ) (hs : 0 < s) : ∀ᶠ M : ℕ in Filter.atTop, x ≤ (M : ℝ) ^ s :=
    ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x
  have H : ∀ᶠ M : ℕ in Filter.atTop, 1 ≤ M ∧ 2 ≤ (M : ℝ) ^ δ ∧
      F ≤ (M : ℝ) ^ (κ / 2) ∧ 1 / F ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hgrowth δ 2 hδ,
      hgrowth (κ / 2) F (by positivity), hgrowth (1 / 4) (1 / F) (by norm_num)] with M hM hδ hF₁ hF₂
    exact ⟨hM, hδ, hF₁, hF₂⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp H
  refine ⟨C, ε, M₀, hC, hε, ?_⟩
  intro M hM γ hγ hγhi hγlo R hR hRε u
  obtain ⟨hM1, hMδ, hFhi, hFlo⟩ := hM₀ M hM
  have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1R
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  let Q := P.comp (Polynomial.X + Polynomial.C (M : ℤ))
  have hQ : Q.natDegree = k + 1 := by
    dsimp only [Q]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hk]
  have hQlc : Q.leadingCoeff = P.leadingCoeff := by
    dsimp only [Q]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hγlo' : (M : ℝ) ^ (1 / 2 - ((k : ℝ) + 1)) ≤ γ := by
    have hd : (M : ℝ) ^ ((k : ℝ) + 1) = (M : ℝ) ^ P.natDegree := by
      rw [hk]
      simpa only [Nat.cast_add, Nat.cast_one] using Real.rpow_natCast (M : ℝ) (k + 1)
    rw [Real.rpow_sub hM0, hd]
    exact (div_le_iff₀ (by positivity)).mpr hγlo
  have hFlo' : (M : ℝ) ^ (-(1 / 4 : ℝ)) ≤ F := by
    rw [Real.rpow_neg hM0.le, ← one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [(div_le_iff₀ hF).mp hFlo]
  have hlo : (M : ℝ) ^ (2 * δ - ((k : ℝ) + 1)) ≤ γ / (R : ℝ) * F := calc
    _ ≤ (M : ℝ) ^ (1 / 4 - ((k : ℝ) + 1) - ε) :=
      Real.rpow_le_rpow_of_exponent_le hM1R (by linarith only [hδ₁, hε'])
    _ = ((M : ℝ) ^ (1 / 2 - ((k : ℝ) + 1)) / (M : ℝ) ^ ε) * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_sub hM0, ← Real.rpow_add hM0]
      congr 1
      ring
    _ ≤ _ := mul_le_mul ((div_le_div_of_nonneg_left (by positivity) hR0 hRε).trans
      (div_le_div_of_nonneg_right hγlo' (by positivity))) hFlo' (by positivity) (by positivity)
  have hhi : (R : ℝ) * (γ / (R : ℝ) * F) ≤ (M : ℝ) ^ (-2 * δ) := calc
    _ = γ * F := by field_simp
    _ ≤ (M : ℝ) ^ (-κ) * (M : ℝ) ^ (κ / 2) :=
      mul_le_mul hγhi hFhi hF.le (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hM0]
      exact Real.rpow_le_rpow_of_exponent_le hM1R (by linarith only [hδ₂])
  have hh := hFourier Q hQ M R (by omega) hR hMδ hRε γ
    (by simpa only [hQlc, F, mul_assoc] using hlo)
    (by simpa only [hQlc, F, mul_assoc] using hhi) u
  classical
  simp only [mass, Finset.sum_filter] at hh ⊢
  rw [Finset.sum_Ico_eq_sum_range, show 2 * M - M = M by omega]
  simpa only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Nat.cast_add, add_comm (M : ℤ)] using hh


/-- The resolved polynomial arc estimate over the full height range. The
spacing and Weyl estimates overlap, so the same uniform constant works
for both regions. -/
theorem polynomial_dyadic_arc_mass (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (C ε : ℝ) (M₀ : ℕ), 0 < C ∧ 0 < ε ∧ ∀ M ≥ M₀, ∀ (γ : ℝ), 0 < γ →
      γ ≤ (M : ℝ) ^ (-κ) → ∀ (R : ℕ), 0 < R →
      (R : ℝ) ≤ min ((M : ℝ) ^ ε) (γ * (M : ℝ) ^ P.natDegree) → ∀ u : ℝ,
        mass (Finset.Ico M (2 * M)) (fun _ => 1)
          (fun m => Arc R u (γ * ((P.eval (m : ℤ) : ℤ) : ℝ))) ≤ C * M / R := by
  obtain ⟨L, M₁, hL, hlow⟩ := polynomial_dyadic_low_height_arc_mass P hP hlc
  obtain ⟨U, ε, M₂, hU, hε, hhigh⟩ := polynomial_dyadic_high_height_arc_mass P hP hlc hκ
  refine ⟨max L U, ε, max 1 (max M₁ M₂), hL.trans_le (le_max_left _ _), hε, ?_⟩
  intro M hM γ hγ hγ' R hR hres u
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hscale {V : ℝ} (hV : V ≤ max L U) : V * M / (R : ℝ) ≤ max L U * M / (R : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV (by positivity)) (by positivity)
  by_cases h : γ * (M : ℝ) ^ P.natDegree ≤ M
  · exact (hlow M ((le_max_left _ _).trans ((le_max_right _ _).trans hM)) γ hγ
      R hR (le_min_iff.mp hres).2 h u).trans (hscale (le_max_left _ _))
  · have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ M := calc
      _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = _ := Real.rpow_one _
    exact (hhigh M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) γ hγ hγ'
      (hhalf.trans (le_of_not_ge h)) R hR (le_min_iff.mp hres).1 u).trans (hscale (le_max_right _ _))

end Langlands.PassageDescentBook
