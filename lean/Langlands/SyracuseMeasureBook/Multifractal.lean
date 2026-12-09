import Langlands.SyracuseMeasureBook
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries

/-!
# Pressure and exact local dimensions of Syracuse cylinder laws

At fixed clock and ternary residue the integer numerator determines the word.
Group the compatible words by the floor of their numerator divided by `3^m`.
Within one floor the clocks are distinct, so their total weight is bounded by
a geometric series starting at the least clock. Hölder across floors uses a
carry moment of order strictly above `q - 1`. Its contraction gives constants
uniform in the depth in `tilted_partition_asymp`.

Powering and normalizing the word weights gives the geometric law with ratio
`r^q`. Its projection satisfies `tilted_cylinder_domination`. Pressure on
both sides of `q` gives exponentially summable deviations from the pressure
derivative. Cylinder covers and mass distribution in the standard metric
then give `fair_multifractal_spectrum` and `tilted_multifractal_spectrum`.
-/

namespace Langlands.SyracuseMeasureBook

open Filter Set Topology MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

/-- The exact cylinder local dimension in the standard metric on the ternary integers. -/
def exactLocalDimSet (r α : ℝ) : Set ℤ_[3] :=
  {x | IsUnit x ∧ Tendsto (fun m : ℕ => localExponent r m x) atTop (𝓝 α)}

/-- Sum of the powers of the single-gap probabilities. -/
def gapPartition (r q : ℝ) : ℝ := (1-r)^q / (1-r^q)

/-- The partition sum takes one representative of each actual ternary cylinder. -/
def cylinderPartition (r q : ℝ) (m : ℕ) : ℝ :=
  ∑ v : ZMod (3^m), (cylMass r m (v.val : ℤ_[3]))^q

private lemma tilted_param {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q) :
    0 < r^q ∧ r^q < 1 :=
  ⟨Real.rpow_pos_of_pos hr _, Real.rpow_lt_one hr.le hr' hq⟩

private lemma partition_pos {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q) :
    0 < gapPartition r q :=
  div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr') _) (sub_pos.mpr (tilted_param hr hr' hq).2)

private lemma tuple_power {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q)
    {m : ℕ} (a : Fin m → ℕ) :
    (tupleWeight r a)^q = (gapPartition r q)^m * tupleWeight (r^q) a := by
  classical
  have hlt := (tilted_param hr hr' hq).2
  simp only [tupleWeight_formula]
  split_ifs
  · have commute (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (x^n)^q = (x^q)^n := by
      rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]
    rw [Real.mul_rpow (by positivity) (by positivity), commute _ (by positivity),
      commute _ hr.le, gapPartition, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr hlt).ne')]
  · simp [Real.zero_rpow hq.ne']

private lemma residue_compat {m : ℕ} (a : Fin m → ℕ) (x : ℤ_[3]) :
    wordCompat m (List.ofFn a) x ↔ PadicInt.toZModPow m x =
      PadicInt.toZModPow m (applySyracuseSim (List.ofFn a) 0) := by
  generalize hw : List.ofFn a = w
  have hl : w.length = m := hw ▸ List.length_ofFn
  exact hl ▸ wordCompat_iff_residue w x 0

private lemma mass_total {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    ∑ v : ZMod (3^m), cylMass r m (v.val : ℤ_[3]) = 1 := by
  classical
  simp_rw [cylMass_eq_wordProb hr hr', wordProb]
  rw [← Summable.tsum_finsetSum (fun v _ => wordProb_summable hr hr' _)]
  convert (tupleWeight_sum hr hr' m).tsum_eq using 1
  apply tsum_congr
  intro a
  simp [residue_compat]

/-- Under projection, taking a power before adding the compatible words gives
a lower bound on the power of the cylinder mass, including every overlap. -/
theorem tilted_cylinder_domination {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 1 ≤ q)
    (m : ℕ) (x : ℤ_[3]) :
    (gapPartition r q)^m * cylMass (r^q) m x ≤ (cylMass r m x)^q := by
  classical
  have hq0 : 0 < q := by linarith
  obtain ⟨hs,hs'⟩ := tilted_param hr hr' hq0
  let P := fun a : Fin m → ℕ => wordCompat m (List.ofFn a) x
  let f := fun a : Fin m → ℕ => if P a then tupleWeight r a else 0
  have hf : Summable f := wordProb_summable hr hr' P
  have hf0 a : 0 ≤ f a := by simp only [f]; split <;> first | exact tupleWeight_nonneg hr hr' _ | rfl
  have hm : cylMass r m x = ∑' a, f a := cylMass_eq_wordProb hr hr' _ _
  rw [cylMass_eq_wordProb hs hs', wordProb, ← tsum_mul_left, hm]
  apply (Summable.mul_left _ (wordProb_summable hs hs' P)).tsum_le_of_sum_le
  intro S
  calc
    _ = ∑ a ∈ S, (f a)^q := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : P a
      · simp [f,h, tuple_power hr hr' hq0]
      · simp [f, h,Real.zero_rpow hq0.ne']
    _ ≤ (∑ a ∈ S, f a)^q := by
      induction S using Finset.induction_on with
      | empty => simp [Real.zero_rpow hq0.ne']
      | insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        exact (add_le_add (le_refl _) ih).trans (Real.add_rpow_le_rpow_add (hf0 a)
          (Finset.sum_nonneg fun b _ => hf0 b) hq)
    _ ≤ _ := Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => hf0 a)
      (hf.sum_le_tsum S fun a _ => hf0 a) hq0.le

/-- The word diagonal gives the exact exponential lower bound at every depth. -/
theorem cylinderPartition_ge_diagonal {r q : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hq : 1 ≤ q) (m : ℕ) : (gapPartition r q)^m ≤ cylinderPartition r q m := by
  obtain ⟨hs,hs'⟩ := tilted_param hr hr' (show 0 < q by linarith)
  simpa only [cylinderPartition, ← Finset.mul_sum, mass_total hs hs', mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun (v : ZMod (3^m)) _ =>
      tilted_cylinder_domination hr hr' hq m (v.val : ℤ_[3]))

private lemma fair_param (q : ℝ) : (1/2 : ℝ)^q = 2^(-q) := by
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

private lemma fair_partition {q : ℝ} (hq : 0 < q) :
    gapPartition (1/2) q = ((2:ℝ)^q-1)⁻¹ := by
  have h : 1 < (2:ℝ)^q := Real.one_lt_rpow (by norm_num) hq
  rw [gapPartition, show (1-(1/2):ℝ) = 1/2 by norm_num, fair_param, Real.rpow_neg (by norm_num)]
  field_simp

theorem fair_cylinder_domination {q : ℝ} (hq : 1 ≤ q) (m : ℕ) (x : ℤ_[3]) :
    cylMass ((2 : ℝ)^(-q)) m x ≤ ((2:ℝ)^q-1)^m * (cylMass (1/2) m x)^q := by
  have hq0 : 0 < q := by linarith
  have h := tilted_cylinder_domination (r := 1/2) (by norm_num) (by norm_num) hq m x
  rw [fair_param, fair_partition hq0, inv_pow, inv_mul_eq_div] at h
  exact (div_le_iff₀ (pow_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hq0)) _)).mp h |>.trans_eq (mul_comm ..)

/-- Moment of the multiplicative carry under the normalized word powers. -/
def carryMultiplier (r q p : ℝ) : ℝ :=
  (2/3 : ℝ)^p * (1-r^q) / (1-(2:ℝ)^p*r^q)

theorem cubic_carry_bound {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15) :
    (2:ℝ)^(3-1:ℝ)*r^(3:ℝ) < 1 ∧ carryMultiplier r 3 (3-1) ≤ 11452/11943 ∧
    (11452/11943 : ℝ) < 1 := by
  have h : r^3 ≤ (8/15:ℝ)^3 := pow_le_pow_left₀ (by linarith) hr' _
  refine ⟨?_, ?_, by norm_num⟩
  · norm_num
    linarith
  norm_num [carryMultiplier]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

private lemma fair_carry {q : ℝ} (hq : 2 < q) :
    (2:ℝ)^(q-1)*(1/2:ℝ)^q < 1 ∧ carryMultiplier (1/2) q (q-1) < 1 := by
  have hpow : (2:ℝ)^(q-1) = 2^q/2 := by rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have hf : (1/2:ℝ)^q = ((2:ℝ)^q)⁻¹ := by rw [fair_param, Real.rpow_neg (by norm_num)]
  have htwo : 0 < (2:ℝ)^q := Real.rpow_pos_of_pos (by norm_num) _
  have hprod : (2:ℝ)^(q-1)*(1/2:ℝ)^q = 1/2 := by rw [hpow,hf]; field_simp
  have hc := (strictConvexOn_rpow (p := q-1) (by linarith)).2
    (show (1:ℝ) ∈ Ici 0 by norm_num) (show (3:ℝ) ∈ Ici 0 by norm_num)
    (by norm_num : (1:ℝ) ≠ 3) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  norm_num [smul_eq_mul] at hc
  rw [hpow] at hc
  rw [carryMultiplier,hprod, Real.div_rpow (by norm_num) (by norm_num), hpow,hf]
  constructor
  · norm_num
  · have hthree : 0 < (3:ℝ)^(q-1) := Real.rpow_pos_of_pos (by norm_num) _
    field_simp
    nlinarith

/-- A little more than the critical carry moment is still contractive. -/
private lemma carry_slack {r q : ℝ} (ha : (2:ℝ)^(q-1)*r^q < 1)
    (hb : carryMultiplier r q (q-1) < 1) :
    ∃ p : ℝ, q-1 < p ∧ 2^p*r^q < 1 ∧ carryMultiplier r q p < 1 := by
  have hA : Continuous (fun p : ℝ => (2:ℝ)^p*r^q) := by fun_prop (disch := norm_num)
  have hB : ContinuousAt (carryMultiplier r q) (q-1) := by
    unfold carryMultiplier
    fun_prop (disch := linarith)
  have h : ∀ᶠ p in 𝓝[>] (q-1), _ := ((hA.continuousAt.eventually (gt_mem_nhds ha)).and
    (hB.eventually (gt_mem_nhds hb))).filter_mono nhdsWithin_le_nhds
  obtain ⟨p,⟨h₁,h₂⟩,h₃⟩ := (h.and (show ∀ᶠ p in 𝓝[>] (q-1), p ∈ Ioi (q-1) from self_mem_nhdsWithin)).exists
  exact ⟨p,h₃,h₁,h₂⟩

private def carrySize {m : ℕ} (a : Fin m → ℕ) : ℝ :=
  1 + (wordNum (List.ofFn a) : ℝ)/3^m

private lemma carrySize_pos {m : ℕ} (a : Fin m → ℕ) : 0 < carrySize a := by
  unfold carrySize
  positivity

private lemma carrySize_snoc {m : ℕ} (a : Fin m → ℕ) (e : ℕ) :
    carrySize (Fin.snoc a e) ≤ 4/3 + ((2:ℝ)^e/3)*carrySize a := by
  have hl : List.ofFn (Fin.snoc a e) = List.ofFn a ++ [e] := by rw [List.ofFn_succ',List.concat_eq_append]; simp
  simp only [carrySize,hl,wordNum_append,wordClock,List.sum_singleton,List.length_ofFn,wordNum,
    List.sum_nil,pow_zero,mul_zero,add_zero,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ]
  field_simp
  nlinarith [show 0 ≤ (2:ℝ)^e * 3^m by positivity]

private lemma gap_carry_moment {r q p : ℝ} (hr : 0 < r)
    (ha : (2:ℝ)^p*r^q < 1) :
    HasSum (fun e : ℕ => gapWeight (r^q) e * ((2:ℝ)^e/3)^p) (carryMultiplier r q p) := by
  have h2 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p
  have hs := Real.rpow_pos_of_pos hr q
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one,Finset.sum_singleton,gapWeight,zero_mul,sub_zero]
  rw [show carryMultiplier r q p = ((2/3:ℝ)^p*(1-r^q))*(1-2^p*r^q)⁻¹ from div_eq_mul_inv ..]
  apply ((hasSum_geometric_of_lt_one (mul_pos h2 hs).le ha).mul_left
    ((2/3:ℝ)^p*(1-r^q))).congr_fun
  · intro n
    symm
    rw [pow_succ,show (2:ℝ)^n*2/3 = (2/3)*(2^n) by ring,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n:ℝ) p, Real.rpow_mul_natCast (by norm_num), mul_pow]
    ring

/-- The normalized power law has a uniformly bounded carry moment at all depths.
The last gap acts by the multiplier `2^e/3` on the cleared numerator. -/
private lemma uniform_carry_moment {r q p : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q)
    (hp : 0 < p) (ha : (2:ℝ)^p*r^q < 1) (hb : carryMultiplier r q p < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ m (S : Finset (Fin m → ℕ)),
      ∑ a ∈ S, tupleWeight (r^q) a * carrySize a ^ p ≤ K := by
  classical
  let M := carryMultiplier r q p
  obtain ⟨hs,hs'⟩ := tilted_param hr hr' hq
  have hM : 0 ≤ M := by
    unfold M carryMultiplier
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hcont : ContinuousAt (fun d : ℝ => d^p*M) 1 := by fun_prop (disch := positivity)
  have hd₁ : (1:ℝ)^p*M < 1 := by simpa [M] using hb
  obtain ⟨d, hd, hdM⟩ := ((show ∀ᶠ d in 𝓝[>] (1:ℝ), d ∈ Ioi 1 from self_mem_nhdsWithin).and
    ((hcont.eventually (gt_mem_nhds hd₁)).filter_mono nhdsWithin_le_nhds)).exists
  have hd' : 1 < d := hd
  let C := (4/3 + (4/3)/(d-1))^p
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hscale (b : ℝ) (h : 0 ≤ b) : (4/3+b)^p ≤ C + d^p*b^p := by
    by_cases hb' : b ≤ (4/3)/(d-1)
    · exact (Real.rpow_le_rpow (by positivity) (add_le_add (le_refl (4/3:ℝ)) hb') hp.le).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ d) p) (Real.rpow_nonneg h p)))
    · have hdb := (div_lt_iff₀ (by linarith : 0 < d-1)).mp (lt_of_not_ge hb')
      rw [← Real.mul_rpow (by linarith : 0 ≤ d) h]
      exact (Real.rpow_le_rpow (by positivity) (by linarith) hp.le).trans (le_add_of_nonneg_left hC.le)
  let K := 1 + C / (1-d^p*M)
  have hden : 0 < 1-d^p*M := sub_pos.mpr hdM
  have hK : 1 ≤ K := le_add_of_nonneg_right (div_nonneg hC.le hden.le)
  have hstep : C + d^p*M*K ≤ K := by
    have h := div_mul_cancel₀ C hden.ne'
    dsimp [K]
    nlinarith
  refine ⟨K,by linarith,?_⟩
  intro m
  induction m with
  | zero =>
    intro S
    apply le_trans _ hK
    simpa [carrySize,wordNum, tupleWeight] using
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (f := fun _ : Fin 0 → ℕ => (1:ℝ)) (by intros; norm_num))
  | succ m ih =>
    intro S
    let E := Fin.snocEquiv (fun _ : Fin (m+1) => ℕ)
    let T := S.map E.symm.toEmbedding
    let U := T.image Prod.fst
    let V := T.image Prod.snd
    let F := fun a : Fin (m+1) → ℕ => tupleWeight (r^q) a * carrySize a ^ p
    have hsub : T ⊆ U ×ˢ V := fun z hz => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hz,Finset.mem_image_of_mem _ hz⟩
    have hrect : ∑ a ∈ S, F a ≤ ∑ e ∈ U, ∑ a ∈ V, F (Fin.snoc a e) := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => F (E z)) hsub
        (fun z _ _ => mul_nonneg (tupleWeight_nonneg hs hs' _) (Real.rpow_nonneg (carrySize_pos _).le _))
      simpa [T,Finset.sum_product,E,Fin.snocEquiv,F] using h
    have hbase := sum_le_hasSum V (fun a _ => tupleWeight_nonneg hs hs' a) (tupleWeight_sum hs hs' m)
    have hgap := sum_le_hasSum U (fun a _ => gapWeight_nonneg hs hs' a) (gapWeight_sum hs hs')
    have hmom := sum_le_hasSum U
      (fun e _ => mul_nonneg (gapWeight_nonneg hs hs' e) (Real.rpow_nonneg (by positivity) _)) (gap_carry_moment hr ha)
    apply hrect.trans
    calc
      _ ≤ ∑ e ∈ U, gapWeight (r^q) e * (C + (d^p*((2:ℝ)^e/3)^p)*K) := by
        apply Finset.sum_le_sum
        intro e _
        have hA : 0 ≤ d^p*((2:ℝ)^e/3)^p := by positivity
        calc
          _ ≤ ∑ a ∈ V, gapWeight (r^q) e * (C*tupleWeight (r^q) a +
              (d^p*((2:ℝ)^e/3)^p)*(tupleWeight (r^q) a * carrySize a^p)) := by
            apply Finset.sum_le_sum
            intro a _
            have hv := (Real.rpow_le_rpow (carrySize_pos _).le (carrySize_snoc a e) hp.le).trans
              (hscale _ (mul_nonneg (by positivity) (carrySize_pos a).le))
            rw [Real.mul_rpow (by positivity) (carrySize_pos a).le] at hv
            have ht : tupleWeight (r^q) (Fin.snoc a e) = tupleWeight (r^q) a * gapWeight (r^q) e := by
              simp [tupleWeight,Fin.prod_univ_castSucc]
            dsimp [F]
            rw [ht]
            convert mul_le_mul_of_nonneg_left hv (mul_nonneg (tupleWeight_nonneg hs hs' a)
              (gapWeight_nonneg hs hs' e)) using 1
            ring
          _ ≤ _ := by
            rw [← Finset.mul_sum,Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (add_le_add (by simpa using mul_le_mul_of_nonneg_left hbase hC.le)
              (mul_le_mul_of_nonneg_left (ih V) hA)) (gapWeight_nonneg hs hs' e)
      _ ≤ K := by
        simp only [mul_add,Finset.sum_add_distrib]
        simp_rw [show ∀ e : ℕ, gapWeight (r^q) e * (d^p*((2:ℝ)^e/3)^p*K) =
          (gapWeight (r^q) e * ((2:ℝ)^e/3)^p)*(d^p*K) by intro e; ring]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        apply le_trans _ hstep
        nlinarith only [mul_le_mul_of_nonneg_right hgap hC.le, mul_le_mul_of_nonneg_right hmom
          (show 0 ≤ d^p*K by positivity), show carryMultiplier r q p = M from rfl]

private def wordFloor {m : ℕ} (a : Fin m → ℕ) : ℕ := wordNum (List.ofFn a) / 3^m

private lemma floor_clock_inj {m : ℕ} {x : ℤ_[3]} {a b : Fin m → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hxa : wordCompat m (List.ofFn a) x) (hxb : wordCompat m (List.ofFn b) x)
    (hfloor : wordFloor a = wordFloor b) (ht : ∑ i, a i = ∑ i, b i) : a = b := by
  simp only [wordCompat,wordClock,Fin.sum_ofFn,ht] at hxa hxb
  exact List.ofFn_injective (wordNum_injective_of_length_and_clock
    (List.forall_mem_ofFn_iff.mpr ha) (List.forall_mem_ofFn_iff.mpr hb) (by simp)
    (by simpa [wordClock,Fin.sum_ofFn] using ht)
    (Nat.ext_div_modEq hfloor ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hxa.symm.trans hxb))))

/-- On one floor the clocks are distinct. Starting at the least clock, all
further weights cost at most a geometric series times the first weight. -/
private lemma one_floor {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q)
    {m : ℕ} {x : ℤ_[3]} {k : ℕ} (T : Finset (Fin m → ℕ))
    (hT : ∀ a ∈ T, (∀ i, 0 < a i) ∧ wordCompat m (List.ofFn a) x ∧ wordFloor a = k) :
    (∑ a ∈ T, tupleWeight r a)^q ≤ (1/(1-r))^q * ∑ a ∈ T, (tupleWeight r a)^q := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hq.ne']
  let t := fun a : Fin m → ℕ => ∑ i, a i
  obtain ⟨b,hb,hmin⟩ := T.exists_min_image t hne
  have hmb : m ≤ t b := by simpa [t,wordClock,Fin.sum_ofFn] using
    (length_le_wordClock (List.forall_mem_ofFn_iff.mpr (hT b hb).1))
  let u := fun a => t a - t b
  have hu : Set.InjOn u T := by
    intro a ha c hc he
    apply floor_clock_inj (hT a ha).1 (hT c hc).1 (hT a ha).2.1 (hT c hc).2.1
      ((hT a ha).2.2.trans (hT c hc).2.2.symm)
    change t a = t c
    dsimp [u] at he
    have := hmin a ha
    have := hmin c hc
    omega
  have heq a (ha : a ∈ T) : tupleWeight r a = tupleWeight r b * r^(u a) := by
    rw [tupleWeight_formula,if_pos (hT a ha).1,tupleWeight_formula,if_pos (hT b hb).1,
      mul_assoc,← pow_add]
    change _ * r^(t a-m) = _ * r^((t b-m)+(t a-t b))
    rw [show (t b-m)+(t a-t b) = t a-m by have := hmin a ha; omega]
  have hgeom := sum_le_hasSum (T.image u) (fun n _ => pow_nonneg hr.le n)
    (hasSum_geometric_of_lt_one hr.le hr')
  rw [Finset.sum_image hu] at hgeom
  have hmass : ∑ a ∈ T, tupleWeight r a ≤ (1/(1-r))*tupleWeight r b := by
    rw [Finset.sum_congr rfl heq,← Finset.mul_sum, one_div,mul_comm _ (tupleWeight r b)]
    exact mul_le_mul_of_nonneg_left hgeom (tupleWeight_nonneg hr hr' _)
  apply (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => tupleWeight_nonneg hr hr' a) hmass hq.le).trans
  rw [Real.mul_rpow (by positivity) (tupleWeight_nonneg hr hr' _)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun a _ => Real.rpow_nonneg (tupleWeight_nonneg hr hr' a) q) hb) (by positivity)

/-- Weighted Hölder across floors. The strict excess in the moment exponent
makes the reciprocal weights summable independently of the length of the word. -/
private lemma floor_holder {p q : ℝ} (hq : 1 < q) (hp : q-1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ k, 0 ≤ f k) →
      (∑ k ∈ S, f k)^q ≤ C * ∑ k ∈ S, ((k:ℝ)+1)^p * (f k)^q := by
  let d := q/(q-1)
  have hq0 : 0 < q := by linarith
  have hd : 0 < d := div_pos hq0 (by linarith)
  have hconj : q.HolderConjugate d := (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  let g := fun k : ℕ => ((k:ℝ)+1)^(-(p/(q-1)))
  have hg : Summable g := by
    apply ((Real.summable_one_div_nat_add_rpow 1 (p/(q-1))).mpr ((one_lt_div (by linarith)).mpr hp)).congr
    intro k
    simp [g,abs_of_pos (by positivity : 0 < (k:ℝ)+1),Real.rpow_neg (by positivity : 0 ≤ (k:ℝ)+1)]
  have hG : 0 ≤ ∑' k, g k := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  refine ⟨(∑' k, g k)^(q-1)+1,by positivity,?_⟩
  intro S f hf
  let A := fun k : ℕ => ((k:ℝ)+1)^(p/q)*f k
  let B := fun k : ℕ => ((k:ℝ)+1)^(-(p/q))
  have hA k : 0 ≤ A k := mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf k)
  have hB k : 0 ≤ B k := Real.rpow_nonneg (by positivity) _
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := A) (g := B) hconj
    (fun k _ => hA k) (fun k _ => hB k)
  have hab k : A k * B k = f k := by
    dsimp [A,B]
    rw [mul_right_comm,← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero,one_mul]
  have hap k : A k ^ q = ((k:ℝ)+1)^p * f k ^ q := by
    dsimp [A]
    rw [Real.mul_rpow (by positivity) (hf k), ← Real.rpow_mul (by positivity),div_mul_cancel₀ _ hq0.ne']
  have hbp k : B k ^ d = g k := by
    dsimp [B,d,g]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  simp only [hab,hap,hbp] at hh
  have h₀ : 0 ≤ ∑ k ∈ S, ((k:ℝ)+1)^p * (f k)^q := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (hf k) _)
  have hg₀ : 0 ≤ ∑ k ∈ S, g k := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
  have H := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => hf k) hh hq0.le
  rw [Real.mul_rpow (Real.rpow_nonneg h₀ _) (Real.rpow_nonneg hg₀ _),← Real.rpow_mul h₀,
    one_div_mul_cancel hq0.ne',Real.rpow_one,← Real.rpow_mul hg₀,
    show 1/d*q = q-1 by dsimp [d]; field_simp,mul_comm] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ h₀
  exact (Real.rpow_le_rpow hg₀ (hg.sum_le_tsum S (fun _ _ => Real.rpow_nonneg (by positivity) _))
    (by linarith)).trans (by linarith)

private lemma partition_upper {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 2 < q)
    (ha : (2:ℝ)^(q-1)*r^q < 1) (hb : carryMultiplier r q (q-1) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, cylinderPartition r q m ≤ C*(gapPartition r q)^m := by
  classical
  obtain ⟨p,hp,ha',hb'⟩ := carry_slack ha hb
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨C,hC,hholder⟩ := floor_holder (by linarith : 1 < q) hp
  obtain ⟨K,hK,hmom⟩ := uniform_carry_moment hr hr' hq0 hp0 ha' hb'
  let D := (1/(1-r))^q
  have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  have hz := partition_pos hr hr' hq0
  refine ⟨C*D*K,by positivity,?_⟩
  intro m
  let v := fun a : Fin m → ℕ => PadicInt.toZModPow m (applySyracuseSim (List.ofFn a) 0)
  let W := tupleWeight r (m := m)
  let cost := fun a : Fin m → ℕ => carrySize a ^ p * (W a)^q
  let F := fun (x : ZMod (3^m)) (a : Fin m → ℕ) => if x = v a then W a else 0
  have hlim (x : ZMod (3^m)) : HasSum (F x) (cylMass r m (x.val : ℤ_[3])) := by
    rw [cylMass_eq_wordProb hr hr']
    unfold wordProb
    convert (wordProb_summable hr hr' (fun a => wordCompat m (List.ofFn a) (x.val : ℤ_[3]))).hasSum using 1
    all_goals first | rfl | (ext a; simp [F,v,residue_compat,W])
  apply le_of_tendsto (x := atTop) (f := fun S : Finset (Fin m → ℕ) =>
    ∑ x : ZMod (3^m), (∑ a ∈ S, F x a)^q)
    (tendsto_finsetSum _ (fun x _ => (hlim x).rpow_const (Or.inr hq0.le)))
  apply Eventually.of_forall
  intro S
  let T := S.filter fun a => ∀ i, 0 < a i
  have cell (x : ZMod (3^m)) :
      (∑ a ∈ S, F x a)^q ≤ C*D*∑ a ∈ T.filter (fun a => v a = x), cost a := by
    let U := T.filter fun a => v a = x
    let I := U.image wordFloor
    let B := fun k => U.filter fun a => wordFloor a = k
    let f := fun k => ∑ a ∈ B k, W a
    have hf k : 0 ≤ f k := Finset.sum_nonneg fun a _ => tupleWeight_nonneg hr hr' a
    have hx : ∑ a ∈ S, F x a = ∑ k ∈ I, f k := by
      rw [show ∑ k ∈ I, f k = ∑ a ∈ U, W a from
        Finset.sum_fiberwise_of_maps_to (fun a => Finset.mem_image_of_mem wordFloor) _]
      simp only [U,T,Finset.sum_filter,F,W]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : ∀ i, 0 < a i
      · simp [h,eq_comm]
      · simp [tupleWeight_formula,h]
    rw [hx]
    apply (hholder I f hf).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [← Finset.sum_fiberwise_of_maps_to (t := I) (g := wordFloor)
      (fun a (_ : a ∈ U) => Finset.mem_image_of_mem wordFloor ‹_›) cost, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hB a (h : a ∈ B k) : (∀ i, 0 < a i) ∧ wordCompat m (List.ofFn a) (x.val : ℤ_[3]) ∧ wordFloor a = k := by
      obtain ⟨hu,hk⟩ := Finset.mem_filter.mp h
      obtain ⟨ht,hx⟩ := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_filter.mp ht).2,(residue_compat _ _).mpr (by simpa [v] using hx.symm),hk⟩
    apply (mul_le_mul_of_nonneg_left (one_floor hr hr' hq0 (B k) hB)
      (Real.rpow_nonneg (by positivity) p)).trans
    rw [mul_left_comm,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Finset.sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (tupleWeight_nonneg hr hr' a) _)
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [← (hB a ha).2.2]
    dsimp [wordFloor,carrySize]
    have h := Nat.cast_div_le (α := ℝ) (m := wordNum (List.ofFn a)) (n := 3^m)
    push_cast at h
    linarith
  apply (Finset.sum_le_sum fun x _ => cell x).trans
  rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun a (_ : a ∈ T) => Finset.mem_univ (v a))]
  have heq a : cost a = (gapPartition r q)^m * (tupleWeight (r^q) a * carrySize a ^ p) := by
    dsimp [cost,W]
    rw [tuple_power hr hr' hq0]
    ring
  simp only [heq,← Finset.mul_sum]
  calc
    _ ≤ C*D*((gapPartition r q)^m*K) := by gcongr; exact hmom m T
    _ = _ := by ring

/-- Two-sided pressure estimate with constants independent of the depth. -/
theorem tilted_partition_asymp {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 2 < q)
    (ha : (2:ℝ)^(q-1)*r^q < 1) (hb : carryMultiplier r q (q-1) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, (gapPartition r q)^m ≤ cylinderPartition r q m ∧
      cylinderPartition r q m ≤ C*(gapPartition r q)^m := by
  obtain ⟨C,hC,H⟩ := partition_upper hr hr' hq ha hb
  exact ⟨C,hC,fun m => ⟨cylinderPartition_ge_diagonal hr hr' (by linarith) m,H m⟩⟩

theorem fair_partition_asymp {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, (((2:ℝ)^q-1)⁻¹)^m ≤ cylinderPartition (1/2) q m ∧
      cylinderPartition (1/2) q m ≤ C*(((2:ℝ)^q-1)⁻¹)^m := by
  simpa only [fair_partition (by linarith : 0 < q)] using
    tilted_partition_asymp (by norm_num : (0:ℝ)<1/2) (by norm_num) hq (fair_carry hq).1 (fair_carry hq).2

/-- High-power pressure is the logarithm of the gap partition function. -/
theorem tilted_pressure {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 2 < q)
    (ha : (2:ℝ)^(q-1)*r^q < 1) (hb : carryMultiplier r q (q-1) < 1) :
    Tendsto (fun m : ℕ => Real.log (cylinderPartition r q m) / m) atTop (𝓝 (Real.log (gapPartition r q))) := by
  obtain ⟨C,hC,H⟩ := tilted_partition_asymp hr hr' hq ha hb
  have hz := partition_pos hr hr' (by linarith : 0 < q)
  have hlim : Tendsto (fun m : ℕ => Real.log (gapPartition r q) + Real.log C/m) atTop
      (𝓝 (Real.log (gapPartition r q))) := by
    simpa using ((tendsto_const_nhds (x := Real.log (gapPartition r q))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := Real.log C)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have h := Real.log_le_log (pow_pos hz _) (H m).1
    rw [Real.log_pow] at h
    exact (le_div_iff₀ (by exact_mod_cast hm)).mpr (by linarith)
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have h := Real.log_le_log ((pow_pos hz _).trans_le (H m).1) (H m).2
    rw [Real.log_mul hC.ne' (pow_ne_zero _ hz.ne'), Real.log_pow] at h
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    field_simp
    linarith

/-- Derivative of the logarithmic gap partition function. -/
def gapSlope (r q : ℝ) : ℝ := Real.log (1-r) + Real.log r * r^q / (1-r^q)

private lemma gap_deriv {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q) :
    HasDerivAt (fun t : ℝ => Real.log (gapPartition r t)) (gapSlope r q) q := by
  have h := ((hasDerivAt_id q).mul_const (Real.log (1-r))).sub
    (((hasDerivAt_const q (1:ℝ)).sub ((hasDerivAt_id q).const_rpow hr)).log
      (sub_pos.mpr (tilted_param hr hr' hq).2).ne')
  have h' : HasDerivAt (fun t : ℝ => t*Real.log (1-r) - Real.log (1-r^t)) (gapSlope r q) q := by
    convert! h using 1
    norm_num [gapSlope,Pi.sub_apply]
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hq] with t ht
  rw [gapPartition,Real.log_div (Real.rpow_pos_of_pos (sub_pos.mpr hr') _).ne'
    (sub_pos.mpr (tilted_param hr hr' ht).2).ne',Real.log_rpow (sub_pos.mpr hr')]

local instance : MeasurableSpace ℤ_[3] := borel _
local instance : BorelSpace ℤ_[3] := ⟨rfl⟩

private lemma mass_congr (r : ℝ) (m : ℕ) {x y : ℤ_[3]} (h : x ∈ ternaryCylinder m y) :
    cylMass r m x = cylMass r m y := by
  change PadicInt.toZModPow m x = PadicInt.toZModPow m y at h
  have hw t : clockWords m t x = clockWords m t y := by ext a; simp [wordCompat,h]
  simp [cylMass,countClock,hw]

private lemma class_mem (m : ℕ) (x : ℤ_[3]) :
    x ∈ ternaryCylinder m ((PadicInt.toZModPow m x).val : ℤ_[3]) := by
  simp [ternaryCylinder]

/-- Sum an estimate on the classes meeting an event, paying once per residue. -/
private lemma event_bound {u : ℝ} (hu : 0 < u) (hu' : u < 1) (m : ℕ)
    (E : Set ℤ_[3]) (f : ZMod (3^m) → ℝ) (hf : ∀ v, 0 ≤ f v)
    (h : ∀ x ∈ E, cylMass u m x ≤ f (PadicInt.toZModPow m x)) :
    syracuseMeasure u hu hu' E ≤ ENNReal.ofReal (∑ v, f v) := by
  classical
  let S := Finset.univ.filter fun v : ZMod (3^m) => ∃ x ∈ E, PadicInt.toZModPow m x = v
  calc
    _ ≤ syracuseMeasure u hu hu' (⋃ v ∈ S, ternaryCylinder m (v.val : ℤ_[3])) := by
      apply measure_mono
      intro x hx
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩,class_mem m x⟩
    _ ≤ _ := measure_biUnion_finset_le ..
    _ ≤ ENNReal.ofReal (∑ v ∈ S, f v) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun v _ => hf v]
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hv).2
      rw [syracuseMeasure_cylinder hu hu', ← mass_congr u m (class_mem m x)]
      exact ENNReal.ofReal_le_ofReal (h x hx)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun v _ _ => hf v))

private lemma ae_units {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∀ᵐ x ∂syracuseMeasure u hu hu', IsUnit x := by
  rw [ae_iff]
  apply le_antisymm _ zero_le
  apply (event_bound hu hu' 1 _ (fun _ => 0) (by simp) ?_).trans (by simp)
  intro x hx
  rw [cylMass_eq_wordProb hu hu',wordProb]
  have h (a : Fin 1 → ℕ) : ¬wordCompat 1 (List.ofFn a) x := by
    intro hc
    have hc' : wordCompat (List.ofFn a).length (List.ofFn a) x := by simpa only [List.length_ofFn] using hc
    obtain ⟨y,hy⟩ := (wordCompat_iff_exists _ _).mp hc'
    exact hx (by rw [hy,List.ofFn_succ]; exact phi_isUnit _ _)
  apply tsum_nonpos
  intro a
  rw [if_neg (h a)]

private lemma unit_mass_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) {x : ℤ_[3]} (hx : IsUnit x) :
    0 < cylMass r m x := (pow_pos (by positivity : 0 < (1-r)*r^5) _).trans_le (cylMass_unit_floor hr hr' m hx)

private def massRate (r : ℝ) (m : ℕ) (x : ℤ_[3]) := Real.log (cylMass r m x) / m

private def projected (r q : ℝ) (hr : 0 < r) (hr' : r < 1) (hq : 0 < q) :=
  syracuseMeasure (r^q) (tilted_param hr hr' hq).1 (tilted_param hr hr' hq).2

private lemma deviation {r q t b : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 1 ≤ q)
    (ht : 2 < t) (ha : (2:ℝ)^(t-1)*r^t < 1) (hb : carryMultiplier r t (t-1) < 1)
    (hgap : Real.log (gapPartition r t) - Real.log (gapPartition r q) < (t-q)*b) :
    ∀ᵐ x ∂projected r q hr hr' (by linarith), ∀ᶠ m : ℕ in atTop, (t-q)*(massRate r m x-b) < 0 := by
  classical
  have hq0 : 0 < q := by linarith
  obtain ⟨hs,hs'⟩ := tilted_param hr hr' hq0
  have hz := partition_pos hr hr' hq0
  have htZ := partition_pos hr hr' (by linarith : 0 < t)
  obtain ⟨C,hC,hpress⟩ := partition_upper hr hr' ht ha hb
  let A := Real.exp ((q-t)*b)/gapPartition r q
  have hA : 0 < A := div_pos (Real.exp_pos _) hz
  have hbase : A*gapPartition r t < 1 := by
    apply (Real.log_lt_log_iff (mul_pos hA htZ) zero_lt_one).mp
    rw [Real.log_mul hA.ne' htZ.ne',Real.log_one,show Real.log A = (q-t)*b-Real.log (gapPartition r q) by
      dsimp [A]
      rw [Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]]
    linarith
  let E := fun m : ℕ => {x : ℤ_[3] | IsUnit x ∧ 0 ≤ (t-q)*(Real.log (cylMass r m x)-m*b)}
  have hm m : syracuseMeasure (r^q) hs hs' (E m) ≤ ENNReal.ofReal (C*(A*gapPartition r t)^m) := by
    have H := event_bound hs hs' m (E m)
      (fun v => A^m * (cylMass r m (v.val : ℤ_[3]))^t)
      (fun v => mul_nonneg (pow_nonneg hA.le _) (Real.rpow_nonneg (cylMass_mem_Icc hr hr' _ _).1 _))
    apply (H ?_).trans
    · apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum,mul_pow]
      calc
        _ ≤ A^m*(C*(gapPartition r t)^m) := mul_le_mul_of_nonneg_left (hpress m) (pow_nonneg hA.le _)
        _ = _ := by ring
    · intro x hx
      obtain ⟨hx,he⟩ := hx
      have hpos := unit_mass_pos hr hr' m hx
      rw [← mass_congr r m (class_mem m x)]
      have H' := tilted_cylinder_domination hr hr' hq m x
      dsimp [A]
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hz _)]
      apply (mul_comm ..).le.trans (H'.trans ?_)
      rw [Real.rpow_def_of_pos hpos,Real.rpow_def_of_pos hpos,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      nlinarith
  have hsumm := (summable_geometric_of_lt_one (mul_pos hA htZ).le hbase).mul_left C
  have hbc := ae_eventually_notMem (μ := syracuseMeasure (r^q) hs hs') (s := E)
    ((ENNReal.tsum_le_tsum hm).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hC.le (pow_nonneg (mul_pos hA htZ).le m)) hsumm]
      exact ENNReal.ofReal_lt_top)).ne
  filter_upwards [hbc,ae_units hs hs'] with x hx hu
  filter_upwards [hx,eventually_gt_atTop 0] with m hm hmp
  have H : (t-q)*(Real.log (cylMass r m x)-m*b) < 0 := lt_of_not_ge (fun h => hm ⟨hu,h⟩)
  have hm' : (0:ℝ) < m := by exact_mod_cast hmp
  dsimp [massRate]
  field_simp
  nlinarith

private lemma typical_rate {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 2 < q)
    (ha : (2:ℝ)^(q-1)*r^q < 1) (hb : carryMultiplier r q (q-1) < 1) :
    ∀ᵐ x ∂projected r q hr hr' (by linarith),
      Tendsto (fun m : ℕ => massRate r m x) atTop (𝓝 (gapSlope r q)) := by
  have hcA : Continuous (fun t : ℝ => (2:ℝ)^(t-1)*r^t) := by fun_prop (disch := positivity)
  have hcB : ContinuousAt (fun t : ℝ => carryMultiplier r t (t-1)) q := by
    unfold carryMultiplier
    fun_prop (disch := first | positivity | linarith)
  have good := ((lt_mem_nhds hq).and (hcA.continuousAt.eventually (gt_mem_nhds ha))).and
    (hcB.eventually (gt_mem_nhds hb))
  have hd := (gap_deriv hr hr' (by linarith : 0 < q)).tendsto_slope
  have both (ε : ℝ) (hε : 0 < ε) : ∀ᵐ x ∂projected r q hr hr' (by linarith),
      ∀ᶠ m : ℕ in atTop, dist (massRate r m x) (gapSlope r q) < ε := by
    have hhi : ∀ᶠ t in 𝓝[>] q, slope (fun t => Real.log (gapPartition r t)) q t < gapSlope r q + ε :=
      (hd.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
        (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
    have hlo : ∀ᶠ t in 𝓝[<] q, gapSlope r q - ε < slope (fun t => Real.log (gapPartition r t)) q t :=
      (hd.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
        (nhdsWithin_mono _ (fun _ h => ne_of_lt h))
    obtain ⟨u,hu,⟨⟨hu₂,huA⟩,huB⟩,huq⟩ := (hhi.and ((good.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in 𝓝[>] q, q < t from self_mem_nhdsWithin))).exists
    obtain ⟨v,hv,⟨⟨hv₂,hvA⟩,hvB⟩,hvq⟩ := (hlo.and ((good.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in 𝓝[<] q, t < q from self_mem_nhdsWithin))).exists
    rw [slope_def_field] at hu hv
    have H₁ := deviation (b := gapSlope r q + ε) hr hr' (by linarith : 1 ≤ q) hu₂ huA huB (by
      have := (div_lt_iff₀ (sub_pos.mpr huq)).mp hu; linarith)
    have H₂ := deviation (b := gapSlope r q - ε) hr hr' (by linarith : 1 ≤ q) hv₂ hvA hvB (by
      have := (lt_div_iff_of_neg (sub_neg.mpr hvq)).mp hv; linarith)
    filter_upwards [H₁,H₂] with x h₁ h₂
    filter_upwards [h₁,h₂] with m h₁ h₂
    rw [Real.dist_eq,abs_lt]
    constructor
    · rcases mul_neg_iff.mp h₂ with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
    · rcases mul_neg_iff.mp h₁ with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => both (1/((k:ℝ)+1)) (by positivity))] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  exact (hx k).mono fun m hm => hm.trans hk

private def radius (m : ℕ) : ℝ := (1/3:ℝ)^m

private lemma radius_pos (m : ℕ) : 0 < radius m := by unfold radius; positivity

private lemma radius_pow (m : ℕ) (d : ℝ) :
    radius m ^ d = Real.exp (-(m:ℝ)*Real.log 3*d) := by
  rw [Real.rpow_def_of_pos (radius_pos _)]
  simp [radius,Real.log_pow,one_div,Real.log_inv]

private lemma radius_tendsto : Tendsto (fun m => ENNReal.ofReal (radius m)) atTop (𝓝 0) := by
  simpa [radius] using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num))

private lemma cylinder_iff {x y : ℤ_[3]} {m : ℕ} :
    y ∈ ternaryCylinder m x ↔ edist y x ≤ ENNReal.ofReal (radius m) := by
  rw [ternaryCylinder_eq_closedBall, Metric.mem_closedBall, edist_dist,
    ENNReal.ofReal_le_ofReal_iff (radius_pos m).le]
  simp [radius,one_div]

private lemma cylinder_diam (m : ℕ) (x : ℤ_[3]) :
    Metric.ediam (ternaryCylinder m x) ≤ ENNReal.ofReal (radius m) :=
  Metric.ediam_le fun _ hy _ hz => cylinder_iff.mp (hy.trans hz.symm)

private def rateSet (r L : ℝ) := {x : ℤ_[3] | IsUnit x ∧ Tendsto (fun m => massRate r m x) atTop (𝓝 L)}

private lemma rateSet_eq (r L : ℝ) :
    rateSet r L = exactLocalDimSet r (-L/Real.log 3) := by
  ext x
  apply and_congr_right
  intro _
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h m : localExponent r m x = -(massRate r m x)/Real.log 3 := by
    unfold localExponent massRate; ring
  constructor
  · intro H
    simpa only [h] using H.neg.div_const (Real.log 3)
  · intro H
    have H' := H.neg.mul_const (Real.log 3)
    simpa only [h,neg_div,neg_neg,div_mul_cancel₀ _ h₃.ne'] using H'

/-- The original Syracuse law with ratio `r^q` gives full mass to the exact
local-dimension level set of the law with ratio `r`. -/
theorem tilted_ae_exactLocalDim {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 2 < q)
    (ha : (2:ℝ)^(q-1)*r^q < 1) (hb : carryMultiplier r q (q-1) < 1) :
    ∀ᵐ x ∂syracuseMeasure (r^q) (Real.rpow_pos_of_pos hr _) (Real.rpow_lt_one hr.le hr' (by linarith)),
      x ∈ exactLocalDimSet r (-gapSlope r q / Real.log 3) := by
  rw [← rateSet_eq]
  exact (ae_units (Real.rpow_pos_of_pos hr _) (Real.rpow_lt_one hr.le hr' (by linarith))).and
    (typical_rate hr hr' hq ha hb)

private lemma upper_dimension {r q L : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q)
    {C : ℝ} (hpress : ∀ m, cylinderPartition r q m ≤ C*(gapPartition r q)^m) :
    dimH (rateSet r L) ≤ ENNReal.ofReal ((Real.log (gapPartition r q)-q*L)/Real.log 3) := by
  classical
  by_contra! hdim
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show (0:ℝ≥0) < d from ENNReal.coe_pos.mp (zero_le.trans_lt hd))
  let Z := gapPartition r q
  have hZ : 0 < Z := partition_pos hr hr' hq
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : (Real.log Z-q*L)/Real.log 3 < d := by
    by_contra! hn
    exact hd.not_ge (by simpa using ENNReal.ofReal_le_ofReal hn)
  have hbound : Real.log Z - d*Real.log 3 < q*L := by
    have := (div_lt_iff₀ h₃).mp hlt
    linarith
  let G := fun m (x : ℤ_[3]) => radius m ^ (d:ℝ) ≤ Z⁻¹^m * (cylMass r m x)^q
  let K := fun N : ℕ => {x : ℤ_[3] | ∀ m ≥ N, G m x}
  have hcover : rateSet r L ⊆ ⋃ N, K N := by
    intro x hx
    obtain ⟨hu,hx⟩ := hx
    apply mem_iUnion.mpr
    apply eventually_atTop.mp
    filter_upwards [((hx.const_mul q).eventually (lt_mem_nhds hbound)),eventually_gt_atTop 0] with m hm hm'
    have hmR : (0:ℝ) < m := by exact_mod_cast hm'
    have hh := (lt_div_iff₀ hmR).mp (show Real.log Z-d*Real.log 3 <
        (q*Real.log (cylMass r m x))/m by simpa [massRate,mul_div_assoc] using hm)
    dsimp only [G]
    rw [radius_pow,Real.rpow_def_of_pos (unit_mass_pos hr hr' m hu),
      ← Real.exp_log (pow_pos (inv_pos.mpr hZ) m),← Real.exp_add,Real.exp_le_exp,
      Real.log_pow,Real.log_inv]
    linarith
  have hK (N : ℕ) : dimH (K N) ≤ d := by
    let T := fun m (v : ZMod (3^m)) =>
      if G m (v.val : ℤ_[3]) then ternaryCylinder m (v.val : ℤ_[3]) else ∅
    have hdiam m (v : ZMod (3^m)) : Metric.ediam (T m v) ≤ ENNReal.ofReal (radius m) := by
      dsimp only [T]; split <;> first | exact cylinder_diam _ _ | simp
    apply dimH_le_of_hausdorffMeasure_ne_top
    have H := Measure.hausdorffMeasure_le_liminf_sum (d:ℝ) (K N) _ radius_tendsto T
      (.of_forall hdiam) (by
        filter_upwards [eventually_ge_atTop N] with m hm
        intro x hx
        refine mem_iUnion.mpr ⟨PadicInt.toZModPow m x,?_⟩
        have hg := hx m hm
        have eq := mass_congr r m (class_mem m x)
        dsimp only [G] at hg
        rw [eq] at hg
        change x ∈ ite _ _ _
        rw [if_pos (show G m _ from hg)]
        exact class_mem m x)
    apply (H.trans_lt (lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C)))).ne
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently ∘ Eventually.of_forall
    intro m
    have hc v : Metric.ediam (T m v) ^ (d:ℝ) ≤
        ENNReal.ofReal (Z⁻¹^m*(cylMass r m (v.val : ℤ_[3]))^q) := by
      by_cases hg : G m (v.val : ℤ_[3])
      · apply (ENNReal.rpow_le_rpow (hdiam _ _) hd0.le).trans
        rw [ENNReal.ofReal_rpow_of_nonneg (radius_pos _).le hd0.le]
        exact ENNReal.ofReal_le_ofReal hg
      · simp only [T,if_neg hg,Metric.ediam_empty,ENNReal.zero_rpow_of_pos hd0,zero_le]
    apply (Finset.sum_le_sum fun v _ => hc v).trans
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => mul_nonneg (by positivity)
      (Real.rpow_nonneg (cylMass_mem_Icc hr hr' m (v.val : ℤ_[3])).1 _)),← Finset.mul_sum,inv_pow,
      inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hZ _)).mpr (hpress m))
  apply hd'.not_ge
  exact (dimH_mono hcover).trans ((dimH_iUnion K).trans_le (iSup_le hK))

private lemma edist_radius {x y : ℤ_[3]} (h : x ≠ y) :
    edist x y = ENNReal.ofReal (radius (x-y).valuation) := by
  rw [edist_dist,dist_eq_three_zpow h]
  simp [radius,one_div]

/-- Every positive diameter is attained and is an exact ternary scale. -/
private lemma diameter_scale (s : Set ℤ_[3]) (hs : ¬s.Subsingleton) :
    ∃ n, Metric.ediam s = ENNReal.ofReal (radius n) := by
  classical
  let P := fun n : ℕ => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (x-y).valuation = n
  obtain ⟨u,hu,v,hv,huv⟩ := Set.not_subsingleton_iff.mp hs
  have hP : ∃ n, P n := ⟨_,u,hu,v,hv,huv,rfl⟩
  let n := Nat.find hP
  obtain ⟨x,hx,y,hy,hxy,hn⟩ := Nat.find_spec hP
  refine ⟨n,le_antisymm (Metric.ediam_le ?_) ?_⟩
  · intro a ha b hb
    rcases eq_or_ne a b with rfl | h
    · simp
    rw [edist_radius h]
    have hle : n ≤ (a-b).valuation := Nat.find_min' hP ⟨a,ha,b,hb,h,rfl⟩
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
  · simpa only [edist_radius hxy,hn] using Metric.edist_le_ediam_of_mem hx hy

private lemma measurable_cylinder_test (m : ℕ) (P : ℤ_[3] → Prop)
    (hP : ∀ x y, x ∈ ternaryCylinder m y → (P x ↔ P y)) : MeasurableSet {x | P x} := by
  classical
  let T := fun v : ZMod (3^m) => if P (v.val : ℤ_[3]) then ternaryCylinder m (v.val : ℤ_[3]) else ∅
  have he : {x | P x} = ⋃ v, T v := by
    ext x
    constructor
    · intro hx
      have H := (hP _ _ (class_mem m x)).mp hx
      exact mem_iUnion.mpr ⟨PadicInt.toZModPow m x,by simpa only [T,if_pos H] using class_mem m x⟩
    · intro hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      dsimp only [T] at hv
      split at hv
      next h => exact (hP _ _ hv).mpr h
      next => exact hv.elim
  rw [he]
  apply MeasurableSet.iUnion
  intro v
  dsimp [T]
  split
  · rw [ternaryCylinder_eq_closedBall]; exact Metric.isClosed_closedBall.measurableSet
  · exact MeasurableSet.empty

/-- Cylinder mass distribution in the literal ternary metric. The cutoff may
depend on the point. Restricting to a common cutoff gives a positive measure
on the level set with the required Hausdorff domination. -/
private lemma mass_distribution (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] (E : Set ℤ_[3])
    (d : ℝ≥0) (hd : 0 < (d:ℝ)) (hE : ∀ᵐ x ∂μ, x ∈ E)
    (hbound : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop,
      μ (ternaryCylinder m x) ≤ ENNReal.ofReal (radius m)^(d:ℝ)) : ↑d ≤ dimH E := by
  classical
  let T := fun N : ℕ => ⋂ m, ⋂ (_ : N ≤ m),
    {x : ℤ_[3] | μ (ternaryCylinder m x) ≤ ENNReal.ofReal (radius m)^(d:ℝ)}
  have hmeas N : MeasurableSet (T N) := MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurable_cylinder_test m _ (fun x y hxy => by
      have h : ternaryCylinder m x = ternaryCylinder m y := Set.ext fun z => by
        change (_ = _) ↔ (_ = _)
        rw [show PadicInt.toZModPow m x = PadicInt.toZModPow m y from hxy]
      rw [h])
  have hU : ∀ᵐ x ∂μ, x ∈ ⋃ N, T N := hbound.mono fun x hx => by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hx
    exact mem_iUnion.mpr ⟨N,mem_iInter.mpr fun m => mem_iInter.mpr (hN m)⟩
  obtain ⟨N,hN⟩ : ∃ N, μ (T N) ≠ 0 := by
    by_contra! hn
    have hu := measure_iUnion_null hn
    have hc := measure_inter_conull (s := (univ : Set ℤ_[3])) (ae_iff.mp hU)
    simp [hu] at hc
  let ν := μ.restrict (T N)
  have hν : ν ≤ Measure.hausdorffMeasure (d:ℝ) := by
    apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (radius N)) (ENNReal.ofReal_pos.mpr (radius_pos N))
    intro s hs
    rw [show ν s = μ (s ∩ T N) from Measure.restrict_apply' (hmeas N)]
    rcases (s ∩ T N).eq_empty_or_nonempty with h | ⟨x,hx,hT⟩
    · simp [h]
    have step m (hm : N ≤ m) (he : Metric.ediam s ≤ ENNReal.ofReal (radius m)) :
        μ (s ∩ T N) ≤ ENNReal.ofReal (radius m)^(d:ℝ) := by
      exact (measure_mono (fun y (hy : y ∈ s ∩ T N) => cylinder_iff.mpr ((Metric.edist_le_ediam_of_mem hy.1 hx).trans he))).trans
        (mem_iInter.mp (mem_iInter.mp hT m) hm)
    by_cases hsing : s.Subsingleton
    · rw [Metric.ediam_eq_zero_iff.mpr hsing,ENNReal.zero_rpow_of_pos hd]
      have hr : Tendsto (fun m => ENNReal.ofReal (radius m) ^ (d:ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos hd] using (((ENNReal.continuous_rpow_const (y := (d:ℝ))).tendsto (0:ℝ≥0∞)).comp radius_tendsto)
      apply ge_of_tendsto hr
      filter_upwards [eventually_ge_atTop N] with m hm
      exact step m hm (by simp [Metric.ediam_eq_zero_iff.mpr hsing])
    · obtain ⟨m,hem⟩ := diameter_scale s hsing
      rw [hem]
      apply step m _ hem.le
      by_contra! hlt
      exact (hem ▸ hs).not_gt (by
        exact (ENNReal.ofReal_lt_ofReal_iff (radius_pos _)).mpr
          (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt))
  apply le_dimH_of_hausdorffMeasure_ne_zero
  apply ne_of_gt ∘ (fun h => lt_of_lt_of_le h (hν E))
  apply pos_iff_ne_zero.mpr
  rw [show ν E = μ (E ∩ T N) from Measure.restrict_apply' (hmeas N),inter_comm,measure_inter_conull (ae_iff.mp hE)]
  exact hN

private lemma dimension_eq {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 2 < q)
    (ha : (2:ℝ)^(q-1)*r^q < 1) (hb : carryMultiplier r q (q-1) < 1) :
    dimH (rateSet r (gapSlope r q)) = ENNReal.ofReal ((Real.log (gapPartition r q)-q*gapSlope r q)/Real.log 3) := by
  classical
  let L := gapSlope r q
  let Z := gapPartition r q
  have hq0 : 0 < q := by linarith
  have hZ : 0 < Z := partition_pos hr hr' hq0
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨C,_,hpress⟩ := partition_upper hr hr' hq ha hb
  refine le_antisymm (upper_dimension hr hr' hq0 hpress) ?_
  by_contra! hdim
  obtain ⟨d,hdim,hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp (zero_le.trans_lt hdim))
  have hd' := (lt_div_iff₀ h₃).mp (ENNReal.coe_lt_ofReal.mp hd)
  have hgap : L*q - Real.log Z < -(d:ℝ)*Real.log 3 := by dsimp [Z,L]; linarith
  obtain ⟨hs,hs'⟩ := tilted_param hr hr' hq0
  let μ := syracuseMeasure (r^q) hs hs'
  have H : ∀ᵐ x ∂μ, Tendsto (fun m => massRate r m x) atTop (𝓝 L) := typical_rate hr hr' hq ha hb
  apply hdim.not_ge
  apply mass_distribution μ _ d hd0 ((ae_units hs hs').and H)
  filter_upwards [H,ae_units hs hs'] with x hx hu
  filter_upwards [(((hx.mul_const q).sub_const (Real.log Z)).eventually (gt_mem_nhds hgap)),
    eventually_gt_atTop 0] with m hm hm'
  have hmR : (0:ℝ) < m := by exact_mod_cast hm'
  have Hm := tilted_cylinder_domination hr hr' (by linarith : 1 ≤ q) m x
  rw [show μ (ternaryCylinder m x) = _ from syracuseMeasure_cylinder hs hs' m x,
    ENNReal.ofReal_rpow_of_nonneg (radius_pos _).le hd0.le]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (pow_pos hZ m)
  apply Hm.trans
  have hh := mul_lt_mul_of_pos_right hm hmR
  dsimp only [massRate] at hh
  field_simp at hh
  rw [radius_pow,Real.rpow_def_of_pos (unit_mass_pos hr hr' m hu),
    ← Real.exp_log (pow_pos hZ m),← Real.exp_add,Real.exp_le_exp,Real.log_pow]
  nlinarith

/-- Exact spectrum of the geometric Syracuse law throughout its open
high-power region. The Gibbs law on the same ternary cylinders has parameter
`r^q`. -/
theorem tilted_multifractal_spectrum {r q : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15) (hq : 2 < q)
    (ha : (2:ℝ)^(q-1)*r^q < 1) (hb : carryMultiplier r q (q-1) < 1) :
    let α := -gapSlope r q / Real.log 3
    dimH (exactLocalDimSet r α) = ENNReal.ofReal (q*α + Real.log (gapPartition r q)/Real.log 3) := by
  dsimp only
  rw [← rateSet_eq,dimension_eq (by linarith : 0 < r) (by linarith : r < 1) hq ha hb]
  congr 1
  ring

/-- Tao's fair law, at every exponent strictly between the minimum and
four thirds of the minimum. -/
theorem fair_multifractal_spectrum {q : ℝ} (hq : 2 < q) :
    let α := Real.log 2 / ((1-(2:ℝ)^(-q))*Real.log 3)
    dimH (exactLocalDimSet (1/2) α) =
      ENNReal.ofReal (q*α - Real.logb 3 ((2:ℝ)^q-1)) := by
  have hq0 : 0 < q := by linarith
  have hs := (tilted_param (by norm_num : (0:ℝ)<1/2) (by norm_num) hq0).2
  rw [fair_param] at hs
  have hα : -gapSlope (1/2) q / Real.log 3 = Real.log 2 / ((1-(2:ℝ)^(-q))*Real.log 3) := by
    rw [gapSlope,show (1-(1/2):ℝ) = 1/2 by norm_num,fair_param,one_div,Real.log_inv]
    field_simp [(sub_pos.mpr hs).ne']
    ring
  have h := tilted_multifractal_spectrum (r := 1/2) le_rfl (by norm_num) hq (fair_carry hq).1 (fair_carry hq).2
  dsimp only at h ⊢
  rw [hα,fair_partition hq0,Real.log_inv] at h
  simpa only [Real.logb,neg_div,sub_eq_add_neg] using h

/-- The fair parametrization exhausts its open interval. Its inverse recovers
the tilted geometric ratio from the local dimension. -/
theorem fair_spectrum_exponents (α : ℝ) :
    (∃ q : ℝ, 2 < q ∧ α = Real.log 2 / ((1-(2:ℝ)^(-q))*Real.log 3)) ↔
      α ∈ Ioo (Real.log 2 / Real.log 3) ((4/3)*(Real.log 2 / Real.log 3)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hquarter : (2:ℝ)^(-(2:ℝ)) = 1/4 := by norm_num
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hs : (2:ℝ)^(-q) < 1/4 := hquarter ▸ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hq)
    have hs0 : 0 < (2:ℝ)^(-q) := Real.rpow_pos_of_pos (by norm_num) _
    have hd : 0 < 1-(2:ℝ)^(-q) := by linarith
    constructor
    · rw [div_lt_div_iff₀ h₃ (mul_pos hd h₃)]
      nlinarith [mul_pos (mul_pos h₂ h₃) hs0]
    · rw [div_lt_iff₀ (mul_pos hd h₃)]
      field_simp
      nlinarith [mul_lt_mul_of_pos_left hs h₂]
  · rintro ⟨hlo,hhi⟩
    let a := Real.log 2 / Real.log 3
    have ha : 0 < a := div_pos h₂ h₃
    have hα : 0 < α := ha.trans hlo
    let s := 1-a/α
    have hs : 0 < s := sub_pos.mpr ((div_lt_one hα).mpr hlo)
    have hs' : s < 1/4 := by
      dsimp only [s]
      have H : (3/4:ℝ)*α < a := by change α < 4/3*a at hhi; linarith
      linarith [(lt_div_iff₀ hα).mpr H]
    let q := -Real.log s / Real.log 2
    have he : (2:ℝ)^(-q) = s := by
      dsimp [q]
      rw [Real.rpow_def_of_pos (by norm_num)]
      convert Real.exp_log hs using 2
      field_simp
    have hq : 2 < q := by
      have hh := (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
        (show (2:ℝ)^(-q) < 2^(-(2:ℝ)) by rw [he,hquarter]; exact hs')
      linarith
    refine ⟨q,hq,?_⟩
    rw [he,show 1-s = a/α by dsimp [s]; ring]
    dsimp [a]
    field_simp

end

end Langlands.SyracuseMeasureBook
