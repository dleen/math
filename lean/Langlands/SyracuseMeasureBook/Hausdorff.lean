import Langlands.SyracuseMeasureBook.LocalDimension

/-! # A vanishing-dimensional cover of the full lower-dimension endpoint -/

namespace Langlands.SyracuseMeasureBook

open Filter Set Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

set_option maxHeartbeats 400000 in
/-- At the endpoint there are arbitrarily long compatible prefixes with
arbitrarily small relative excess. -/
theorem endpoint_low_excess {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15)
    {x : ℤ_[3]} (hx : x ∈ minEndpoint r) (k N : ℕ) :
    ∃ w : List ℕ, N ≤ w.length ∧ Positive w ∧ k*(wordClock w-w.length) ≤ w.length ∧
      wordCompat w.length w x := by
  by_contra hbad
  have hr0 : 0 < r := by linarith
  have hrs : r < 1 := by linarith
  obtain ⟨K,hK,hcut⟩ := thick_split_tail_bound
  let b : ℝ := 99/100
  let d : ℕ := 2*(k+1)
  have hd : d ≠ 0 := by dsimp [d]; omega
  let q := b^((d:ℝ)⁻¹)
  have hb : 0 < b := by norm_num [b]
  have hq : 0 < q := Real.rpow_pos_of_pos hb _
  have hq' : q < 1 := Real.rpow_lt_one hb.le (by norm_num [b]) (by positivity)
  have hpow : q^d = b := Real.rpow_inv_natCast_pow hb.le hd
  let B := fun i : ℕ × ℕ => (K*((19/20 : ℝ)/b)^i.1)*((1+i.2)*(r/b)^i.2)
  have hg := (summable_geometric_of_lt_one (by norm_num [b] : 0 ≤ (19/20:ℝ)/b) (by norm_num [b])).mul_left K
  have ht : r/b < 1 := (div_lt_one hb).mpr (by dsimp [b]; linarith)
  have hratio : 0 < r/b := div_pos hr0 hb
  have hv : Summable (fun v : ℕ => (1+v)*(r/b)^v) := by
    apply ((summable_geometric_of_lt_one hratio.le ht).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r/b) (by simpa only [Real.norm_eq_abs,abs_of_pos hratio] using ht))).congr
    intro v; ring
  have hB : Summable B := hg.mul_of_nonneg hv (fun i => by positivity) (fun i => by positivity)
  have hB0 i : 0 ≤ B i := by dsimp [B]; positivity
  have hsum0 : 0 ≤ ∑' i, B i := tsum_nonneg hB0
  have hceil : ∀ᶠ m : ℕ in atTop, cylMass r m x ≤ ((∑' i, B i)+1)*((1-r)*q)^m := by
    filter_upwards [eventually_ge_atTop (2*N)] with m hm
    have H := cylMass_le_majorant hr0 hrs m x (fun i => B i*((1-r)*q)^m) (hB.mul_right _)
    rw [tsum_mul_right] at H
    apply le_trans (H ?_) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    intro i
    obtain ⟨n,v⟩ := i
    by_cases hn : n ≤ m
    · by_cases ha : (terminalPeakWords (m-n) v x).Nonempty
      · obtain ⟨a,ha⟩ := ha
        obtain ⟨ht,hp,hc⟩ := mem_clockWords.mp (Finset.mem_filter.mp ha).1
        have hlarge : m ≤ d*(n+v) := by
          have H : ¬(N ≤ m-n ∧ k*v ≤ m-n) := by
            rintro ⟨hN,hv⟩
            exact hbad ⟨List.ofFn a,by simpa using hN,List.forall_mem_ofFn_iff.mpr hp,
              by simpa [wordClock,Fin.sum_ofFn,ht] using hv,by simpa using hc⟩
          dsimp [d]
          have he := Nat.sub_add_cancel hn
          rcases not_and_or.mp H with h | h <;> nlinarith
        have hbq : b^(n+v) ≤ q^m := by
          rw [← hpow, ← pow_mul]
          exact pow_le_pow_of_le_one hq.le hq'.le hlarge
        have bound := (div_le_iff₀ (pow_pos (sub_pos.mpr hrs) m)).mp (hcut hr hr' m x n v)
        apply bound.trans
        rw [mul_pow]
        have heq : K*(19/20 : ℝ)^n*(1+v)*r^v = B (n,v)*b^(n+v) := by
          dsimp [B]
          rw [pow_add,div_pow (19/20:ℝ) b,div_pow r b]
          field_simp
        rw [heq]
        nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbq (hB0 (n,v)))
          (pow_nonneg (sub_nonneg.mpr hrs.le) m)]
      · simp [cylMass_nv,hn,Finset.not_nonempty_iff_eq_empty.mp ha]
        exact mul_nonneg (hB0 _) (by positivity)
    · simp [cylMass_nv,hn]
      exact mul_nonneg (hB0 _) (by positivity)
  have H := dim_ge_of_eventual_ceiling hr0 hrs hx.1 (mul_pos (sub_pos.mpr hrs) hq) (by linarith) hceil
  rw [hx.2,endpointExponent,Real.log_mul (sub_pos.mpr hrs).ne' hq.ne',
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<3))] at H
  linarith [Real.log_neg hq hq']

private def codeCylinder {j : ℕ} (a : Fin j → ℕ) : Set ℤ_[3] :=
  {x | wordCompat j (List.ofFn a) x}

private theorem code_diam {j : ℕ} (a : Fin j → ℕ) :
    Metric.ediam (codeCylinder a) ≤ ENNReal.ofReal ((1/3:ℝ)^j) := by
  apply Metric.ediam_le
  intro x hx y hy
  have eqπ (u : ℤ_[3]) (hu : wordCompat j (List.ofFn a) u) : PadicInt.toZModPow j u =
      PadicInt.toZModPow j (applySyracuseSim (List.ofFn a) 0) := by
    have H := (wordCompat_iff_residue (List.ofFn a) u 0).mp (by simpa only [List.length_ofFn] using hu :
      wordCompat (List.ofFn a).length (List.ofFn a) u)
    exact (congrArg (fun n => PadicInt.toZModPow n u = PadicInt.toZModPow n (applySyracuseSim (List.ofFn a) 0))
      (List.length_ofFn (f := a))).mp H
  have hπ := (eqπ x hx).trans (eqπ y hy).symm
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm,one_div,inv_pow, ← zpow_natCast, ← zpow_neg]
  apply (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact hπ

private def lowExcess (k : ℕ) {j : ℕ} (a : Fin j → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ k*((∑ i, a i)-j) ≤ j

/-- Uniformly summable covering costs at every positive Hausdorff exponent.
A second geometric law counts placements of the excess at no entropy loss. -/
theorem thick_endpoint_dimH_zero {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15) :
    dimH (minEndpoint r) = 0 := by
  classical
  borelize ℤ_[3]
  apply le_antisymm _ bot_le
  apply dimH_le
  intro d hd
  by_contra! h
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (by simpa using h : 0 < d)
  let θ : ℝ := (1/3:ℝ)^(d:ℝ)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ' : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd0
  let b := (1-θ)/2
  have hb : 0 < b := by dsimp [b]; linarith
  have hb' : b < 1 := by dsimp [b]; linarith
  have hlim : Tendsto (fun k : ℕ => (1-b)*b^(1/(k:ℝ))) atTop (𝓝 (1-b)) := by
    simpa using ((tendsto_const_nhds (x := b)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (.inl hb.ne')).const_mul (1-b)
  obtain ⟨k,hk,hk0⟩ := ((hlim.eventually (lt_mem_nhds (show θ < 1-b by dsimp [b]; linarith))).and
    (eventually_gt_atTop 0)).exists
  let q := θ / ((1-b)*b^(1/(k:ℝ)))
  have hden : 0 < (1-b)*b^(1/(k:ℝ)) := mul_pos (sub_pos.mpr hb') (Real.rpow_pos_of_pos hb _)
  have hq : 0 < q := div_pos hθ hden
  have hq' : q < 1 := (div_lt_one hden).mpr hk
  have hweight {j : ℕ} (a : Fin j → ℕ) (ha : lowExcess k a) : θ^j ≤ q^j*tupleWeight b a := by
    let v := (∑ i, a i)-j
    have hkv : (k:ℝ)*(v:ℝ) ≤ j := by exact_mod_cast ha.2
    have hka : (0:ℝ) < k := by exact_mod_cast hk0
    have hv : (b^(1/(k:ℝ)))^j ≤ b^v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_natCast b]
      apply Real.rpow_le_rpow_of_exponent_ge hb hb'.le
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hka]; linarith
    rw [tupleWeight_formula,if_pos ha.1]
    calc
      _ = q^j*((1-b)^j*(b^(1/(k:ℝ)))^j) := by
        rw [← mul_pow, ← mul_pow, div_mul_cancel₀ _ hden.ne']
      _ ≤ _ := by gcongr
  let T := fun N : ℕ => fun z : (Σ j : ℕ, Fin (j+N) → ℕ) =>
    if lowExcess k z.2 then codeCylinder z.2 else ∅
  have diam (N : ℕ) (z : Σ j : ℕ, Fin (j+N) → ℕ) :
      Metric.ediam (T N z) ≤ ENNReal.ofReal ((1/3:ℝ)^(z.1+N)) := by
    dsimp only [T]
    split_ifs
    · exact code_diam _
    · simp
  have hμ := hausdorffMeasure_le_liminf_tsum (d:ℝ) (minEndpoint r)
    (l := atTop) (fun N : ℕ => ENNReal.ofReal ((1/3:ℝ)^N))
    (by simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num))) T
    (.of_forall fun N z => (diam N z).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (Nat.le_add_left ..)))) (by
      apply Eventually.of_forall
      intro N x hx
      obtain ⟨w,hw,hp,hv,hc⟩ := endpoint_low_excess hr hr' hx k N
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' hw
      let a := fun i : Fin (j+N) => w.get (i.cast hj.symm)
      have ha : List.ofFn a = w := by
        rw [← List.ofFn_get w]
        exact (List.ofFn_congr hj w.get).symm
      have he : lowExcess k a := by
        refine ⟨fun i => hp _ (List.get_mem _ _),?_⟩
        rw [← Fin.sum_ofFn,ha,← hj]; exact hv
      refine Set.mem_iUnion.mpr ⟨⟨j,a⟩,?_⟩
      change x ∈ ite _ (codeCylinder a) ∅
      rw [if_pos he]
      change wordCompat (j+N) (List.ofFn a) x
      rw [ha,← hj]; exact hc)
  have bound (N j : ℕ) (a : Fin (j+N) → ℕ) : Metric.ediam (T N ⟨j,a⟩) ^ (d:ℝ) ≤
      ENNReal.ofReal (q^(j+N)*tupleWeight b a) := by
    by_cases ha : lowExcess k a
    · apply (ENNReal.rpow_le_rpow (diam N ⟨j,a⟩) hd0.le).trans
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd0.le]
      apply ENNReal.ofReal_le_ofReal
      apply le_trans _ (hweight a ha)
      rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
    · simp [T,ha,ENNReal.zero_rpow_of_pos hd0]
  let S := ∑' j : ℕ, q^j
  have hqsum := summable_geometric_of_lt_one hq.le hq'
  have total (N : ℕ) : (∑' z, Metric.ediam (T N z) ^ (d:ℝ)) ≤ ENNReal.ofReal S := by
    rw [ENNReal.tsum_sigma']
    have HS : ENNReal.ofReal S = ∑' j : ℕ, ENNReal.ofReal (q^j) :=
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hqsum
    rw [HS]
    apply ENNReal.tsum_le_tsum
    intro j
    apply (ENNReal.tsum_le_tsum (bound N j)).trans
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (pow_nonneg hq.le _) (tupleWeight_nonneg hb hb' a))
      ((tupleWeight_sum hb hb' _).summable.mul_left _),tsum_mul_left,(tupleWeight_sum hb hb' _).tsum_eq,mul_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq.le hq'.le (Nat.le_add_right ..))
  rw [hd] at hμ
  exact (lt_of_le_of_lt (hμ.trans (liminf_le_of_frequently_le (Eventually.of_forall total).frequently))
    ENNReal.ofReal_lt_top).false

end Langlands.SyracuseMeasureBook
