import Langlands.SyracuseMeasureBook.Peak
import Langlands.SyracuseMeasureBook.Orbit
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Positive normalized limsup

Peeling one of finitely many possible outer gaps preserves arbitrarily long
codings. A gap above one spends excess. A gap of one spends a digit of the
first cylinder separating the root from the fixed point.
-/

namespace Langlands.SyracuseMeasureBook

open Filter Topology

private def LongCodes (v : ℕ) (x : ℤ_[3]) : Prop :=
  ∀ N : ℕ, ∃ w : List ℕ, N ≤ w.length ∧ Positive w ∧ wordClock w ≤ w.length+v ∧
    wordCompat w.length w x

def fixedPointOrbit : Set ℤ_[3] :=
  {x | ∃ w : List ℕ, Positive w ∧ x = applySyracuseSim w (-1)}

theorem fixedPointOrbit_countable : fixedPointOrbit.Countable := by
  apply (Set.countable_range (fun w : List ℕ => applySyracuseSim w (-1))).mono
  rintro x ⟨w,_,hw⟩
  exact ⟨w,hw.symm⟩

private lemma peel_long {v : ℕ} {x : ℤ_[3]} (h : LongCodes v x) :
    ∃ (e : Fin (v+2)) (y : ℤ_[3]), 0 < e.val ∧ x = phi e y ∧ LongCodes (v-(e.val-1)) y := by
  let P := fun (e : Fin (v+2)) (N : ℕ) => 0 < e.val ∧ ∃ w : List ℕ,
    N ≤ w.length ∧ Positive w ∧ wordClock w ≤ w.length + (v-(e.val-1)) ∧
    ∃ z : ℤ_[3], x = phi e (applySyracuseSim w z)
  have H (N : ℕ) : ∃ e, P e N := by
    obtain ⟨w,hw,hp,hv,hx⟩ := h (N+1)
    cases w with
    | nil => simp at hw
    | cons e w =>
      obtain ⟨z,hz⟩ := (wordCompat_iff_exists _ _).mp hx
      have he := hp e (by simp)
      have htail : Positive w := fun a ha => hp a (.tail _ ha)
      have hlen := length_le_wordClock htail
      simp only [List.length_cons] at hw hv
      change e + wordClock w ≤ _ at hv
      exact ⟨⟨e, by omega⟩,he,w,by omega,htail,by dsimp; omega,z,hz⟩
  obtain ⟨e,hfreq⟩ := (frequently_exists (l := (atTop : Filter ℕ))).mp (Eventually.of_forall H).frequently
  obtain ⟨_,he,w,_,_,_,z,hz⟩ := hfreq.exists
  let y := applySyracuseSim w z
  refine ⟨e,y,he,hz,fun N => ?_⟩
  obtain ⟨M,hM,_,u,hu,hpu,hvu,z',hz'⟩ := frequently_atTop.mp hfreq N
  refine ⟨u,hM.trans hu,hpu,hvu,(wordCompat_iff_exists _ _).mpr ⟨z',?_⟩⟩
  exact sim_injective [e.val] (hz.symm.trans hz')

private lemma orbit_of_long (v : ℕ) (x : ℤ_[3]) (h : LongCodes v x) : x ∈ fixedPointOrbit := by
  induction v using Nat.strong_induction_on generalizing x with
  | ind v ih =>
    by_cases hx : x = -1
    · exact ⟨[],by simp [Positive],hx⟩
    have H : ¬ ∀ k : ℕ, wordCompat k (List.replicate k 1) x := by
      intro H
      apply hx
      apply PadicInt.ext_of_toZModPow.mp
      intro k
      have hc : wordCompat (List.replicate k 1).length (List.replicate k 1) x := by simpa using H k
      have he := (wordCompat_iff_residue _ _ (-1)).mp hc
      rw [ones_fix] at he
      exact (congrArg (fun n => PadicInt.toZModPow n x = PadicInt.toZModPow n (-1))
        (List.length_replicate (a := (1:ℕ)) (n := k))).mp he
    obtain ⟨k,hk⟩ := not_forall.mp H
    clear hx H
    induction k generalizing x with
    | zero => exact (hk (by simp [wordCompat]; exact Subsingleton.elim _ _)).elim
    | succ k ik =>
      obtain ⟨e,y,he,hxy,hy⟩ := peel_long h
      suffices y ∈ fixedPointOrbit by
        obtain ⟨w,hp,hw⟩ := this
        exact ⟨e.val::w,by simpa [Positive,he] using hp,hxy.trans (congrArg (phi e) hw)⟩
      by_cases h₁ : e.val = 1
      · have hy' : LongCodes v y := by simpa [h₁] using hy
        apply ik y hy'
        intro hc
        apply hk
        have hl : wordCompat (List.replicate k 1).length (List.replicate k 1) y := by simpa using hc
        obtain ⟨z,hz⟩ := (wordCompat_iff_exists _ _).mp hl
        have heq : x = applySyracuseSim (List.replicate (k+1) 1) z := by
          simpa [List.replicate_succ,applySyracuseSim,h₁,hz] using hxy
        simpa using ((wordCompat_iff_exists _ _).mpr ⟨z,heq⟩)
      · exact ih _ (by have := e.isLt; omega) y hy

private theorem no_cut_eventually {x : ℤ_[3]} (hx : x ∉ fixedPointOrbit) (r : ℝ) (n v : ℕ) :
    ∀ᶠ m : ℕ in atTop, cylMass_nv r m x n v = 0 := by
  have h : ¬ LongCodes v x := fun hc => hx (orbit_of_long v x hc)
  unfold LongCodes at h
  obtain ⟨N,hN⟩ := not_forall.mp h
  filter_upwards [eventually_ge_atTop (N+n)] with m hm
  have he : terminalPeakWords (m-n) v x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ht,hp,hc⟩ := mem_clockWords.mp (Finset.mem_filter.mp ha).1
    exact hN ⟨List.ofFn a,by simp; omega,List.forall_mem_ofFn_iff.mpr hp,
      by simp [wordClock,Fin.sum_ofFn,ht],by simpa using hc⟩
  simp [cylMass_nv,show n ≤ m by omega,he]

set_option maxHeartbeats 400000 in
theorem thick_limsup_pos_iff_orbit {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15) (x : ℤ_[3]) :
    0 < limsup (fun m : ℕ => cylMass r m x / (1-r)^m) atTop ↔ x ∈ fixedPointOrbit := by
  have hr0 : 0 < r := by linarith
  have hrs : r < 1 := by linarith
  have hs : 0 < 1-r := sub_pos.mpr hrs
  constructor
  · contrapose!
    intro hx
    obtain ⟨K,hK,hcut⟩ := thick_split_tail_bound
    let F := fun m (i : ℕ × ℕ) => cylMass_nv r m x i.1 i.2 / (1-r)^m
    let B := fun i : ℕ × ℕ => (K*(19/20 : ℝ)^i.1)*((1+i.2)*r^i.2)
    have hgeom := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (19/20 : ℝ)) (by norm_num)).mul_left K
    have hv : Summable (fun v : ℕ => (1+v)*r^v) := by
      apply ((summable_geometric_of_lt_one hr0.le hrs).add
        (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by simpa [abs_of_pos hr0]))).congr
      intro v; ring
    have hB : Summable B := hgeom.mul_of_nonneg hv (fun n => by positivity) (fun v => by positivity)
    have hF m i : F m i ≤ B i := by simpa [F,B,mul_assoc] using hcut hr hr' m x i.1 i.2
    have hnon m i : 0 ≤ F m i := by
      dsimp [F,cylMass_nv]
      split
      · apply div_nonneg _ (pow_nonneg hs.le _)
        apply Finset.sum_nonneg
        intro a _
        apply mul_nonneg (tupleWeight_nonneg hr0 hrs _)
        apply tsum_nonneg
        intro b; split_ifs <;> first | exact tupleWeight_nonneg hr0 hrs _ | rfl
      · positivity
    have ht : Tendsto (fun m => ∑' i, F m i) atTop (𝓝 0) := by
      simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ))
        hB (fun i => tendsto_const_nhds.congr' ((no_cut_eventually hx r i.1 i.2).mono
          (fun m hm => by simp [F,hm]))) (.of_forall fun m i => by simpa [abs_of_nonneg (hnon m i)] using hF m i)
    have H m : cylMass r m x / (1-r)^m ≤ ∑' i, F m i := by
      rw [div_le_iff₀ (pow_pos hs _), ← tsum_mul_right]
      refine cylMass_le_majorant hr0 hrs _ _ _ ((Summable.of_nonneg_of_le (hnon m) (hF m) hB).mul_right _) ?_
      intro i
      simp [F,hs.ne']
    have ht' := squeeze_zero (fun m => div_nonneg (cylMass_mem_Icc hr0 hrs m x).1 (pow_nonneg hs.le _)) H ht
    exact ht'.limsup_eq.le
  · rintro ⟨w,hp,rfl⟩
    obtain ⟨C,_,hC⟩ := cylMass_max_asymp
    have hb := (show ∀ m : ℕ, cylMass r m (applySyracuseSim w (-1)) / (1-r)^m ≤ C from
      fun m => (div_le_iff₀ (pow_pos hs _)).mpr ((hC hr hr' m).2 _))
    apply lt_of_lt_of_le (pow_pos hr0 (wordClock w-w.length))
    apply le_limsup_of_frequently_le _ ⟨C,show ∀ᶠ m : ℕ in atTop, _ from Eventually.of_forall hb⟩
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop w.length] with m hm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (le_div_iff₀ (pow_pos hs _)).mpr (by simpa [mul_comm] using orbit_cylMass_lower hr0 hrs hp n)

end Langlands.SyracuseMeasureBook
