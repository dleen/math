import Langlands.SyracuseMeasureBook.Cylinders

/-!
# The numerator at a peak and after a peak

At the final clock, multiply every prefix height by the common denominator.
Inside a run of ones the term `3^length` pays the entire numerator increment.
Only a larger gap charges a new copy of the maximal height.
-/

namespace Langlands.SyracuseMeasureBook

/-- Maximum of the cleared prefix heights, including the empty prefix. -/
def peakHeight : List ℕ → ℕ
  | [] => 1
  | a :: u => max (2 ^ wordClock (a :: u)) (3 * peakHeight u)

private lemma peak_ge_end (w : List ℕ) : 3^w.length ≤ peakHeight w := by
  induction w with
  | nil => decide
  | cons e u ih =>
    exact (show 3^((e::u).length) ≤ 3*peakHeight u by simpa [pow_succ'] using Nat.mul_le_mul_left 3 ih).trans
      (le_max_right _ _)

theorem peakHeight_snoc (w : List ℕ) (e : ℕ) :
    peakHeight (w ++ [e]) = max (2^e * peakHeight w) (3^(w.length+1)) := by
  induction w with
  | nil => simp [peakHeight, wordClock]
  | cons a u ih =>
    change max (2^wordClock (a::(u++[e]))) (3*peakHeight (u++[e])) = _
    rw [ih]
    simp only [peakHeight, wordClock, List.sum_cons, List.sum_append, List.sum_nil, add_zero,
      List.length_cons, pow_add, pow_one, mul_max_of_nonneg _ _ (Nat.zero_le _), ← max_assoc]
    simp [max_comm, mul_comm, mul_left_comm]

/-- An attaining cut, including a peak at either endpoint. -/
theorem exists_peak_split (w : List ℕ) :
    ∃ u v, w = u ++ v ∧ peakHeight u = 3^u.length ∧ peakHeight v = 2^wordClock v ∧
      peakHeight w = 3^u.length * 2^wordClock v := by
  induction w with
  | nil => exact ⟨[],[],by simp [peakHeight,wordClock]⟩
  | cons e w ih =>
    by_cases h : 3*peakHeight w ≤ 2^wordClock (e::w)
    · exact ⟨[],e::w,by simp [peakHeight, wordClock] at h ⊢; omega⟩
    · obtain ⟨u,v,rfl,hu,hv,hm⟩ := ih
      have hle : 2^wordClock (e::(u++v)) ≤ 3*peakHeight (u++v) := by omega
      have hc : 2^wordClock (e::u) ≤ 3*peakHeight u := by
        apply Nat.le_of_mul_le_mul_right (c := 2^wordClock v) _ (by positivity)
        simpa [wordClock,pow_add,hm,hu,mul_assoc] using hle
      refine ⟨e::u,v,rfl,?_,hv,?_⟩
      · change max _ _ = _
        rw [max_eq_right hc,hu,List.length_cons,pow_succ']
      · change max _ _ = _
        rw [max_eq_right hle, hm, List.length_cons, pow_succ', mul_assoc]

/-- Two simultaneous integer bounds. The excess controls the numerator at a
maximum, while length controls it after a maximum. -/
theorem wordNum_peak_bounds {w : List ℕ} (hp : Positive w) :
    wordNum w ≤ (wordClock w-w.length)*peakHeight w + 3^w.length ∧
    3*wordNum w ≤ w.length*peakHeight w := by
  induction w using List.reverseRecOn with
  | nil => simp [wordNum, wordClock]
  | append_singleton w e ih =>
    have hpre : Positive w := fun a ha => hp _ (List.mem_append_left _ ha)
    have he : 0 < e := hp e (by simp)
    have hs : w.length ≤ w.sum := length_le_wordClock hpre
    obtain ⟨h₁,h₂⟩ := ih hpre
    let M := peakHeight (w++[e])
    have hprev : 2^e*peakHeight w ≤ M := by rw [show M = _ from peakHeight_snoc w e]; exact le_max_left _ _
    have hend : 3^(w.length+1) ≤ M := by rw [show M = _ from peakHeight_snoc w e]; exact le_max_right _ _
    have hgap : 2^e*3^w.length ≤ M :=
      (Nat.mul_le_mul_left _ (peak_ge_end w)).trans hprev
    have hnum : wordNum (w++[e]) = 2^e*wordNum w + 3^w.length := by simp [wordNum_append,wordClock,wordNum]
    rw [hnum]
    change _ ≤ _ * M + _ ∧ _ ≤ _ * M
    simp only [List.length_append, List.length_singleton, wordClock, List.sum_append, List.sum_singleton]
    have hex : w.sum+e-(w.length+1) = (w.sum-w.length)+(e-1) := by omega
    rw [hex, add_mul, add_mul, one_mul]
    constructor
    · have hA := Nat.mul_le_mul_left (2^e) h₁
      have hB := Nat.mul_le_mul_left (w.sum-w.length) hprev
      change wordNum w ≤ (w.sum-w.length)*peakHeight w + 3^w.length at h₁
      by_cases h : e = 1
      · subst e; simp only [Nat.sub_self,zero_mul,add_zero,pow_succ] at *
        nlinarith
      · have hC := Nat.mul_le_mul_right M (show 1 ≤ e-1 by omega)
        simp only [one_mul] at hC
        simp only [wordClock] at hA
        nlinarith [pow_succ 3 w.length, Nat.zero_le (3^w.length)]
    · have hA := Nat.mul_le_mul_left (2^e) h₂
      have hB := Nat.mul_le_mul_left w.length hprev
      nlinarith [pow_succ 3 w.length]


/-- Fixed-clock prefixes at their terminal peak and suffixes at their initial peak. -/
noncomputable def terminalPeakWords (j v : ℕ) (x : ℤ_[3]) : Finset (Fin j → ℕ) :=
  (clockWords j (j+v) x).filter fun a => peakHeight (List.ofFn a) = 3^j

noncomputable def initialPeakWords (n t : ℕ) (x : ℤ_[3]) : Finset (Fin n → ℕ) :=
  (clockWords n t x).filter fun a => peakHeight (List.ofFn a) = 2^t

theorem terminalPeakWords_card_le (j v : ℕ) (x : ℤ_[3]) :
    (terminalPeakWords j v x).card ≤ v+2 := by
  have H := clockWords_card_le_of_num_le (A := terminalPeakWords j v x) (B := (v+1)*3^j)
    (Finset.filter_subset _ (clockWords j (j+v) x))
  have hB : ∀ a ∈ terminalPeakWords j v x, wordNum (List.ofFn a) ≤ (v+1)*3^j := by
    intro a ha
    obtain ⟨hc,hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨ht,hpos,_⟩ := mem_clockWords.mp hc
    simpa [wordClock, Fin.sum_ofFn, ht, hp, add_mul] using
      (wordNum_peak_bounds (List.forall_mem_ofFn_iff.mpr hpos)).1
  simpa using H hB

theorem initialPeakWords_card_le (n t : ℕ) (x : ℤ_[3]) :
    (initialPeakWords n t x).card ≤ n*2^t / 3^n + 1 := by
  apply clockWords_card_le_of_num_le (Finset.filter_subset _ (clockWords n t x))
  intro a ha
  obtain ⟨hc,hp⟩ := Finset.mem_filter.mp ha
  have h := (wordNum_peak_bounds (List.forall_mem_ofFn_iff.mpr (mem_clockWords.mp hc).2.1)).2
  rw [hp,List.length_ofFn] at h
  omega

private lemma initial_clock_ge {n t : ℕ} {x : ℤ_[3]} (h : (initialPeakWords n t x).Nonempty) :
    3*n ≤ 2*t := by
  obtain ⟨a,ha⟩ := h
  have H := peak_ge_end (List.ofFn a)
  rw [(Finset.mem_filter.mp ha).2,List.length_ofFn] at H
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(3*n) = 8^n := by rw [pow_mul]; norm_num
    _ ≤ 9^n := Nat.pow_le_pow_left (by decide) _
    _ = (3^n)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2^t)^2 := Nat.pow_le_pow_left H _
    _ = 2^(2*t) := by rw [← pow_mul, mul_comm]

/-- Up to clock `6n`, every fixed clock already has a uniform exponential margin.
The coefficient accounts for the two ends of the progression of numerators. -/
theorem initialPeakWords_weight_le {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15)
    (n t : ℕ) (ht : t ≤ 6*n) (x : ℤ_[3]) :
    ((initialPeakWords n t x).card : ℝ)*r^(t-n) ≤ (1+n)*(93/100 : ℝ)^n := by
  by_cases h : (initialPeakWords n t x).Nonempty
  · have hmin := initial_clock_ge h
    have hnt : n ≤ t := by omega
    have hr0 : 0 < r := by linarith
    have hr1 : r ≤ 1 := by linarith
    have hA : r^(t-n) ≤ (93/100 : ℝ)^n := by
      have hs : (r^(t-n))^2 ≤ ((93/100 : ℝ)^n)^2 := by
        calc
          _ = r^((t-n)*2) := (pow_mul ..).symm
          _ ≤ r^n := pow_le_pow_of_le_one hr0.le hr1 (by omega)
          _ ≤ ((93/100 : ℝ)^2)^n := pow_le_pow_left₀ hr0.le (by linarith) _
          _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      nlinarith [pow_nonneg hr0.le (t-n), pow_nonneg (by norm_num : (0 : ℝ) ≤ 93/100) n]
    have hB : (2:ℝ)^t / 3^n * r^(t-n) ≤ (93/100 : ℝ)^n := by
      have hE : (2*r)^(t-n) ≤ (2*r)^(5*n) := pow_le_pow_right₀ (by linarith) (by omega)
      calc
        _ = (2/3 : ℝ)^n * (2*r)^(t-n) := by
          have hpow : (2 : ℝ)^t = 2^n*2^(t-n) := by rw [← pow_add, Nat.add_sub_of_le hnt]
          rw [div_pow, mul_pow, hpow]; ring
        _ ≤ (2/3 : ℝ)^n * (2*(8/15 : ℝ))^(5*n) := by
          gcongr
          exact hE.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
        _ = ((2/3 : ℝ)*(2*(8/15 : ℝ))^5)^n := by rw [pow_mul, ← mul_pow]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hc : ((initialPeakWords n t x).card : ℝ) ≤ (n:ℝ)*(2:ℝ)^t/3^n+1 := by
      calc
        _ ≤ ((n*2^t/3^n+1 : ℕ) : ℝ) := by exact_mod_cast initialPeakWords_card_le n t x
        _ ≤ _ := by push_cast; gcongr; exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := n*2^t) (n := 3^n))
    rw [mul_div_assoc] at hc
    nlinarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hr0.le (t-n)), hA,
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]; positivity

/-- Sum over all clocks of the initial-peak words after dividing out the split probability. -/
noncomputable def initialPeakMass (r : ℝ) (n : ℕ) (x : ℤ_[3]) : ℝ :=
  ∑' t, ((initialPeakWords n t x).card : ℝ)*r^(t-n)

private theorem long_clock_majorant {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15)
    {n t : ℕ} (ht : 6*n ≤ t) :
    r^(t-n) ≤ (93/100 : ℝ)^n * ((1-5/6 : ℝ)^n*(5/6 : ℝ)^(t-n)) := by
  have he : 5*n ≤ t-n := by omega
  have hratio : (r / (5/6))^(t-n) ≤ ((16/25 : ℝ)^5)^n := by
    rw [← pow_mul]
    calc
      _ ≤ (r / (5/6))^(5*n) := pow_le_pow_of_le_one (by linarith) (by linarith) he
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ = (r / (5/6))^(t-n) * (5/6 : ℝ)^(t-n) := by rw [← mul_pow]; norm_num
    _ ≤ ((16/25 : ℝ)^5)^n * (5/6 : ℝ)^(t-n) := by gcongr
    _ ≤ ((93/100 : ℝ)*(1-5/6))^n * (5/6 : ℝ)^(t-n) := by gcongr; norm_num
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem initialPeakMass_poly {r : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 8/15) (n : ℕ) (x : ℤ_[3]) :
    initialPeakMass r n x ≤ (((6*n+1 : ℕ) : ℝ)*(1+n)+1)*(93/100 : ℝ)^n := by
  let A := (93/100 : ℝ)^n
  let F := fun t : ℕ => if t ∈ Finset.range (6*n+1) then (1+n)*A else 0
  let G := fun t : ℕ => A * ((countClock n t x : ℝ)*(1-5/6 : ℝ)^n*(5/6 : ℝ)^(t-n))
  have hF : HasSum F (((6*n+1 : ℕ) : ℝ)*((1+n)*A)) := by
    have hsum : (∑ t ∈ Finset.range (6*n+1), F t) = (((6*n+1 : ℕ) : ℝ)*((1+n)*A)) := by
      calc
        _ = ∑ _ ∈ Finset.range (6*n+1), (1+n)*A := Finset.sum_congr rfl fun t ht => if_pos ht
        _ = _ := by simp
    rw [← hsum]
    exact (hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := Finset.range (6*n+1)) (f := F)
      (fun t ht => if_neg ht))
  have hG : HasSum G (A*cylMass (5/6) n x) :=
    (cylMass_summable (by norm_num) (by norm_num) n x).hasSum.mul_left A
  have hn : 0 ≤ r := by linarith
  have h t : ((initialPeakWords n t x).card : ℝ)*r^(t-n) ≤ F t + G t := by
    by_cases ht : t ≤ 6*n
    · have hG0 : 0 ≤ G t := by dsimp [G,A]; positivity
      simpa [F, ht, A] using
        (initialPeakWords_weight_le hr hr' n t ht x).trans (le_add_of_nonneg_right hG0)
    · have hC : ((initialPeakWords n t x).card : ℝ) ≤ countClock n t x := by
        exact_mod_cast Finset.card_filter_le (clockWords n t x) _
      simp only [F, Finset.mem_range, Nat.lt_succ_iff, if_neg ht, zero_add]
      have H := mul_le_mul hC (long_clock_majorant hr hr' (by omega : 6*n ≤ t)) (pow_nonneg hn _)
        (Nat.cast_nonneg _)
      dsimp [G,A]
      linarith only [H]
  have hsum := Summable.of_nonneg_of_le (fun t => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _)) h
    (hF.add hG).summable
  have htot := hsum.tsum_le_tsum h (hF.add hG).summable
  rw [(hF.add hG).tsum_eq] at htot
  have hmass := (cylMass_mem_Icc (by norm_num : (0 : ℝ) < 5/6) (by norm_num) n x).2
  change _ ≤ _*A
  unfold initialPeakMass
  nlinarith only [htot, mul_le_mul_of_nonneg_left hmass (by dsimp [A]; positivity : 0 ≤ A)]

/-- An explicit exponential rate for the total compatible suffix mass at any root. -/
theorem initialPeakMass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1/2 ≤ r → r ≤ 8/15 → ∀ n x,
      initialPeakMass r n x ≤ C*(19/20 : ℝ)^n := by
  let q : ℝ := 93/95
  let P := fun n : ℕ => (6*(n:ℝ)^2+7*n+2)*q^n
  have hs (d : ℕ) := summable_pow_mul_geometric_of_norm_lt_one d (r := q) (by norm_num [q])
  have hP : Summable P := by
    apply (((hs 2).mul_left 6).add (((hs 1).mul_left 7).add ((hs 0).mul_left 2))).congr
    intro n
    dsimp [P]; ring
  refine ⟨(∑' n, P n)+1, ?_, fun r hr hr' n x => ?_⟩
  · have H : 0 ≤ ∑' n, P n := tsum_nonneg (g := P) (fun n => by dsimp [P,q]; positivity)
    linarith
  · have H := hP.le_tsum n (fun i _ => by dsimp [P,q]; positivity)
    have hq : (93/100 : ℝ)^n = q^n*(19/20 : ℝ)^n := by rw [← mul_pow]; norm_num [q]
    apply (initialPeakMass_poly hr hr' n x).trans
    rw [hq]
    push_cast
    calc
      _ = P n * (19/20 : ℝ)^n := by dsimp [P]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)


private theorem flat_prob {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) (y : ℤ_[3]) :
    wordProb r n (fun b =>
      wordCompat n (List.ofFn b) y ∧ peakHeight (List.ofFn b) = 2^wordClock (List.ofFn b)) =
      (1-r)^n*initialPeakMass r n y := by
  classical
  rw [wordProb_by_clock hr hr', initialPeakMass, ← tsum_mul_left]
  apply tsum_congr
  intro t
  rw [mul_left_comm ((1-r)^n), ← mul_assoc]
  apply congrArg (fun S : Finset (Fin n → ℕ) => (S.card : ℝ)*(1-r)^n*r^(t-n))
  ·
    ext b
    simp only [initialPeakWords, Finset.mem_filter, mem_clockWords, Finset.Nat.mem_antidiagonalTuple,
      wordClock, Fin.sum_ofFn]
    grind

theorem sim_injective (u : List ℕ) : Function.Injective (applySyracuseSim u) := by
  intro x y h
  have he := congrArg ((2:ℤ_[3])^wordClock u * ·) h
  simpa only [applySyracuseSim_spec, add_right_inj, mul_right_inj' (pow_ne_zero _ (by norm_num : (3:ℤ_[3]) ≠ 0))] using he

theorem wordCompat_append_at (u v : List ℕ) (y : ℤ_[3]) :
    wordCompat (u.length+v.length) (u++v) (applySyracuseSim u y) ↔ wordCompat v.length v y := by
  rw [← List.length_append, wordCompat_iff_exists, wordCompat_iff_exists]
  apply exists_congr
  intro z
  change applySyracuseSim u y = List.foldr phi z (u++v) ↔ _
  rw [List.foldr_append]
  exact (sim_injective u).eq_iff

/-- Joint contribution of words whose prefix ends at a peak at depth `j`
with excess `v`, and whose remaining `n` gaps never rise above that peak. -/
noncomputable def cylMass_nv (r : ℝ) (m : ℕ) (x : ℤ_[3]) (n v : ℕ) : ℝ :=
  if n ≤ m then
    ∑ a ∈ terminalPeakWords (m-n) v x, tupleWeight r a *
      wordProb r n (fun b => wordCompat m (List.ofFn a ++ List.ofFn b) x ∧
        peakHeight (List.ofFn b) = 2^wordClock (List.ofFn b))
  else 0

theorem thick_split_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 1/2 ≤ r → r ≤ 8/15 → ∀ m x n v,
    cylMass_nv r m x n v / (1-r)^m ≤ C*(19/20 : ℝ)^n*(1+v)*r^v := by
  obtain ⟨K,hK,hbound⟩ := initialPeakMass_bound
  refine ⟨2*K,by positivity,?_⟩
  intro r hr hr' m x n v
  have hr0 : 0 < r := by linarith
  have hrs : r < 1 := by linarith
  rw [div_le_iff₀ (pow_pos (sub_pos.mpr hrs) _)]
  by_cases hnm : n ≤ m
  · let j := m-n
    have hjn : j+n=m := Nat.sub_add_cancel hnm
    let A := terminalPeakWords j v x
    let B := (1-r)^m * r^v * (K*(19/20 : ℝ)^n)
    have hterm (a : Fin j → ℕ) (ha : a ∈ A) :
        tupleWeight r a * wordProb r n (fun b => wordCompat m (List.ofFn a ++ List.ofFn b) x ∧
        peakHeight (List.ofFn b) = 2^wordClock (List.ofFn b)) ≤ B := by
      obtain ⟨ht,hpos,hx⟩ := mem_clockWords.mp (Finset.mem_filter.mp ha).1
      have hx' : wordCompat (List.ofFn a).length (List.ofFn a) x := by simpa only [List.length_ofFn] using hx
      obtain ⟨y,hy⟩ := (wordCompat_iff_exists _ _).mp hx'
      have he (b : Fin n → ℕ) : wordCompat m (List.ofFn a ++ List.ofFn b) x ↔
          wordCompat n (List.ofFn b) y := by
        simpa only [List.length_ofFn, hjn, ← hy] using wordCompat_append_at (List.ofFn a) (List.ofFn b) y
      simp_rw [he]
      rw [flat_prob hr0 hrs,tupleWeight_formula,if_pos hpos,ht,Nat.add_sub_cancel_left]
      dsimp [B]
      rw [← hjn,pow_add]
      calc
        _ = (1-r)^j*(1-r)^n*r^v*initialPeakMass r n y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbound r hr hr' n y) (by positivity)
    have hsum := Finset.sum_le_sum hterm
    have hcard : (A.card : ℝ) ≤ v+2 := by exact_mod_cast terminalPeakWords_card_le j v x
    have hB : 0 ≤ B := by dsimp [B]; positivity
    rw [cylMass_nv, if_pos hnm]
    calc
      _ ≤ (A.card : ℝ)*B := by simpa using hsum
      _ ≤ (2*(1+v))*B := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) v]) hB
      _ = _ := by dsimp [B]; ring
  · rw [cylMass_nv, if_neg hnm]; positivity


private def atCut (m : ℕ) (x : ℤ_[3]) (i : ℕ × ℕ) (a : Fin m → ℕ) : Prop :=
  let w := List.ofFn a
  let j := m-i.1
  let u := w.take j
  let v := w.drop j
  i.1 ≤ m ∧ Positive u ∧ wordClock u = j+i.2 ∧ peakHeight u = 3^j ∧
    wordCompat j u x ∧ wordCompat m w x ∧ peakHeight v = 2^wordClock v

private theorem atCut_covers (m : ℕ) (x : ℤ_[3]) (a : Fin m → ℕ)
    (hpos : ∀ i, 0 < a i) (hx : wordCompat m (List.ofFn a) x) : ∃ i, atCut m x i a := by
  obtain ⟨u,v,hw,h₁,h₂,_⟩ := exists_peak_split (List.ofFn a)
  have hl : m = u.length + v.length := by simpa using congrArg List.length hw
  have hp : Positive u := by
    have hh : Positive (u++v) := hw ▸ List.forall_mem_ofFn_iff.mpr hpos
    exact fun e he => hh e (List.mem_append_left _ he)
  have hx' := hx
  rw [hw, ← List.length_ofFn (f := a), hw, wordCompat_iff_exists] at hx'
  obtain ⟨y,hy⟩ := hx'
  have hc : wordCompat u.length u x := by
    rw [wordCompat_iff_exists]
    exact ⟨applySyracuseSim v y, by simpa [applySyracuseSim,List.foldr_append] using hy⟩
  refine ⟨(v.length,wordClock u-u.length),?_⟩
  simp only [atCut, hw, show m-v.length=u.length by omega, List.take_left, List.drop_left]
  exact ⟨by omega,hp,(Nat.add_sub_of_le (length_le_wordClock hp)).symm,h₁,hc,hw ▸ hx,h₂⟩

private theorem atCut_prob {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (m : ℕ) (x : ℤ_[3]) (i : ℕ × ℕ) :
    wordProb r m (atCut m x i) = cylMass_nv r m x i.1 i.2 := by
  classical
  obtain ⟨n,v⟩ := i
  by_cases hnm : n ≤ m
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hnm
    rw [wordProb_append hr hr' j n, cylMass_nv, if_pos (by omega), Nat.add_sub_cancel]
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro a
    let Q := fun b : Fin n → ℕ => wordCompat (j+n) (List.ofFn a ++ List.ofFn b) x ∧
        peakHeight (List.ofFn b) = 2^wordClock (List.ofFn b)
    have H (b : Fin n → ℕ) : atCut (j+n) x (n,v) (Fin.append a b) ↔ a ∈ terminalPeakWords j v x ∧ Q b := by
      simp only [atCut, Nat.add_sub_cancel, List.ofFn_fin_append, terminalPeakWords, Finset.mem_filter,
        mem_clockWords, Q, Nat.le_add_left, true_and]
      have hl : (List.ofFn a ++ List.ofFn b).take j = List.ofFn a := by
        simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn a) (l₂ := List.ofFn b)
      have hr : (List.ofFn a ++ List.ofFn b).drop j = List.ofFn b := by
        simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn a) (l₂ := List.ofFn b)
      rw [hl,hr]
      simp only [Positive, List.forall_mem_ofFn_iff, wordClock, Fin.sum_ofFn]
      tauto
    by_cases h : a ∈ terminalPeakWords j v x
    · rw [Set.indicator_of_mem h]
      congr 1
      unfold wordProb
      apply tsum_congr
      intro b
      simp only [H, h, true_and, Q]
    · rw [Set.indicator_of_notMem h]
      simp [wordProb, H, h]
  · simp [wordProb, atCut, hnm, cylMass_nv]

/-- A summable majorant on the cut events bounds the entire cylinder. -/
theorem cylMass_le_majorant {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (m : ℕ) (x : ℤ_[3]) (B : ℕ × ℕ → ℝ) (hB : Summable B)
    (h : ∀ i : ℕ × ℕ, cylMass_nv r m x i.1 i.2 ≤ B i) : cylMass r m x ≤ ∑' i, B i := by
  classical
  let F := fun i a => if atCut m x i a then tupleWeight r a else 0
  have hn i a : 0 ≤ F i a := by dsimp [F]; split <;> first | exact tupleWeight_nonneg hr hr' _ | rfl
  have he i : (∑' a, F i a) ≤ B i := (atCut_prob hr hr' m x i).le.trans (h i)
  have hs : Summable (Function.uncurry F) := (summable_prod_of_nonneg (fun z => hn z.1 z.2)).mpr
    ⟨fun i => wordProb_summable hr hr' (atCut m x i), Summable.of_nonneg_of_le
      (fun i => tsum_nonneg (hn i)) he hB⟩
  calc
    _ ≤ ∑' a, ∑' i, F i a := by
      rw [cylMass_eq_wordProb hr hr']
      apply (wordProb_summable hr hr' _).tsum_le_tsum _ hs.prod_symm.prod
      intro a
      split_ifs with hx
      · by_cases hp : ∀ i, 0 < a i
        · obtain ⟨i,hi⟩ := atCut_covers m x a hp hx
          simpa [F,hi] using (hs.prod_symm.prod_factor a).le_tsum i (fun k _ => hn k a)
        · rw [tupleWeight_formula,if_neg hp]
          exact tsum_nonneg fun i => hn i a
      · exact tsum_nonneg fun i => hn i a
    _ = ∑' i, ∑' a, F i a := hs.tsum_comm
    _ ≤ _ := hs.prod.tsum_le_tsum he hB

set_option maxHeartbeats 400000 in
/-- Sharp exponential order of the largest tilted cylinder, with one constant
for the whole closed interval of waiting parameters. -/
theorem cylMass_max_asymp : ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 1/2 ≤ r → r ≤ 8/15 →
    ∀ m : ℕ, (1-r)^m ≤ cylMass r m (-1) ∧ ∀ x, cylMass r m x ≤ C*(1-r)^m := by
  obtain ⟨K,hK,hcut⟩ := thick_split_tail_bound
  let B := fun i : ℕ × ℕ => (19/20 : ℝ)^i.1 * ((1+i.2)*(8/15 : ℝ)^i.2)
  have hgeom := summable_geometric_of_lt_one (by norm_num : 0 ≤ (19/20 : ℝ)) (by norm_num)
  have hv : Summable (fun v : ℕ => (1+v)*(8/15 : ℝ)^v) := by
    apply ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (8/15 : ℝ)) (by norm_num)).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (8/15 : ℝ)) (by norm_num))).congr
    intro v; ring
  have hB : Summable B := hgeom.mul_of_nonneg hv (fun n => by positivity) (fun v => by positivity)
  have hn : 0 ≤ ∑' i, B i := tsum_nonneg fun i => by dsimp [B]; positivity
  refine ⟨K*(∑' i, B i)+1,by positivity,?_⟩
  intro r hr hr' m
  have hr0 : 0 < r := by linarith
  have hrs : r < 1 := by linarith
  refine ⟨cylMass_neg_one_lower hr0 hrs m,fun x => ?_⟩
  have Hb := cylMass_le_majorant hr0 hrs m x (fun i => B i * (K*(1-r)^m)) (hB.mul_right _)
  rw [tsum_mul_right] at Hb
  apply le_trans (Hb ?_)
  · nlinarith [pow_nonneg (sub_nonneg.mpr hrs.le) m]
  · intro i
    have H := (div_le_iff₀ (pow_pos (sub_pos.mpr hrs) m)).mp (hcut hr hr' m x i.1 i.2)
    apply H.trans
    dsimp [B]
    calc
      _ ≤ K*(19/20 : ℝ)^i.1*(1+i.2)*(8/15 : ℝ)^i.2*(1-r)^m := by gcongr
      _ = _ := by ring

end Langlands.SyracuseMeasureBook
