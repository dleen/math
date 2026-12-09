import Langlands.SyracuseMeasureBook

/-!
# Lower tails of the fair Syracuse cylinders

All densities use probability Haar on the units at positive depth. Run starts
use full Haar. The mod-nine rows give both the sharp one-level floor and the
Perron obstruction. The stopping estimate assumes a local complement Haar
floor. Super-contraction is a separate hypothesis in the polynomial-floor
theorem, whose endpoint is the unfiltered rate `L 1`.
-/

noncomputable section
open Finset Filter Topology
namespace Langlands.SyracuseMeasureBook

/-! ## The sharp child floor -/

private abbrev f := cylDensity (1/2)

private lemma fair_congr (n : ℕ) {x y : ℤ_[3]}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) : f n x = f n y := by
  have hc t : clockWords n t x = clockWords n t y := by ext a; simp [wordCompat,h]
  simp [f, cylDensity, cylMass, countClock, hc]

private lemma fair_reduce (m b : ℕ) : f m (b : ℤ_[3]) = f m ((b % 3^m : ℕ) : ℤ_[3]) := by
  apply fair_congr
  simp

private lemma fair_nonneg (n : ℕ) (x : ℤ_[3]) : 0 ≤ f n x :=
  mul_nonneg (by positivity) (cylMass_mem_Icc (r := 1/2) (by norm_num) (by norm_num) n x).1

private lemma fair_le (n : ℕ) (x : ℤ_[3]) : f n x ≤ 2/3 * 3^n :=
  mul_le_of_le_one_right (by positivity) (cylMass_mem_Icc (r := 1/2) (by norm_num) (by norm_num) n x).2

private lemma fair_step (n : ℕ) (x : ℤ_[3]) :
    f (n+1) x = 1/2 * f (n+1) (2*x) + 3/2 * splitAt (f n) x := by
  have h := cylDensity_stationarity 1 n x
  norm_num [meanWeight] at h
  exact h

private lemma fair_step_nat (n b : ℕ) :
    f (n+1) b = 1/2 * f (n+1) (↑(2*b : ℕ)) +
      3/2 * (if b % 3 = 2 then f n (↑((2*b-1)/3 : ℕ)) else 0) := by
  classical
  rw [fair_step]
  push_cast
  congr 2
  unfold splitAt
  split_ifs with h hb hb
  · congr 1
    have he : 2*b = 1+3*((2*b-1)/3) := by omega
    have hp : 2*(b:ℤ_[3]) = 1+3*(((2*b-1)/3 : ℕ):ℤ_[3]) := by exact_mod_cast he
    have h' := h.choose_spec.symm.trans hp
    simpa only [add_right_inj, mul_right_inj' (by norm_num : (3:ℤ_[3]) ≠ 0)] using h'
  · have hz := congrArg (PadicInt.toZModPow 1) h.choose_spec
    have he : ((2*b : ℕ) : ZMod 3) = (↑(1:ℕ) : ZMod 3) := by
      simpa only [map_mul,map_natCast,map_ofNat,map_add,map_one,
        show (3:ZMod (3^1))=0 by decide, zero_mul,add_zero,Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_one] using hz
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
    omega
  · exfalso
    apply h
    refine ⟨↑((2*b-1)/3 : ℕ), ?_⟩
    exact_mod_cast (show 2*b = 1+3*((2*b-1)/3) by omega)
  · rfl

private lemma fair_zero (x : ℤ_[3]) : f 0 x = 2/3 := by
  classical
  rw [f, cylDensity, cylMass_eq_wordProb (by norm_num) (by norm_num)]
  have hx : PadicInt.toZModPow 0 x = (wordNum [] : ZMod (3^0)) := by
    change (_ : ZMod 1) = _
    exact Subsingleton.elim _ _
  simp [wordProb, tupleWeight, wordCompat, hx]

private lemma row12 :
    (∀ b : Fin 3, f 1 b.val = (![0,2/3,4/3] : Fin 3 → ℝ) b) ∧
    (∀ b : Fin 9, f 2 b.val =
      (![0,16/21,32/21,0,22/21,8/21,0,4/21,44/21] : Fin 9 → ℝ) b) := by
  have row (m b : ℕ) := fair_step_nat m b
  have eqn (m b : ℕ) := (row m b).trans (by
    rw [fair_reduce (m+1) (2*b), fair_reduce m ((2*b-1)/3)])
  have a := eqn 0 0
  have b := eqn 0 1
  have c := eqn 0 2
  have d := eqn 1 0
  have e := eqn 1 1
  have g := eqn 1 2
  have h := eqn 1 3
  have i := eqn 1 4
  have j := eqn 1 5
  have k := eqn 1 6
  have l := eqn 1 7
  have t := eqn 1 8
  norm_num [fair_zero] at a b c d e g h i j k l t
  constructor <;> intro x <;> fin_cases x <;> norm_num <;> linarith

/-- At every positive depth each ternary child retains at least two sevenths
of its parent's fair density. Equality already occurs at residue seven modulo nine. -/
theorem cylDensity_child_ge_two_sevenths {m : ℕ} (hm : 0 < m) (x : ℤ_[3]) :
    2/7 * cylDensity (1/2) m x ≤ cylDensity (1/2) (m+1) x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction m generalizing x with
  | zero =>
    let n := (PadicInt.toZModPow 2 x).val
    have hn : n < 9 := (PadicInt.toZModPow 2 x).val_lt
    have hx : PadicInt.toZModPow 2 (n : ℤ_[3]) = PadicInt.toZModPow 2 x := by simp [n]
    have hy : PadicInt.toZModPow 1 (n : ℤ_[3]) = PadicInt.toZModPow 1 x := by
      rw [← PadicInt.cast_toZModPow 1 2 (by decide), hx, PadicInt.cast_toZModPow _ _ (by decide)]
    change 2/7 * f 1 x ≤ f 2 x
    rw [← fair_congr 1 hy, ← fair_congr 2 hx, fair_reduce 1 n]
    have H := row12.2 ⟨n,hn⟩
    have G := row12.1 ⟨n % 3, Nat.mod_lt _ (by decide)⟩
    change f 2 (n : ℤ_[3]) = _ at H
    change f 1 (↑(n%3 : ℕ)) = _ at G
    rw [show 3^1 = 3 by decide, G, H]
    interval_cases n <;> norm_num
  | succ m ih =>
    let D := fun y : ℤ_[3] => f (m+3) y - 2/7 * f (m+2) y
    have hb : BddBelow (Set.range D) := by
      refine ⟨-(2/7 * (2/3 * 3^(m+2))), ?_⟩
      rintro _ ⟨y,rfl⟩
      dsimp [D]
      linarith [fair_nonneg (m+3) y, fair_le (m+2) y]
    have hs (y : ℤ_[3]) : 2/7 * splitAt (f (m+1)) y ≤ splitAt (f (m+2)) y := by
      classical
      unfold splitAt
      split <;> simp [*]
    have hlow : (1/2:ℝ) * (⨅ y, D y) ≤ ⨅ y, D y := by
      apply le_ciInf
      intro y
      have h := ciInf_le hb (2*y)
      dsimp [D] at h ⊢
      linarith only [h, hs y, fair_step (m+2) y, fair_step (m+1) y]
    have h := ciInf_le hb x
    change 2/7 * f (m+2) x ≤ f (m+3) x
    change (⨅ y, D y) ≤ f (m+3) x - 2/7*f (m+2) x at h
    linarith

/-- The depth-one parent of residue seven realizes the uniform ratio. -/
theorem cylDensity_child_floor_attained :
    cylDensity (1/2) 2 (7 : ℤ_[3]) = 2/7*cylDensity (1/2) 1 (7 : ℤ_[3]) := by
  have h := row12.2 7
  have g := row12.1 1
  change f 2 (7 : ℤ_[3]) = 4/21 at h
  change f 1 (1 : ℤ_[3]) = 2/3 at g
  change f 2 (7 : ℤ_[3]) = 2/7*f 1 (7 : ℤ_[3])
  have H := fair_reduce 1 7
  norm_num at H
  linarith only [h,g,H]

/-! ## Unit tails and the stopped negative moment -/

/-- Haar fraction of unit residues with fair density strictly below the threshold. -/
def unitTailProb (m : ℕ) (s : ℝ) : ℝ := by
  classical
  let U := (ZMod (3^m))ˣ
  exact (univ.filter fun x : U => f m (x.val.val : ℤ_[3]) < s).card / (Fintype.card U : ℝ)

/-- The integer representative of the run coordinate, with origin at zero. -/
def runCoord : ℕ → ℕ
  | 0 => 0
  | u+1 => 4 * runCoord u + 1

theorem runCoord_spec (u : ℕ) : 3 * runCoord u + 1 = 4^u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [runCoord, pow_succ, ← ih]; ring

/-- A run checks every unit position among the first `K` raw shifts.
Starting positions have full Haar weight. -/
def uRunProb (m K : ℕ) (s : ℝ) : ℝ := by
  classical
  exact ((univ.filter fun u : ZMod (3^m) => ∀ k < K, runCoord (u.val+k) % 3 ≠ 0 →
    f m (runCoord (u.val+k) : ℤ_[3]) < s).card : ℝ) / 3^m

/-- The next unit follows one raw shift from class one and two from class two.
Neither orientation can have both endpoints in the mod-nine trough. -/
theorem mod9_consecutive_trough_impossible (u : ℕ)
    (hu : runCoord u % 9 = 5 ∨ runCoord u % 9 = 7) :
    let v := if runCoord u % 3 = 1 then u+1 else u+2
    runCoord v % 3 ≠ 0 ∧ runCoord v % 9 ≠ 5 ∧ runCoord v % 9 ≠ 7 := by
  dsimp only
  split <;> simp only [runCoord] <;> omega

private abbrev UnitsAt (m : ℕ) := (ZMod (3^m))ˣ
private abbrev liftNat {m : ℕ} (x : UnitsAt m) := x.val.val

private def cell (m d b : ℕ) : Finset (UnitsAt m) :=
  univ.filter fun x => liftNat x % 3^d = b % 3^d

private lemma cell_mem {m d b : ℕ} {x : UnitsAt m} :
    x ∈ cell m d b ↔ liftNat x % 3^d = b % 3^d := by simp [cell]

private lemma mod_down {i j a b : ℕ} (hij : i ≤ j) (h : a % 3^j = b % 3^j) :
    a % 3^i = b % 3^i := Nat.ModEq.of_dvd (pow_dvd_pow 3 hij) h

private lemma f_eq_mod {i a b : ℕ} (h : a % 3^i = b % 3^i) :
    f i (a : ℤ_[3]) = f i (b : ℤ_[3]) := by
  rw [fair_reduce i a, h, ← fair_reduce]

private lemma lift_coprime {m : ℕ} (hm : 0 < m) (x : UnitsAt m) : liftNat x % 3 ≠ 0 := by
  have hc := (ZMod.val_coe_unit_coprime x).of_dvd_right (dvd_pow_self 3 hm.ne')
  exact fun h => (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hc.symm
    (Nat.dvd_of_mod_eq_zero h)

private lemma unit_child {m : ℕ} (hm : 0 < m) (x : UnitsAt m) (i : ℕ) :
    2/7*f i (liftNat x : ℤ_[3]) ≤ f (i+1) (liftNat x : ℤ_[3]) := by
  cases i with
  | succ i => exact cylDensity_child_ge_two_sevenths (by omega) _
  | zero =>
    rw [fair_zero, fair_reduce]
    let n := liftNat x % 3
    have hn : n < 3 := Nat.mod_lt _ (by decide)
    have hn' : n ≠ 0 := lift_coprime hm x
    have h := row12.1 ⟨n,hn⟩
    change 2/7 * (2/3) ≤ f 1 (n : ℤ_[3])
    change f 1 (n : ℤ_[3]) = _ at h
    rw [h]
    interval_cases n <;> norm_num at *

private def crosses {m : ℕ} (d b : ℕ) (x : UnitsAt m) (i : ℕ) : Prop :=
  d < i ∧ i ≤ m ∧ f i (liftNat x : ℤ_[3]) < f d (b : ℤ_[3])/2

private def stopped (m d b : ℕ) : Finset (UnitsAt m) := by
  classical
  exact (cell m d b).filter fun x => ∃ i, crosses d b x i

/-- In every unit cylinder at any terminal depth, at least fraction `α` of
its Haar descendants reach that depth without dropping below half the initial
density. The assumption concerns only positive-depth cylinders. -/
def ComplementHaarFloor (α : ℝ) : Prop := ∀ m d b : ℕ, 0 < d → d ≤ m →
  ((stopped m d b).card : ℝ) ≤ (1-α) * (cell m d b).card

private def firstStop {m : ℕ} (d b : ℕ) (x : UnitsAt m) : ℕ := by
  classical
  exact if h : ∃ i, crosses d b x i then Nat.find h else m+1

private lemma first_spec {m d b : ℕ} {x : UnitsAt m} (h : x ∈ stopped m d b) :
    crosses d b x (firstStop d b x) ∧ ∀ i < firstStop d b x, ¬crosses d b x i := by
  classical
  have he := (mem_filter.mp h).2
  simp only [firstStop, dif_pos he]
  exact ⟨Nat.find_spec he, fun _ => Nat.find_min he⟩

private def stopTag {m : ℕ} (d b : ℕ) (x : UnitsAt m) : ℕ × ℕ :=
  (firstStop d b x, liftNat x % 3^(firstStop d b x))

private lemma stop_fiber {m d b : ℕ} {x : UnitsAt m} (hx : x ∈ stopped m d b) :
    (stopped m d b).filter (fun y => stopTag d b y = stopTag d b x) =
      cell m (firstStop d b x) (liftNat x) := by
  classical
  let j := firstStop d b x
  obtain ⟨⟨hdj,hjm,hxj⟩,hmin⟩ := first_spec hx
  ext y
  constructor
  · intro hy
    obtain ⟨_,hp⟩ := mem_filter.mp hy
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    change firstStop d b y = j at h₁
    change liftNat y % 3^(firstStop d b y) = liftNat x % 3^j at h₂
    rw [h₁] at h₂
    exact cell_mem.mpr h₂
  · intro hy
    have he := cell_mem.mp hy
    have hsame (i : ℕ) (hi : i ≤ j) :
        f i (liftNat y : ℤ_[3]) = f i (liftNat x : ℤ_[3]) := f_eq_mod (mod_down hi he)
    have hyj : crosses d b y j := ⟨hdj,hjm,(hsame j le_rfl).trans_lt hxj⟩
    have hys : y ∈ stopped m d b := mem_filter.mpr
      ⟨cell_mem.mpr ((mod_down hdj.le he).trans (cell_mem.mp (mem_filter.mp hx).1)), j, hyj⟩
    obtain ⟨hyc,hym⟩ := first_spec hys
    have hj : firstStop d b y = j := by
      apply le_antisymm (le_of_not_gt fun ht => hym j ht hyj)
      by_contra! ht
      exact hmin _ ht ⟨hyc.1,hyc.2.1,(hsame _ ht.le).symm.trans_lt hyc.2.2⟩
    exact mem_filter.mpr ⟨hys, Prod.ext hj (by simpa only [stopTag,hj,j] using he)⟩

private lemma stop_retains {m d b : ℕ} (hm : 0 < m) {x : UnitsAt m}
    (hx : x ∈ stopped m d b) :
    f d (b : ℤ_[3])/7 ≤ f (firstStop d b x) (liftNat x : ℤ_[3]) := by
  classical
  obtain ⟨⟨hdj,hjm,_⟩,hmin⟩ := first_spec hx
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : firstStop d b x ≠ 0)
  have hp : f d (b : ℤ_[3])/2 ≤ f i (liftNat x : ℤ_[3]) := by
    by_cases he : d = i
    · subst i
      rw [f_eq_mod (cell_mem.mp (mem_filter.mp hx).1)]
      linarith [fair_nonneg d (b : ℤ_[3])]
    · by_contra! ht
      exact hmin i (by omega) ⟨by omega,by omega,ht⟩
  rw [hi]
  linarith [unit_child hm x i]

/-- The finite unit-Haar expectation of the negative power. -/
def unitNegativeMoment (m : ℕ) (η : ℝ) : ℝ :=
  (∑ x : UnitsAt m, f m (liftNat x : ℤ_[3]) ^ (-η)) / Fintype.card (UnitsAt m)

private lemma neg_power_bound {a x k η : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hη : 0 < η) (hx : a/k ≤ x) : x^(-η) ≤ k^η * a^(-η) := by
  calc
    _ ≤ (a/k)^(-η) := Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
    _ = _ := by rw [Real.div_rpow ha.le hk.le, Real.rpow_neg hk.le, div_inv_eq_mul, mul_comm]

private lemma local_moment {α η B : ℝ} (hα : ComplementHaarFloor α) (hη : 0 < η)
    (hB : 0 < B) (hbudget : 2^η + (1-α)*B*7^η ≤ B)
    (m d b : ℕ) (hm : 0 < m) (hd : d ≤ m) (hd₀ : 0 < d) (hb : 0 < f d (b : ℤ_[3])) :
    ∑ x ∈ cell m d b, (f m (liftNat x : ℤ_[3]))^(-η) ≤
      (cell m d b).card * (B * (f d (b : ℤ_[3]))^(-η)) := by
  classical
  let A := f d (b : ℤ_[3])
  let V := fun x : UnitsAt m => f m (liftNat x : ℤ_[3]) ^ (-η)
  let S := stopped m d b
  let C := cell m d b
  let g := stopTag (m := m) d b
  have hSC : S ⊆ C := filter_subset _ _
  have hgood (x) (hx : x ∈ C \ S) : V x ≤ 2^η * A^(-η) := by
    apply neg_power_bound hb (by norm_num) hη
    obtain ⟨hxc,hxs⟩ := mem_sdiff.mp hx
    by_cases he : d = m
    · subst d
      rw [f_eq_mod (cell_mem.mp hxc)]
      linarith
    · by_contra! h
      exact hxs (mem_filter.mpr ⟨hxc,m,by exact ⟨by omega,le_rfl,h⟩⟩)
  have hgoodSum : ∑ x ∈ C \ S, V x ≤ C.card * (2^η*A^(-η)) := by
    calc
      _ ≤ (C \ S).card • (2^η*A^(-η)) := sum_le_card_nsmul _ _ _ hgood
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact sdiff_subset
  have hg : ∀ x ∈ S, g x ∈ S.image g := fun _ hx => mem_image_of_mem _ hx
  have hbadSum : ∑ x ∈ S, V x ≤ (S.card : ℝ) * (B*7^η*A^(-η)) := by
    have hc : (S.card : ℝ) * (B*7^η*A^(-η)) = ∑ _ ∈ S, B*7^η*A^(-η) := by simp
    rw [hc, ← sum_fiberwise_of_maps_to hg V, ← sum_fiberwise_of_maps_to hg (fun _ => B*7^η*A^(-η))]
    apply sum_le_sum
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    change ∑ y ∈ S.filter (fun y => stopTag d b y = stopTag d b x), V y ≤ _
    have hf := stop_fiber hx
    change S.filter (fun y => g y = g x) = cell m (firstStop d b x) (liftNat x) at hf
    change (S.filter fun y => g y = g x).sum V ≤
      ∑ _ ∈ S.filter (fun y => g y = g x), B*7^η*A^(-η)
    rw [hf, sum_const, nsmul_eq_mul]
    have hj := (first_spec hx).1
    have hret := stop_retains hm hx
    have hjpos : 0 < f (firstStop d b x) (liftNat x : ℤ_[3]) := lt_of_lt_of_le (by positivity) hret
    apply (local_moment hα hη hB hbudget m _ _ hm hj.2.1 (hd₀.trans hj.1) hjpos).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (neg_power_bound hb (by norm_num : (0:ℝ)<7) hη hret) hB.le
  have hstop := hα m d b hd₀ hd
  change (S.card : ℝ) ≤ (1-α)*C.card at hstop
  change C.sum V ≤ C.card * (B*A^(-η))
  rw [← sum_sdiff hSC]
  calc
    _ ≤ C.card * (2^η*A^(-η)) + ((1-α)*C.card) * (B*7^η*A^(-η)) :=
      add_le_add hgoodSum (hbadSum.trans (mul_le_mul_of_nonneg_right hstop (by positivity)))
    _ = (C.card * A^(-η)) * (2^η + (1-α)*B*7^η) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hbudget (show 0 ≤ (C.card : ℝ)*A^(-η) by positivity)
termination_by m-d
decreasing_by obtain ⟨h,_,_⟩ := hj; omega

private lemma leaf_pos {m : ℕ} (hm : 0 < m) (x : UnitsAt m) (i : ℕ) :
    0 < f i (liftNat x : ℤ_[3]) := by
  induction i with
  | zero => rw [fair_zero]; norm_num
  | succ i ih => exact lt_of_lt_of_le (mul_pos (by norm_num) ih) (unit_child hm x i)

/-- The first-stop overshoot costs a factor seven. The explicit exponent
makes the geometric ratio `(1-α) * 7^η` strictly less than one. -/
theorem stopping_time_uniform_negative_moment {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hfloor : ComplementHaarFloor α) :
    let η := Real.log (1+α/2) / Real.log 7
    0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      unitNegativeMoment m η ≤ C ∧ ∀ s : ℝ, 0 < s → unitTailProb m s ≤ C*s^η := by
  classical
  let η := Real.log (1+α/2) / Real.log 7
  have hη : 0 < η := div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have h7 : (7:ℝ)^η = 1+α/2 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    dsimp [η]
    rw [show Real.log 7 * (Real.log (1+α/2) / Real.log 7) = Real.log (1+α/2) by
      field_simp [(Real.log_pos (by norm_num : (1:ℝ)<7)).ne'], Real.exp_log (by linarith)]
  have hgap : 0 < 1-(1-α)*7^η := by rw [h7]; nlinarith [sq_nonneg α]
  let B := 2^η / (1-(1-α)*7^η)
  have hB : 0 < B := div_pos (by positivity) hgap
  have hbudget : 2^η + (1-α)*B*7^η ≤ B := by
    have h := (div_mul_cancel₀ ((2:ℝ)^η) hgap.ne')
    change B*(1-(1-α)*7^η) = 2^η at h
    linarith only [h]
  let C := B*(2/3:ℝ)^(-η)
  refine ⟨hη,C,mul_pos hB (by positivity),?_⟩
  intro m
  have hleaf (x : UnitsAt m) : 0 < f m (liftNat x : ℤ_[3]) := by
    cases m with
    | zero => rw [fair_zero]; norm_num
    | succ m => exact leaf_pos (by omega) x _
  have H : (∑ x : UnitsAt m, f m (liftNat x : ℤ_[3])^(-η)) ≤ Fintype.card (UnitsAt m)*C := by
    cases m with
    | zero =>
      simp only [fair_zero, sum_const, card_univ, nsmul_eq_mul]
      have h₁ : 1 ≤ B := by
        have hp : 0 ≤ (1-α)*B*7^η := mul_nonneg (mul_nonneg (sub_nonneg.mpr hα') hB.le) (by positivity)
        linarith only [hbudget,hp,Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hη.le]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact le_mul_of_one_le_left (by positivity) h₁
    | succ m =>
      have HC (b : ℕ) (hb : 2/3 ≤ f 1 (b : ℤ_[3])) :
          ∑ x ∈ cell (m+1) 1 b, f (m+1) (liftNat x : ℤ_[3])^(-η) ≤ (cell (m+1) 1 b).card*C := by
        apply (local_moment hfloor hη hB hbudget (m+1) 1 b (by omega) (by omega) (by decide)
          (lt_of_lt_of_le (by norm_num) hb)).trans
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hb (neg_nonpos.mpr hη.le)) hB.le) (Nat.cast_nonneg _)
      have hcov : cell (m+1) 1 1 ∪ cell (m+1) 1 2 = univ := by
        ext x
        have h := lift_coprime (Nat.succ_pos m) x
        simp only [mem_union, cell_mem, pow_one, mem_univ, iff_true]
        omega
      have hdis : Disjoint (cell (m+1) 1 1) (cell (m+1) 1 2) := by
        apply disjoint_left.mpr
        intro x hx hy
        have h := (cell_mem.mp hx).symm.trans (cell_mem.mp hy)
        omega
      rw [← card_univ, ← hcov, sum_union hdis, card_union_of_disjoint hdis, Nat.cast_add, add_mul]
      apply add_le_add
      · exact HC 1 (row12.1 1).ge
      · apply HC 2
        have h := row12.1 2
        change f 1 (↑(2:ℕ)) = 4/3 at h
        linarith
  have hc : (0:ℝ) < Fintype.card (UnitsAt m) := by exact_mod_cast Fintype.card_pos
  constructor
  · exact (div_le_iff₀ hc).mpr (by simpa only [C, mul_comm] using H)
  · intro s hs
    let T := univ.filter (fun x : UnitsAt m => f m (liftNat x : ℤ_[3]) < s)
    have hl : (T.card : ℝ)*s^(-η) ≤ ∑ x : UnitsAt m, f m (liftNat x : ℤ_[3])^(-η) := by
      calc
        _ = ∑ _ ∈ T, s^(-η) := by simp
        _ ≤ ∑ x ∈ T, f m (liftNat x : ℤ_[3])^(-η) := sum_le_sum fun x hx =>
          Real.rpow_le_rpow_of_nonpos (hleaf x) (mem_filter.mp hx).2.le (neg_nonpos.mpr hη.le)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (Real.rpow_pos_of_pos (hleaf x) _).le)
    change (T.card : ℝ) / Fintype.card (UnitsAt m) ≤ C*s^η
    apply (div_le_iff₀ hc).mpr
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv] at hl
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hs η)).mp (hl.trans H)
    linarith only [hh]

/-! ## Super-contraction and the unfiltered minimum -/

private lemma tail_mono (m : ℕ) {s t : ℝ} (h : s ≤ t) : unitTailProb m s ≤ unitTailProb m t := by
  classical
  unfold unitTailProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun _ _ hx => lt_of_lt_of_le hx h))

private lemma floor_of_tail_small (m : ℕ) {s : ℝ} (h : unitTailProb m s < 1/(3:ℝ)^m) :
    s ≤ minDensity (1/2) m := by
  classical
  apply le_ciInf
  intro x
  by_contra! hx
  let u := Units.map (PadicInt.toZModPow m).toMonoidHom x
  have hu : f m (liftNat u : ℤ_[3]) < s := by
    apply lt_of_eq_of_lt _ hx
    apply fair_congr
    simp [u, liftNat]
  let T := univ.filter (fun z : UnitsAt m => f m (liftNat z : ℤ_[3]) < s)
  have hpos : 1 ≤ T.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hcard : Fintype.card (UnitsAt m) ≤ 3^m := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ (Units.val_injective (α := ZMod (3^m)))
  change (T.card : ℝ) / Fintype.card (UnitsAt m) < 1/3^m at h
  have hlt := (div_lt_div_iff₀ (by exact_mod_cast (Fintype.card_pos (α := UnitsAt m))) (by positivity)).mp h
  have hrec : (Fintype.card (UnitsAt m) : ℝ) ≤ (3:ℝ)^m := by exact_mod_cast hcard
  nlinarith [show (1:ℝ) ≤ T.card by exact_mod_cast hpos, pow_pos (by norm_num : (0:ℝ)<3) m]

private lemma rate_eq_one_of_poly {a γ : ℝ} (ha : 0 < a)
    (h : ∀ m : ℕ, 0 < m → a * (m:ℝ)^γ ≤ minDensity (1/2) m) : L 1 = 1 := by
  have ht := minDensity_root_limit 1
  rw [tiltRatio_one] at ht
  have hlog : Tendsto (fun m : ℕ => Real.log (m:ℝ)/(m:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc := ((tendsto_const_nhds (x := Real.log a)).mul tendsto_one_div_atTop_nhds_zero_nat).add
    (hlog.const_mul γ)
  have hl : Tendsto (fun m : ℕ => (a*(m:ℝ)^γ)^(1/(m:ℝ))) atTop (𝓝 1) := by
    have H := Real.continuous_exp.continuousAt.tendsto.comp hc
    simp only [mul_zero, add_zero, Real.exp_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    change Real.exp (Real.log a*(1/(m:ℝ)) + γ*(Real.log (m:ℝ)/(m:ℝ))) = _
    rw [Real.rpow_def_of_pos (mul_pos ha (Real.rpow_pos_of_pos hm' γ)),
      Real.log_mul ha.ne' (Real.rpow_pos_of_pos hm' γ).ne', Real.log_rpow hm']
    congr 1
    ring
  apply le_antisymm
  · apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨u,hu⟩ := retainedMinimum_attained (r := 1/2) (by norm_num) (by norm_num) 0 (k+1)
    have hb : BddBelow (Set.range fun x : ℤ_[3]ˣ => f (k+1) x) :=
      ⟨0,by rintro _ ⟨x,rfl⟩; exact fair_nonneg _ _⟩
    have hmin : minDensity (1/2) (k+1) ≤ f (k+1) u := ciInf_le hb u
    have hmean := retainedMinimum_mean_le (r := 1/2) (by norm_num) (by norm_num) 0 k
    rw [← hu, retainedMass_zero_cutoff (by norm_num) (by norm_num)] at hmean
    apply Real.rpow_le_one (le_ciInf fun x => fair_nonneg _ _) _ (by positivity)
    apply hmin.trans
    unfold f cylDensity
    rw [pow_succ]
    linarith only [hmean]
  · apply le_of_tendsto_of_tendsto' hl ht
    intro m
    by_cases hm : 0 < m
    · exact Real.rpow_le_rpow (by positivity) (h m hm) (by positivity)
    · have he : m = 0 := by omega
      simp [he]

/-- A power seed and uniform super-contraction give a stretched exponential
on the same cylinders, a polynomial minimum, and the unfiltered rate one. -/
theorem supercontraction_implies_poly_floor {C₁ C₂ η₀ κ c s₀ : ℝ}
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hη : 0 < η₀) (hκ : 0 < κ)
    (hc : 0 < c) (hc' : c < 1) (hs₀ : 0 < s₀)
    (seed : ∀ m > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → unitTailProb m s ≤ C₁*s^η₀)
    (step : ∀ m > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ →
      unitTailProb m (c*s) ≤ C₂*(unitTailProb m s)^(1+κ)) :
    ∃ β t A a : ℝ, 0 < β ∧ 0 < t ∧ 0 < A ∧ 0 < a ∧
      (∀ m > 0, ∀ s : ℝ, 0 < s → s ≤ t → unitTailProb m s ≤ Real.exp (-(A/s)^β)) ∧
      (∀ (m : ℕ), 0 < m → a*(m:ℝ)^(-β⁻¹) ≤ minDensity (1/2) m) ∧ L 1 = 1 := by
  let b := max 0 (Real.log C₂ / κ)
  have hb : 0 ≤ b := le_max_left _ _
  have hlog₂ : Real.log C₂ ≤ b*κ := (div_le_iff₀ hκ).mp (le_max_right _ _)
  let t := min s₀ ((Real.exp (-b-1)/C₁)^η₀⁻¹)
  have ht : 0 < t := lt_min hs₀ (by positivity)
  have hseed : C₁*t^η₀ ≤ Real.exp (-b-1) := by
    have hp := Real.rpow_le_rpow ht.le (min_le_right s₀ _) hη.le
    rw [Real.rpow_inv_rpow (by positivity) hη.ne'] at hp
    linarith only [(le_div_iff₀ h₁).mp hp]
  let β := Real.log (1+κ) / (-Real.log c)
  have hβ : 0 < β := div_pos (Real.log_pos (by linarith)) (neg_pos.mpr (Real.log_neg hc hc'))
  have hcβ : c^β = (1+κ)⁻¹ := by
    rw [Real.rpow_def_of_pos hc, ← Real.exp_log (by linarith : 0 < 1+κ), ← Real.exp_neg]
    congr 1
    dsimp [β]
    field_simp [(Real.log_neg hc hc').ne]
  have hgrid (m : ℕ) (hm : 0 < m) (n : ℕ) :
      unitTailProb m (t*c^n) ≤ Real.exp (-b-(1+κ)^n) := by
    induction n with
    | zero => simpa using (seed m hm t ht (min_le_left _ _)).trans hseed
    | succ n ih =>
      have hcp : c^n ≤ 1 := pow_le_one₀ hc.le hc'.le
      have hq : 0 ≤ unitTailProb m (t*c^n) := by unfold unitTailProb; positivity
      have hg := step m hm (t*c^n) (by positivity) ((mul_le_of_le_one_right ht.le hcp).trans (min_le_left _ _))
      rw [show t*c^(n+1) = c*(t*c^n) by ring]
      apply hg.trans
      apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq ih (by linarith)) h₂.le).trans
      rw [← Real.exp_mul, ← Real.exp_log h₂, ← Real.exp_add, Real.exp_le_exp, pow_succ]
      linarith only [hlog₂]
  let A := t*c
  have hA : 0 < A := mul_pos ht hc
  have htail (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      unitTailProb m s ≤ Real.exp (-(A/s)^β) := by
    obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hs ht) ((div_le_one ht).mpr hst) hc hc'
    have hsn : s ≤ t*c^n := by linarith only [(div_le_iff₀ ht).mp hu]
    apply ((tail_mono m hsn).trans (hgrid m hm n)).trans
    apply Real.exp_le_exp.mpr
    have hsc : A/s ≤ (c^n)⁻¹ := by
      apply (div_le_iff₀ hs).mpr
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hc n)]
      dsimp [A]
      rw [pow_succ] at hl
      linarith only [(lt_div_iff₀ ht).mp hl]
    have hpow := Real.rpow_le_rpow (div_nonneg hA.le hs.le) hsc hβ.le
    rw [Real.inv_rpow (pow_nonneg hc.le n), ← Real.rpow_natCast_mul hc.le, mul_comm (n:ℝ),
      Real.rpow_mul_natCast hc.le, hcβ, inv_pow, inv_inv] at hpow
    linarith only [hb,hpow]
  let a := A / (2:ℝ)^β⁻¹
  have ha : 0 < a := div_pos hA (by positivity)
  have hmin (m : ℕ) (hm : 0 < m) : a*(m:ℝ)^(-β⁻¹) ≤ minDensity (1/2) m := by
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hp : 0 < (m:ℝ) := by linarith
    let s := a*(m:ℝ)^(-β⁻¹)
    have hs : 0 < s := mul_pos ha (Real.rpow_pos_of_pos hp _)
    have hsA : s ≤ A := by
      apply (mul_le_of_le_one_right ha.le (Real.rpow_le_one_of_one_le_of_nonpos hm' (neg_nonpos.mpr (inv_nonneg.mpr hβ.le)))).trans
      exact div_le_self hA.le (Real.one_le_rpow (by norm_num) (by positivity))
    have hst := hsA.trans (mul_le_of_le_one_right ht.le hc'.le)
    apply floor_of_tail_small
    apply (htail m hm s hs hst).trans_lt
    have hs' : (A/s)^β = 2*m := by
      dsimp [s,a]
      rw [Real.rpow_neg hp.le]
      rw [show A / (A / 2^β⁻¹ * ((m:ℝ)^β⁻¹)⁻¹) = 2^β⁻¹*(m:ℝ)^β⁻¹ by
        field_simp [hA.ne', (Real.rpow_pos_of_pos hp β⁻¹).ne', (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) β⁻¹).ne']]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by norm_num) hβ.ne',
        Real.rpow_inv_rpow hp.le hβ.ne']
    rw [hs', Real.exp_neg, one_div, inv_lt_inv₀ (by positivity) (by positivity),
      ← Real.exp_log (by positivity : (0:ℝ)<3^m), Real.exp_lt_exp, Real.log_pow]
    nlinarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≠1)]
  exact ⟨β,t,A,a,hβ,ht,hA,ha,htail,hmin,rate_eq_one_of_poly ha hmin⟩

/-! ## The one-step classwise moment matrix -/

private def weightNum (x : ZMod 9) : ℕ := (![0,20,40,0,17,10,0,5,34] : Fin 9 → ℕ) x

/-- Total unit-branch weight in the unrolled fair equation, indexed by the
output residue modulo nine. -/
def amgmWeight (x : ZMod 9) : ℝ := weightNum x / 21

/-- Closed form for the Perron root of the one-step classwise moment bound. -/
def amgmRho (η : ℝ) : ℝ :=
  (((4*2^η+1)/5)*((21/40:ℝ)^η + (21/10:ℝ)^η) +
    ((2^η+16)/17)*(21/34:ℝ)^η)/3

/-- For every positive moment the Perron factor strictly expands. The six
exponentials have positive weighted logarithmic drift, certified over ℚ. -/
private lemma rho_gt_one {η : ℝ} (hη : 0 < η) : 1 < amgmRho η := by
  have ht (x : ℝ) (hx : 0 < x) : 1+η*Real.log x ≤ x^η := by
    rw [Real.rpow_def_of_pos hx]
    linarith [Real.add_one_le_exp (Real.log x*η)]
  have hp : 0 < 68*Real.log (21/20) + 17*Real.log (21/40) +
      68*Real.log (21/5) + 17*Real.log (21/10) +
      5*Real.log (21/17) + 80*Real.log (21/34) := by
    have hnat : (20 : ℕ) ^ 68 * 40 ^ 17 * 5 ^ 68 * 10 ^ 17 * 17 ^ 5 * 34 ^ 80 < 21 ^ 255 := by
      decide
    have hnum : ((((20 : ℕ) ^ 68 * 40 ^ 17 * 5 ^ 68 * 10 ^ 17 * 17 ^ 5 * 34 ^ 80 : ℕ) : ℝ)) <
        (((21 : ℕ) ^ 255 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    have hp1 : (0 : ℝ) < ((((20 : ℕ) ^ 68 * 40 ^ 17 * 5 ^ 68 * 10 ^ 17 * 17 ^ 5 * 34 ^ 80 : ℕ) : ℝ)) := by
      positivity
    have hp2 : (0 : ℝ) < (((21 : ℕ) ^ 255 : ℕ) : ℝ) := by positivity
    have hlog := Real.strictMonoOn_log hp1 hp2 hnum
    have hlhs : Real.log ((((20 : ℕ) ^ 68 * 40 ^ 17 * 5 ^ 68 * 10 ^ 17 * 17 ^ 5 * 34 ^ 80 : ℕ) : ℝ)) =
        68 * Real.log 20 + 17 * Real.log 40 + 68 * Real.log 5 + 17 * Real.log 10 +
          5 * Real.log 17 + 80 * Real.log 34 := by
      have h1 : (0 : ℝ) < ((20 : ℕ) ^ 68 : ℕ) := by positivity
      have h2 : (0 : ℝ) < ((40 : ℕ) ^ 17 : ℕ) := by positivity
      have h3 : (0 : ℝ) < ((5 : ℕ) ^ 68 : ℕ) := by positivity
      have h4 : (0 : ℝ) < ((10 : ℕ) ^ 17 : ℕ) := by positivity
      have h5 : (0 : ℝ) < ((17 : ℕ) ^ 5 : ℕ) := by positivity
      have h6 : (0 : ℝ) < ((34 : ℕ) ^ 80 : ℕ) := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Real.log_mul (by positivity) h6.ne', Real.log_mul (by positivity) h5.ne',
        Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) h3.ne',
        Real.log_mul h1.ne' h2.ne',
        Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
    have hrhs : Real.log (((21 : ℕ) ^ 255 : ℕ) : ℝ) = 255 * Real.log 21 := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlhs, hrhs] at hlog
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hm (x : ℝ) (hx : 0 ≤ x) : (2:ℝ)^η*x^η = (2*x)^η :=
    (Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx).symm
  have he : 255*amgmRho η =
      68*(21/20:ℝ)^η + 17*(21/40:ℝ)^η + 68*(21/5:ℝ)^η +
      17*(21/10:ℝ)^η + 5*(21/17:ℝ)^η + 80*(21/34:ℝ)^η := by
    unfold amgmRho
    have h₁ := hm (21/40) (by norm_num)
    have h₂ := hm (21/10) (by norm_num)
    have h₃ := hm (21/34) (by norm_num)
    norm_num1 at h₁ h₂ h₃
    linear_combination 68*h₁ + 68*h₂ + 5*h₃
  linarith only [he, mul_pos hη hp, ht (21/20) (by norm_num), ht (21/40) (by norm_num),
    ht (21/5) (by norm_num), ht (21/10) (by norm_num), ht (21/17) (by norm_num),
    ht (21/34) (by norm_num)]

private abbrev Fine (n : ℕ) := UnitsAt (2+n)

/-- Reduction of a unit at depth `2+n` to depth two. -/
def amgmProject (n : ℕ) : Fine n →* (ZMod 9)ˣ :=
  Units.map (ZMod.castHom (show 9 ∣ 3^(2+n) from pow_dvd_pow 3 (by omega : 2 ≤ 2+n))
    (ZMod 9)).toMonoidHom

private def gapImage (n e : ℕ) (z : Fine n) : Fine n :=
  Units.map (PadicInt.toZModPow (2+n)).toMonoidHom (phi_isUnit e (liftNat z : ℤ_[3])).unit

private lemma project_val (n : ℕ) (z : Fine n) :
    (amgmProject n z).val = (liftNat z : ZMod 9) := by
  change (z.val : ZMod (3^(2+n))).cast = _
  exact ZMod.cast_eq_val _

private lemma project_gap (n e : ℕ) (z : Fine n) :
    (amgmProject n (gapImage n e z)).val =
      5^e * (1+3*(amgmProject n z).val) := by
  let P := PadicInt.toZModPow (p := 3) 2
  have hg : (amgmProject n (gapImage n e z)).val = P (phi e (liftNat z : ℤ_[3])) := by
    change (PadicInt.toZModPow (2+n) (phi e (liftNat z : ℤ_[3]))).cast = _
    exact PadicInt.cast_toZModPow 2 (2+n) (by omega) _
  have he := congrArg P (phi_spec e (liftNat z : ℤ_[3]))
  simp only [map_mul,map_pow,map_ofNat,map_add,map_one,map_natCast] at he
  rw [hg, project_val, ← he, ← mul_assoc, ← mul_pow, show (5*2:ZMod 9)=1 by decide,
    one_pow, one_mul]

private lemma project_zero (z : Fine 0) : amgmProject 0 z = z := by
  ext
  simpa only [project_val] using ZMod.natCast_zmod_val (z : ZMod 9)

/-- The `h`-th complete block of six gaps in the cyclic geometric law. -/
private def blockWeight (n : ℕ) (h : Fin (3^n)) : ℝ :=
  ((1-(1/64:ℝ))/(1-(1/64:ℝ)^(3^n)))*(1/64:ℝ)^h.val

private lemma block_sum (n : ℕ) : ∑ h : Fin (3^n), blockWeight n h = 1 := by
  simp only [blockWeight, ← mul_sum, Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul_neg (1/64:ℝ) (3^n)
  have hn : (1/64:ℝ)^(3^n) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq (sub_pos.mpr hn).ne', mul_comm]
  exact h

private def withinBlock (i : Fin 6) : ℝ := (32:ℝ)/63 * (1/2:ℝ)^i.val

private def rawFactor (η : ℝ) (v : ZMod 9) : ℝ :=
  (amgmWeight v)⁻¹ * ((amgmWeight v)⁻¹)^η

/-- The fair one-gap Jensen matrix at depth `2+n`. A column pushes a parent
through the affine branches; six consecutive gaps form one block, and
`6 * 3^n = φ(3^(2+n))` is a full period of the denominator. -/
def amgmMatrix (n : ℕ) (η : ℝ) : Matrix (Fine n) (Fine n) ℝ := fun x z =>
  ∑ i : Fin 6, ∑ h : Fin (3^n), if gapImage n (6*h.val+i.val+1) z = x then
    withinBlock i * blockWeight n h * rawFactor η (amgmProject n x).val else 0

private lemma gap_period (n k g : ℕ) (z : Fine n) :
    gapImage n (6*3^n*k+g) z = gapImage n g z := by
  let u := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right (2+n))
  have ht : Nat.totient (3^(2+n)) = 6*3^n := by
    rw [show 2+n=(n+1)+1 by omega,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    rw [pow_succ]; ring
  have hp := ZMod.pow_totient u
  rw [ht] at hp
  have hp' : (2:ZMod (3^(2+n)))^(6*3^n) = 1 := congrArg Units.val hp
  have hg (e : ℕ) : (2:ZMod (3^(2+n)))^e*(gapImage n e z).val = 1+3*z.val := by
    change (2:ZMod (3^(2+n)))^e*PadicInt.toZModPow (2+n) (phi e (liftNat z : ℤ_[3])) = _
    have H := congrArg (PadicInt.toZModPow (2+n)) (phi_spec e (liftNat z : ℤ_[3]))
    simpa only [map_mul,map_pow,map_ofNat,map_one,map_add,map_natCast,liftNat,ZMod.natCast_zmod_val] using H
  have H := hg (6*3^n*k+g)
  have hpow : (2:ZMod (3^(2+n)))^(6*3^n*k+g) = 2^g := by
    rw [pow_add _ _ g,pow_mul _ _ k,hp',one_pow,one_mul]
  rw [hpow] at H
  apply Units.ext
  exact (u.isUnit.pow g).mul_right_inj.mp (H.trans (hg g).symm)

private lemma residue_gap_sum (n : ℕ) (i : Fin 6) (h : Fin (3^n)) :
    HasSum (fun k : ℕ => gapWeight (1/2) (6*3^n*k+(6*h.val+i.val+1)))
      (withinBlock i * blockWeight n h) := by
  let q := (1/64:ℝ)^(3^n)
  have hq : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have H := (hasSum_geometric_of_lt_one (le_of_lt (by dsimp [q]; positivity : 0 < q)) hq).mul_left
    ((1/2:ℝ)*(1/64:ℝ)^h.val*(1/2:ℝ)^i.val)
  rw [show withinBlock i * blockWeight n h = (1/2:ℝ)*(1/64:ℝ)^h.val*(1/2:ℝ)^i.val*(1-q)⁻¹ by
    dsimp [withinBlock,blockWeight,q]; ring]
  apply H.congr
  intro S
  apply sum_congr rfl
  intro k _
  dsimp only
  rw [show 6*3^n*k+(6*h.val+i.val+1) = (6*(3^n*k)+6*h.val+i.val)+1 by ring, gapWeight]
  dsimp only [q]
  rw [pow_add _ _ i.val, pow_add _ _ (6*h.val), pow_mul _ 6 (3^n*k), pow_mul _ 6 h.val,
    show (1/2:ℝ)^6 = 1/64 by norm_num, pow_mul _ (3^n) k]
  ring

/-- Each matrix coefficient groups the actual geometric gap law by its
residue in one full period. Every summand uses the original affine branch. -/
theorem amgmMatrix_eq_fair_gap_sums (n : ℕ) (η : ℝ) (x z : (ZMod (3^(2+n)))ˣ) :
    amgmMatrix n η x z = ∑ i : Fin 6, ∑ h : Fin (3^n), ∑' k : ℕ,
      let e := 6*3^n*k+(6*h.val+i.val+1)
      if PadicInt.toZModPow (2+n) (phi e (z.val.val : ℤ_[3])) = x.val then
        gapWeight (1/2) e * ((amgmWeight (amgmProject n x).val)⁻¹ *
          ((amgmWeight (amgmProject n x).val)⁻¹)^η) else 0 := by
  classical
  unfold amgmMatrix
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro h _
  let g := 6*h.val+i.val+1
  have hb (k : ℕ) : PadicInt.toZModPow (2+n) (phi (6*3^n*k+g) (z.val.val : ℤ_[3])) = x.val
      ↔ gapImage n g z = x := by
    change (gapImage n (6*3^n*k+g) z).val = x.val ↔ _
    rw [gap_period, Units.ext_iff]
  change (if gapImage n g z = x then _ else _) = ∑' k : ℕ,
    if PadicInt.toZModPow (2+n) (phi (6*3^n*k+g) (z.val.val : ℤ_[3])) = x.val then
      gapWeight (1/2) (6*3^n*k+g) * rawFactor η (amgmProject n x).val else 0
  simp_rw [hb]
  split
  · exact ((residue_gap_sum n i h).mul_right _).tsum_eq.symm
  · simp

/-- Uniform averaging over the `3^n` fine atoms above a mod-nine unit. -/
def amgmAverage (n : ℕ) : Matrix (ZMod 9)ˣ (Fine n) ℝ := fun a x =>
  if amgmProject n x = a then (3^n : ℝ)⁻¹ else 0

private lemma gap_class (n : ℕ) (i : Fin 6) (h : Fin (3^n)) (z : Fine n) :
    amgmProject n (gapImage n (6*h.val+i.val+1) z) =
      gapImage 0 (i.val+1) (amgmProject n z) := by
  apply Units.ext
  rw [project_gap, ← project_zero (gapImage 0 _ _), project_gap, project_zero]
  rw [show 6*h.val+i.val+1 = 6*h.val+(i.val+1) by omega, pow_add,pow_mul,
    show (5:ZMod 9)^6 = 1 by decide,one_pow,one_mul]

private lemma coarse_action (n : ℕ) (η : ℝ) (v : (ZMod 9)ˣ → ℝ) (z : Fine n) :
    (∑ x : Fine n, v (amgmProject n x) * amgmMatrix n η x z) =
      ∑ i : Fin 6, withinBlock i * (let a := gapImage 0 (i.val+1) (amgmProject n z)
        rawFactor η a.val * v a) := by
  classical
  simp only [amgmMatrix, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, gap_class]
  rw [← one_mul (withinBlock i * _), ← block_sum n, sum_mul]
  apply sum_congr rfl
  intro h _
  ring

/-- Exact left intertwining, with the counting-to-Haar normalization included. -/
theorem amgm_left_lumping (n : ℕ) (η : ℝ) :
    amgmAverage n * amgmMatrix n η = amgmMatrix 0 η * amgmAverage n := by
  classical
  ext a z
  let v := fun b : (ZMod 9)ˣ => if b = a then (3^n : ℝ)⁻¹ else 0
  change (∑ x : Fine n, v (amgmProject n x) * amgmMatrix n η x z) = _
  rw [coarse_action]
  have h := coarse_action 0 η v (amgmProject n z)
  simp only [project_zero] at h
  rw [← h, Matrix.mul_apply]
  simp [amgmAverage, v, mul_ite, ite_mul, mul_comm]

private def colTwo (η : ℝ) (p : Bool) : ℝ :=
  if p then (4/15)*((21/40:ℝ)^η+(21/10:ℝ)^η)+(1/51)*(21/34:ℝ)^η
  else (1/15)*((21/40:ℝ)^η+(21/10:ℝ)^η)+(16/51)*(21/34:ℝ)^η

private def leftWeight (η : ℝ) (z : (ZMod 9)ˣ) :=
  colTwo η (z.val.val % 3 = 1)

private lemma leftWeight_pos (η : ℝ) (z : (ZMod 9)ˣ) : 0 < leftWeight η z := by
  unfold leftWeight colTwo
  split <;> positivity

private lemma unit_nine (z : (ZMod 9)ˣ) :
    z.val = 1 ∨ z.val = 2 ∨ z.val = 4 ∨ z.val = 5 ∨ z.val = 7 ∨ z.val = 8 := by
  revert z
  decide

private lemma coarse_gap_val (i : Fin 6) (z : (ZMod 9)ˣ) :
    (gapImage 0 (i.val+1) z).val = (5:ZMod 9)^(i.val+1)*(1+3*z.val) := by
  simpa only [project_zero] using project_gap 0 (i.val+1) z

private lemma half_rpow (η x : ℝ) (hx : 0 ≤ x) :
    (2*x)^η = (2:ℝ)^η*x^η := Real.mul_rpow (by norm_num) hx

private lemma coarse_eigen (η : ℝ) (z : (ZMod 9)ˣ) :
    (∑ i : Fin 6, withinBlock i *
      (rawFactor η (gapImage 0 (i.val+1) z).val * leftWeight η (gapImage 0 (i.val+1) z))) =
      amgmRho η * leftWeight η z := by
  have h₁ := half_rpow η (21/40) (by norm_num)
  have h₂ := half_rpow η (21/10) (by norm_num)
  have h₃ := half_rpow η (21/34) (by norm_num)
  norm_num1 at h₁ h₂ h₃
  let table₁ : Fin 6 → ℕ × Bool := ![(40,false),(20,true),(10,false),(5,true),(34,false),(17,true)]
  let table₂ : Fin 6 → ℕ × Bool := ![(34,false),(17,true),(40,false),(20,true),(10,false),(5,true)]
  have rows : ∀ (z : (ZMod 9)ˣ) (i : Fin 6),
      let v := (5:ZMod 9)^(i.val+1)*(1+3*z.val)
      (weightNum v, decide (v.val%3=1)) = (if z.val.val%3=1 then table₁ i else table₂ i) := by
    decide
  let term := fun p : ℕ × Bool => (p.1/21:ℝ)⁻¹ * ((p.1/21:ℝ)⁻¹)^η * colTwo η p.2
  change (∑ i : Fin 6, withinBlock i *
    term (weightNum (gapImage 0 (i.val+1) z).val, decide ((gapImage 0 (i.val+1) z).val.val%3=1))) = _
  simp_rw [coarse_gap_val, rows]
  by_cases hz : z.val.val%3=1 <;>
    norm_num [Fin.sum_univ_succ, withinBlock, term, table₁, table₂, leftWeight, hz, colTwo, amgmRho,
      h₁, h₂, h₃] <;> ring

private lemma all_eigen (n : ℕ) (η : ℝ) (z : Fine n) :
    ∑ x : Fine n, leftWeight η (amgmProject n x)*amgmMatrix n η x z =
      amgmRho η * leftWeight η (amgmProject n z) := by
  rw [coarse_action, coarse_eigen]

private lemma matrix_nonneg (n : ℕ) (η : ℝ) (x z : Fine n) : 0 ≤ amgmMatrix n η x z := by
  unfold amgmMatrix
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro h _
  split
  · have hw : 0 < amgmWeight (amgmProject n x).val := by
      have hp : ∀ z : (ZMod 9)ˣ, 0 < weightNum z.val := by decide
      exact div_pos (by exact_mod_cast hp (amgmProject n x)) (by norm_num)
    have hgap : (1/64:ℝ)^(3^n) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    have hh : 0 < 1-(1/64:ℝ)^(3^n) := sub_pos.mpr hgap
    unfold withinBlock blockWeight rawFactor
    positivity
  · rfl

/-- The upper Collatz–Wielandt characterization of the Perron root.
All inequalities here are against strictly positive left test vectors. -/
def amgmPerronRoot (n : ℕ) (η : ℝ) : ℝ :=
  sInf {r | ∃ v : Fine n → ℝ, (∀ x, 0 < v x) ∧
    ∀ z, ∑ x, v x*amgmMatrix n η x z ≤ r*v z}

/-- The exact Perron factor at every depth `2+n`. The lifted positive left
eigenvector realizes the infimum, and comparison at a minimum ratio bounds
every positive test vector from below. -/
theorem amgm_perron_root_eq (n : ℕ) (η : ℝ) : amgmPerronRoot n η = amgmRho η := by
  classical
  let w := fun x : Fine n => leftWeight η (amgmProject n x)
  have hw (x) : 0 < w x := leftWeight_pos _ _
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨v,hv,h⟩
      have h₀ : 0 ≤ r*v 1 := (sum_nonneg fun x _ => mul_nonneg (hv x).le (matrix_nonneg _ _ _ _)).trans (h 1)
      exact nonneg_of_mul_nonneg_left h₀ (hv 1)
    · exact ⟨w,hw,fun z => (all_eigen n η z).le⟩
  · unfold amgmPerronRoot
    apply le_csInf
    · exact ⟨amgmRho η,w,hw,fun z => (all_eigen n η z).le⟩
    rintro r ⟨v,hv,h⟩
    obtain ⟨z,_,hz⟩ := exists_min_image (univ : Finset (Fine n)) (fun x => v x / w x) univ_nonempty
    let a := v z / w z
    have ha : 0 < a := div_pos (hv z) (hw z)
    have hscale (x) : a*w x ≤ v x := (le_div_iff₀ (hw x)).mp (hz x (mem_univ _))
    have he : a*w z = v z := div_mul_cancel₀ _ (hw z).ne'
    have hcomp : a* (amgmRho η*w z) ≤ r*v z := by
      rw [← all_eigen n η z, mul_sum]
      apply le_trans _ (h z)
      apply sum_le_sum
      intro x _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hscale x) (matrix_nonneg _ _ _ _)
    rw [mul_left_comm, he] at hcomp
    exact (le_of_mul_le_mul_right hcomp (hv z))

/-- The one-step classwise moment recursion expands for every positive
exponent at every depth. -/
theorem amgm_perron_root_gt_one (n : ℕ) {η : ℝ} (hη : 0 < η) : 1 < amgmPerronRoot n η := by
  rw [amgm_perron_root_eq]
  exact rho_gt_one hη

/-- The six unrolled dyadic gap weights really sum to the displayed mod-nine
row weight. At exponent minus one the matrix is the unweighted fair transfer. -/
theorem amgmWeight_eq_fair_row_sum (x : (ZMod 9)ˣ) :
    (∑ z : (ZMod 9)ˣ, amgmMatrix 0 (-1) x z) = amgmWeight x.val := by
  classical
  let ticket := fun (z : (ZMod 9)ˣ) (i : Fin 6) =>
    if (5:ZMod 9)^(i.val+1)*(1+3*z.val)=x.val then 2^(5-i.val) else 0
  have hcount : ∀ a : (ZMod 9)ˣ, (∑ z : (ZMod 9)ˣ, ∑ i : Fin 6,
      if (5:ZMod 9)^(i.val+1)*(1+3*z.val)=a.val then 2^(5-i.val) else 0) = 3*weightNum a.val := by
    decide
  have hc := hcount x
  change (∑ z, ∑ i, ticket z i) = _ at hc
  have hw : 0 < amgmWeight x.val := by
    have H : ∀ a : (ZMod 9)ˣ, 0 < weightNum a.val := by decide
    exact div_pos (by exact_mod_cast H x) (by norm_num)
  have he (i : Fin 6) (z : (ZMod 9)ˣ) :
      gapImage 0 (i.val+1) z=x ↔ (5:ZMod 9)^(i.val+1)*(1+3*z.val)=x.val := by
    rw [← coarse_gap_val, Units.ext_iff]
  have hb (i : Fin 6) : withinBlock i = (↑(2^(5-i.val) : ℕ) : ℝ)/63 := by
    fin_cases i <;> norm_num [withinBlock]
  have hentry (z : (ZMod 9)ˣ) : amgmMatrix 0 (-1) x z = (∑ i, ticket z i : ℕ)/ (63:ℝ) := by
    unfold amgmMatrix
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    change (∑ h : Fin 1, _) = _
    rw [Fin.sum_univ_one]
    norm_num [ticket,Fin.val_zero, blockWeight, rawFactor, project_zero,
      Real.rpow_neg_one, hw.ne',hb,he]
    split <;> simp_all
  simp_rw [hentry]
  rw [← sum_div, ← Nat.cast_sum, hc]
  push_cast
  unfold amgmWeight
  ring

/-- The closed-form factor is a genuine eigenvalue with a positive left
eigenvector and dominates the modulus of every complex left eigenvalue. -/
theorem amgm_perron_eigenvalue (n : ℕ) (η : ℝ) :
    (∃ w : Fine n → ℝ, (∀ x, 0 < w x) ∧
      ∀ z, ∑ x, w x * amgmMatrix n η x z = amgmRho η * w z) ∧
    ∀ (lam : ℂ) (v : Fine n → ℂ), v ≠ 0 →
      (∀ z, ∑ x, v x * (amgmMatrix n η x z : ℂ) = lam * v z) → ‖lam‖ ≤ amgmRho η := by
  classical
  let w := fun x : Fine n => leftWeight η (amgmProject n x)
  have hw (x) : 0 < w x := leftWeight_pos _ _
  refine ⟨⟨w,hw,all_eigen n η⟩,?_⟩
  intro lam v hv he
  obtain ⟨y,hy⟩ : ∃ y, v y ≠ 0 := by simpa only [Ne,funext_iff,Pi.zero_apply,not_forall] using hv
  obtain ⟨z,_,hz⟩ := exists_max_image (univ : Finset (Fine n)) (fun x => ‖v x‖ / w x) univ_nonempty
  let a := ‖v z‖ / w z
  have ha : 0 < a := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hy) (hw y)) (hz y (mem_univ _))
  have hau : a*w z = ‖v z‖ := div_mul_cancel₀ _ (hw z).ne'
  have hscale (x) : ‖v x‖ ≤ a*w x := (div_le_iff₀ (hw x)).mp (hz x (mem_univ _))
  have hbound : ‖lam‖*‖v z‖ ≤ amgmRho η*‖v z‖ := by
    calc
      _ = ‖∑ x, v x*(amgmMatrix n η x z : ℂ)‖ := by rw [he,norm_mul]
      _ ≤ ∑ x, ‖v x*(amgmMatrix n η x z : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ x, a*(w x*amgmMatrix n η x z) := by
        apply sum_le_sum
        intro x _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (matrix_nonneg _ _ _ _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hscale x) (matrix_nonneg _ _ _ _)
      _ = _ := by rw [← mul_sum, all_eigen, mul_left_comm, hau]
  exact le_of_mul_le_mul_right hbound (hau ▸ mul_pos ha (hw z))

/-! ## Finite Haar averages in the run coordinate -/

private lemma coord_add (u v : ℕ) : runCoord (u+v) = runCoord u + 4^u*runCoord v := by
  have h := runCoord_spec (u+v)
  rw [pow_add, ← runCoord_spec v] at h
  nlinarith [runCoord_spec u]

private lemma coord_mod (m a b : ℕ) :
    runCoord a ≡ runCoord b [MOD 3^m] ↔ a ≡ b [MOD 3^m] := by
  wlog hab : b ≤ a generalizing a b
  · rw [Nat.ModEq.comm, this b a (by omega), Nat.ModEq.comm]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [coord_add, Nat.add_modEq_left_iff, Nat.add_modEq_left_iff]
  have hc : (3^m).Coprime (4^b) := ((by decide : Nat.Coprime 3 4).pow_left m).pow_right b
  rw [hc.dvd_mul_left]
  by_cases hk : k = 0
  · simp [hk,runCoord]
  have hy : runCoord k ≠ 0 := by cases k <;> simp_all [runCoord]
  have he : 4^k-1 = 3*runCoord k := by have := runCoord_spec k; omega
  have hv := padicValNat.pow_sub_pow (p := 3) (by decide) (by decide : 1 < 4)
    (by decide) (by decide) hk
  rw [one_pow, he, padicValNat.mul (by decide) hy] at hv
  rw [Nat.pow_dvd_iff_le_padicValNat (by decide) hy, Nat.pow_dvd_iff_le_padicValNat (by decide) hk]
  norm_num at hv
  omega

/-- The power coordinate permutes the residue classes at every depth. -/
theorem runCoord_bijective (m : ℕ) :
    Function.Bijective (fun u : ZMod (3^m) => (runCoord u.val : ZMod (3^m))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro u v huv
  apply ZMod.val_injective
  have h := (coord_mod m _ _).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp huv)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt u.val_lt, Nat.mod_eq_of_lt v.val_lt] using h

private def avg (m : ℕ) (g : ℕ → ℝ) := (∑ u : Fin (3^m), g u.val)/(3:ℝ)^m

private lemma avg_mono (m : ℕ) {G H : ℕ → ℝ} (h : ∀ n, G n ≤ H n) : avg m G ≤ avg m H :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private lemma avg_congr (m : ℕ) {G H : ℕ → ℝ} (h : ∀ n, G n = H n) : avg m G = avg m H :=
  le_antisymm (avg_mono _ fun n => (h n).le) (avg_mono _ fun n => (h n).ge)

private def Period (m : ℕ) (g : ℕ → ℝ) : Prop := ∀ a b, a ≡ b [MOD 3^m] → g a = g b

private lemma avg_perm (m : ℕ) (T : ℕ → ℕ)
    (hT : ∀ a b, T a ≡ T b [MOD 3^m] ↔ a ≡ b [MOD 3^m])
    {G : ℕ → ℝ} (hG : Period m G) : avg m (fun u => G (T u)) = avg m G := by
  let t := fun u : Fin (3^m) => (⟨T u % 3^m, Nat.mod_lt _ (by positivity)⟩ : Fin (3^m))
  have hi : Function.Injective t := by
    intro x y he
    have h := (hT x y).mp (congrArg Fin.val he)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h)
  let e := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  unfold avg
  congr 1
  apply Fintype.sum_equiv e
  intro x
  apply hG
  exact (Nat.mod_mod _ _).symm

private lemma avg_affine (m b a : ℕ) (ha : a.Coprime 3) {G : ℕ → ℝ} (hp : Period m G) :
    avg m (fun x => G (b+a*x)) = avg m G := by
  apply avg_perm _ _ _ hp
  intro x y
  constructor
  · exact fun h => (Nat.ModEq.add_left_cancel' b h).cancel_left_of_coprime ((ha.pow_right m).symm)
  · exact fun h => (h.mul_left a).add_left b

private lemma avg_split (m k : ℕ) (G : ℕ → ℝ) :
    avg (m+k) G = avg k (fun b => avg m (fun t => G (b+3^k*t))) := by
  unfold avg
  rw [Fin.sum_univ_eq_sum_range G, pow_add, ← Fin.sum_univ_eq_sum_range, pow_add]
  have h := (finProdFinEquiv (m := 3^m) (n := 3^k)).sum_comp (fun x => G x.val)
  rw [← h, Fintype.sum_prod_type, sum_comm, ← sum_div]
  change (∑ b : Fin (3^k), ∑ t : Fin (3^m), G (b.val+3^k*t.val))/((3:ℝ)^m*3^k) = _
  ring

private def flag (p : Prop) : ℝ := by classical exact if p then 1 else 0

private lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  classical
  unfold flag
  split_ifs <;> simp_all

private lemma avg_zmod (m : ℕ) (G : ℕ → ℝ) :
    avg m G = (∑ x : ZMod (3^m), G x.val)/(3:ℝ)^m := by
  unfold avg
  congr 1
  apply Fintype.sum_equiv (ZMod.finEquiv (3^m)).toEquiv
  intro x
  congr 1
  have h (n : ℕ) [NeZero n] (a : Fin n) : a.val = (ZMod.finEquiv n a).val := by
    cases n with
    | zero => exact Fin.elim0 a
    | succ k => rfl
  exact h _ x

private def tailFlag (m : ℕ) (s : ℝ) (x : ℕ) := flag (f m (x : ℤ_[3]) < s)

private lemma tail_period (m : ℕ) (s : ℝ) : Period m (tailFlag m s) := by
  intro a b h
  simp only [tailFlag, f_eq_mod h]

private lemma class_period (m b : ℕ) {G : ℕ → ℝ} (hg : Period (m+1) G) :
    Period m (fun t => G (b+3*t)) := by
  intro x y h
  apply hg
  rw [pow_succ, mul_comm]
  exact (h.mul_left' 3).add_left b

private def unitAvg (m : ℕ) (G : ℕ → ℝ) :=
  (∑ u : UnitsAt m, G (liftNat u)) / Fintype.card (UnitsAt m)

private lemma tail_avg (m : ℕ) (s : ℝ) : unitTailProb m s = unitAvg m (tailFlag m s) := by
  classical
  simp [unitTailProb, unitAvg, tailFlag, flag]

private lemma unit_classes (m : ℕ) (G : ℕ → ℝ) :
    unitAvg (m+1) G = (avg m (fun t => G (1+3*t)) + avg m (fun t => G (2+3*t)))/2 := by
  let label := fun x : Fin 2 × Fin (3^m) => 1+x.1.val+3*x.2.val
  have hlt (x) : label x < 3^(m+1) := by
    have h₁ := x.1.isLt
    have h₂ := x.2.isLt
    dsimp only [label]; rw [pow_succ]; omega
  have hcop (x) : (label x).Coprime (3^(m+1)) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    dsimp [label]
    have := x.1.isLt
    omega
  let T := fun x => ZMod.unitOfCoprime (label x) (hcop x)
  have hval (x) : liftNat (T x) = label x := by
    change ((↑(label x) : ZMod (3^(m+1))).val) = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hlt x)]
  have hc : Fintype.card (UnitsAt (m+1)) = 2*3^m := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    omega
  let e := Equiv.ofBijective T ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y he
      have hh := congrArg liftNat he
      rw [hval,hval] at hh
      have h₁ := x.1.isLt
      have h₂ := y.1.isLt
      dsimp only [label] at hh
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),
    by simp [hc]⟩)
  have hsum := e.sum_comp (fun u => G (liftNat u))
  change (∑ x, G (liftNat (T x))) = _ at hsum
  simp_rw [hval] at hsum
  unfold unitAvg avg
  rw [← hsum, hc, Fintype.sum_prod_type, Fin.sum_univ_two]
  dsimp [label]
  push_cast
  ring

/-! ## Repulsion and the weighted parent bound -/

private def nextUnit (x : ℕ) := if x%3=1 then 4*x+1 else 16*x+5

/-- Probability of two consecutive unit positions below the threshold, starting
with uniform unit Haar in the output coordinate. -/
def pairTroughProb (m : ℕ) (s : ℝ) : ℝ :=
  unitAvg m (fun x => flag (f m (x:ℤ_[3]) < s ∧ f m (nextUnit x : ℤ_[3]) < s))

private lemma coord_mod_three (u : ℕ) : runCoord u % 3 = u % 3 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [runCoord]; omega

/-- Averaging consecutive unit output coordinates agrees with averaging the
actual adjacent unit positions in the exponential ordering. -/
theorem pairTroughProb_eq_run_positions {m : ℕ} (hm : 0 < m) (s : ℝ) :
    pairTroughProb m s = (∑ u : (ZMod (3^m))ˣ,
      flag (f m (runCoord (liftNat u) : ℤ_[3]) < s ∧
        f m (runCoord (if liftNat u%3=1 then liftNat u+1 else liftNat u+2) : ℤ_[3]) < s)) /
          Fintype.card (UnitsAt m) := by
  classical
  have hc (u : UnitsAt m) : (runCoord (liftNat u)).Coprime (3^m) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    intro h
    exact lift_coprime hm u ((coord_mod_three _).symm.trans (Nat.mod_eq_zero_of_dvd h))
  let T := fun u : UnitsAt m => ZMod.unitOfCoprime (runCoord (liftNat u)) (hc u)
  have hv (u) : liftNat (T u) = runCoord (liftNat u) % 3^m := ZMod.val_natCast _ _
  have hi : Function.Injective T := by
    intro u v he
    apply Units.ext
    apply ZMod.val_injective
    have h := congrArg liftNat he
    rw [hv,hv] at h
    have hh := (coord_mod m _ _).mp h
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt u.val.val_lt, Nat.mod_eq_of_lt v.val.val_lt] using hh
  let e := Equiv.ofBijective T ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  unfold pairTroughProb unitAvg
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro u
  have h : liftNat (T u) ≡ runCoord (liftNat u) [MOD 3^m] := by
    rw [hv]; exact Nat.mod_mod _ _
  have h₃ := h.of_dvd (dvd_pow_self 3 hm.ne')
  change liftNat (T u)%3 = _ at h₃
  rw [coord_mod_three] at h₃
  change flag _ = flag (f m (liftNat (T u) : ℤ_[3]) < s ∧ f m (nextUnit (liftNat (T u)) : ℤ_[3]) < s)
  rw [f_eq_mod h]
  unfold nextUnit
  rw [h₃]
  split
  · rw [runCoord, f_eq_mod ((h.mul_left 4).add_right 1)]
  · rw [runCoord,runCoord, f_eq_mod ((h.mul_left 16).add_right 5)]
    rw [show 4*(4*runCoord (liftNat u)+1)+1=16*runCoord (liftNat u)+5 by ring]

private lemma half_step (m x : ℕ) (hx : x%3=1) :
    f (m+1) (↑(2*x : ℕ)) = 2*f (m+1) (x:ℤ_[3]) := by
  have h := fair_step_nat m x
  rw [if_neg (by omega)] at h
  linarith

private lemma split_le (m x : ℕ) (hx : x%3=2) :
    f m (↑((2*x-1)/3 : ℕ)) ≤ (2/3)*f (m+1) (x:ℤ_[3]) := by
  have h := fair_step_nat m x
  rw [if_pos hx] at h
  linarith [fair_nonneg (m+1) (↑(2*x : ℕ))]

private def evenClass (x : ℕ) := if x%3=1 then 2*x else x
private def doubleCost (x : ℕ) : ℝ := if x%3=1 then 2 else 1

private lemma double_eq (m x : ℕ) :
    f (m+1) (evenClass x : ℤ_[3]) = doubleCost x * f (m+1) (x:ℤ_[3]) := by
  unfold evenClass doubleCost
  split
  · exact half_step _ _ ‹_›
  · simp

private def chosenParent (x : ℕ) := (2*evenClass x-1)/3

private lemma parent_le (m x : ℕ) (hx : x%3 ≠ 0) :
    f (m+1) (evenClass (chosenParent x) : ℤ_[3]) ≤
      doubleCost (chosenParent x) * (2/3) * doubleCost x * f (m+2) (x:ℤ_[3]) := by
  have h := split_le (m+1) (evenClass x) (by unfold evenClass; split <;> omega)
  rw [double_eq] at h
  rw [double_eq]
  have hpos : 0 ≤ doubleCost (chosenParent x) := by unfold doubleCost; split <;> norm_num
  exact (mul_le_mul_of_nonneg_left h hpos).trans_eq (by unfold chosenParent; ring)

private def classTwoTail (m : ℕ) (s : ℝ) := avg m (fun t => tailFlag (m+1) s (2+3*t))

private lemma two_tails (m : ℕ) (s : ℝ) :
    unitTailProb (m+1) s = (classTwoTail m (2*s)+classTwoTail m s)/2 := by
  rw [tail_avg, unit_classes]
  unfold classTwoTail
  congr 2
  calc
    _ = avg m (fun t => tailFlag (m+1) (2*s) (2+3*(0+2*t))) := by
      apply avg_congr
      intro t
      have h := half_step m (1+3*t) (by omega)
      rw [show 2*(1+3*t) = 2+3*(0+2*t) by omega] at h
      unfold tailFlag
      congr 1
      exact propext (by constructor <;> intro ht <;> linarith only [ht,h])
    _ = _ := avg_affine m 0 2 (by decide) (class_period m 2 (tail_period _ _))

private def rowData : Fin 2 → Fin 3 → ℕ × ℕ × ℕ :=
  ![![(8,0,8),(2,3,8),(4,12,16)], ![(4,0,4),(4,37,64),(2,1,2)]]

private def pairTest (m : ℕ) (s : ℝ) (x : ℕ) :=
  flag (f m (x:ℤ_[3]) < s ∧ f m (nextUnit x : ℤ_[3]) < s)

private lemma pair_row (m : ℕ) (s : ℝ) (i : Fin 2) (r : Fin 3) :
    avg m (fun t => pairTest (m+2) s (1+i.val+3*(r.val+3*t))) ≤
      classTwoTail m ((rowData i r).1*s/3) := by
  let d := rowData i r
  have hc : d.2.2.Coprime 3 := by fin_cases i <;> fin_cases r <;> decide
  rw [classTwoTail, ← avg_affine m d.2.1 d.2.2 hc (class_period m 2 (tail_period _ _))]
  apply avg_mono
  intro t
  apply flag_mono
  rintro ⟨hl,hr⟩
  let x := 1+i.val+3*(r.val+3*t)
  let z := if (i.val=0 ∧ r.val≠0) ∨ (i.val=1 ∧ r.val=1) then nextUnit x else x
  have hz : f (m+2) (z:ℤ_[3]) < s := by dsimp only [z]; split <;> assumption
  let parents : Fin 2 → Fin 3 → ℕ × ℕ :=
    ![![(1,12),(11,24),(19,24)], ![(1,6),(113,192),(5,6)]]
  have hpar : chosenParent z = (parents i r).1 + (parents i r).2*t := by
    fin_cases i <;> fin_cases r <;>
      norm_num [parents,z,x,nextUnit,chosenParent,evenClass,Nat.add_mod,Nat.mul_mod] <;>
      (apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 3); apply Nat.sub_eq_of_eq_add; ring)
  have hdata : z%3 ≠ 0 ∧ evenClass (chosenParent z) = 2+3*(d.2.1+d.2.2*t) ∧
      doubleCost (chosenParent z) * 2 * doubleCost z = d.1 := by
    rw [hpar]
    fin_cases i <;> fin_cases r <;>
      norm_num [z,x,d,rowData,parents,nextUnit, evenClass, doubleCost,
        Nat.add_mod, Nat.mul_mod] <;>
      omega
  obtain ⟨hu,he,hw⟩ := hdata
  have h := parent_le m z hu
  rw [he] at h
  have hp (a) : 0 < doubleCost a := by unfold doubleCost; split <;> norm_num
  nlinarith only [h, hw, mul_pos (mul_pos (hp (chosenParent z)) (hp z)) (sub_pos.mpr hz),
    congrArg (fun a : ℝ => a*s) hw]

/-- A pair of low unit neighbors forces a parent below one of two thresholds;
the two smaller-threshold contributions carry total weight two thirds. -/
theorem pair_trough_le_weighted_parent {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    pairTroughProb m s ≤ (1/3)*unitTailProb (m-1) (4*s/3) +
      (2/3)*unitTailProb (m-1) (2*s/3) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  change unitAvg (k+2) (pairTest (k+2) s) ≤ _
  rw [unit_classes, avg_split k 1, avg_split k 1, show k+2-1=k+1 by omega,
    two_tails, two_tails]
  have h₁ := pair_row k s 0 0
  have h₂ := pair_row k s 0 1
  have h₃ := pair_row k s 0 2
  have h₄ := pair_row k s 1 0
  have h₅ := pair_row k s 1 1
  have h₆ := pair_row k s 1 2
  dsimp only [rowData, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h₁ h₂ h₃ h₄ h₅ h₆
  change (avg 1 _ + avg 1 _)/2 ≤ _
  have avg_one (G : ℕ → ℝ) : avg 1 G = (G 0 + G 1 + G 2)/3 := by
    change (∑ t : Fin 3, G t.val)/3^1 = _
    rw [Fin.sum_univ_three, pow_one]; rfl
  rw [avg_one, avg_one]
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  rw [show 2*(4*s/3) = 8*s/3 by ring, show 2*(2*s/3) = 4*s/3 by ring]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

/-! ## Two-sided comparison of run and tail probabilities -/

private lemma avg_const (m : ℕ) (a : ℝ) : avg m (fun _ => a) = a := by
  simp [avg, mul_comm]

private lemma avg_mul (m : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    avg m (fun x => c*g x) = c*avg m g := by simp [avg, ← mul_sum, mul_div_assoc]

private lemma uavg_mono (m : ℕ) {g h : ℕ → ℝ} (H : ∀ x, g x ≤ h x) :
    unitAvg m g ≤ unitAvg m h :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => H (liftNat x)) (Nat.cast_nonneg _)

private lemma uavg_mul (m : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    unitAvg m (fun x => c*g x) = c*unitAvg m g := by simp [unitAvg, ← mul_sum, mul_div_assoc]

private lemma unit_refine {m : ℕ} (hm : 0 < m) (k : ℕ) (g : ℕ → ℝ) :
    unitAvg (m+k) g = unitAvg m (fun b => avg k (fun t => g (b+3^m*t))) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [show r+1+k = (k+r)+1 by omega, unit_classes, unit_classes, avg_split k r, avg_split k r]
  congr 2 <;> apply avg_congr <;> intro b <;> apply avg_congr <;> intro t <;> congr 1 <;> rw [pow_succ] <;> ring

private lemma child_avg (m b : ℕ) :
    avg 1 (fun i => f (m+1) (↑(b+3^m*i : ℕ))) = f m (b:ℤ_[3]) := by
  classical
  let q := 3^m
  have hq : 0 < q := by dsimp [q]; positivity
  have reduced (a : ℕ) (ha : a < q) :
      avg 1 (fun i => f (m+1) (↑(a+q*i : ℕ))) = f m (a:ℤ_[3]) := by
    let c := fun i : Fin 3 => (↑(a+q*i.val) : ZMod (3^(m+1)))
    have hval (i) : (c i).val = a+q*i.val := by
      apply ZMod.val_natCast_of_lt
      rw [pow_succ]
      have := i.isLt
      change a+q*i.val < q*3
      nlinarith [Nat.mul_le_mul_left q (by omega : i.val ≤ 2)]
    have hmem (z : ZMod (3^(m+1))) :
        z ∈ children m (a:ℤ_[3]) ↔ z.val % q = a := by
      unfold children
      simp only [mem_filter, mem_univ, true_and]
      change PadicInt.toZModPow m (z.val : ℤ_[3]) = PadicInt.toZModPow m (a : ℤ_[3]) ↔ _
      rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff']
      rw [Nat.mod_eq_of_lt ha]
    have hsum : (∑ i : Fin 3, cylMass (1/2) (m+1) (↑(a+q*i.val : ℕ))) =
        ∑ z ∈ children m (a:ℤ_[3]), cylMass (1/2) (m+1) (z.val:ℤ_[3]) := by
      apply sum_bij (fun i _ => c i)
      · intro i _
        rw [hmem,hval,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
      · intro i _ j _ hij
        have he := congrArg ZMod.val hij
        rw [hval,hval] at he
        exact Fin.ext (by nlinarith [Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)])
      · intro z hz
        have hz' := (hmem z).mp hz
        have hlt := z.val_lt
        have hlt' : z.val < q*3 := hlt.trans_eq (pow_succ _ _)
        let t : Fin 3 := ⟨z.val/q,(Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [mul_comm] using hlt')⟩
        refine ⟨t,mem_univ _,ZMod.val_injective _ ?_⟩
        rw [hval, ← hz']
        exact Nat.mod_add_div _ _
      · intro i _
        rw [hval]
    rw [cylMass_consistency (by norm_num) (by norm_num)] at hsum
    change (∑ i : Fin 3, ((2/3:ℝ)*3^(m+1))*cylMass (1/2) (m+1) (↑(a+q*i.val : ℕ))) / 3^1 = _
    rw [← mul_sum,hsum]
    unfold f cylDensity
    rw [pow_succ]
    ring
  let G := fun t : ℕ => f (m+1) (↑(b%q+q*t : ℕ))
  have hp : Period 1 G := by
    intro t v h
    apply f_eq_mod
    rw [pow_succ]
    exact ((show t ≡ v [MOD 3] from h).mul_left' q).add_left _
  calc
    _ = avg 1 (fun t => G (b/q+1*t)) := by
      apply avg_congr
      intro t
      simp only [G, q, one_mul, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
    _ = avg 1 G := avg_affine _ _ _ (by decide) hp
    _ = f m (b:ℤ_[3]) := (reduced _ (Nat.mod_lt _ hq)).trans (fair_reduce _ _).symm

private lemma descendant_avg (m k b : ℕ) :
    avg k (fun i => f (m+k) (↑(b+3^m*i : ℕ))) = f m (b:ℤ_[3]) := by
  induction k with
  | zero => simp [avg]
  | succ k ih =>
    rw [show k+1=1+k by omega, avg_split]
    apply Eq.trans _ ih
    apply avg_congr
    intro t
    convert child_avg (m+k) (b+3^m*t) using 1
    apply congrArg (avg 1)
    funext i
    rw [show m+(1+k)=m+k+1 by omega]
    congr 2
    ring

private lemma tail_child {m : ℕ} (hm : 0 < m) (s : ℝ) :
    unitTailProb m s ≤ 3*unitTailProb (m+1) s := by
  rw [tail_avg,tail_avg,unit_refine hm, ← uavg_mul]
  apply uavg_mono
  intro b
  have h := child_avg m b
  let a := fun i : Fin 3 => f (m+1) (↑(b+3^m*i.val : ℕ))
  change (∑ i, a i)/3^1 = _ at h
  change flag (f m (b:ℤ_[3]) < s) ≤ 3*((∑ i : Fin 3, flag (a i < s))/3^1)
  rw [pow_one] at h ⊢
  rw [show 3*((∑ i : Fin 3, flag (a i < s))/3) = ∑ i : Fin 3, flag (a i < s) by ring]
  classical
  by_cases hb : f m (b:ℤ_[3]) < s
  · obtain ⟨i,hi⟩ : ∃ i, a i < s := by
      by_contra! hn
      have H := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => hn i)
      simp at H
      linarith only [H,h,hb]
    rw [flag, if_pos hb]
    apply (show (1:ℝ) = flag (a i<s) by simp [flag,hi]).trans_le
    exact single_le_sum (f := fun i : Fin 3 => flag (a i<s)) (fun i _ => by unfold flag; split <;> norm_num) (mem_univ i)
  · simp only [flag, if_neg hb]
    exact sum_nonneg fun i _ => by split <;> norm_num

private lemma tail_descendants {m : ℕ} (hm : 0 < m) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    unitTailProb m s ≤ 2*unitTailProb (m+k) (2*s) := by
  rw [tail_avg, tail_avg, unit_refine hm, ← uavg_mul]
  apply uavg_mono
  intro b
  let F := fun i : ℕ => f (m+k) (↑(b+3^m*i : ℕ))
  let T := fun i : ℕ => flag (F i < 2*s)
  have ht (i) : 2*s*(1-T i) ≤ F i := by
    dsimp [T,flag]
    split <;> linarith [fair_nonneg (m+k) (↑(b+3^m*i : ℕ))]
  have hav := descendant_avg m k b
  change avg k F = _ at hav
  change flag (f m (b:ℤ_[3]) < s) ≤ 2*avg k T
  by_cases hb : f m (b:ℤ_[3]) < s
  · simp only [flag, if_pos hb]
    have HH := avg_mono k ht
    rw [avg_mul, hav] at HH
    have hc : avg k (fun i => 1-T i) = 1-avg k T := by
      unfold avg
      rw [sum_sub_distrib, sub_div]
      simp
    rw [hc] at HH
    nlinarith
  · rw [flag, if_neg hb]
    have hn : 0 ≤ avg k T := by
      rw [← avg_const k 0]
      apply avg_mono
      intro i
      dsimp [T,flag]
      split <;> norm_num
    linarith

private def shiftY (x k : ℕ) := 4^k*x+runCoord k

private lemma coord_shift (u k : ℕ) : runCoord (u+k) = shiftY (runCoord u) k := by
  rw [Nat.add_comm, coord_add]
  simp only [shiftY, Nat.add_comm]

private def runEvent (m K : ℕ) (s : ℝ) (x : ℕ) : Prop :=
  ∀ k < K, shiftY x k % 3 ≠ 0 → f m (shiftY x k : ℤ_[3]) < s

private lemma run_period {m : ℕ} (hm : 0 < m) (K : ℕ) (s : ℝ) :
    Period m (fun x => flag (runEvent m K s x)) := by
  intro a b h
  apply congrArg flag
  apply propext
  have he (k) : shiftY a k ≡ shiftY b k [MOD 3^m] :=
    (h.mul_left (4^k)).add_right (runCoord k)
  have h₃ (k) := (he k).of_dvd (dvd_pow_self 3 hm.ne')
  unfold runEvent
  simp_rw [show ∀ k, shiftY a k % 3 = shiftY b k % 3 from h₃, fun k => f_eq_mod (he k)]

private lemma run_avg_raw (m K : ℕ) (s : ℝ) :
    uRunProb m K s = avg m (fun u => flag (runEvent m K s (runCoord u))) := by
  classical
  rw [avg_zmod]
  simp [uRunProb,flag,runEvent,← coord_shift]

private lemma run_avg {m : ℕ} (hm : 0 < m) (K : ℕ) (s : ℝ) :
    uRunProb m K s = avg m (fun x => flag (runEvent m K s x)) := by
  rw [run_avg_raw]
  exact avg_perm m runCoord (coord_mod m) (run_period hm K s)

private lemma growth_four (m k x : ℕ) :
    f (m+1) (↑(4^k*x : ℕ)) ≤ (4:ℝ)^k*f (m+1) (x:ℤ_[3]) := by
  have hd (n : ℕ) : f (m+1) (↑(2*n : ℕ)) ≤ 2*f (m+1) (n:ℤ_[3]) := by
    have h := fair_step_nat m n
    split_ifs at h <;> linarith [fair_nonneg m (↑((2*n-1)/3 : ℕ))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show 4^k*4*x=2*(2*(4^k*x)) by ring]
    linarith only [hd (2*(4^k*x)),hd (4^k*x),ih]

private lemma term_le (m t k : ℕ) :
    f m (shiftY (1+2*t) k : ℤ_[3]) ≤ (2/3)*4^k*f (m+1) (↑(2+3*t : ℕ)) := by
  let x := 2+3*t
  have hmod : 4^k ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow k
  have h : (4^k*x)%3=2 := by
    rw [Nat.mul_mod,hmod]
    simp [x]
  have hc : (2*(4^k*x)-1)/3 = shiftY (1+2*t) k := by
    have h' : 2*(4^k*x) = 1+3*shiftY (1+2*t) k := by
      dsimp [x,shiftY]
      linarith only [runCoord_spec k]
    omega
  have hp := split_le m (4^k*x) h
  rw [hc] at hp
  linarith only [hp,growth_four m k x]

private lemma classTwo_mono (m : ℕ) {s t : ℝ} (h : s ≤ t) :
    classTwoTail m s ≤ classTwoTail m t :=
  avg_mono m fun _ => flag_mono (fun hh => lt_of_lt_of_le hh h)

private lemma tail_nonpos (m : ℕ) {s : ℝ} (h : s ≤ 0) : unitTailProb m s = 0 := by
  classical
  simp [unitTailProb]
  intro x
  exact h.trans (fair_nonneg _ _)

/-- A single low child cylinder forces a whole run of low unit positions.
The child-to-parent comparison contributes the factor three. -/
theorem runProb_ge_tail {m : ℕ} (hm : 0 < m) (K : ℕ) (s : ℝ) :
    (1/3)*unitTailProb m (3*(4:ℝ)⁻¹^K*s) ≤ uRunProb m K s := by
  by_cases hs : 0 ≤ s
  · let a := 3*(4:ℝ)⁻¹^K*s
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hchild := tail_child hm a
    have hq : unitTailProb (m+1) a ≤ classTwoTail m (2*a) := by
      rw [two_tails]
      linarith only [classTwo_mono m (show a ≤ 2*a by linarith)]
    have hr : classTwoTail m (2*a) ≤ uRunProb m K s := by
      rw [run_avg hm, ← avg_affine m 1 2 (by decide) (run_period hm K s)]
      apply avg_mono
      intro t
      apply flag_mono
      intro hx k hk _
      have hterm := term_le m t k
      have hx' : f (m+1) (↑(2+3*t : ℕ)) < 2*a := hx
      have hpos : (0:ℝ) < (2/3)*4^k := by positivity
      apply hterm.trans_lt
      apply (mul_lt_mul_of_pos_left hx' hpos).trans_le
      have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (show k+1 ≤ K by omega)
      rw [pow_succ] at hpow
      dsimp only [a]
      rw [inv_pow]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hs]
    change 1/3 * unitTailProb m a ≤ _
    linarith only [hchild,hq,hr]
  · rw [tail_nonpos m (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hs)),mul_zero]
    unfold uRunProb
    positivity

private lemma mean_mark (l d b : ℕ) (hb : b < 3^d) (G : ℕ → ℝ) :
    (3:ℝ)^d * avg (l+d) (fun x => if x%3^d=b then G x else 0) =
      avg l (fun t => G (b+3^d*t)) := by
  rw [avg_split]
  let j : Fin (3^d) := ⟨b,hb⟩
  have h (i : Fin (3^d)) :
      avg l (fun t => if (i.val+3^d*t)%3^d=b then G (i.val+3^d*t) else 0) =
        if i=j then avg l (fun t => G (b+3^d*t)) else 0 := by
    by_cases he : i=j
    · subst i
      simp [j,Nat.mod_eq_of_lt hb]
    · have hne : i.val ≠ b := fun H => he (Fin.ext H)
      simp [Nat.mod_eq_of_lt i.isLt,hne,he,avg_const]
  unfold avg at h ⊢
  simp_rw [h]
  simp
  field_simp

private lemma gap_one_chain (l j n : ℕ) (hn : 0 < n) :
    f (l+1) (↑(3*(2^j*n)-1 : ℕ)) ≤ (2/3:ℝ)^j *
      f (l+(j+1)) (↑(3^(j+1)*n-1 : ℕ)) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    let t := 3^(j+1)*n
    have ht : 0 < t := by dsimp [t]; positivity
    have hx := split_le (l+(j+1)) (3*t-1) (by omega)
    rw [show (2*(3*t-1)-1)/3=2*t-1 by omega] at hx
    have h := ih (2*n) (by omega)
    rw [show 3^(j+1)*(2*n)=2*t by dsimp [t]; ring] at h
    rw [show 3*(2^(j+1)*n)=3*(2^j*(2*n)) by ring]
    rw [show 3^(j+1+1)*n=3*t by dsimp [t]; ring]
    change _ ≤ (2/3:ℝ)^(j+1)*f ((l+(j+1))+1) (↑(3*t-1 : ℕ))
    exact h.trans ((mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ (2/3:ℝ)^j)).trans_eq (by ring))

private lemma residue_visit (d u b : ℕ) (hb : b < 3^d) :
    ∃ k : Fin (3^d), runCoord (u+k.val) % 3^d = b := by
  obtain ⟨v,hv⟩ := (runCoord_bijective d).surjective (↑b)
  let z : ZMod (3^d) := v-u
  let k : Fin (3^d) := ⟨z.val,z.val_lt⟩
  have h : u+k.val ≡ v.val [MOD 3^d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [k,z]
  refine ⟨k, ?_⟩
  have hh := (coord_mod d _ _).mpr h
  have hval := (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
  exact Eq.trans (hh.trans hval) (Nat.mod_eq_of_lt hb)

private lemma run_marked {m j K : ℕ} (hj : j < m) (hK : 3^(j+1) ≤ K) (s : ℝ) :
    uRunProb m K s ≤ (3:ℝ)^(j+1)*avg m (fun x =>
      if x%3^(j+1)=3^(j+1)-1 then tailFlag m s x else 0) := by
  classical
  let D := 3^(j+1)
  let b := D-1
  let G := fun x : ℕ => if x%D=b then tailFlag m s x else 0
  have hp : Period m G := by
    intro a z h
    dsimp only [G]
    rw [mod_down (by omega : j+1 ≤ m) h, tail_period m s _ _ h]
  have hG (x) : 0 ≤ G x := by dsimp [G,tailFlag,flag]; split_ifs <;> norm_num
  have hpoint (u : ℕ) :
      flag (runEvent m K s (runCoord u)) ≤ ∑ k : Fin D, G (runCoord (u+k.val)) := by
    by_cases h : runEvent m K s (runCoord u)
    · rw [flag, if_pos h]
      obtain ⟨k,hk⟩ := residue_visit (j+1) u b (by dsimp [b,D]; have := pow_pos (by decide : 0<3) (j+1); omega)
      change runCoord (u+k.val)%D=b at hk
      have hb : b%3=2 := by dsimp [b,D]; rw [pow_succ]; have := pow_pos (by decide : 0<3) j; omega
      have hunit : runCoord (u+k.val)%3≠0 := by
        have H : runCoord (u+k.val) ≡ b [MOD D] := by
          change _ % D = b % D
          rw [hk, Nat.mod_eq_of_lt (show b<D by dsimp [b,D]; have := pow_pos (by decide : 0<3) (j+1); omega)]
        exact fun he => by have hh := H.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero j)); change _ % 3 = _ % 3 at hh; omega
      have ht := h k.val (lt_of_lt_of_le k.isLt hK) (by rwa [← coord_shift])
      rw [← coord_shift] at ht
      calc
        (1:ℝ) = G (runCoord (u+k.val)) := by simp [G,hk,tailFlag,flag,ht]
        _ ≤ _ := single_le_sum (f := fun i : Fin D => G (runCoord (u+i.val))) (fun i _ => hG _) (mem_univ k)
    · rw [flag, if_neg h]
      exact sum_nonneg fun k _ => hG _
  rw [run_avg_raw]
  apply (avg_mono _ hpoint).trans_eq
  have ht (k : Fin D) :
      avg m (fun u => G (runCoord (u+k.val))) = avg m G := by
    have hperm a z : runCoord (a+k.val) ≡ runCoord (z+k.val) [MOD 3^m] ↔ a ≡ z [MOD 3^m] := by
      rw [coord_mod]
      exact ⟨Nat.ModEq.add_right_cancel' _, fun h => h.add_right _⟩
    exact avg_perm _ _ hperm hp
  change avg m (fun u => ∑ k : Fin D, G (runCoord (u+k.val))) = 3^(j+1)*avg m G
  have hsum : avg m (fun u => ∑ k : Fin D, G (runCoord (u+k.val))) =
      ∑ k : Fin D, avg m (fun u => G (runCoord (u+k.val))) := by
    unfold avg
    rw [sum_comm, sum_div]
  rw [hsum]
  simp [ht,D]

/-- In a run of length at least `3^(j+1)`, a visit to the cylinder of
minus one admits `j` gap-one steps. The last extra digit keeps the endpoint
a unit, and averaging the descendants returns the bound to depth `m`. -/
theorem runProb_le_tail {m K j : ℕ} (hj : j < m) (hK : 3^(j+1) ≤ K) (s : ℝ) :
    uRunProb m K s ≤ 4*unitTailProb m (2*(2/3:ℝ)^j*s) := by
  obtain ⟨l,hm⟩ := Nat.exists_eq_add_of_le' (show j+1 ≤ m by omega)
  subst m
  let t := (2/3:ℝ)^j*s
  have hrun := run_marked hj hK s
  rw [mean_mark l (j+1) _ (by have := pow_pos (by decide : 0<3) (j+1); omega)] at hrun
  have hclass : (avg l fun x => tailFlag (l+(j+1)) s ((3^(j+1)-1)+3^(j+1)*x)) ≤
      classTwoTail l t := by
    unfold classTwoTail
    rw [← avg_affine l (2^j-1) (2^j) ((by decide : Nat.Coprime 2 3).pow_left j)
      (class_period l 2 (tail_period _ _))]
    apply avg_mono
    intro x
    apply flag_mono
    intro hx
    have hh := gap_one_chain l j (x+1) (by omega)
    have h₃ := pow_pos (by decide : 0<3) (j+1)
    have h₂ := pow_pos (by decide : 0<2) j
    rw [show 3^(j+1)*(x+1)-1=3^(j+1)-1+3^(j+1)*x by rw [Nat.mul_add]; omega,
      show 3*(2^j*(x+1))-1=2+3*(2^j-1+2^j*x) by rw [Nat.mul_add]; omega] at hh
    exact hh.trans_lt (mul_lt_mul_of_pos_left hx (by positivity))
  have hQ : classTwoTail l t ≤ 2*unitTailProb (l+1) t := by
    rw [two_tails]
    have hp : 0 ≤ classTwoTail l (2*t) := by
      unfold classTwoTail
      rw [← avg_const l 0]
      apply avg_mono
      intro x
      dsimp [tailFlag,flag]
      split <;> norm_num
    linarith
  have he : l+(j+1) = (l+1)+j := by omega
  by_cases ht : 0 < t
  · have h := tail_descendants (m := l+1) (by omega) j ht
    rw [← he] at h
    change uRunProb (l+(j+1)) K s ≤ _
    rw [show 2*(2/3:ℝ)^j*s = 2*t by dsimp [t]; ring]
    linarith only [hrun,hclass,hQ,h]
  · rw [tail_nonpos (l+1) (le_of_not_gt ht)] at hQ
    have hp : 0 ≤ unitTailProb (l+(j+1)) (2*(2/3:ℝ)^j*s) := by unfold unitTailProb; positivity
    linarith only [hrun,hclass,hQ,hp]

end Langlands.SyracuseMeasureBook
