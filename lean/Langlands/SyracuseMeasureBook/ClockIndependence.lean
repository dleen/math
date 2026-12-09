import Langlands.SyracuseMeasureBook

/-!
# Equal-clock ancestors and ternary digit contraction

A short fair word contributes a whole atom. At a fixed two-gap clock, distinct
prefixes contribute disjointly even after retaining only long paths. Modulo 27
one can select both unit digits of the inverse carry before choosing the depth.
-/

namespace Langlands.SyracuseMeasureBook

open Filter Asymptotics
open scoped BigOperators Topology

/-- A single short word already weighs as much as the stated threshold. -/
theorem clockWords_eq_empty_of_cylDensity_lt {m t : ℕ} {x : ℤ_[3]}
    (ht : t < 2*m) (hx : cylDensity (1/2) m x < 4/3 * (3/4)^m) :
    clockWords m t x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hs, hp, hc⟩ := mem_clockWords.mp ha
  have hw := List.forall_mem_ofFn_iff.mpr hp
  have hmt : m ≤ t := by simpa [wordClock, Fin.sum_ofFn, hs] using length_le_wordClock hw
  have h := wordWeight_le_cylMass (r := 1/2) (by norm_num) (by norm_num) hw
    (by simpa using hc : wordCompat (List.ofFn a).length (List.ofFn a) x)
  simp only [List.length_ofFn, wordClock, Fin.sum_ofFn, hs,
    show (1-(1/2:ℝ)) = 1/2 by norm_num, ← pow_add, Nat.add_sub_of_le hmt] at h
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show t+1 ≤ 2*m by omega)
  rw [pow_succ, pow_mul] at hpow
  have hbase : (3/4:ℝ)^m = (3:ℝ)^m * ((1/2:ℝ)^2)^m := by rw [← mul_pow]; norm_num
  rw [cylDensity, hbase] at hx
  nlinarith only [hx, mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 3^m),
    mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 3^m)]

/-- On this strict lower tail deleting every short clock leaves the density unchanged. -/
theorem fairLongDensity_eq_cylDensity_of_lt {m : ℕ} {x : ℤ_[3]}
    (hx : cylDensity (1/2) m x < 4/3 * (3/4)^m) :
    fairLongDensity m x = cylDensity (1/2) m x := by
  rw [fairLongDensity, ← retainedMass_fair_long, retainedMass_eq_clock_sum
    (by norm_num : (0:ℝ) < 1/2) (by norm_num), cylDensity, cylMass]
  congr 1
  apply tsum_congr
  intro t
  split_ifs with ht
  · rfl
  · simp [countClock, clockWords_eq_empty_of_cylDensity_lt (lt_of_not_ge ht) hx]

private noncomputable abbrev half := (1/2 : ℝ)

private lemma fairProb_bounds {n : ℕ} (P : (Fin n → ℕ) → Prop) :
    0 ≤ wordProb half n P ∧ wordProb half n P ≤ 1 := by
  classical
  constructor
  · apply tsum_nonneg
    intro a
    split_ifs <;> first | rfl | exact tupleWeight_nonneg (by norm_num) (by norm_num) _
  · rw [← (tupleWeight_sum (r := half) (by norm_num) (by norm_num) n).tsum_eq]
    apply (wordProb_summable (r := half) (by norm_num) (by norm_num) P).tsum_le_tsum _
      (tupleWeight_sum (by norm_num) (by norm_num) n).summable
    intro a
    split_ifs <;> first | rfl | exact tupleWeight_nonneg (by norm_num) (by norm_num) _

private def gaps (T b : ℕ) : Fin 2 → ℕ := ![T-b,b]

private lemma gaps_clock {T b : ℕ} (hb : b < T) : ∑ i, gaps T b i = T := by
  simp [gaps, Fin.sum_univ_two, Nat.sub_add_cancel hb.le]

private lemma gaps_weight {T b : ℕ} (hb : 0 < b) (hT : b < T) :
    tupleWeight half (gaps T b) = half^T := by
  have hp : ∀ i, 0 < gaps T b i := by
    intro i
    fin_cases i <;> simp [gaps, hb, Nat.sub_pos_of_lt hT]
  rw [tupleWeight_formula, if_pos hp, gaps_clock hT, show 1-half=half by norm_num,
    ← pow_add, Nat.add_sub_of_le (by omega)]

private lemma gaps_image {T b : ℕ} (hb : b < T) {x z : ℤ_[3]}
    (hz : 2^T*x = 3 + 2^b + 9*z) : x = applySyracuseSim (List.ofFn (gaps T b)) z := by
  apply mul_left_cancel₀ (a := (2 : ℤ_[3])^T) (pow_ne_zero _ (by norm_num))
  have h := applySyracuseSim_spec (List.ofFn (gaps T b)) z
  rw [show wordClock (List.ofFn (gaps T b)) = T by
    simpa only [wordClock, Fin.sum_ofFn] using gaps_clock hb] at h
  rw [h, hz]
  simp [gaps, List.ofFn_succ, wordNum, wordClock]
  ring

/-- Normalization used by both the unrestricted and the retained fair law. -/
private noncomputable def retainedDensity (d m : ℕ) (x : ℤ_[3]) : ℝ :=
  2/3 * 3^m * retainedMass half d m x

private lemma two_prefix_bound {d T b c : ℕ} (hd : d*2 ≤ T)
    (hb : 0 < b) (hbT : b < T) (hc : 0 < c) (hcT : c < T) (hne : b ≠ c)
    {x y z : ℤ_[3]} (hy : 2^T*x = 3 + 2^b + 9*y) (hz : 2^T*x = 3 + 2^c + 9*z)
    (n : ℕ) :
    9 * half^T * (retainedDensity d n y + retainedDensity d n z) ≤
      retainedDensity d (2+n) x := by
  classical
  let Q := fun (a : Fin 2 → ℕ) (v : Fin n → ℕ) => retained d x (Fin.append a v)
  let F := fun a => tupleWeight half a * wordProb half n (Q a)
  have hF a : 0 ≤ F a := mul_nonneg (tupleWeight_nonneg (by norm_num) (by norm_num) _)
    (fairProb_bounds _).1
  have hs : Summable F := Summable.of_nonneg_of_le hF
    (fun a => mul_le_of_le_one_right (tupleWeight_nonneg (by norm_num) (by norm_num) _)
      (fairProb_bounds (Q a)).2) (tupleWeight_sum (by norm_num) (by norm_num) 2).summable
  have branch {k : ℕ} (hk : 0 < k) (hkT : k < T) {u : ℤ_[3]}
      (hu : 2^T*x = 3 + 2^k + 9*u) :
      half^T * retainedMass half d n u ≤ F (gaps T k) := by
    dsimp only [F]
    rw [gaps_weight hk hkT]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (wordProb_summable (r := half) (by norm_num) (by norm_num) (retained d u)).tsum_le_tsum _
      (wordProb_summable (by norm_num) (by norm_num) (Q (gaps T k)))
    intro v
    have extend (hv : retained d u v) : Q (gaps T k) v := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        induction i using Fin.addCases with
        | left i => fin_cases i <;> simp [gaps, hk, Nat.sub_pos_of_lt hkT]
        | right i => simpa using hv.1 i
      · rw [Fin.sum_univ_add]
        simpa [Nat.mul_add, gaps_clock hkT] using Nat.add_le_add hd hv.2.1
      · have H := (wordCompat_append_at (List.ofFn (gaps T k)) (List.ofFn v) u).mpr
          (by simpa using hv.2.2)
        simpa only [List.ofFn_fin_append, List.length_ofFn, ← gaps_image hkT hu] using H
    split_ifs <;> first | rfl | exact tupleWeight_nonneg (by norm_num) (by norm_num) _ | grind
  have hne' : gaps T b ≠ gaps T c := fun h => hne (congrFun h 1)
  have hsum := hs.sum_le_tsum ({gaps T b, gaps T c} : Finset _) (fun a _ => hF a)
  rw [Finset.sum_pair hne'] at hsum
  have H := (add_le_add (branch hb hbT hy) (branch hc hcT hz)).trans hsum
  have total : retainedMass half d (2+n) x = ∑' a, F a :=
    wordProb_append (by norm_num) (by norm_num) 2 n _
  rw [← total] at H
  unfold retainedDensity
  rw [pow_add]
  nlinarith only [mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ) ≤ 3^n)]

private noncomputable abbrev digit (z : ℤ_[3]) : ZMod 3 := PadicInt.toZModPow 1 z

private lemma unit_of_digit_ne_zero {z : ℤ_[3]} (hz : digit z ≠ 0) : IsUnit z := by
  by_contra h
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd z).mp (PadicInt.not_isUnit_iff.mp h)
  apply hz
  simp [digit, hu, map_ofNat, show (3 : ZMod (3^1)) = 0 by decide]

/-- Dividing the cleared numerator by nine exposes its next ternary digit. -/
private lemma lift_parent {x : ℤ_[3]} {T b r : ℕ}
    (h : (2 : ZMod 27)^T * PadicInt.toZModPow 3 x = 3 + 2^b + 9*(r : ZMod 27)) :
    ∃ z : ℤ_[3], 2^T*x = 3 + 2^b + 9*z ∧ digit z = r := by
  have hk : (2^T*x - (3+2^b+9*(r:ℤ_[3]))) ∈ RingHom.ker (PadicInt.toZModPow 3) := by
    simpa only [RingHom.mem_ker, map_sub, map_mul, map_pow, map_ofNat, map_add, map_natCast,
      sub_eq_zero] using h
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
  obtain ⟨u, hu⟩ := hk
  refine ⟨r+3*u, ?_, ?_⟩
  · linear_combination hu
  · simp [digit, map_ofNat, show (3 : ZMod (3^1)) = 0 by decide]

/-- The two selected inverse words have second gaps indexed by distinct members
of the progression `a, a+6, a+12`. Their carries occupy the two unit digits. -/
def TwoGapAncestors (x : ℤ_[3]) (a : ℕ) (p n : ℤ_[3]ˣ) : Prop :=
  1 ≤ a ∧ a ≤ 6 ∧ 14 ≤ 2*a+12 ∧ ¬ (3 : ℤ_[3]) ∣ (p.val - n.val) ∧
    PadicInt.toZModPow 1 p.val = 1 ∧ PadicInt.toZModPow 1 n.val = 2 ∧
    ∃ j k : Fin 3, j ≠ k ∧
      2^(2*a+12)*x = 3 + 2^(a+6*j.val) + 9*p.val ∧
      2^(2*a+12)*x = 3 + 2^(a+6*k.val) + 9*n.val

private lemma shell_exists (x : ℤ_[3]ˣ) : ∃ a p n, TwoGapAncestors x a p n := by
  let r : ZMod 27 := PadicInt.toZModPow 3 x.val
  have hr : IsUnit r := x.isUnit.map (PadicInt.toZModPow 3)
  have unitRow : ∀ u v : ZMod 27, u*v=1 → u.val%3 ≠ 0 := by decide
  have hrow : r.val%3 ≠ 0 := unitRow r hr.unit.inv (by simpa only [IsUnit.unit_spec] using hr.unit.val_inv)
  have rows : ∀ u : ZMod 27, u.val%3 ≠ 0 → ∃ i : Fin 6, ∃ j k : Fin 3,
      j ≠ k ∧ 2^(2*(i.val+1)+12)*u = 3 + 2^(i.val+1+6*j.val) + 9 ∧
      2^(2*(i.val+1)+12)*u = 3 + 2^(i.val+1+6*k.val) + 9*2 := by decide
  obtain ⟨i,j,k,hjk,hj,hk⟩ := rows r hrow
  obtain ⟨p,hp,h1⟩ := lift_parent (r := 1) (by simpa [r] using hj)
  obtain ⟨n,hn,h2⟩ := lift_parent (r := 2) (by simpa [r] using hk)
  have up := unit_of_digit_ne_zero (z := p) (by rw [h1]; decide)
  have un := unit_of_digit_ne_zero (z := n) (by rw [h2]; decide)
  refine ⟨i.val+1,up.unit,un.unit,by omega,by omega,by omega,?_,?_,?_,j,k,hjk,?_,?_⟩
  · rw [up.unit_spec, un.unit_spec]
    rintro ⟨v,hv⟩
    have H := congrArg (PadicInt.toZModPow 1) hv
    change PadicInt.toZModPow 1 (p-n) = PadicInt.toZModPow 1 (3*v) at H
    simp only [map_sub, map_mul, map_ofNat, ← show digit p = PadicInt.toZModPow 1 p from rfl,
      ← show digit n = PadicInt.toZModPow 1 n from rfl, h1, h2] at H
    exact (by decide : ¬ ((1:ZMod 3)-2=0)) (by simpa [show (3:ZMod (3^1))=0 by decide] using H)
  · rw [up.unit_spec]
    change digit p = 1
    simpa using h1
  · rw [un.unit_spec]
    change digit n = 2
    simpa using h2
  · simpa only [IsUnit.unit_spec] using hp
  · simpa only [IsUnit.unit_spec] using hn

private lemma shell_unique {x : ℤ_[3]} {a a' : ℕ} {p n p' n' : ℤ_[3]ˣ}
    (h : TwoGapAncestors x a p n) (h' : TwoGapAncestors x a' p' n') : a' = a := by
  have compat {s : ℕ} {y z : ℤ_[3]ˣ} (H : TwoGapAncestors x s y z) :
      (2:ZMod 9)^(2*s+12)*PadicInt.toZModPow 2 x = 3 + 2^s := by
    obtain ⟨_,_,_,_,_,_,j,_,_,hy,_⟩ := H
    have E := congrArg (PadicInt.toZModPow 2) hy
    simpa [map_ofNat, pow_add (2:ZMod 9) s, pow_mul (2:ZMod 9) 6,
      show (2:ZMod 9)^6=1 by decide, show (9:ZMod 9)=0 by decide] using E
  have inj : ∀ u : ZMod 9, ∀ i l : Fin 6,
      2^(2*(i.val+1)+12)*u = 3 + 2^(i.val+1) →
      2^(2*(l.val+1)+12)*u = 3 + 2^(l.val+1) → l=i := by decide
  let i : Fin 6 := ⟨a-1,by have := h.2.1; omega⟩
  let l : Fin 6 := ⟨a'-1,by have := h'.2.1; omega⟩
  have hi : i.val+1 = a := by have := h.1; dsimp [i]; omega
  have hl : l.val+1 = a' := by have := h'.1; dsimp [l]; omega
  exact hl.symm.trans ((congrArg (fun k : Fin 6 => k.val+1)
    (inj _ i l (hi ▸ compat h) (hl ▸ compat h'))).trans hi)

private lemma shell_bound {x : ℤ_[3]} {a : ℕ} {p n : ℤ_[3]ˣ} (h : TwoGapAncestors x a p n)
    {d : ℕ} (hd : d ≤ 2) (m : ℕ) (hm : 3 ≤ m) :
    9*half^(2*a+12)*(retainedDensity d (m-2) p + retainedDensity d (m-2) n) ≤
      retainedDensity d m x := by
  obtain ⟨ha,_,_,_,_,_,j,k,hjk,hp,hn⟩ := h
  have hne : j.val ≠ k.val := fun he => hjk (Fin.ext he)
  simpa only [show 2+(m-2)=m by omega] using
    two_prefix_bound (d := d) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hp hn (m-2)

private lemma density_zero (m : ℕ) (x : ℤ_[3]) :
    retainedDensity 0 m x = cylDensity half m x := by
  rw [retainedDensity, retainedMass_zero_cutoff (by norm_num) (by norm_num), cylDensity]

private lemma density_two (m : ℕ) (x : ℤ_[3]) :
    retainedDensity 2 m x = fairLongDensity m x := by
  rw [retainedDensity, retainedMass_fair_long, fairLongDensity]

/-- The same unique parameter and the same ordered unit parents work for every
depth and for both clock cutoffs. -/
theorem twoGap_shell_breaker (x : ℤ_[3]ˣ) :
    ∃! a : ℕ, ∃ p n : ℤ_[3]ˣ, TwoGapAncestors x a p n ∧ ∀ m ≥ 3,
      9*(1/2:ℝ)^(2*a+12)*(cylDensity (1/2) (m-2) p + cylDensity (1/2) (m-2) n) ≤
        cylDensity (1/2) m x ∧
      9*(1/2:ℝ)^(2*a+12)*(fairLongDensity (m-2) p + fairLongDensity (m-2) n) ≤
        fairLongDensity m x := by
  obtain ⟨a,p,n,h⟩ := shell_exists x
  refine ⟨a,⟨p,n,h,fun m hm => ⟨?_,?_⟩⟩,?_⟩
  · simpa only [density_zero] using shell_bound h (d := 0) (by decide) m hm
  · simpa only [density_two] using shell_bound h (d := 2) (by decide) m hm
  · rintro b ⟨_,_,h',_⟩
    exact shell_unique h h'

theorem twoGap_shell_breaker_cylDensity (x : ℤ_[3]ˣ) :
    ∃! a : ℕ, ∃ p n : ℤ_[3]ˣ, TwoGapAncestors x a p n ∧ ∀ m ≥ 3,
      9*(1/2:ℝ)^(2*a+12)*(cylDensity (1/2) (m-2) p + cylDensity (1/2) (m-2) n) ≤
        cylDensity (1/2) m x := by
  obtain ⟨a,⟨p,n,h,H⟩,_⟩ := twoGap_shell_breaker x
  exact ⟨a,⟨p,n,h,fun m hm => (H m hm).1⟩,fun _ ⟨_,_,h',_⟩ => shell_unique h h'⟩

theorem twoGap_shell_breaker_fairLongDensity (x : ℤ_[3]ˣ) :
    ∃! a : ℕ, ∃ p n : ℤ_[3]ˣ, TwoGapAncestors x a p n ∧ ∀ m ≥ 3,
      9*(1/2:ℝ)^(2*a+12)*(fairLongDensity (m-2) p + fairLongDensity (m-2) n) ≤
        fairLongDensity m x := by
  obtain ⟨a,⟨p,n,h,H⟩,_⟩ := twoGap_shell_breaker x
  exact ⟨a,⟨p,n,h,fun m hm => (H m hm).2⟩,fun _ ⟨_,_,h',_⟩ => shell_unique h h'⟩

/-- On the class 26 modulo 27, the inverse words (1,7) and (7,1) give
the unique carry solving `256*x = 131 + 9*y` and its translate by 14. -/
theorem commutator_1_7_fairLongDensity (x : ℤ_[3]) (hx : PadicInt.toZModPow 3 x = 26) :
    ∃! y : ℤ_[3], 256*x = 131 + 9*y ∧ IsUnit y ∧ IsUnit (y+14) ∧
      x = phi 1 (phi 7 y) ∧ x = phi 7 (phi 1 (y+14)) ∧ ∀ m ≥ 3,
      (9/256:ℝ)*(fairLongDensity (m-2) y + fairLongDensity (m-2) (y+14)) ≤
        fairLongDensity m x := by
  obtain ⟨y, hy, h2⟩ := lift_parent (T := 8) (b := 7) (r := 2) (x := x) (by rw [hx]; decide)
  have hz : (2:ℤ_[3])^8*x = 3+2^1+9*(y+14) := by linear_combination hy
  have h1 : digit (y+14) = 1 := by
    change PadicInt.toZModPow 1 (y+14) = 1
    rw [map_add, map_ofNat, ← show digit y = PadicInt.toZModPow 1 y from rfl, h2]
    decide
  refine ⟨y, ⟨by linear_combination hy, unit_of_digit_ne_zero (by rw [h2]; decide),
    unit_of_digit_ne_zero (by rw [h1]; decide), ?_, ?_, ?_⟩, ?_⟩
  · exact gaps_image (by decide) hy
  · exact gaps_image (by decide) hz
  · intro m hm
    have H := two_prefix_bound (d := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hy hz (m-2)
    norm_num only [density_two, show 2+(m-2)=m by omega,
      show 9*half^8=(9/256:ℝ) by norm_num] at H
    exact H
  · rintro z ⟨he,_⟩
    apply mul_left_cancel₀ (a := (9:ℤ_[3])) (by norm_num)
    linear_combination hy - he

/-- Pearson divergence from the uniform ternary digit. -/
noncomputable def chiSq3 (P : ZMod 3 → ℝ) : ℝ := 3*(∑ i, P i^2) - 1

/-- Independent addition of two digits modulo three. -/
noncomputable def conv3 (P Q : ZMod 3 → ℝ) (i : ZMod 3) : ℝ := ∑ j, P j * Q (i-j)

/-- Relative entropy from the uniform digit, with the usual zero-mass convention. -/
noncomputable def kl3 (P : ZMod 3 → ℝ) : ℝ := ∑ i, P i * Real.log (3*P i)

private lemma sum_three (P : ZMod 3 → ℝ) : ∑ i, P i = P 0 + P 1 + P 2 :=
  Fin.sum_univ_three P

/-- Only normalization is needed for the polynomial convolution identity. -/
theorem ternary_conv_chiSq_eq {P Q : ZMod 3 → ℝ} (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1) :
    chiSq3 (conv3 P Q) = (1/2) * chiSq3 P * chiSq3 Q := by
  rw [sum_three] at hP hQ
  simp only [chiSq3, conv3, sum_three]
  change 3*((P 0*Q 0 + P 1*Q 2 + P 2*Q 1)^2 +
    (P 0*Q 1 + P 1*Q 0 + P 2*Q 2)^2 +
    (P 0*Q 2 + P 1*Q 1 + P 2*Q 0)^2)-1 = _
  rw [show P 2=1-P 0-P 1 by linarith, show Q 2=1-Q 0-Q 1 by linarith]
  ring

/-- On [0,3] the entropy integrand has curvature at least 1/3. -/
private lemma entropy_quadratic {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3) :
    (u-1)^2 ≤ 6*(u*Real.log u-u+1) := by
  let G := fun t : ℝ => 6*(t*Real.log t-t+1)-(t-1)^2
  have cont : Continuous G := by
    dsimp [G]
    fun_prop (disch := positivity)
  have derivG {t : ℝ} (ht : 0 < t) : HasDerivAt G (6*Real.log t-2*(t-1)) t := by
    simpa [G, Pi.sub_def, Pi.pow_def] using
      ((((Real.hasDerivAt_mul_log ht.ne').sub (hasDerivAt_id t)).add_const 1).const_mul 6).sub
        (((hasDerivAt_id t).sub_const 1).pow 2)
  have G1 : G 1 = 0 := by simp [G]
  suffices H : G 1 ≤ G u by rw [G1] at H; dsimp [G] at H; linarith
  by_cases h : u ≤ 1
  · apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) cont.continuousOn _ _ ⟨hu,h⟩
      (Set.right_mem_Icc.mpr zero_le_one) h
    · rw [interior_Icc]
      exact fun t ht => (derivG ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(derivG ht.1).deriv]
      linarith [Real.log_le_sub_one_of_pos ht.1, ht.2]
  · apply monotoneOn_of_deriv_nonneg (convex_Icc 1 3) cont.continuousOn _ _
      (Set.left_mem_Icc.mpr (by norm_num)) ⟨le_of_not_ge h,hu'⟩ (le_of_not_ge h)
    · rw [interior_Icc]
      exact fun t ht => (derivG (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      rw [(derivG ht0).deriv]
      have H := Real.one_sub_inv_le_log_of_pos ht0
      have H' := mul_le_mul_of_nonneg_left H ht0.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ ht0.ne'] at H'
      apply nonneg_of_mul_nonneg_left _ ht0
      nlinarith only [H', mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le)]

/-- A ternary digit's Pearson divergence is at most six times its entropy deficit. -/
theorem ternary_pinsker_chiSq_le {P : ZMod 3 → ℝ} (h0 : ∀ i, 0 ≤ P i) (hP : ∑ i, P i = 1) :
    chiSq3 P ≤ 6 * kl3 P := by
  have H (i : ZMod 3) := entropy_quadratic (u := 3*P i) (mul_nonneg (by norm_num) (h0 i))
    (by have hp := Finset.single_le_sum (f := P) (fun j _ => h0 j) (Finset.mem_univ i)
        linarith)
  simp only [chiSq3, kl3, sum_three] at hP ⊢
  linarith [H 0, H 1, H 2]

private lemma zero_tail_of_nonpos_factor {B : ℕ → ℝ} {c h₀ : ℕ} {q : ℝ}
    (hB : ∀ h, 0 ≤ B h) (hq : q ≤ 0) (step : ∀ h ≥ h₀, B h ≤ q * B (h/c)) :
    ∀ᶠ h in atTop, B h = 0 := by
  filter_upwards [eventually_ge_atTop h₀] with h hh
  exact le_antisymm ((step h hh).trans (mul_nonpos_of_nonpos_of_nonneg hq (hB _))) (hB h)

/-- A floor-divided clock loses no exponent. The shifted weight `(h+1)^A`
absorbs the rounding error since `h+1 ≤ c*(h/c+1)`. -/
theorem polynomial_decay_of_block_contraction {B : ℕ → ℝ} {c h₀ : ℕ} {q : ℝ}
    (hB : ∀ h, 0 ≤ B h) (hmono : Antitone B) (hc : 2 ≤ c) (hq : q < 1)
    (step : ∀ h ≥ h₀, B h ≤ q * B (h/c)) :
    B =O[atTop] (fun h : ℕ => (h:ℝ) ^ (Real.log q / Real.log c)) := by
  by_cases hq0 : 0 < q
  · have hc1 : (1:ℝ) < c := by exact_mod_cast (show 1 < c by omega)
    have hlog := Real.log_pos hc1
    let A := -Real.log q / Real.log c
    have hA : 0 ≤ A := div_nonneg (neg_nonneg.mpr (Real.log_neg hq0 hq).le) hlog.le
    have scale : (c:ℝ)^A * q = 1 := by
      rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < c), show Real.log c*A = -Real.log q by
        dsimp [A]; field_simp, Real.exp_neg, Real.exp_log hq0, inv_mul_cancel₀ hq0.ne']
    let C := ((h₀:ℝ)+1)^A * B 0
    have bound (n : ℕ) : ((n:ℝ)+1)^A * B n ≤ C := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases small : n ≤ h₀
        · have hsmall : (n:ℝ)+1 ≤ (h₀:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right small 1
          exact mul_le_mul (Real.rpow_le_rpow (by positivity) hsmall hA)
            (hmono n.zero_le) (hB _) (by positivity)
        · have hlt := Nat.div_lt_self (n := n) (k := c) (by omega) (by omega)
          have round : (n:ℝ)+1 ≤ (c:ℝ)*((↑(n/c):ℝ)+1) := by
            exact_mod_cast (show n+1 ≤ c*(n/c+1) from Nat.lt_mul_div_succ n (by omega))
          calc
            _ ≤ ((c:ℝ)*((↑(n/c):ℝ)+1))^A * (q*B (n/c)) :=
              mul_le_mul (Real.rpow_le_rpow (by positivity) round hA) (step n (by omega))
                (hB _) (by positivity)
            _ = ((↑(n/c):ℝ)+1)^A * B (n/c) := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
              linear_combination (((↑(n/c):ℝ)+1)^A * B (n/c))*scale
            _ ≤ C := ih _ hlt
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e : Real.log q / Real.log c = -A := by dsimp [A]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (hB n), Real.norm_eq_abs, abs_of_nonneg (by positivity),
      e, Real.rpow_neg hn'.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn' _), mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn'.le (by linarith : (n:ℝ) ≤ n+1) hA)
      (hB n)).trans (bound n)
  · apply isBigO_iff.mpr
    refine ⟨0, ?_⟩
    filter_upwards [zero_tail_of_nonpos_factor hB (le_of_not_gt hq0) step] with n hn
    simp [hn]

/-- A block factor below the inverse block size gives a summable clock profile. -/
theorem summable_of_block_contraction {B : ℕ → ℝ} {c h₀ : ℕ} {q : ℝ}
    (hB : ∀ h, 0 ≤ B h) (hmono : Antitone B) (hc : 2 ≤ c) (hq : q < 1/(c:ℝ))
    (step : ∀ h ≥ h₀, B h ≤ q * B (h/c)) : Summable B := by
  by_cases hq0 : 0 < q
  · have hc1 : (1:ℝ) < c := by exact_mod_cast (show 1 < c by omega)
    apply summable_of_isBigO_nat _ (polynomial_decay_of_block_contraction hB hmono hc
      (hq.trans (by simpa using (inv_lt_one_of_one_lt₀ hc1))) step)
    apply Real.summable_nat_rpow.mpr
    apply (div_lt_iff₀ (Real.log_pos hc1)).mpr
    simpa [one_div, Real.log_inv] using Real.log_lt_log hq0 hq
  · apply summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
    apply isBigO_iff.mpr
    refine ⟨0, ?_⟩
    filter_upwards [zero_tail_of_nonpos_factor hB (le_of_not_gt hq0) step] with n hn
    simp [hn]

end Langlands.SyracuseMeasureBook
