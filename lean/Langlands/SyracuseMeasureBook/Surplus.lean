import Langlands.SyracuseMeasureBook.Blocks
import Langlands.SyracuseMeasureBook.Peak

/-! # Stopping a tree of admissible blocks

The single rational base `161/120` absorbs both the mod-81 certificate loss
and the worst permitted periodic padding slope. All stopping budgets are
integers, even for a nonintegral periodic mean.
-/

namespace Langlands.SyracuseMeasureBook

open Finset Filter Topology

private noncomputable abbrev R : ℝ := 161/120

private def Valid (x : ℤ_[3]) (w : List ℕ) : Prop :=
  Positive w ∧ ∃ y : ℤ_[3], IsUnit y ∧ x = applySyracuseSim w y

open Classical in
private noncomputable def terminal (x : ℤ_[3]) (w : List ℕ) : ℤ_[3] :=
  if h : ∃ y : ℤ_[3], IsUnit y ∧ x = applySyracuseSim w y then h.choose else 0


private lemma terminal_spec {x w} (h : Valid x w) :
    IsUnit (terminal x w) ∧ x = applySyracuseSim w (terminal x w) := by
  rw [terminal,dif_pos h.2]
  exact h.2.choose_spec

private lemma valid_append {x u v} (hu : Valid x u) (hv : Valid (terminal x u) v) : Valid x (u++v) := by
  obtain ⟨y,hy,he⟩ := hv.2
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (hu.1 a) (hv.1 a),y,hy,?_⟩
  rw [(terminal_spec hu).2,he]
  simp [applySyracuseSim,List.foldr_append]

private def joinWords (U : Finset (List ℕ)) (V : List ℕ → Finset (List ℕ)) : Finset (List ℕ) :=
  U.biUnion fun u => (V u).image (u++·)

private lemma mem_joinWords {U : Finset (List ℕ)} {V : List ℕ → Finset (List ℕ)} {w : List ℕ} :
    w ∈ joinWords U V ↔ ∃ u ∈ U, ∃ v ∈ V u, u++v=w := by simp [joinWords]

private lemma sum_joinWords {U : Finset (List ℕ)} (V : List ℕ → Finset (List ℕ)) {k : ℕ}
    (h : ∀ u ∈ U, u.length=k) (f : List ℕ → ℝ) :
    ∑ w ∈ joinWords U V, f w = ∑ u ∈ U, ∑ v ∈ V u, f (u++v) := by
  rw [joinWords,sum_biUnion]
  · apply sum_congr rfl
    intro u hu
    exact sum_image (fun _ _ _ _ he => List.append_cancel_left he)
  · intro u hu v hv huv
    apply disjoint_left.mpr
    rintro w hw hv'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    obtain ⟨b,_,he⟩ := mem_image.mp hv'
    exact huv ((List.append_inj he ((h v hv).trans (h u hu).symm)).1.symm)

private noncomputable def triples (x : ℤ_[3]) := (range 21).biUnion fun i => blocks x (i+4)

private lemma triple_spec {x w} (h : w ∈ triples x) :
    w.length=3 ∧ 7 ≤ wordClock w ∧ wordClock w ≤ 27 ∧ Valid x w := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  obtain ⟨hl,ht,hp,hy⟩ := block_spec h
  exact ⟨hl,by omega,by simp at hi; omega,hp,hy⟩

private lemma triple_weight {x : ℤ_[3]} (hx : IsUnit x) :
    1 ≤ ∑ w ∈ triples x, R⁻¹^(wordClock w-3) := by
  have h0 := block_weight_lower hx
  have hdisc : (1:ℝ) < 7/6*((160:ℝ)/161)^24 := by norm_num
  have hcalc i (hi : i ∈ range 21) : (3/4:ℝ)^(i+4)*((160:ℝ)/161)^24 ≤ R⁻¹^(i+4) := by
    calc
      _ ≤ (3/4:ℝ)^(i+4)*((160:ℝ)/161)^(i+4) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp at hi; omega)) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num [R]
  rw [triples,sum_biUnion]
  · apply hdisc.le.trans
    apply (mul_le_mul_of_nonneg_right h0.le (by positivity)).trans
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    calc
      _ ≤ (blocks x (i+4)).card * R⁻¹^(i+4) := by
        rw [mul_assoc]; gcongr; exact hcalc i hi
      _ = ∑ w ∈ blocks x (i+4), R⁻¹^(wordClock w-3) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl (fun w hw => by rw [(block_spec hw).2.1]; simp)
  · intro i _ j _ hij
    exact disjoint_left.mpr fun w h₁ h₂ => hij (by have := (block_spec h₁).2.1; have := (block_spec h₂).2.1; omega)

private noncomputable def groups (x : ℤ_[3]) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | P+1 => joinWords (triples x) fun u => groups (terminal x u) P

private lemma group_spec {x : ℤ_[3]} (hx : IsUnit x) {P w} (hw : w ∈ groups x P) :
    w.length=3*P ∧ 7*P ≤ wordClock w ∧ wordClock w ≤ 27*P ∧ Valid x w := by
  induction P generalizing x w with
  | zero =>
    have h : w=[] := by simpa [groups] using hw
    subst w
    exact ⟨rfl,by decide,by decide,by simp [Positive],x,hx,rfl⟩
  | succ P ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_joinWords.mp hw
    obtain ⟨huL,hu₁,hu₂,huV⟩ := triple_spec hu
    obtain ⟨hvL,hv₁,hv₂,hvV⟩ := ih (terminal_spec huV).1 hv
    refine ⟨by simp [huL,hvL]; omega,?_,?_,valid_append huV hvV⟩ <;>
      simp only [wordClock,List.sum_append] at * <;> omega

private lemma group_weight {x : ℤ_[3]} (hx : IsUnit x) (P : ℕ) :
    1 ≤ ∑ w ∈ groups x P, R⁻¹^(wordClock w-3*P) := by
  induction P generalizing x with
  | zero => simp [groups,wordClock]
  | succ P ih =>
    rw [groups,sum_joinWords _ (fun u hu => (triple_spec hu).1)]
    refine (triple_weight hx).trans (sum_le_sum fun u hu => ?_)
    obtain ⟨_,hu₁,_,huV⟩ := triple_spec hu
    have hy := (terminal_spec huV).1
    apply (le_mul_of_one_le_right (by positivity) (ih hy)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have hv₁ := (group_spec hy hv).2.1
    rw [← pow_add]
    exact le_of_eq (congrArg (R⁻¹^·) (by simp only [wordClock,List.sum_append] at *; omega))

/-- A stopped family. Every suffix has length divisible by `3P`; subtracting
`3A` per group gives a positive integral clock for the induction. -/
private lemma stopped_family {P A : ℕ} (hP : 0<P) (hA : P ≤ A) (ha : 50*A ≤ 51*P)
    (T : ℕ) (x : ℤ_[3]) (hx : IsUnit x) :
    ∃ S : Finset (List ℕ), R^T ≤ S.card ∧ ∀ w ∈ S, Valid x w ∧ ∃ j : ℕ,
      w.length=3*P*j ∧ 7*P*j ≤ wordClock w ∧
      3*A*j+T ≤ wordClock w ∧ wordClock w ≤ 3*A*j+T+(if T=0 then 0 else 24*P) := by
  classical
  induction T using Nat.strong_induction_on generalizing x with
  | ind T ih =>
    by_cases hT : T=0
    · subst T
      refine ⟨{[]},by simp,?_⟩
      intro w hw
      obtain rfl := mem_singleton.mp hw
      exact ⟨⟨by simp [Positive],x,hx,rfl⟩,0,by simp [wordClock]⟩
    let U := groups x P
    let cost := fun u : List ℕ => wordClock u-3*A
    have hc (u : List ℕ) (hu : u ∈ U) : 0 < cost u ∧ cost u ≤ 24*P := by
      have H := group_spec hx hu
      dsimp [cost]; omega
    have child (u : List ℕ) (hu : u ∈ U) := ih (T-cost u) (by have := hc _ hu; omega)
      (terminal x u) (terminal_spec (group_spec hx hu).2.2.2).1
    let V := fun u => if hu : u ∈ U then (child u hu).choose else ∅
    have hV u (hu : u ∈ U) : R^(T-cost u) ≤ (V u).card := by
      simpa [V,hu] using (child u hu).choose_spec.1
    refine ⟨joinWords U V,?_,?_⟩
    · have he : ((joinWords U V).card:ℝ) = ∑ u ∈ U, ((V u).card:ℝ) := by
        simpa using sum_joinWords V (fun u hu => (group_spec hx hu).1) (fun _ => (1:ℝ))
      rw [he]
      apply (le_mul_of_one_le_right (by positivity : 0 ≤ R^T) (group_weight hx P)).trans
      rw [mul_sum]
      refine sum_le_sum fun u hu => le_trans ?_ (hV u hu)
      have hstep : cost u ≤ wordClock u-3*P := by dsimp [cost]; omega
      have hneg := pow_le_pow_of_le_one (by norm_num [R] : 0 ≤ R⁻¹) (by norm_num [R]) hstep
      apply (mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ R^T)).trans
      rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos (by norm_num [R]) _),← pow_add]
      exact pow_le_pow_right₀ (by norm_num [R]) (by omega)
    · intro w hw
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_joinWords.mp hw
      obtain ⟨huL,hu₁,hu₂,huV⟩ := group_spec hx hu
      obtain ⟨hvV,j,hL,hv₁,hv₂,hv₃⟩ := (child u hu).choose_spec.2 v (by simpa [V,hu] using hv)
      refine ⟨valid_append huV hvV,j+1,?_,?_,?_,?_⟩
      · simp only [List.length_append,huL,hL]; ring
      all_goals
        have hcost := hc u hu
        simp only [wordClock,List.sum_append,Nat.mul_add,Nat.mul_one,cost] at *
      · omega
      · omega
      · by_cases h : T < u.sum-3*A
        · have hzero : T-cost u=0 := Nat.sub_eq_zero_of_le h.le
          simp only [cost, wordClock] at hzero
          simp [hzero] at hv₃
          simp [hT]; omega
        · simp [hT]; split at hv₃ <;> omega


private def addLast (w : List ℕ) (h : ℕ) : List ℕ :=
  match w.reverse with
  | [] => []
  | e::u => u.reverse ++ [e+h]

private lemma addLast_snoc (u : List ℕ) (e h : ℕ) : addLast (u++[e]) h = u++[e+h] := by
  simp [addLast]

private lemma addLast_inj (h : ℕ) : Function.Injective (fun w => addLast w h) := by
  intro u v he
  induction u using List.reverseRecOn <;> induction v using List.reverseRecOn <;>
    simp_all [addLast,List.append_eq_nil_iff]

private lemma shift_even (e h : ℕ) (y : ℤ_[3]) : ∃ z, phi e y = phi (e+2*h) z := by
  induction h with
  | zero => exact ⟨y,by simp⟩
  | succ h ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨4*z+1,hz.trans ?_⟩
    apply mul_left_cancel₀ (a := (2:ℤ_[3])^(e+2*(h+1))) (pow_ne_zero _ (by norm_num))
    rw [phi_spec,show e+2*(h+1)=2+(e+2*h) by omega,pow_add,mul_assoc,phi_spec]
    ring

private lemma addLast_spec {w : List ℕ} {x : ℤ_[3]} (hw : w ≠ []) (hp : Positive w)
    (hc : wordCompat w.length w x) (h : ℕ) :
    (addLast w (2*h)).length = w.length ∧ wordClock (addLast w (2*h)) = wordClock w+2*h ∧
      Positive (addLast w (2*h)) ∧ wordCompat w.length (addLast w (2*h)) x := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u e _ =>
    have he : 0<e := hp _ (by simp)
    obtain ⟨y,hy⟩ := (wordCompat_iff_exists _ x).mp hc
    obtain ⟨z,hz⟩ := shift_even e h y
    rw [addLast_snoc]
    refine ⟨by simp,by simp [wordClock,add_assoc],?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a (List.mem_append_left _ ha)
      · simp only [List.mem_singleton] at ha; omega
    · have heq : x = applySyracuseSim (u++[e+2*h]) z := by
        simpa [applySyracuseSim,List.foldr_append,hz] using hy
      simpa only [List.length_append,List.length_singleton] using (wordCompat_iff_exists _ x).mpr ⟨z,heq⟩

private lemma tuple_of_word {m : ℕ} (w : List ℕ) (hl : w.length=m) :
    ∃ a : Fin m → ℕ, List.ofFn a = w := by subst m; exact ⟨w.get,List.ofFn_get w⟩

/-- Padding and shifting can lose only polynomial multiplicity. Recording the
original clock and the suffix length recovers the suffix from the shifted word. -/
private lemma padded_count {x : ℤ_[3]} {m : ℕ} (hm : 0<m) {S : Finset (List ℕ)}
    (hpad : ∀ w ∈ S, ∃ u : List ℕ, (u++w).length=m ∧ wordClock (u++w) ≤ 2*m ∧
      Positive (u++w) ∧ wordCompat m (u++w) x) :
    S.card ≤ (m+1)*(2*m+1)*(countClock m (2*m) x+countClock m (2*m+1) x) := by
  classical
  let pad := fun w => if h : w ∈ S then (hpad w h).choose else []
  let W := fun w => pad w ++ w
  have spec w (hw : w ∈ S) : (W w).length=m ∧ wordClock (W w) ≤ 2*m ∧ Positive (W w) ∧
      wordCompat m (W w) x := by simpa [W,pad,hw] using (hpad w hw).choose_spec
  let J := fun w => (2*m+1-wordClock (W w))/2
  let V := fun w => addLast (W w) (2*J w)
  have Vspec w (hw : w ∈ S) : (V w).length=m ∧
      (wordClock (V w)=2*m ∨ wordClock (V w)=2*m+1) ∧ Positive (V w) ∧ wordCompat m (V w) x := by
    obtain ⟨hl,ht,hp,hc⟩ := spec w hw
    have hne : W w ≠ [] := fun h => by simp [h] at hl; omega
    obtain ⟨h₁,h₂,h₃,h₄⟩ := addLast_spec hne hp (hl ▸ hc) (J w)
    refine ⟨h₁.trans hl,?_,h₃,hl ▸ h₄⟩
    change wordClock (addLast _ _) = _ ∨ _
    dsimp only [V]
    rw [h₂]; dsimp [J]; omega
  let a := fun w => if hw : w ∈ S then (tuple_of_word _ (Vspec w hw).1).choose else fun _ : Fin m => 0
  have ha w (hw : w ∈ S) : List.ofFn (a w) = V w := by
    simpa [a,hw] using (tuple_of_word _ (Vspec w hw).1).choose_spec
  let U := clockWords m (2*m) x ∪ clockWords m (2*m+1) x
  let A := (range (m+1) ×ˢ range (2*m+1)) ×ˢ U
  have he : S.card ≤ A.card := by
    apply card_le_card_of_injOn (fun w => ((w.length,wordClock (W w)),a w))
    · intro w hw
      obtain ⟨hl,ht,_,_⟩ := spec w hw
      obtain ⟨_,hc,hp,hx⟩ := Vspec w hw
      have hL : w.length ≤ m := by simp only [W,List.length_append] at hl; omega
      change ((w.length,wordClock (W w)),a w) ∈ A
      refine mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hL),mem_range.mpr (Nat.lt_succ_of_le ht)⟩,?_⟩
      have hmem : a w ∈ clockWords m (wordClock (V w)) x := by
        rw [mem_clockWords,← Fin.sum_ofFn,ha w hw]
        refine ⟨rfl,?_,hx⟩
        exact List.forall_mem_ofFn_iff.mp (ha w hw ▸ hp)
      rcases hc with hc | hc
      · exact mem_union_left _ (hc ▸ hmem)
      · exact mem_union_right _ (hc ▸ hmem)
    · intro u hu v hv he
      obtain ⟨⟨hl,ht⟩,hc⟩ := Prod.mk.inj he |>.imp_left Prod.mk.inj
      have hV := (ha u hu).symm.trans ((congrArg List.ofFn hc).trans (ha v hv))
      have hJ : J u=J v := by simp [J,ht]
      change addLast (W u) (2*J u) = addLast (W v) (2*J v) at hV
      rw [hJ] at hV
      have hW := addLast_inj _ hV
      have hP : (pad u).length = (pad v).length := by
        have H := congrArg List.length hW
        simp only [W,List.length_append] at H; omega
      exact (List.append_inj hW hP).2
  apply he.trans
  simp only [A,card_product,card_range]
  exact Nat.mul_le_mul_left _ (card_union_le _ _)

private def repeatWord (v : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => v ++ repeatWord v k

private lemma repeat_spec {v : List ℕ} (hp : Positive v) {y : ℤ_[3]} (hy : y=applySyracuseSim v y) (k : ℕ) :
    (repeatWord v k).length = v.length*k ∧ wordClock (repeatWord v k)=wordClock v*k ∧
      Positive (repeatWord v k) ∧ y=applySyracuseSim (repeatWord v k) y := by
  induction k with
  | zero => simp [repeatWord,wordClock,Positive,applySyracuseSim]
  | succ k ih =>
    obtain ⟨hl,ht,hp',hy'⟩ := ih
    refine ⟨by simp [repeatWord,hl,Nat.mul_succ,add_comm],
      by simp [repeatWord,wordClock] at ht ⊢; rw [ht]; ring,
      fun e he => (List.mem_append.mp he).elim (hp e) (hp' e),?_⟩
    simpa only [repeatWord,applySyracuseSim,List.foldr_append] using hy.trans (congrArg (applySyracuseSim v) hy')

/-- A periodic admissible tail, with the mean-gap condition kept integral. -/
def SlowPeriodic (x : ℤ_[3]) : Prop :=
  ∃ u v : List ℕ, ∃ y : ℤ_[3], Positive u ∧ Positive v ∧ v ≠ [] ∧ IsUnit y ∧
    x = applySyracuseSim u y ∧ y = applySyracuseSim v y ∧ 50*wordClock v ≤ 51*v.length


/-- The finite images of the all-ones fixed point have a slow admissible period. -/
theorem slowPeriodic_of_orbit {x : ℤ_[3]} (hx : ∃ w : List ℕ, Positive w ∧ x=applySyracuseSim w (-1)) :
    SlowPeriodic x := by
  obtain ⟨u,hp,hu⟩ := hx
  exact ⟨u,[1],-1,hp,by simp [Positive],by simp,by simp,hu,by simpa using (ones_fix 1).symm,by decide⟩

theorem slowPeriodic_dense : Dense {x : Z3Units | SlowPeriodic x.val} :=
  fixed_point_orbit_dense.mono fun _ h => slowPeriodic_of_orbit h

/-- Clearing the denominator of the periodic fixed point exhibits rationality
inside the ternary integers. -/
theorem slowPeriodic_rational {x : ℤ_[3]} (hx : SlowPeriodic x) :
    ∃ a b : ℤ, b ≠ 0 ∧ (b : ℤ_[3])*x = a := by
  obtain ⟨u,v,y,_,hv,hne,_,hu,hy,_⟩ := hx
  let D : ℤ := 2^wordClock v - 3^v.length
  have ht : 0 < wordClock v := (List.length_pos_iff.mpr hne).trans_le (length_le_wordClock hv)
  have hd : D ≠ 0 := by
    intro h
    have H := congrArg (fun z : ℤ => (z : ZMod 2)) h
    apply (by decide : (0:ZMod 2)≠1)
    simpa only [D,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_zero,
      show (2:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide,zero_pow ht.ne',one_pow,
      sub_eq_zero] using H
  refine ⟨D*(wordNum u:ℤ)+3^u.length*(wordNum v:ℤ),D*2^wordClock u,mul_ne_zero hd (pow_ne_zero _ (by decide)),?_⟩
  have h₁ := applySyracuseSim_spec v y
  rw [← hy] at h₁
  have h₂ := applySyracuseSim_spec u y
  rw [← hu] at h₂
  dsimp [D]
  push_cast
  linear_combination ((2:ℤ_[3])^wordClock v-3^v.length)*h₂ + 3^u.length*h₁

/-- Integer stopping budget for periodic padding. The constant depends only
on the preperiod and the period, and works at every sufficiently large depth. -/
theorem slowPeriodic_count {x : ℤ_[3]} (hx : SlowPeriodic x) :
    ∃ K : ℕ, ∀ᶠ m : ℕ in atTop, ∃ T : ℕ, 49*m ≤ 50*T+K ∧
      (161/120:ℝ)^T ≤ (m+1)*(2*m+1)*(countClock m (2*m) x+countClock m (2*m+1) x) := by
  obtain ⟨u,v,y,hu,hv,hne,hy,hx,hyFix,ha⟩ := hx
  let P := v.length
  let A := wordClock v
  let B := 2*P-A
  let C := wordClock u + A + 24*P
  have hP : 0<P := List.length_pos_iff.mpr hne
  have hA : P ≤ A := length_le_wordClock hv
  change 50*A ≤ 51*P at ha
  have hB : 0<B := by dsimp [B]; omega
  have hBsum : B+A=2*P := by dsimp [B]; omega
  have hBmargin : 49*P ≤ 50*B := by omega
  refine ⟨50*C+49*(u.length+P),?_⟩
  filter_upwards [eventually_ge_atTop (u.length+P*(C+1))] with m hm
  let Q := (m-u.length)/P
  let Z := (m-u.length)%P
  have hZ : Z<P := Nat.mod_lt _ hP
  have hQ : C+1 ≤ Q := (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.mul_comm]; omega)
  have hBQ : C ≤ B*Q := by nlinarith
  have hm' : m=u.length+P*Q+Z := by
    have H := Nat.mod_add_div (m-u.length) P
    change Z+P*Q=m-u.length at H
    omega
  let T := B*Q-C
  have hT : T+C=B*Q := Nat.sub_add_cancel hBQ
  let f := v.take Z
  let z := applySyracuseSim (v.drop Z) y
  have hf : f.length=Z := by simp [f,List.length_take,show Z ≤ v.length from hZ.le]
  have hclock : wordClock f ≤ A := by
    have H := congrArg wordClock (List.take_append_drop Z v)
    simp only [wordClock,List.sum_append] at H
    dsimp [f,A,wordClock]; omega
  have hzf : y=applySyracuseSim f z := by
    change y=List.foldr phi (List.foldr phi y (v.drop Z)) (v.take Z)
    rw [← List.foldr_append,List.take_append_drop]; exact hyFix
  have hz : IsUnit z := by
    cases H : v.drop Z with
    | nil => simpa [z,H,applySyracuseSim] using hy
    | cons a w => simpa [z,H,applySyracuseSim] using phi_isUnit a (applySyracuseSim w y)
  obtain ⟨S,hS,hwords⟩ := stopped_family hP hA ha T z hz
  refine ⟨T,?_,hS.trans ?_⟩
  · have h := Nat.mul_le_mul_right Q hBmargin
    nlinarith only [h,hm',hT,hZ.le]
  · have hcnt := padded_count (x := x) (S := S) (m := m) (by nlinarith : 0<m)
    suffices h : ∀ w ∈ S, ∃ a : List ℕ, (a++w).length=m ∧ wordClock (a++w) ≤ 2*m ∧
        Positive (a++w) ∧ wordCompat m (a++w) x by exact_mod_cast hcnt h
    intro w hw
    obtain ⟨hvalid,j,hLen,hlo,h₁,h₂⟩ := hwords w hw
    have hhi : wordClock w ≤ 3*A*j+T+24*P := by split at h₂ <;> omega
    have hfit : 3*j ≤ Q := by
      apply Nat.le_of_mul_le_mul_left (c := B) _ hB
      have hEq : (B+A)*j = 2*P*j := by rw [hBsum]
      dsimp [C] at hT
      nlinarith only [hlo,hhi,hEq,hT,Nat.zero_le (P*j),Nat.zero_le A,Nat.zero_le (wordClock u)]
    let I := Q-3*j
    have hI : I+3*j=Q := Nat.sub_add_cancel hfit
    let a := u ++ repeatWord v I ++ f
    obtain ⟨hl,ht,hp,hyI⟩ := repeat_spec hv hyFix I
    have hfpos : Positive f := fun e he => hv e (List.mem_of_mem_take he)
    have hL : (a++w).length=m := by
      simp only [a,List.length_append,hl,hf,hLen]
      nlinarith only [congrArg (P*·) hI,hm']
    have hW : wordClock (a++w) ≤ 2*m := by
      have hsum : A*Q+B*Q=2*P*Q := by rw [← Nat.add_mul, Nat.add_comm A B, hBsum]
      simp only [a,wordClock,List.sum_append] at *
      dsimp only [C,wordClock] at hT
      change u.sum+(repeatWord v I).sum+f.sum+w.sum ≤ 2*m
      change (repeatWord v I).sum = A*I at ht
      apply le_trans (b := 2*P*Q)
      · nlinarith only [ht,hclock,hT,hhi,hsum,congrArg (A*·) hI]
      · nlinarith only [hm',Nat.zero_le u.length,Nat.zero_le Z]
    refine ⟨a,hL,hW,?_,?_⟩
    · intro e he
      simp only [a,List.mem_append] at he
      exact he.elim (fun h => h.elim (fun h => h.elim (hu _) (hp _)) (hfpos _)) (hvalid.1 _)
    · obtain ⟨t,_,hwt⟩ := hvalid.2
      have H : x = applySyracuseSim (a++w) t := by
        calc
          _ = applySyracuseSim u (applySyracuseSim (repeatWord v I) (applySyracuseSim f (applySyracuseSim w t))) :=
            hx.trans (congrArg (applySyracuseSim u) (hyI.trans (congrArg (applySyracuseSim (repeatWord v I))
              (hzf.trans (congrArg (applySyracuseSim f) hwt)))))
          _ = _ := by simp [a,applySyracuseSim,List.foldr_append]
      exact hL ▸ (wordCompat_iff_exists _ _).mpr ⟨t,H⟩

end Langlands.SyracuseMeasureBook
