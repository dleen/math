import Langlands.SyracuseMeasureBook.Peak
import Langlands.SyracuseMeasureBook.Orbit
import Langlands.SyracuseMeasureBook.Records
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Retaining unit carries at the last gap

Each nonunit terminal carry sends two copies of its word to disjoint sets of
unit carries, at costs `r²` and `r⁴`. Both shifts preserve every lower cutoff.
-/

namespace Langlands.SyracuseMeasureBook

open Filter Topology

/-- A positive prefix whose total clock meets a linear lower cutoff. -/
def retained (d : ℕ) {m : ℕ} (x : ℤ_[3]) (a : Fin m → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ d*m ≤ ∑ i, a i ∧ wordCompat m (List.ofFn a) x

def unitCarry {m : ℕ} (x : ℤ_[3]) (a : Fin m → ℕ) : Prop :=
  ∃ y : ℤ_[3], IsUnit y ∧ x = applySyracuseSim (List.ofFn a) y

noncomputable def retainedMass (r : ℝ) (d m : ℕ) (x : ℤ_[3]) : ℝ :=
  wordProb r m (retained d x)

noncomputable def retainedMinimum (r : ℝ) (d m : ℕ) : ℝ := ⨅ x : ℤ_[3]ˣ, retainedMass r d m x

private theorem wordProb_eq_tsum (r : ℝ) (m : ℕ) (P : (Fin m → ℕ) → Prop) [DecidablePred P] :
    wordProb r m P = ∑' a, if P a then tupleWeight r a else 0 := by
  unfold wordProb
  apply tsum_congr
  intro a
  by_cases ha : P a <;> simp [ha]

private lemma wordProb_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (P : (Fin m → ℕ) → Prop) :
    0 ≤ wordProb r m P := by
  apply tsum_nonneg; intro a
  split_ifs <;> first | exact tupleWeight_nonneg hr hr' _ | rfl

private lemma wordProb_mono {r : ℝ} (hr : 0 < r) (hr' : r < 1) {m : ℕ} {P Q : (Fin m → ℕ) → Prop}
    (hp : ∀ a, P a → Q a) : wordProb r m P ≤ wordProb r m Q := by
  classical
  apply (wordProb_summable hr hr' P).tsum_le_tsum _ (wordProb_summable hr hr' Q)
  intro a
  split_ifs <;> first | contradiction | rfl | exact tupleWeight_nonneg hr hr' _ | exact False.elim (by grind)

private def shift (k : Bool) : ℕ := if k then 4 else 2

private def shifted {m : ℕ} (a : Fin (m+1) → ℕ) (k : Bool) : Fin (m+1) → ℕ :=
  Fin.snoc (Fin.init a) (a (Fin.last m)+shift k)

private noncomputable def newCarry (k : Bool) (y : ℤ_[3]) : ℤ_[3] := if k then 16*y+5 else 4*y+1

private theorem shift_phi (k : Bool) (e : ℕ) (y : ℤ_[3]) :
    phi (e+shift k) (newCarry k y) = phi e y := by
  apply mul_left_cancel₀ (a := (2:ℤ_[3])^(e+shift k)) (pow_ne_zero _ (by norm_num))
  rw [phi_spec, pow_add, mul_comm ((2:ℤ_[3])^e) (2^shift k), mul_assoc,phi_spec]
  cases k <;> simp [newCarry,shift] <;> ring

private theorem split_last {m : ℕ} (a : Fin (m+1) → ℕ) (y : ℤ_[3]) :
    applySyracuseSim (List.ofFn a) y =
      applySyracuseSim (List.ofFn (Fin.init a)) (phi (a (Fin.last m)) y) := by
  rw [List.ofFn_succ' a,List.concat_eq_append]
  simp [applySyracuseSim,List.foldr_append]
  rfl

private theorem shift_point {m : ℕ} (a : Fin (m+1) → ℕ) (k : Bool) (y : ℤ_[3]) :
    applySyracuseSim (List.ofFn (shifted a k)) (newCarry k y) = applySyracuseSim (List.ofFn a) y := by
  rw [split_last (shifted a k), split_last a]
  simp [shifted,shift_phi]

private lemma nonunit_digit {y : ℤ_[3]} (hy : ¬IsUnit y) :
    PadicInt.toZModPow 1 y = 0 := by
  obtain ⟨u,hu⟩ := (PadicInt.norm_lt_one_iff_dvd y).mp (PadicInt.not_isUnit_iff.mp hy)
  rw [hu,map_mul,map_natCast]
  change (3 : ZMod 3)*_ = 0
  rw [show (3 : ZMod 3)=0 by decide,zero_mul]

private lemma newCarry_digit {y : ℤ_[3]} (hy : ¬IsUnit y) (k : Bool) :
    PadicInt.toZModPow 1 (newCarry k y) = if k then 2 else 1 := by
  cases k <;> simp [newCarry,map_ofNat,nonunit_digit hy]; decide

private lemma newCarry_unit {y : ℤ_[3]} (hy : ¬IsUnit y) (k : Bool) : IsUnit (newCarry k y) := by
  by_contra h
  have hc := (newCarry_digit hy k).symm.trans (nonunit_digit h)
  cases k <;> revert hc <;> decide

private lemma shifted_weight {m : ℕ} (a : Fin (m+1) → ℕ) (ha : ∀ i, 0 < a i) (r : ℝ) (k : Bool) :
    tupleWeight r (shifted a k) = r^(shift k)*tupleWeight r a := by
  have he := ha (Fin.last m)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  unfold tupleWeight
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i => gapWeight r (a i))]
  simp [shifted,Fin.init,hn,Nat.succ_add,gapWeight,pow_add]
  ring

private lemma shifted_pos {m : ℕ} {a : Fin (m+1) → ℕ} (ha : ∀ i, 0 < a i) (k : Bool) :
    ∀ i, 0 < shifted a k i := by
  intro i
  induction i using Fin.lastCases with
  | last => simp only [shifted,Fin.snoc_last]; have := ha (Fin.last m); omega
  | cast i => exact (by simpa [shifted,Fin.init] using ha i.castSucc)

private lemma shifted_sum {m : ℕ} (a : Fin (m+1) → ℕ) (k : Bool) :
    ∑ i, shifted a k i = (∑ i, a i)+shift k := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc a]
  simp [shifted,Fin.init,add_assoc]

private lemma carry_witness {d m : ℕ} {x : ℤ_[3]} {a : Fin m → ℕ} (ha : retained d x a)
    (hn : ¬ unitCarry x a) : ∃ y, ¬IsUnit y ∧ x = applySyracuseSim (List.ofFn a) y := by
  obtain ⟨y,hy⟩ := (wordCompat_iff_exists _ x).mp (by simpa using ha.2.2 :
      wordCompat (List.ofFn a).length (List.ofFn a) x)
  exact ⟨y,fun hu => hn ⟨y,hu,hy⟩,hy⟩

private lemma shift_bad {d m : ℕ} {x : ℤ_[3]} {a : Fin (m+1) → ℕ} (ha : retained d x a)
    (hn : ¬unitCarry x a) (k : Bool) : retained d x (shifted a k) ∧ unitCarry x (shifted a k) := by
  obtain ⟨y,hy,hx⟩ := carry_witness ha hn
  have h := hx.trans (shift_point a k y).symm
  exact ⟨⟨shifted_pos ha.1 k,(shifted_sum a k) ▸ by have := ha.2.1; omega,
    by simpa using ((wordCompat_iff_exists _ _).mpr ⟨_,h⟩)⟩, _,newCarry_unit hy k,h⟩

/-- Quantitative carry retention. The two images of every bad word have
distinct nonzero first digits even when the source and cutoff are fixed. -/
theorem unitCarry_mass_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d m : ℕ) (x : ℤ_[3]) :
    (r^2+r^4)*retainedMass r d (m+1) x ≤
      (1+r^2+r^4)*wordProb r (m+1) (fun a => retained d x a ∧ unitCarry x a) := by
  classical
  let bad := fun a : Fin (m+1) → ℕ => retained d x a ∧ ¬unitCarry x a
  let good := fun a : Fin (m+1) → ℕ => retained d x a ∧ unitCarry x a
  let F := fun a => if good a then tupleWeight r a else 0
  let E := fun z : Bool × Subtype bad => shifted z.2.val z.1
  have hi : Function.Injective E := by
    rintro ⟨k,⟨a,ha⟩⟩ ⟨l,⟨b,hb⟩⟩ (he : shifted a k = shifted b l)
    obtain ⟨y,hy,hx⟩ := carry_witness ha.1 ha.2
    obtain ⟨z,hz,hx'⟩ := carry_witness hb.1 hb.2
    have he' : newCarry k y = newCarry l z := by
      apply sim_injective (List.ofFn (shifted a k))
      rw [shift_point,← hx,he,shift_point,← hx']
    have hk : k = l := by
      have h := congrArg (PadicInt.toZModPow 1) he'
      rw [newCarry_digit hy,newCarry_digit hz] at h
      cases k <;> cases l <;> first | rfl | revert h; decide
    subst l
    congr 2
    have hx₁ := congrArg Fin.init he
    have hx₂ := congrFun he (Fin.last m)
    simp [shifted] at hx₁ hx₂
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b,hx₁,hx₂]
  have hs := (tupleWeight_sum hr hr' (m+1)).summable.subtype bad
  have hsum := (hasSum_fintype (fun k : Bool => r^shift k)).summable.mul_of_nonneg hs
    (fun k => pow_nonneg hr.le _) (fun a => tupleWeight_nonneg hr hr' _)
  have hcmp := hsum.tsum_le_tsum_of_inj E hi (fun a _ => by split_ifs <;>
      first | exact tupleWeight_nonneg hr hr' _ | rfl)
    (fun ⟨k,a⟩ => by
      have hg := shift_bad a.property.1 a.property.2 k
      simp [E,if_pos (show good (shifted a.val k) from hg), shifted_weight _ a.property.1.1])
    (wordProb_summable hr hr' good : Summable F)
  rw [hsum.tsum_prod] at hcmp
  simp_rw [tsum_mul_left] at hcmp
  rw [tsum_fintype, Fintype.sum_bool] at hcmp
  have hbad : (∑' a : Subtype bad, tupleWeight r a.val) = wordProb r (m+1) bad := by
    change (∑' a : {a | bad a}, tupleWeight r a.val) = _
    rw [tsum_subtype]
    apply tsum_congr
    intro a
    by_cases h : bad a <;> simp [Set.indicator,h]
  rw [← wordProb_eq_tsum] at hcmp
  simp only [Function.comp_apply] at hcmp
  rw [hbad] at hcmp
  have htotal : retainedMass r d (m+1) x = wordProb r (m+1) bad + wordProb r (m+1) good := by
    rw [wordProb_eq_tsum r _ bad,wordProb_eq_tsum r _ good, ← (wordProb_summable hr hr' bad).tsum_add (wordProb_summable hr hr' good)]
    apply tsum_congr
    intro a
    by_cases h : retained d x a <;> by_cases hu : unitCarry x a <;> simp [h,hu,bad,good]
  rw [htotal]
  simp only [shift, if_true, Bool.false_eq_true, if_false] at hcmp
  linarith

/-- Independent suffixes contribute their true minimum at every retained unit carry. -/
theorem retainedMass_append {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d m n : ℕ) (x : ℤ_[3]) :
    wordProb r m (fun a => retained d x a ∧ unitCarry x a) * retainedMinimum r d n ≤
      retainedMass r d (m+n) x := by
  classical
  let G := fun a : Fin m → ℕ => retained d x a ∧ unitCarry x a
  let Q := fun (a : Fin m → ℕ) (b : Fin n → ℕ) => retained d x (Fin.append a b)
  let c := retainedMinimum r d n
  have hmin (y : ℤ_[3]) (hy : IsUnit y) : c ≤ retainedMass r d n y := by
    have hbb : BddBelow (Set.range (fun u : ℤ_[3]ˣ => retainedMass r d n u)) :=
      ⟨0, by rintro _ ⟨u,rfl⟩; exact wordProb_nonneg hr hr' _ _⟩
    simpa [c,retainedMinimum] using ciInf_le hbb hy.unit
  have hupper (a : Fin m → ℕ) : wordProb r n (Q a) ≤ 1 := by
    rw [← (tupleWeight_sum hr hr' n).tsum_eq]
    exact (wordProb_summable hr hr' _).tsum_le_tsum (fun b => by split_ifs <;>
      first | rfl | exact tupleWeight_nonneg hr hr' _) (tupleWeight_sum hr hr' n).summable
  rw [retainedMass, wordProb_append hr hr', wordProb_eq_tsum r _ G, ← tsum_mul_right]
  apply ((wordProb_summable hr hr' G).mul_right c).tsum_le_tsum _
    (Summable.of_nonneg_of_le (fun a => mul_nonneg (tupleWeight_nonneg hr hr' _) (wordProb_nonneg hr hr' _ _))
      (fun a => mul_le_of_le_one_right (tupleWeight_nonneg hr hr' _) (hupper a)) (tupleWeight_sum hr hr' _).summable)
  intro a
  by_cases ha : G a
  · rw [if_pos ha]
    obtain ⟨⟨hp,ht,_⟩,y,hy,hx⟩ := ha
    apply mul_le_mul_of_nonneg_left _ (tupleWeight_nonneg hr hr' _)
    refine (hmin y hy).trans (wordProb_mono hr hr' ?_)
    intro b hb
    refine ⟨?_,?_,?_⟩
    · intro i; induction i using Fin.addCases <;> simp [hp,hb.1]
    · rw [Fin.sum_univ_add]
      simpa [Nat.mul_add] using Nat.add_le_add ht hb.2.1
    · have H := (wordCompat_append_at (List.ofFn a) (List.ofFn b) y).mpr (by simpa using hb.2.2)
      simpa only [List.ofFn_fin_append, List.length_ofFn, ← hx] using H
  · rw [if_neg ha,zero_mul]
    exact mul_nonneg (tupleWeight_nonneg hr hr' _) (wordProb_nonneg hr hr' _ _)

/-- The fair carry fraction is exactly the uniform lower bound `5/21` on the
unnormalized law. Unit Haar normalization supplies the remaining `3/2`. -/
theorem fair_retained_split (d m n : ℕ) (x : ℤ_[3]) :
    (5/21 : ℝ)*retainedMass (1/2) d (m+1) x * retainedMinimum (1/2) d n ≤
      retainedMass (1/2) d ((m+1)+n) x := by
  have h := unitCarry_mass_bound (r := 1/2) (by norm_num) (by norm_num) d m x
  norm_num at h
  apply le_trans _ (retainedMass_append (r := 1/2) (by norm_num) (by norm_num) d (m+1) n x)
  apply mul_le_mul_of_nonneg_right (by linarith)
  exact le_ciInf fun y => wordProb_nonneg (by norm_num) (by norm_num) _ _


private theorem retained_continuous (r : ℝ) (d m : ℕ) : Continuous (retainedMass r d m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_const (y := retainedMass r d m x)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < (3:ℝ)^(-(m:ℤ)))] with y hy
  have hnorm := (Metric.mem_ball.mp hy).le
  rw [dist_eq_norm] at hnorm
  have hh := (PadicInt.norm_le_pow_iff_mem_span_pow (y-x) m).mp hnorm
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at hh
  unfold retainedMass
  congr 1
  funext a
  simp [retained,wordCompat,hh]

theorem retainedMinimum_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d m : ℕ) (x : ℤ_[3]ˣ) :
    retainedMinimum r d m ≤ retainedMass r d m x := by
  apply ciInf_le _ x
  exact ⟨0,by rintro _ ⟨u,rfl⟩; exact wordProb_nonneg hr hr' _ _⟩

theorem retainedMinimum_attained {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d m : ℕ) :
    ∃ x : ℤ_[3]ˣ, retainedMass r d m x = retainedMinimum r d m := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := ℤ_[3]ˣ))
    ((retained_continuous r d m).comp Units.continuous_val).continuousOn
  exact ⟨x,le_antisymm (le_ciInf fun u => hx (Set.mem_univ u)) (retainedMinimum_le hr hr' _ _ _)⟩

theorem retained_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) {d : ℕ} (hd : d ≤ 2)
    (m : ℕ) {x : ℤ_[3]} (hx : IsUnit x) : 0 < retainedMass r d m x := by
  classical
  obtain ⟨w,hw,hb,y,_,hy⟩ := exists_bounded_word m hx
  subst m
  have hs : 2*w.length ≤ w.sum := by
    clear hy
    induction w with
    | nil => simp
    | cons e w ih =>
      have H := ih fun a ha => hb _ (.tail _ ha)
      have := (hb e (.head _)).1
      simp only [List.length_cons,List.sum_cons]
      omega
  have hp (i : Fin w.length) : 0 < w.get i := by have := (hb _ (List.get_mem _ i)).1; omega
  have hret : retained d x w.get := by
    refine ⟨hp,?_,?_⟩
    · rw [← Fin.sum_ofFn,List.ofFn_get]
      exact (Nat.mul_le_mul_right _ hd).trans hs
    · rw [List.ofFn_get,wordCompat_iff_exists]; exact ⟨y,hy⟩
  have hw0 : 0 < tupleWeight r w.get := by rw [tupleWeight_formula,if_pos hp]; positivity
  apply hw0.trans_le
  have H := (wordProb_summable hr hr' (retained d x)).le_tsum w.get (fun a _ => by
    split_ifs <;> first | exact tupleWeight_nonneg hr hr' _ | rfl)
  simpa only [if_pos hret,retainedMass,wordProb_eq_tsum] using H

private theorem retained_le_one {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d m : ℕ) (x : ℤ_[3]) :
    retainedMass r d m x ≤ 1 := by
  classical
  rw [← (tupleWeight_sum hr hr' m).tsum_eq]
  exact (wordProb_summable hr hr' _).tsum_le_tsum (fun a => by split_ifs <;>
    first | rfl | exact tupleWeight_nonneg hr hr' _) (tupleWeight_sum hr hr' m).summable

noncomputable def carryFraction (r : ℝ) : ℝ := (r^2+r^4)/(1+r^2+r^4)

theorem retained_split {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d : ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) (x : ℤ_[3]) :
    carryFraction r * retainedMass r d m x * retainedMinimum r d n ≤ retainedMass r d (m+n) x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  apply le_trans _ (retainedMass_append hr hr' d (m+1) n x)
  apply mul_le_mul_of_nonneg_right _ (le_ciInf fun y => wordProb_nonneg hr hr' _ _)
  rw [carryFraction, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using unitCarry_mass_bound hr hr' d m x

/-- The minimum growth on the split clock, before multiplication by the Haar factor three. -/
noncomputable def retainedRate (r : ℝ) (d : ℕ) : ℝ :=
  liminf (fun n : ℕ => retainedMinimum r d n^(1/(n:ℝ))) atTop

theorem retained_rate_and_root {r : ℝ} (hr : 0 < r) (hr' : r < 1) {d : ℕ} (hd : d ≤ 2) :
    0 < retainedRate r d ∧
    Tendsto (fun n : ℕ => retainedMinimum r d n ^ (1/(n:ℝ))) atTop (𝓝 (retainedRate r d)) ∧
    ∃ x : ℤ_[3]ˣ, ∀ j > 0, retainedMinimum r d j ≤ retainedMass r d j x ∧
      carryFraction r * retainedMass r d j x ≤ retainedRate r d ^ j := by
  let h := retainedMinimum r d
  let c := carryFraction r
  have hc : 0 < c := by dsimp [c,carryFraction]; positivity
  have hc' : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith : r^2+r^4 ≤ 1+r^2+r^4)
  have hpos (n : ℕ) : 0 < h n := by
    obtain ⟨u,hu⟩ := retainedMinimum_attained hr hr' d n
    rw [show h n = _ from hu.symm]
    exact retained_pos hr hr' hd n u.isUnit
  have hb (n : ℕ) : c * h n ≤ 1 := mul_le_one₀ hc'
    (hpos n).le ((retainedMinimum_le hr hr' d n 1).trans (retained_le_one hr hr' _ _ _))
  have hmul (m n : ℕ) : (c*h m)*(c*h n) ≤ c*h (m+n) := by
    by_cases hm : m = 0
    · subst m
      simpa only [Nat.zero_add] using mul_le_of_le_one_left (mul_nonneg hc.le (hpos n).le) (hb 0)
    · obtain ⟨x,hx⟩ := retainedMinimum_attained hr hr' d (m+n)
      have h₁ := retained_split hr hr' d (Nat.pos_of_ne_zero hm) n x
      have h₂ := retainedMinimum_le hr hr' d m x
      change _ ≤ retainedMass r d (m+n) x at h₁
      rw [hx] at h₁
      calc
        _ = c * (c*h m*h n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₂ hc.le) (hpos n).le).trans h₁) hc.le
  obtain ⟨L,hL,_,ht⟩ := supermultiplicative_root_limit (fun n => mul_pos hc (hpos n)) hb hmul
  have hcroot : Tendsto (fun n : ℕ => c ^ (1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c)).rpow tendsto_one_div_atTop_nhds_zero_nat (.inl hc.ne')
  have hlim : Tendsto (fun n : ℕ => h n ^ (1/(n:ℝ))) atTop (𝓝 L) := by
    convert (ht.div hcroot one_ne_zero) using 1
    · ext n
      dsimp only [Pi.div_apply]
      rw [Real.mul_rpow hc.le (hpos n).le, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc _).ne']
    · simp
  have hrate : retainedRate r d = L := hlim.liminf_eq
  rw [hrate]
  refine ⟨hL,hlim,exists_record_minimum_root hL hpos ?_ (retainedMinimum_attained hr hr' d)
    (retainedMinimum_le hr hr' d) (fun j n hj _ x => retained_split hr hr' d hj n x) hlim⟩
  exact fun j => (retained_continuous r d j).comp Units.continuous_val

theorem retainedMass_eq_clock_sum {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d m : ℕ) (x : ℤ_[3]) :
    retainedMass r d m x = ∑' t, if d*m ≤ t then (countClock m t x : ℝ)*(1-r)^m*r^(t-m) else 0 := by
  classical
  rw [retainedMass,wordProb_by_clock hr hr']
  apply tsum_congr
  intro t
  by_cases ht : d*m ≤ t
  · rw [if_pos ht]
    apply congrArg (fun S : Finset (Fin m → ℕ) => (S.card : ℝ)*(1-r)^m*r^(t-m))
    ext a
    rw [Finset.mem_filter,Finset.Nat.mem_antidiagonalTuple,mem_clockWords]
    dsimp [retained]
    grind
  · rw [if_neg ht]
    have hempty : ∀ (inst : DecidablePred (fun a : Fin m → ℕ => (∀ i, 0 < a i) ∧ retained d x a)),
        @Finset.filter _ _ inst (Finset.Nat.antidiagonalTuple m t) = ∅ := by
      intro inst
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hA,_,_,hT,_⟩ := Finset.mem_filter.mp ha
      exact ht ((Finset.Nat.mem_antidiagonalTuple.mp hA) ▸ hT)
    simp only [hempty,Finset.card_empty,Nat.cast_zero,zero_mul]

theorem retainedMass_zero_cutoff {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    retainedMass r 0 m x = cylMass r m x := by simp [retainedMass_eq_clock_sum hr hr',cylMass]

theorem retainedMass_fair_long (m : ℕ) (x : ℤ_[3]) :
    retainedMass (1/2) 2 m x = ∑' t, if 2*m ≤ t then (countClock m t x : ℝ)*(1/2:ℝ)^t else 0 := by
  rw [retainedMass_eq_clock_sum (by norm_num) (by norm_num)]
  apply tsum_congr
  intro t
  split_ifs with ht
  · norm_num only [show (1-1/2:ℝ)=1/2 by norm_num]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  · rfl

/-- A complete level of unit residues has total retained mass at most one. -/
theorem retainedMinimum_mean_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d k : ℕ) :
    (2*3^k : ℝ)*retainedMinimum r d (k+1) ≤ 1 := by
  classical
  let U := (ZMod (3^(k+1)))ˣ
  let lift := fun b : U => (((b : ZMod (3^(k+1))).val : ℕ) : ℤ_[3])
  have hu (b : U) : IsUnit (lift b) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact ((ZMod.val_coe_unit_coprime b).of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero k))).symm
  have hc : (Fintype.card U : ℝ) = 2*3^k := by
    change (Fintype.card (ZMod (3^(k+1)))ˣ : ℝ) = _
    rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    push_cast; ring
  calc
    _ = ∑ _ : U, retainedMinimum r d (k+1) := by simp [hc]
    _ ≤ ∑ b : U, retainedMass r d (k+1) (lift b) := Finset.sum_le_sum fun b _ =>
      by simpa using retainedMinimum_le hr hr' d (k+1) (hu b).unit
    _ ≤ _ := by
      simp_rw [retainedMass,wordProb_eq_tsum]
      rw [← Summable.tsum_finsetSum (fun b _ => wordProb_summable hr hr' (retained d (lift b))),
        ← (tupleWeight_sum hr hr' (k+1)).tsum_eq]
      apply (summable_sum (s := Finset.univ) (fun b _ => wordProb_summable hr hr' (retained d (lift b)))).tsum_le_tsum _
        (tupleWeight_sum hr hr' (k+1)).summable
      intro a
      by_cases he : ∃ b : U, retained d (lift b) a
      · obtain ⟨b,hb⟩ := he
        rw [Finset.sum_eq_single b,if_pos hb]
        · intro c _ hcb
          apply if_neg
          intro hc'
          have eqd (z : U) (hz : retained d (lift z) a) :
              (z : ZMod (3^(k+1))) = PadicInt.toZModPow (k+1) (applySyracuseSim (List.ofFn a) 0) := by
            have H := (wordCompat_iff_residue (List.ofFn a) (lift z) 0).mp (by simpa using hz.2.2)
            have H' : PadicInt.toZModPow (k+1) (lift z) =
                PadicInt.toZModPow (k+1) (applySyracuseSim (List.ofFn a) 0) :=
              (congrArg (fun n => PadicInt.toZModPow n (lift z) =
                PadicInt.toZModPow n (applySyracuseSim (List.ofFn a) 0)) (List.length_ofFn (f := a))).mp H
            simpa [lift] using H'
          exact hcb (Units.ext ((eqd c hc').trans (eqd b hb).symm))
        · simp
      · push Not at he
        simpa [he] using tupleWeight_nonneg hr hr' a

end Langlands.SyracuseMeasureBook
