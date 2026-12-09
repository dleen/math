import Langlands.CFClockCounting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Empirical collision frequencies after a finite head

The sequence in this file is the actual sequence of labels, including its
finite head. A periodic tail implies convergence of its ordered equal-label
pair count, divided by `N²`, to the pair count on one period divided by `s²`.
No limit hypothesis is supplied by the caller.

The labels may be rational cubeclasses, or classes of signed elliptic marks
modulo a fixed subgroup. The theorem uses only their equality relation;
identifying either arithmetic relation with label equality is a separate
arithmetic input. See `results/ternary-mark-division.md`, “One collision
frequency distinguishes all three orbit fates”.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Langlands.Collision

/-- Ordered equal-label pairs in the first `N` terms, normalized by `N²`.
The value at `N = 0` uses the ordinary real division convention. -/
def empiricalCollision {α : Type*} [DecidableEq α] (q : ℕ → α) (N : ℕ) : ℝ :=
  (pairCount (Finset.range N) q : ℝ) / (N : ℝ) ^ 2

/-- A nonnegative quantity vanishes when its square is bounded by a
vanishing quantity. Useful for the clock bounds on an injective prefix. -/
theorem tendsto_zero_of_sq_le {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ^ 2 ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (hf n)
  · intro b hb
    filter_upwards [(tendsto_order.mp hg).2 (b ^ 2) (sq_pos_of_pos hb)] with n hn
    by_contra hnot
    have hbf : b ≤ f n := le_of_not_gt hnot
    have hsq := mul_self_le_mul_self hb.le hbf
    nlinarith [hfg n]

/-- Refining a label can only remove collisions. This applies in particular
when equality of signed-mark classes implies equality of rational charges. -/
theorem pairCount_le_of_refinement {ι α β : Type*}
    [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (S : Finset ι) (q : ι → α) (r : ι → β)
    (h : ∀ i ∈ S, ∀ j ∈ S, q i = q j → r i = r j) :
    pairCount S q ≤ pairCount S r := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj, h j hj i hi hji⟩

theorem empiricalCollision_le_of_refinement {α β : Type*}
    [DecidableEq α] [DecidableEq β] (q : ℕ → α) (r : ℕ → β)
    (h : ∀ i j, q i = q j → r i = r j) (N : ℕ) :
    empiricalCollision q N ≤ empiricalCollision r N := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast pairCount_le_of_refinement (Finset.range N) q r
    (fun i _ j _ hij => h i j hij)

private theorem periodic_mod {β : Type*} (f : ℕ → β) {s : ℕ}
    (hf : Function.Periodic f s) (n : ℕ) : f n = f (n % s) := by
  have h : f (n % s + (n / s) * s) = f (n % s) := by
    simpa only [Nat.cast_id] using hf.nat_mul (n / s) (n % s)
  rw [Nat.mul_comm (n / s) s, Nat.mod_add_div] at h
  exact h

private theorem periodic_sum_mul (f : ℕ → ℝ) {s : ℕ}
    (hf : Function.Periodic f s) (k : ℕ) :
    (∑ i ∈ Finset.range (k * s), f i) =
      (k : ℝ) * ∑ i ∈ Finset.range s, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : (∑ i ∈ Finset.range s, f (k * s + i)) =
        ∑ i ∈ Finset.range s, f i := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Nat.cast_id, Nat.add_comm] using hf.nat_mul k i
    rw [hshift, Nat.cast_add, Nat.cast_one]
    ring

private theorem periodic_sum_div_mod (f : ℕ → ℝ) {s : ℕ}
    (hf : Function.Periodic f s) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) =
      (n / s : ℕ) * (∑ i ∈ Finset.range s, f i) +
        ∑ i ∈ Finset.range (n % s), f i := by
  conv_lhs => rw [← Nat.div_add_mod' n s]
  rw [Finset.sum_range_add, periodic_sum_mul f hf]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.cast_id, Nat.add_comm] using hf.nat_mul (n / s) i

/-- Cesàro averaging of a periodic `[0,1]`-valued sequence, with its limit
proved from periodicity. The remainder of the last period costs at most `s`. -/
theorem tendsto_periodic_average (f : ℕ → ℝ) (s : ℕ) (hs : 0 < s)
    (hf : Function.Periodic f s) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / (n : ℝ)) atTop
      (𝓝 ((∑ i ∈ Finset.range s, f i) / (s : ℝ))) := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hquot : Tendsto (fun n : ℕ => (n / s : ℕ) / (n : ℝ)) atTop
      (𝓝 (1 / (s : ℝ))) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_mod_div_atTop_nhds_zero_nat hs)).div_const (s : ℝ)
    simp only [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hdecomp : (n % s : ℝ) + (n / s : ℕ) * (s : ℝ) = n := by
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.mod_add_div n s)
    field_simp [hn0, hs0]
    nlinarith
  have hrem : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n % s), f i) / (n : ℝ)) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero
      (b := (0 : ℝ)) (B := (s : ℝ))
    · exact .of_forall (fun n => Finset.sum_nonneg fun i _ => hf0 i)
    · apply Eventually.of_forall
      intro n
      calc
        (∑ i ∈ Finset.range (n % s), f i) ≤
            ∑ _i ∈ Finset.range (n % s), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hf1 i
        _ = (n % s : ℕ) := by simp
        _ ≤ (s : ℝ) := by exact_mod_cast (Nat.mod_lt n hs).le
    · exact tendsto_natCast_atTop_atTop
  have hlim := (hquot.const_mul (∑ i ∈ Finset.range s, f i)).add hrem
  simp only [mul_one_div, add_zero] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun n => by
    change (∑ i ∈ Finset.range s, f i) * ((n / s : ℕ) / (n : ℝ)) +
        (∑ i ∈ Finset.range (n % s), f i) / (n : ℝ) =
      (∑ i ∈ Finset.range n, f i) / (n : ℝ)
    rw [periodic_sum_div_mod f hf n, add_div]
    ring

/-- A finite head has vanishing contribution to an empirical average. -/
theorem tendsto_eventually_periodic_average (f : ℕ → ℝ) (H s : ℕ) (hs : 0 < s)
    (hf : Function.Periodic (fun n => f (H + n)) s)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / (n : ℝ)) atTop
      (𝓝 ((∑ i ∈ Finset.range s, f (H + i)) / (s : ℝ))) := by
  have htail := tendsto_periodic_average (fun n => f (H + n)) s hs hf
    (fun n => hf0 _) (fun n => hf1 _)
  have hhead : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range H, f i) / (n + H : ℕ)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat
      (∑ i ∈ Finset.range H, f i)).comp (tendsto_add_atTop_nat H)
  have hlim := hhead.add (htail.mul (tendsto_natCast_div_add_atTop (H : ℝ)))
  simp only [mul_one, zero_add] at hlim
  apply (tendsto_add_atTop_iff_nat H).mp
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  change (∑ i ∈ Finset.range H, f i) / (n + H : ℕ) +
      ((∑ i ∈ Finset.range n, f (H + i)) / (n : ℝ)) *
        ((n : ℝ) / ((n : ℝ) + (H : ℝ))) =
    (∑ i ∈ Finset.range (n + H), f i) / (n + H : ℕ)
  rw [Nat.add_comm n H, Finset.sum_range_add]
  push_cast
  rw [add_div]
  congr 1
  field_simp [hn0]
  ring

private theorem cast_card_filter {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ((S.filter p).card : ℝ) = ∑ i ∈ S, if p i then (1 : ℝ) else 0 := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

/-- The range of an eventually periodic sequence is covered by its finite
head and one period; this is the finite support used in the proof below. -/
theorem mem_head_period_image {α : Type*} [DecidableEq α]
    (q : ℕ → α) (H s : ℕ) (hs : 0 < s)
    (hq : Function.Periodic (fun n => q (H + n)) s) (n : ℕ) :
    q n ∈ (Finset.range (H + s)).image q := by
  by_cases hn : n < H
  · exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
  · have hH : H ≤ n := by omega
    have hmodlt := Nat.mod_lt (n - H) hs
    refine Finset.mem_image.mpr
      ⟨H + (n - H) % s, Finset.mem_range.mpr (by omega), ?_⟩
    have hmod := periodic_mod (fun k => q (H + k)) hq (n - H)
    simpa only [Nat.add_sub_of_le hH] using hmod.symm

/-- Eventual periodicity of the actual labels proves existence of the
collision limit, and identifies it with the normalized one-period count. -/
theorem tendsto_empiricalCollision_of_eventually_periodic
    {α : Type*} [DecidableEq α] (q : ℕ → α) (H s : ℕ) (hs : 0 < s)
    (hq : Function.Periodic (fun n => q (H + n)) s) :
    Tendsto (empiricalCollision q) atTop
      (𝓝 ((pairCount (Finset.range s) (fun i => q (H + i)) : ℝ) /
        (s : ℝ) ^ 2)) := by
  let T := (Finset.range (H + s)).image q
  have hsupport : ∀ n, q n ∈ T := mem_head_period_image q H s hs hq
  have havg (a : α) : Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun i => q i = a).card : ℝ) / (n : ℝ)) atTop
      (𝓝 ((((Finset.range s).filter fun i => q (H + i) = a).card : ℝ) /
        (s : ℝ))) := by
    simp only [cast_card_filter]
    apply tendsto_eventually_periodic_average
      (fun n => if q n = a then (1 : ℝ) else 0) H s hs
    · intro n
      change (if q (H + (n + s)) = a then (1 : ℝ) else 0) =
        (if q (H + n) = a then (1 : ℝ) else 0)
      have hqn := hq n
      change q (H + (n + s)) = q (H + n) at hqn
      rw [hqn]
    · intro n
      split_ifs <;> norm_num
    · intro n
      split_ifs <;> norm_num
  have hlim := tendsto_finsetSum T (fun a _ => (havg a).pow 2)
  have hperiod : ∀ i ∈ Finset.range s, q (H + i) ∈ T :=
    fun i _ => hsupport _
  have heq (n : ℕ) : empiricalCollision q n =
      ∑ a ∈ T,
        ((((Finset.range n).filter fun i => q i = a).card : ℝ) / (n : ℝ)) ^ 2 := by
    unfold empiricalCollision
    rw [pairCount_eq_sum_sq (Finset.range n) q T (fun i _ => hsupport i)]
    simp only [Nat.cast_sum, Nat.cast_pow, Finset.sum_div, div_pow]
  have hpeq : ((pairCount (Finset.range s) (fun i => q (H + i)) : ℝ) /
      (s : ℝ) ^ 2) = ∑ a ∈ T,
        ((((Finset.range s).filter fun i => q (H + i) = a).card : ℝ) /
          (s : ℝ)) ^ 2 := by
    rw [pairCount_eq_sum_sq (Finset.range s) (fun i => q (H + i)) T hperiod]
    simp only [Nat.cast_sum, Nat.cast_pow, Finset.sum_div, div_pow]
  rw [hpeq]
  exact hlim.congr' (Eventually.of_forall fun n => (heq n).symm)

/-- Matching positions in a period always collide, so the limiting
frequency is at least `1/s`, without an injectivity assumption on the labels. -/
theorem one_div_le_period_collision {α : Type*} [DecidableEq α]
    (q : ℕ → α) (s : ℕ) (hs : 0 < s) :
    1 / (s : ℝ) ≤ (pairCount (Finset.range s) q : ℝ) / (s : ℝ) ^ 2 := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hp : (s : ℝ) ≤ (pairCount (Finset.range s) q : ℝ) := by
    have hpN := card_le_pairCount (Finset.range s) q
    simp only [Finset.card_range] at hpN
    exact_mod_cast hpN
  calc
    1 / (s : ℝ) = (s : ℝ) / (s : ℝ) ^ 2 := by
      field_simp [hsR.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hp (sq_nonneg _)

/-- An eventually constant actual label sequence has collision frequency
one, even though its finite-prefix pair counts may differ from `N²`. -/
theorem tendsto_empiricalCollision_of_eventually_constant
    {α : Type*} [DecidableEq α] (q : ℕ → α) (H : ℕ) (a : α)
    (hq : ∀ n, q (H + n) = a) :
    Tendsto (empiricalCollision q) atTop (𝓝 1) := by
  have hper : Function.Periodic (fun n => q (H + n)) 1 := by
    intro n
    change q (H + (n + 1)) = q (H + n)
    exact (hq (n + 1)).trans (hq n).symm
  have h := tendsto_empiricalCollision_of_eventually_periodic q H 1 (by omega) hper
  have hpc : pairCount (Finset.range 1) (fun i => q (H + i)) = 1 := by
    simp only [pairCount, Finset.range_one, Finset.sum_singleton,
      Finset.filter_singleton, ite_true, Finset.card_singleton]
  simpa only [hpc, Nat.cast_one, one_pow, div_one] using h

end Langlands.Collision
