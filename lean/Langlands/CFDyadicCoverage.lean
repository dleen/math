import Langlands.CFLocalHistory
import Collatz.CrandallTreeResidues

/-!
# Bounded fertile-target coverage of dyadic classes

For a three-unit target, one bounded odd child supplies any prescribed
three-adic class.  The dyadic induction then prefixes one actual shortcut step
per bit while carrying enough three-adic precision for odd inverse steps.
No assumption about reaching 1 is used.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.CFDyadicCoverage

open Collatz.CrandallTree
open Langlands.History Langlands.CFLocalHistory

/-- If the displayed odd-child exponent is known, it is the exact shortcut
clock to the parent. -/
theorem odd_child_clock {a x y : ℕ} (ha : 1 ≤ a) (hx : Odd x)
    (he : 2 ^ a * y = 3 * x + 1) : (U 3)^[a] x = y := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have e : 3 * x + 1 = 2 * (2 ^ b * y) := by
    rw [← he]
    ring
  rw [Function.iterate_succ_apply, U_odd (Nat.odd_iff.mp hx), e,
    Nat.mul_div_cancel_left _ two_pos, iterate_U_two_pow_mul]

/-- Either 2 or 4 carries a three-unit to 1 modulo 3. -/
theorem fertile_exponent (y : ℕ) (hy : ¬ 3 ∣ y) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 2 ∧ (3 : ℤ) ∣ 2 ^ a * (y : ℤ) - 1 := by
  have hmod : y % 3 = 1 ∨ y % 3 = 2 := by
    have hne : y % 3 ≠ 0 := fun h => hy (Nat.dvd_of_mod_eq_zero h)
    have hlt := Nat.mod_lt y (by decide : 0 < 3)
    omega
  rcases hmod with h | h
  · have hz : (y : ℤ) % 3 = 1 := by exact_mod_cast h
    refine ⟨2, by omega, by omega, ?_⟩
    rw [Int.dvd_iff_emod_eq_zero]
    norm_num
    omega
  · have hz : (y : ℤ) % 3 = 2 := by exact_mod_cast h
    refine ⟨1, by omega, by omega, ?_⟩
    rw [Int.dvd_iff_emod_eq_zero]
    norm_num
    omega

/-- One bounded actual odd child of a three-unit realizes any class modulo a
power of three. -/
theorem bounded_child_three_class (y k : ℕ) (hy : 0 < y) (hy3 : ¬ 3 ∣ y)
    (b : ℤ) : ∃ x u : ℕ, 0 < x ∧ u ≤ 2 * 3 ^ k ∧
      (3 : ℤ) ^ k ∣ (x : ℤ) - b ∧ (U 3)^[u] x = y := by
  obtain ⟨a, ha, ha2, hfert⟩ := fertile_exponent y hy3
  obtain ⟨t, _, ht, htclass⟩ := child_block_surj (q := 3) (ℓ := 2)
    (by norm_num) (by norm_num) (by norm_num) hfert k 0 b
  let X := child 3 2 a (y : ℤ) t
  have hpos : 0 < X := child_pos (q := 3) (ℓ := 2) (by norm_num) ha hy hfert t
  have hmul : (3 : ℤ) * X = 2 ^ (a + 2 * t) * (y : ℤ) - 1 :=
    mul_child (q := 3) (ℓ := 2) (by norm_num) hfert t
  let x := X.toNat
  have hcast : (x : ℤ) = X := Int.toNat_of_nonneg hpos.le
  have hx : 0 < x := by
    have hxz : (0 : ℤ) < (x : ℤ) := by rw [hcast]; exact hpos
    exact_mod_cast hxz
  have hchild : IsOddChild 3 y x :=
    isOddChild_of_int (q := 3) (by omega : 1 ≤ a + 2 * t) hpos.le hmul
  have hEqZ : (2 : ℤ) ^ (a + 2 * t) * y = 3 * (x : ℤ) + 1 := by
    rw [hcast]
    linarith
  have hEq : 2 ^ (a + 2 * t) * y = 3 * x + 1 := by exact_mod_cast hEqZ
  refine ⟨x, a + 2 * t, hx, ?_, ?_, odd_child_clock (by omega) hchild.1 hEq⟩
  · omega
  · rw [hcast]
    exact htclass

/-- Bounded joint coverage.  For each dyadic bit the odd lift costs one
additional three-adic digit.  The clock bound depends on the two moduli only. -/
theorem bounded_joint_target (e k : ℕ) (c b : ℤ) (y : ℕ)
    (hy : 0 < y) (hy3 : ¬ 3 ∣ y) :
    ∃ x u : ℕ, 0 < x ∧ u ≤ 2 * 3 ^ (k + e) + e ∧
      (2 : ℤ) ^ e ∣ (x : ℤ) - c ∧
      (3 : ℤ) ^ k ∣ (x : ℤ) - b ∧ (U 3)^[u] x = y := by
  induction e generalizing k c b with
  | zero =>
    obtain ⟨x, u, hx, hu, hxb, hxy⟩ := bounded_child_three_class y k hy hy3 b
    exact ⟨x, u, hx, by simpa using hu, by simp, hxb, hxy⟩
  | succ e ih =>
    rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · obtain ⟨b₀, hb₀⟩ := exists_two_pow_mul_sub_dvd (q := 3) (by decide) 1 k b
      obtain ⟨z, u, hz, hu, hzc, hzb, hzy⟩ := ih k (c / 2) b₀
      refine ⟨2 * z, u + 1, by omega, ?_, ?_, ?_, ?_⟩
      · have hp : 3 ^ (k + e) ≤ 3 ^ (k + (e + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hp2 := Nat.mul_le_mul_left 2 hp
        omega
      · have e1 : ((2 * z : ℕ) : ℤ) - c = 2 * ((z : ℤ) - c / 2) := by
          push_cast
          omega
        rw [e1, pow_succ']
        exact mul_dvd_mul_left 2 hzc
      · have e2 : ((2 * z : ℕ) : ℤ) - b = 2 * ((z : ℤ) - b₀) + (2 ^ 1 * b₀ - b) := by
          push_cast
          ring
        rw [e2]
        exact dvd_add (Dvd.dvd.mul_left hzb 2) hb₀
      · rw [Function.iterate_succ_apply, U_two_mul]
        exact hzy
    · obtain ⟨j, hj⟩ : Odd ((3 : ℤ) * c) := (by norm_num : Odd (3 : ℤ)).mul (Int.odd_iff.mpr hc)
      obtain ⟨b₁, hb₁⟩ := exists_two_pow_mul_sub_dvd (q := 3) (by decide) 1 (k + 1) (1 + 3 * b)
      obtain ⟨z, u, hz, hu, hzc, hzb, hzy⟩ := ih (k + 1) (j + 1) b₁
      have hA : (3 : ℤ) ^ (k + 1) ∣ 2 * (z : ℤ) - 1 - 3 * b := by
        have e1 : 2 * (z : ℤ) - 1 - 3 * b =
            2 * ((z : ℤ) - b₁) + (2 ^ 1 * b₁ - (1 + 3 * b)) := by ring
        rw [e1]
        exact dvd_add (Dvd.dvd.mul_left hzb 2) hb₁
      have hB : (3 : ℤ) ∣ 2 * (z : ℤ) - 1 := by
        have e2 : 2 * (z : ℤ) - 1 = (2 * (z : ℤ) - 1 - 3 * b) + 3 * b := by ring
        rw [e2]
        exact dvd_add ((dvd_pow_self (3 : ℤ) (Nat.succ_ne_zero k)).trans hA)
          (dvd_mul_right _ _)
      let X : ℤ := (2 * (z : ℤ) - 1) / 3
      have hX : (3 : ℤ) * X = 2 * z - 1 := Int.mul_ediv_cancel' hB
      have hpos : 0 < X := pos_of_mul_eq (q := 3) hX (by omega)
      let x : ℕ := X.toNat
      have hcast : (x : ℤ) = X := Int.toNat_of_nonneg hpos.le
      have hx : 0 < x := by
        have hxz : (0 : ℤ) < (x : ℤ) := by rw [hcast]; exact hpos
        exact_mod_cast hxz
      have hchild : IsOddChild 3 z x :=
        isOddChild_of_int (q := 3) (a := 1) le_rfl hpos.le (by
          norm_num only [Nat.cast_ofNat, pow_one]
          exact hX)
      have hEqZ : (2 : ℤ) * z = 3 * (x : ℤ) + 1 := by rw [hcast]; linarith
      have hEq : 2 * z = 3 * x + 1 := by exact_mod_cast hEqZ
      have hxstep : U 3 x = z := by
        have h := odd_child_clock (a := 1) (by decide) hchild.1 (by simpa using hEq)
        simpa using h
      refine ⟨x, u + 1, hx, ?_, ?_, ?_, ?_⟩
      · have he : k + 1 + e = k + (e + 1) := by omega
        rw [he] at hu
        omega
      · rw [hcast]
        apply (isCoprime_two (q := 3) (by decide)).pow_left.dvd_of_dvd_mul_left
        have e3 : (3 : ℤ) * (X - c) = 2 * ((z : ℤ) - (j + 1)) := by
          rw [mul_sub, hX]
          linear_combination -hj
        norm_num only [Nat.cast_ofNat]
        rw [e3, pow_succ']
        exact mul_dvd_mul_left 2 hzc
      · rw [hcast]
        have e4 : (3 : ℤ) * (X - b) = 2 * (z : ℤ) - 1 - 3 * b := by
          rw [mul_sub, hX]
        rw [pow_succ', ← e4] at hA
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hA
      · rw [Function.iterate_succ_apply, hxstep]
        exact hzy

/-- Every dyadic class has a predecessor of any positive three-unit, with a
uniform bound on the actual shortcut clock. -/
theorem dyadic_fertile_target (e : ℕ) (a : ℤ) (y : ℕ)
    (hy : 0 < y) (hy3 : ¬ 3 ∣ y) :
    ∃ m u : ℕ, 0 < m ∧ InClass (2 ^ e) a m ∧
      u ≤ 2 * 3 ^ e + e ∧ (shortcut^[u]) m = y := by
  obtain ⟨m, u, hm, hu, hc, _, ht⟩ := bounded_joint_target e 0 a 0 y hy hy3
  have hs : U 3 = shortcut := funext Langlands.Seam.crandall_eq_shortcut
  rw [hs] at ht
  refine ⟨m, u, hm, ?_, ?_, ht⟩
  · simpa [InClass] using hc
  · simpa using hu

/-- Every positive shortcut component meets every dyadic class. -/
theorem dyadic_component_coverage (e : ℕ) (a : ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ m i j : ℕ, 0 < m ∧ InClass (2 ^ e) a m ∧
      (shortcut^[i]) n = (shortcut^[j]) m := by
  obtain ⟨i, _, hi, hi3⟩ := late_three_unit n 0 hn
  obtain ⟨m, j, hm, hc, _, he⟩ := dyadic_fertile_target e a ((shortcut^[i]) n) hi hi3
  exact ⟨m, i, j, hm, hc, he.symm⟩

/-- The source class meets the target orbit with any prescribed excess of
the target clock over the source clock. -/
theorem dyadic_ordered_meeting (e : ℕ) (a : ℤ) (n r : ℕ) (hn : 0 < n) :
    ∃ m t u : ℕ, 0 < m ∧ InClass (2 ^ e) a m ∧ u + r ≤ t ∧
      (shortcut^[t]) n = (shortcut^[u]) m := by
  obtain ⟨t, ht, hy, hy3⟩ := late_three_unit n (2 * 3 ^ e + e + r) hn
  obtain ⟨m, u, hm, hc, hu, he⟩ := dyadic_fertile_target e a ((shortcut^[t]) n) hy hy3
  exact ⟨m, t, u, hm, hc, by omega, he.symm⟩

/-- A single literal history in the dyadic class generates each target
history by its original polynomial head and an arbitrarily deep Frobenius
power. -/
theorem dyadic_history_at_depth (e : ℕ) (a : ℤ) (n r : ℕ) (hn : 0 < n) :
    ∃ m j : ℕ, ∃ P : F₂[X], 0 < m ∧ InClass (2 ^ e) a m ∧ r ≤ j ∧
      laurentHistory shortcut n = algebraMap Base Laurent (P : Base) +
        laurentHistory shortcut m ^ (2 ^ j) := by
  obtain ⟨m, t, u, hm, hc, hu, he⟩ := dyadic_ordered_meeting e a n r hn
  obtain ⟨P, hp⟩ := history_of_ordered_meeting n m t u hn hm (by omega) he
  exact ⟨m, t-u, P, hm, hc, by omega, hp⟩

/-- Every dyadic class generates the complete literal positive-source
history algebra. -/
theorem dyadic_historyAlgebra_eq (e : ℕ) (a : ℤ) :
    historyAlgebra {n | 0 < n ∧ InClass (2 ^ e) a n} = historyAlgebra {n | 0 < n} := by
  apply le_antisymm
  · apply Algebra.adjoin_mono
    rintro z ⟨n, ⟨hn, _⟩, rfl⟩
    exact ⟨n, hn, rfl⟩
  · apply Algebra.adjoin_le
    rintro z ⟨n, hn, rfl⟩
    obtain ⟨m, j, P, hm, hc, _, he⟩ := dyadic_history_at_depth e a n 0 hn
    rw [he]
    exact (historyAlgebra {n | 0 < n ∧ InClass (2 ^ e) a n}).add_mem
      (Subalgebra.algebraMap_mem _ _)
      ((historyAlgebra {n | 0 < n ∧ InClass (2 ^ e) a n}).pow_mem
        (Algebra.subset_adjoin ⟨m, ⟨hm, hc⟩, rfl⟩) _)

/-- An invariant readout attains its entire positive range in each dyadic
class. -/
theorem dyadic_full_range {α : Type*} (F : ℕ → α) (hF : TailInvariant F)
    (e : ℕ) (a : ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ InClass (2 ^ e) a m ∧ F m = F n := by
  obtain ⟨m, i, j, hm, hc, he⟩ := dyadic_component_coverage e a n hn
  refine ⟨m, hm, hc, ?_⟩
  exact (tailInvariant_iter hF m hm j).trans
    ((congrArg F he.symm).trans (tailInvariant_iter hF n hn i).symm)

/-- Continuity in the dyadic congruence topology on positive sources. -/
def DyadicContinuousAt {α : Type*} [MetricSpace α] (F : ℕ → α) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : ℕ, ∀ m : ℕ,
    0 < m → InClass (2 ^ e) (n : ℤ) m → dist (F m) (F n) < ε

/-- A tail-invariant readout is dyadically continuous at a positive source
exactly when it is constant on the positive integers. -/
theorem dyadic_continuousAt_iff_constant {α : Type*} [MetricSpace α]
    (F : ℕ → α) (hF : TailInvariant F) (n : ℕ) :
    DyadicContinuousAt F n ↔ ∀ x, 0 < x → F x = F n := by
  constructor
  · intro hcont x hx
    by_contra hne
    have hd : 0 < dist (F x) (F n) := dist_pos.mpr hne
    obtain ⟨e, hsmall⟩ := hcont _ hd
    obtain ⟨m, hm, hc, hv⟩ := dyadic_full_range F hF e (n : ℤ) x hx
    have hlt := hsmall m hm hc
    rw [hv] at hlt
    exact (lt_irrefl _) hlt
  · intro hconst ε hε
    refine ⟨0, ?_⟩
    intro m hm _
    rw [hconst m hm, dist_self]
    exact hε

/-- A uniform positive unit/exception gap makes dyadic continuity at one
positive source equivalent to all positive sources reaching 1. -/
theorem dyadic_continuousAt_iff_all_reachOne {α : Type*} [MetricSpace α]
    (F : ℕ → α) (hF : TailInvariant F) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ n, 0 < n → ¬ ReachesOne n → δ ≤ dist (F n) (F 1))
    (n : ℕ) (hn : 0 < n) :
    DyadicContinuousAt F n ↔ ∀ x, 0 < x → ReachesOne x := by
  constructor
  · intro hcont x hx
    by_contra hbad
    have hconst := (dyadic_continuousAt_iff_constant F hF n).mp hcont
    have he : F x = F 1 := (hconst x hx).trans (hconst 1 (by decide)).symm
    have hg := hgap x hx hbad
    rw [he, dist_self] at hg
    exact (not_le_of_gt hδ) hg
  · intro hall
    apply (dyadic_continuousAt_iff_constant F hF n).mpr
    intro x hx
    exact (readout_eq_unit_of_reachesOne F hF x hx (hall x hx)).trans
      (readout_eq_unit_of_reachesOne F hF n hn (hall n hn)).symm

end Langlands.CFDyadicCoverage
