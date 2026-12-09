import Langlands.CFCollisionLimits
import Langlands.CFHeightPacking
import Langlands.CFOddPath
import Mathlib.Data.Nat.Sqrt

/-!
# Vanishing cubic collision frequency on an injective Syracuse orbit

The observable uses the actual incoming clock and the next odd state. Equal
labels at one clock give quadratically separated numerical states; injectivity
transfers their height packing bound back to the sampled time indices. The
clock budget then proves vanishing empirical collision frequency without a
unit-equation bound or a Beukers–Schlickewei hypothesis.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Langlands.Collision

attribute [local instance] cubeClassDecEq

/-- The actual rational cubeclass of the charge at odd event `i`. -/
def orbitCharge (n : ℕ) (hn : Odd n) (i : ℕ) : CubeClass :=
  chargeClass (oddClock n i) (oddState n (i + 1)) (oddState_pos hn _)

/-- Ordered equal-charge pairs, including the diagonal, divided by `N²`. -/
def orbitCollision (n : ℕ) (hn : Odd n) : ℕ → ℝ :=
  empiricalCollision (orbitCharge n hn)

/-- A fixed clock and charge on finite indices give separation of the image
of their states. Injectivity is deliberately not needed for this assertion. -/
theorem same_clock_image_separated {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x k : ι → ℕ) (hx : ∀ i, 0 < x i)
    (a : CubeClass) (t : ℕ) (hk : ∀ i ∈ S, k i = t)
    (hq : ∀ i ∈ S, chargeClass (k i) (x i) (hx i) = a) :
    QuadraticallySeparated (S.image x) := by
  have hpos : ∀ y ∈ S.image x, 0 < y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx i
  apply same_clock_fiber_separated (k := t) hpos a
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  simpa only [hk i hi] using hq i hi

/-- One odd step grows by at most a factor of two. -/
theorem oddState_succ_le_two_mul {n : ℕ} (hn : Odd n) (i : ℕ) :
    oddState n (i + 1) ≤ 2 * oddState n i := by
  have hp : 2 ≤ 2 ^ oddClock n i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (oddClock_pos hn i)
  have hm := Nat.mul_le_mul_right (oddState n (i + 1)) hp
  have he := odd_edge n i
  have hx := oddState_pos hn i
  nlinarith only [hm, he, hx]

/-- Every prefix state has an explicit height bound from the initial state. -/
theorem oddState_le_two_pow {n : ℕ} (hn : Odd n) (i : ℕ) :
    oddState n i ≤ n * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      calc
        oddState n (i + 1) ≤ 2 * oddState n i := oddState_succ_le_two_mul hn i
        _ ≤ 2 * (n * 2 ^ i) := Nat.mul_le_mul_left 2 ih
        _ = n * 2 ^ (i + 1) := by rw [pow_succ]; ring

/-- An injective actual orbit cannot visit the fixed state one. -/
theorem oddState_two_le_of_injective {n : ℕ} (hn : Odd n)
    (hinj : Function.Injective (oddState n)) (i : ℕ) : 2 ≤ oddState n i := by
  have hx := oddState_pos hn i
  by_contra h
  have hu : oddState n i = 1 := by omega
  have he : oddState n (i + 1) = oddState n i := by
    rw [oddState_succ, hu, syracuse_unit]
  have := hinj he
  omega

/-- A prefix middle state fits a dyadic height interval based at two. -/
theorem oddState_prefix_height {n N i : ℕ} (hn : Odd n) (hi : i < N) :
    oddState n (i + 1) ≤ 2 * 2 ^ (N + Nat.log2 n) := by
  have hnlog : n ≤ 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc
    oddState n (i + 1) ≤ n * 2 ^ (i + 1) := oddState_le_two_pow hn _
    _ ≤ n * 2 ^ N := Nat.mul_le_mul_left n
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    _ ≤ 2 ^ (Nat.log2 n + 1) * 2 ^ N := Nat.mul_le_mul_right _ hnlog
    _ = 2 * 2 ^ (N + Nat.log2 n) := by
      rw [← pow_add, show Nat.log2 n + 1 + N = (N + Nat.log2 n) + 1 by omega,
        pow_succ]
      omega

/-- The literal joint charge-and-clock fiber in the first `N` events. -/
def orbitChargeFiber (n : ℕ) (hn : Odd n) (N : ℕ) (a : CubeClass) (t : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range N).filter fun i => orbitCharge n hn i = a ∧ oddClock n i = t

/-- The numerical image of a joint fiber is quadratically separated. -/
theorem orbitChargeFiber_separated (n : ℕ) (hn : Odd n) (N : ℕ)
    (a : CubeClass) (t : ℕ) :
    QuadraticallySeparated
      ((orbitChargeFiber n hn N a t).image fun i => oddState n (i + 1)) := by
  classical
  apply same_clock_image_separated _ _ (oddClock n)
    (fun i => oddState_pos hn (i + 1)) a t
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.2
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.1

/-- On an injective orbit the numerical fiber image retains every index. -/
theorem orbitChargeFiber_card_image {n : ℕ} (hn : Odd n)
    (hinj : Function.Injective (oddState n)) (N : ℕ) (a : CubeClass) (t : ℕ) :
    ((orbitChargeFiber n hn N a t).image fun i => oddState n (i + 1)).card =
      (orbitChargeFiber n hn N a t).card := by
  apply Finset.card_image_iff.mpr
  intro i _ j _ hij
  exact Nat.add_right_cancel (hinj hij)

/-- The sharp elementary packing estimate: the fiber width is logarithmic
in the prefix length plus the logarithm of the initial height. -/
theorem orbitChargeFiber_pow_le {n : ℕ} (hn : Odd n)
    (hinj : Function.Injective (oddState n)) (N : ℕ) (a : CubeClass) (t : ℕ)
    (hne : (orbitChargeFiber n hn N a t).Nonempty) :
    2 ^ ((orbitChargeFiber n hn N a t).card - 1) ≤ N + Nat.log2 n + 1 := by
  classical
  let S := (orbitChargeFiber n hn N a t).image fun i => oddState n (i + 1)
  have hS : S.Nonempty := hne.image _
  have hlow : ∀ x ∈ S, 2 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact oddState_two_le_of_injective hn hinj i.succ
  have hhigh : ∀ x ∈ S, x ≤ 2 * 2 ^ (N + Nat.log2 n) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact oddState_prefix_height hn (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hp := quadratic_packing_escape hS (by decide : 2 ≤ 2) hlow
    (orbitChargeFiber_separated n hn N a t) hhigh
  simpa only [S, orbitChargeFiber_card_image hn hinj] using hp

/-- A square-root consequence of the sharper exponential fiber bound. -/
theorem orbitChargeFiber_card_sq_le {n : ℕ} (hn : Odd n)
    (hinj : Function.Injective (oddState n)) (N : ℕ) (a : CubeClass) (t : ℕ) :
    (orbitChargeFiber n hn N a t).card ^ 2 ≤ 4 * (N + Nat.log2 n + 1) := by
  classical
  by_cases hne : (orbitChargeFiber n hn N a t).Nonempty
  · have hp := orbitChargeFiber_pow_le hn hinj N a t hne
    have hc : 0 < (orbitChargeFiber n hn N a t).card := Finset.card_pos.mpr hne
    have he : (orbitChargeFiber n hn N a t).card + 1 =
        ((orbitChargeFiber n hn N a t).card - 1) + 2 := by omega
    calc
      _ ≤ 2 ^ ((orbitChargeFiber n hn N a t).card + 1) := square_le_two_pow_succ _
      _ = 4 * 2 ^ ((orbitChargeFiber n hn N a t).card - 1) := by
        rw [he, pow_add]; norm_num [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 4 hp
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

/-- A convenient uniform integral bound for every joint fiber. -/
def escapeWidth (n N : ℕ) : ℕ := Nat.sqrt (4 * (N + Nat.log2 n + 1))

/-- The actual collision count pays once for the total positive clock. -/
theorem orbit_pairCount_le {n : ℕ} (hn : Odd n)
    (hinj : Function.Injective (oddState n)) (N : ℕ) :
    pairCount (Finset.range N) (orbitCharge n hn) ≤
      escapeWidth n N * (3 * N + 2 * Nat.log2 n) := by
  classical
  have hfiber : ∀ a t,
      ((Finset.range N).filter fun i => orbitCharge n hn i = a ∧ oddClock n i = t).card
        ≤ escapeWidth n N := by
    intro a t
    exact Nat.le_sqrt'.mpr (orbitChargeFiber_card_sq_le hn hinj N a t)
  have hp := pairCount_le_clock (Finset.range N) (orbitCharge n hn) (oddClock n)
    (escapeWidth n N) (fun i _ => oddClock_pos hn i) hfiber
  apply hp.trans
  apply Nat.mul_le_mul_left
  simpa only [clockSum, Finset.card_range] using clockSum_counting_budget hn N

/-- The chosen width is sublinear in the number of sampled events. -/
theorem tendsto_escapeWidth_div (n : ℕ) :
    Tendsto (fun N : ℕ => (escapeWidth n N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hinv := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hg : Tendsto (fun N : ℕ =>
      4 * (1 / (N : ℝ) + ((Nat.log2 n : ℝ) + 1) * (1 / (N : ℝ)) ^ 2))
      atTop (𝓝 0) := by
    simpa using (hinv.add ((hinv.pow 2).const_mul ((Nat.log2 n : ℝ) + 1))).const_mul 4
  apply tendsto_zero_of_sq_le (fun N => by positivity) _ hg
  intro N
  by_cases hN : N = 0
  · simp [hN]
  · have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hwidth : (escapeWidth n N : ℝ) ^ 2 ≤ 4 * ((N : ℝ) + Nat.log2 n + 1) := by
      exact_mod_cast Nat.sqrt_le' (4 * (N + Nat.log2 n + 1))
    calc
      ((escapeWidth n N : ℝ) / (N : ℝ)) ^ 2 =
          (escapeWidth n N : ℝ) ^ 2 / (N : ℝ) ^ 2 := div_pow _ _ _
      _ ≤ (4 * ((N : ℝ) + Nat.log2 n + 1)) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hwidth (sq_nonneg _)
      _ = _ := by field_simp [hNR]; ring

/-- On every actual injective positive odd Syracuse orbit, the ordered
rational-cubeclass collision frequency tends to zero. -/
theorem tendsto_orbitCollision_of_injective {n : ℕ} (hn : Odd n)
    (hinj : Function.Injective (oddState n)) :
    Tendsto (orbitCollision n hn) atTop (𝓝 0) := by
  classical
  have hclock : Tendsto (fun N : ℕ => 3 + (2 * (Nat.log2 n : ℝ)) / (N : ℝ))
      atTop (𝓝 3) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (Nat.log2 n : ℝ)))
  have hlim := (tendsto_escapeWidth_div n).mul hclock
  simp only [zero_mul] at hlim
  apply squeeze_zero (fun N => by unfold orbitCollision empiricalCollision; positivity) _ hlim
  intro N
  by_cases hN : N = 0
  · simp [hN, orbitCollision, empiricalCollision]
  · have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hp : (pairCount (Finset.range N) (orbitCharge n hn) : ℝ) ≤
        (escapeWidth n N : ℝ) * (3 * (N : ℝ) + 2 * Nat.log2 n) := by
      exact_mod_cast orbit_pairCount_le hn hinj N
    calc
      orbitCollision n hn N ≤
          ((escapeWidth n N : ℝ) * (3 * (N : ℝ) + 2 * Nat.log2 n)) /
            (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hp (sq_nonneg _)
      _ = _ := by field_simp [hNR]

end Langlands.Collision
