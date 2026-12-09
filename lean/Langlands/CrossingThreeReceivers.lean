import Mathlib
import Langlands.CFOddPath

/-!
# Actual first exits have three terminal rows

The states and clocks below are the existing literal Syracuse iterates and
their exact two-adic valuations. The height is real. No escape assumption,
prime departure, invented predecessor, or analytic/Galois axiom is used.
The three-clock theorem applies to every positive odd start; restricting
the source to integers prime to three is therefore allowed, not needed.

The final finite-sum estimate retains shallow/long cross terms. It is an
arithmetic transfer for the original source majorant, not a formalization
of Faltings, elliptic heights, Mordell--Weil representations, or Studnia.
-/

namespace Langlands.CrossingThreeReceivers

open Langlands.Collision
open scoped BigOperators

/-- First exit in odd time, with every earlier state still under the same
real threshold. This definition also makes sense at time zero. -/
def FirstExit (n : ℕ) (Y : ℝ) (τ : ℕ) : Prop :=
  Y < (oddState n τ : ℝ) ∧ ∀ i < τ, (oddState n i : ℝ) ≤ Y

/-- The three actual rows, in valuation clocks rather than dyadic divisors. -/
def ThreeRows (k l : ℕ) : Prop :=
  (k = 1 ∧ l = 1) ∨ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1)

private theorem pow_lower (a k : ℕ) (h : a ≤ k) :
    (2 : ℝ) ^ a ≤ (2 : ℝ) ^ k := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- A rising positive odd arrow necessarily strips precisely one factor of
two. Oddness supplies clock positivity at the actual-path application. -/
theorem rising_clock {p z k : ℕ} {Y : ℝ} (hk : 0 < k)
    (he : 2 ^ k * z = 3 * p + 1) (hp : (p : ℝ) ≤ Y)
    (hz : Y < (z : ℝ)) : k = 1 := by
  have heR : (2 : ℝ) ^ k * z = 3 * p + 1 := by exact_mod_cast he
  by_contra h
  have hpow := pow_lower 2 k (by omega)
  norm_num at hpow
  have hm := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg z : (0 : ℝ) ≤ z)
  have hzp : p < z := by exact_mod_cast (lt_of_le_of_lt hp hz)
  have hzR : (p : ℝ) + 1 ≤ z := by exact_mod_cast hzp
  nlinarith

/-- One preceding arrow at a first exit has clock at most two. -/
theorem preceding_clock_le_two {w p z l : ℕ} {Y : ℝ}
    (hY : 2 ≤ Y) (he : 2 ^ l * p = 3 * w + 1)
    (hf : 2 * z = 3 * p + 1) (hw : (w : ℝ) ≤ Y)
    (hz : Y < (z : ℝ)) : l ≤ 2 := by
  have heR : (2 : ℝ) ^ l * p = 3 * w + 1 := by exact_mod_cast he
  have hfR : (2 : ℝ) * z = 3 * p + 1 := by exact_mod_cast hf
  by_contra h
  have hpow := pow_lower 3 l (by omega)
  norm_num at hpow
  have hm := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
  linarith

/-- The local arithmetic theorem underlying all three receiver rows. It
retains the exact arrows, the first two upper bounds and the final exit. -/
theorem three_rows_of_arrows {x w p z k l : ℕ} {Y : ℝ}
    (hY : 10 ≤ Y) (hk : 0 < k) (hl : 0 < l)
    (he : 2 ^ k * w = 3 * x + 1) (hf : 2 ^ l * p = 3 * w + 1)
    (hg : 2 * z = 3 * p + 1) (hx : (x : ℝ) ≤ Y)
    (hw : (w : ℝ) ≤ Y) (hz : Y < (z : ℝ)) : ThreeRows k l := by
  have heR : (2 : ℝ) ^ k * w = 3 * x + 1 := by exact_mod_cast he
  have hfR : (2 : ℝ) ^ l * p = 3 * w + 1 := by exact_mod_cast hf
  have hgR : (2 : ℝ) * z = 3 * p + 1 := by exact_mod_cast hg
  have hl2 := preceding_clock_le_two (by linarith : 2 ≤ Y) hf hg hw hz
  have hk2 : k ≤ 2 := by
    by_contra h
    have hd := pow_lower 3 k (by omega)
    have he' := pow_lower 1 l (by omega)
    norm_num at hd he'
    have hm := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
    have hn := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    linarith
  interval_cases k <;> interval_cases l <;> simp_all [ThreeRows]
  norm_num at heR hfR
  linarith

/-- Literal Collatz-to-three-row reduction, including the terminal clock.
Writing the exit time as `j+3` records the required genuine ancestry. -/
theorem firstExit_three_rows {n j : ℕ} {Y : ℝ} (hn : Odd n)
    (hY : 10 ≤ Y) (h : FirstExit n Y (j + 3)) :
    ThreeRows (oddClock n j) (oddClock n (j + 1)) ∧ oddClock n (j + 2) = 1 := by
  have hg := odd_edge n (j + 2)
  have hm : oddClock n (j + 2) = 1 := rising_clock (oddClock_pos hn _)
    (by simpa only [Nat.add_assoc] using hg) (h.2 (j + 2) (by omega)) h.1
  have hg' : 2 * oddState n (j + 3) = 3 * oddState n (j + 2) + 1 := by
    simpa [hm, Nat.add_assoc] using hg
  refine ⟨three_rows_of_arrows hY (oddClock_pos hn _) (oddClock_pos hn _)
    (odd_edge n j) (by simpa [Nat.add_assoc] using odd_edge n (j + 1))
    hg' (h.2 _ (by omega)) (h.2 _ (by omega)) h.1, hm⟩

/-- The sharp physical departure interval; the lower inequality is written
without subtraction or division. -/
theorem firstExit_departure_interval {n j : ℕ} {Y : ℝ} (hn : Odd n)
    (h : FirstExit n Y (j + 1)) :
    (oddState n j : ℝ) ≤ Y ∧ 2 * Y < 3 * (oddState n j : ℝ) + 1 := by
  have hm := rising_clock (oddClock_pos hn j) (odd_edge n j) (h.2 j (by omega)) h.1
  have he : (2 : ℝ) * oddState n (j + 1) = 3 * oddState n j + 1 := by
    exact_mod_cast (by simpa [hm] using odd_edge n j :
      2 * oddState n (j + 1) = 3 * oddState n j + 1)
  exact ⟨h.2 j (by omega), by linarith [h.1]⟩

/-- Every noninitial odd state is automatically prime to three. -/
theorem successor_three_free (n i : ℕ) : ¬ 3 ∣ oddState n (i + 1) := by
  intro h
  have hd : 3 ∣ 2 ^ oddClock n i * oddState n (i + 1) := dvd_mul_of_dvd_right h _
  rw [odd_edge] at hd
  omega

private theorem syracuse_of_odd_edge {x y k : ℕ} (hy : Odd y)
    (he : 3 * x + 1 = 2 ^ k * y) : Collatz.TargetPredecessorSeed.syracuse x = y := by
  rw [Collatz.TargetPredecessorSeed.syracuse_eq_oddPart_of_edge he]
  simp only [Collatz.TargetPredecessorSeed.oddPart, Nat.divMaxPow,
    Nat.maxPowDvdDiv_of_not_dvd hy.not_two_dvd_nat]

/-- Admission of a literal finite three-arrow path implies an actual first
exit. This connects the small controls to the same Syracuse definition. -/
theorem firstExit_of_three_arrows {x w p z k l m : ℕ} {Y : ℝ}
    (hw : Odd w) (hp : Odd p) (hz : Odd z)
    (he : 3 * x + 1 = 2 ^ k * w) (hf : 3 * w + 1 = 2 ^ l * p)
    (hg : 3 * p + 1 = 2 ^ m * z)
    (hxY : (x : ℝ) ≤ Y) (hwY : (w : ℝ) ≤ Y) (hpY : (p : ℝ) ≤ Y)
    (hzY : Y < (z : ℝ)) : FirstExit x Y 3 := by
  have h1 : oddState x 1 = w := by simpa using syracuse_of_odd_edge hw he
  have h2 : oddState x 2 = p := by
    rw [show 2 = 1 + 1 by rfl, oddState_succ, h1]
    exact syracuse_of_odd_edge hp hf
  have h3 : oddState x 3 = z := by
    rw [show 3 = 2 + 1 by rfl, oddState_succ, h2]
    exact syracuse_of_odd_edge hz hg
  refine ⟨by simpa only [h3] using hzY, ?_⟩
  intro i hi
  interval_cases i
  · exact hxY
  · simpa only [h1] using hwY
  · simpa only [h2] using hpY

/-- All three receiver rows occur on genuine three-free finite paths.
These are admission controls, not nontorsion or escaping examples. -/
theorem admitted_examples :
    FirstExit 31 71 3 ∧ FirstExit 59 89 3 ∧ FirstExit 41 47 3 := by
  constructor
  · exact firstExit_of_three_arrows (w := 47) (p := 71) (z := 107)
      (k := 1) (l := 1) (m := 1) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · exact firstExit_of_three_arrows (w := 89) (p := 67) (z := 101)
      (k := 1) (l := 2) (m := 1) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact firstExit_of_three_arrows (w := 31) (p := 47) (z := 71)
      (k := 2) (l := 1) (m := 1) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Among clocks one and two, the target residue fixes the clock and hence
the entire predecessor. No predecessor is manufactured by this lemma. -/
theorem short_predecessor_unique {x y p k l : ℕ}
    (hk : 0 < k) (hk2 : k ≤ 2) (hl : 0 < l) (hl2 : l ≤ 2)
    (hx : 2 ^ k * p = 3 * x + 1) (hy : 2 ^ l * p = 3 * y + 1) :
    k = l ∧ x = y := by
  interval_cases k <;> interval_cases l <;> norm_num at hx hy ⊢ <;> omega

/-- Long histories reaching one physical departure have identical final
two incoming clocks and states. The histories themselves may differ. -/
theorem terminal_word_unique {x w x' w' p k l k' l' : ℕ}
    (h : ThreeRows k l) (h' : ThreeRows k' l')
    (hx : 2 ^ k * w = 3 * x + 1) (hw : 2 ^ l * p = 3 * w + 1)
    (hx' : 2 ^ k' * w' = 3 * x' + 1) (hw' : 2 ^ l' * p = 3 * w' + 1) :
    k = k' ∧ l = l' ∧ x = x' ∧ w = w' := by
  have hb : 0 < k ∧ k ≤ 2 ∧ 0 < l ∧ l ≤ 2 := by rcases h with h | h | h <;> omega
  have hb' : 0 < k' ∧ k' ≤ 2 ∧ 0 < l' ∧ l' ≤ 2 := by
    rcases h' with h | h | h <;> omega
  obtain ⟨hl, hwEq⟩ := short_predecessor_unique hb.2.2.1 hb.2.2.2
    hb'.2.2.1 hb'.2.2.2 hw hw'
  subst w'
  obtain ⟨hk, hxEq⟩ := short_predecessor_unique hb.1 hb.2.1 hb'.1 hb'.2.1 hx hx'
  exact ⟨hk, hl, hxEq, rfl⟩

/-- The genuinely shallow exception: its start exceeds a third of the
threshold. It covers depth one and depth two, never a synthetic ancestor. -/
theorem shallow_start_large {n τ : ℕ} {Y : ℝ} (hn : Odd n)
    (hY : 10 ≤ Y) (hτ : 0 < τ) (hτ2 : τ ≤ 2) (h : FirstExit n Y τ) :
    Y < 3 * (n : ℝ) := by
  interval_cases τ
  · have hp := firstExit_departure_interval hn h
    simp only [oddState_zero] at hp
    linarith
  · have hp := firstExit_departure_interval hn h
    have he : (2 : ℝ) ^ oddClock n 0 * oddState n 1 = 3 * n + 1 := by
      exact_mod_cast odd_edge n 0
    have hk := pow_lower 1 (oddClock n 0) (oddClock_pos hn 0)
    norm_num at hk
    have hm := mul_le_mul_of_nonneg_right hk
      (Nat.cast_nonneg (oddState n 1) : (0 : ℝ) ≤ oddState n 1)
    linarith [hp.2]

private theorem two_step_clock {n : ℕ} {Y : ℝ} (hn : Odd n)
    (hY : 2 ≤ Y) (h : FirstExit n Y 2) : oddClock n 0 ≤ 2 := by
  have hm := rising_clock (oddClock_pos hn 1) (odd_edge n 1) (h.2 1 (by omega)) h.1
  apply preceding_clock_le_two hY (odd_edge n 0)
    (by simpa [hm] using odd_edge n 1) (h.2 0 (by omega)) h.1

/-- At a fixed departure, the finite set of genuine depth-one/depth-two
starts contains at most two elements. Invalid or nonintegral starts are
never included. -/
theorem shallow_fiber_card_le_two (S : Finset ℕ) (τ : ℕ → ℕ) (p : ℕ) {Y : ℝ}
    (hY : 2 ≤ Y) (hn : ∀ n ∈ S, Odd n)
    (ht : ∀ n ∈ S, 0 < τ n ∧ τ n ≤ 2)
    (hf : ∀ n ∈ S, FirstExit n Y (τ n))
    (hp : ∀ n ∈ S, oddState n (τ n - 1) = p) : S.card ≤ 2 := by
  have hcard : S.card ≤ ({1, 2} : Finset ℕ).card :=
    Finset.card_le_card_of_injOn τ
      (by intro n hm; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          have := ht n hm; omega)
      (by
        intro n hns m hms heq
        obtain ⟨htn, htn2⟩ := ht n hns
        have htm := ht m hms
        have hpn := hp n hns
        have hpm := hp m hms
        have hfn := hf n hns
        have hfm := hf m hms
        interval_cases hτ : τ n
        · have hσ : τ m = 1 := by omega
          simp [hσ] at hpn hpm
          omega
        · have hσ : τ m = 2 := by omega
          simp only [hσ] at hfn hfm
          have hkn := two_step_clock (hn n hns) hY hfn
          have hkm := two_step_clock (hn m hms) hY hfm
          have hen := odd_edge n 0
          have hem := odd_edge m 0
          simp only [hσ, Nat.reduceSub] at hpn hpm
          simp only [oddState_zero, hpn, hpm] at hen hem
          exact (short_predecessor_unique (oddClock_pos (hn n hns) 0) hkn
            (oddClock_pos (hn m hms) 0) hkm hen hem).2)
  simpa using hcard

/-- The original positive-diagonal majorant bounds the entire shallow
mass in one physical group by `2/Y²`. -/
theorem shallow_mass_le (S : Finset ℕ) (τ : ℕ → ℕ) (p : ℕ)
    (a : ℕ → ℝ) {Y : ℝ} (hY : 10 ≤ Y)
    (hn : ∀ n ∈ S, Odd n) (ht : ∀ n ∈ S, 0 < τ n ∧ τ n ≤ 2)
    (hf : ∀ n ∈ S, FirstExit n Y (τ n))
    (hp : ∀ n ∈ S, oddState n (τ n - 1) = p)
    (ha : ∀ n ∈ S, a n ≤ 1 / (3 * (n : ℝ)) ^ 2) :
    ∑ n ∈ S, a n ≤ 2 / Y ^ 2 := by
  have hYpos : 0 < Y := by linarith
  have hcard := shallow_fiber_card_le_two S τ p (by linarith) hn ht hf hp
  have hb : ∀ n ∈ S, a n ≤ 1 / Y ^ 2 := by
    intro n hns
    have hlarge := shallow_start_large (hn n hns) hY (ht n hns).1 (ht n hns).2 (hf n hns)
    apply (ha n hns).trans
    exact one_div_le_one_div_of_le (sq_pos_of_pos hYpos) (by nlinarith)
  calc
    ∑ n ∈ S, a n ≤ ∑ _n ∈ S, (1 / Y ^ 2) := Finset.sum_le_sum hb
    _ = (S.card : ℝ) * (1 / Y ^ 2) := by simp
    _ ≤ 2 * (1 / Y ^ 2) := by gcongr; exact_mod_cast hcard
    _ = 2 / Y ^ 2 := by ring

/-- Removing at most `ε` mass per group costs at most `2 ε` times total
mass. This is the estimate that retains all short--long cross terms. -/
theorem energy_loss_le (P : Finset ℕ) (M m : ℕ → ℝ) {ε : ℝ}
    (hm : ∀ p ∈ P, 0 ≤ m p) (hMm : ∀ p ∈ P, m p ≤ M p)
    (hloss : ∀ p ∈ P, M p - m p ≤ ε) :
    0 ≤ (∑ p ∈ P, M p ^ 2) - ∑ p ∈ P, m p ^ 2 ∧
    (∑ p ∈ P, M p ^ 2) - ∑ p ∈ P, m p ^ 2 ≤
      2 * ε * ∑ p ∈ P, M p := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun p hp => by nlinarith [hm p hp, hMm p hp]
  · calc
      ∑ p ∈ P, (M p ^ 2 - m p ^ 2) ≤ ∑ p ∈ P, (2 * ε * M p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hMp : 0 ≤ M p := (hm p hp).trans (hMm p hp)
        have hprod := mul_le_mul_of_nonneg_right (hloss p hp)
          (show 0 ≤ 2 * M p by positivity)
        nlinarith [sq_nonneg (M p - m p)]
      _ = 2 * ε * ∑ p ∈ P, M p := by rw [Finset.mul_sum]

/-- Counting actual positive integer departures under a real threshold
costs no rounding error. -/
theorem departure_card_le (P : Finset ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (hp : ∀ p ∈ P, 0 < p ∧ (p : ℝ) ≤ Y) : (P.card : ℝ) ≤ Y := by
  have hsub : P ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro p hpP
    exact Finset.mem_Icc.mpr ⟨(hp p hpP).1, Nat.le_floor (hp p hpP).2⟩
  have hc : P.card ≤ ⌊Y⌋₊ := by simpa using Finset.card_le_card hsub
  exact (by exact_mod_cast hc : (P.card : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hY)

/-- The entire energy of genuine shallow groups has the stated `4/Y³`
bound, under the original source majorant. Apply this to the complement
of the groups having long ancestry, so every retained group keeps its
full mass and all its cross terms. The explicit cardinality hypothesis
is the physical count of positive integer departures at most `Y`. -/
theorem unlabelled_energy_le (P : Finset ℕ) (S : ℕ → Finset ℕ)
    (τ : ℕ → ℕ) (a : ℕ → ℝ) {Y : ℝ} (hY : 10 ≤ Y)
    (hcard : (P.card : ℝ) ≤ Y)
    (hn : ∀ p ∈ P, ∀ n ∈ S p, Odd n)
    (ht : ∀ p ∈ P, ∀ n ∈ S p, 0 < τ n ∧ τ n ≤ 2)
    (hf : ∀ p ∈ P, ∀ n ∈ S p, FirstExit n Y (τ n))
    (hp : ∀ p ∈ P, ∀ n ∈ S p, oddState n (τ n - 1) = p)
    (ha : ∀ p ∈ P, ∀ n ∈ S p, 0 ≤ a n ∧ a n ≤ 1 / (3 * (n : ℝ)) ^ 2) :
    0 ≤ ∑ p ∈ P, (∑ n ∈ S p, a n) ^ 2 ∧
    (∑ p ∈ P, (∑ n ∈ S p, a n) ^ 2) ≤ 4 / Y ^ 3 := by
  have hYpos : 0 < Y := by linarith
  refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  calc
    ∑ p ∈ P, (∑ n ∈ S p, a n) ^ 2 ≤ ∑ _p ∈ P, (2 / Y ^ 2) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hpP
      have hm := shallow_mass_le (S p) τ p a hY (hn p hpP) (ht p hpP)
        (hf p hpP) (hp p hpP) (fun n hnS => (ha p hpP n hnS).2)
      have hnonneg : 0 ≤ ∑ n ∈ S p, a n :=
        Finset.sum_nonneg fun n hnS => (ha p hpP n hnS).1
      nlinarith [sq_nonneg (2 / Y ^ 2 - ∑ n ∈ S p, a n)]
    _ = (P.card : ℝ) * (2 / Y ^ 2) ^ 2 := by simp
    _ ≤ Y * (2 / Y ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 4 / Y ^ 3 := by field_simp [ne_of_gt hYpos]; ring

/-- These are the three literal divisor rows, not an arbitrary receiver
index carrying a postulated occurrence predicate. -/
inductive Row where
  | twoTwo | twoFour | fourTwo
  deriving DecidableEq

def Row.d : Row → ℕ
  | .twoTwo => 2
  | .twoFour => 2
  | .fourTwo => 4

def Row.e : Row → ℕ
  | .twoTwo => 2
  | .twoFour => 4
  | .fourTwo => 2

/-- The exact rational parameter of each fixed genus-two cover. -/
def Row.B : Row → ℚ
  | .twoTwo => 343 / 9
  | .twoFour => 631 / 18
  | .fourTwo => 533 / 9

def Row.A (r : Row) : ℚ := r.B - 2

/-- The fixed rational Weierstrass models receiving the three rows. -/
def Row.curve (r : Row) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 9
  a₃ := 0
  a₄ := -6 * r.A
  a₆ := r.A ^ 2

theorem curve_discriminant (r : Row) :
    r.curve.Δ = -432 * r.A ^ 3 * (r.A + 4) := by
  simp only [Row.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The receiver models are genuinely nonsingular elliptic curves. This
does not assert non-CM status or any Mordell--Weil rank theorem. -/
instance curve_isElliptic (r : Row) : r.curve.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, curve_discriminant]
  cases r <;> norm_num [Row.A, Row.B]

def Row.ratio (r : Row) (p : ℚ) : ℚ :=
  (r.e : ℚ) / 2 * ((3 * p + 1) * (9 * p + 5)) /
    (((r.e : ℚ) * p - 1) * ((r.d : ℚ) * r.e * p - r.d - 3))

def Row.calibration (r : Row) : ℚ :=
  (5 * (r.e : ℚ) / (2 * (r.d + 3))) ^ 2

def Row.oldMarkCube (r : Row) (x w p : ℚ) : ℚ :=
  -12 * r.e * x * p / ((r.d + 3) ^ 2 * w ^ 2)

def exitMarkCube (p : ℚ) : ℚ := -24 * p * (9 * p + 5) / (25 * (3 * p + 1) ^ 2)

/-- The original mark ratio has exactly the stated fixed calibration and
an explicit cube correction. The constants `4` and `25/49` are retained;
this theorem never declares them to be cubes. -/
theorem calibration_identity (r : Row) (x w p : ℚ)
    (hx : (r.d : ℚ) * w = 3 * x + 1)
    (hw : (r.e : ℚ) * p = 3 * w + 1)
    (hxpos : 0 < x) (hwpos : 0 < w) (hppos : 0 < p) :
    r.calibration * (exitMarkCube p / r.oldMarkCube x w p) =
      r.ratio p * (((r.e : ℚ) * p - 1) / (3 * p + 1)) ^ 3 := by
  have h₁ : (r.e : ℚ) * p - 1 = 3 * w := by linarith
  have h₂ : (r.d : ℚ) * r.e * p - r.d - 3 = 9 * x := by
    have hc := congrArg (fun q : ℚ => (r.d : ℚ) * q) hw
    nlinarith [hc]
  have h₃ : 3 * p + 1 ≠ 0 := by positivity
  unfold Row.calibration exitMarkCube Row.oldMarkCube Row.ratio
  rw [h₁, h₂]
  cases r <;> norm_num only [Row.d, Row.e, Nat.cast_ofNat] <;>
    field_simp [ne_of_gt hxpos, ne_of_gt hwpos, ne_of_gt hppos, h₃] <;> ring

theorem calibration_values :
    Row.twoTwo.calibration = 1 ∧ Row.twoFour.calibration = 4 ∧
      Row.fourTwo.calibration = 25 / 49 := by
  norm_num [Row.calibration, Row.d, Row.e]

def Row.discriminantCoordinate (r : Row) (p : ℚ) : ℚ :=
  ((2 * (r.d : ℚ) * r.e * r.ratio p - 27) * p -
    (2 * r.d + 3) * r.ratio p - 12) / 3

/-- Direct algebra on the three actual rows supplies a rational ordinate
on the fixed cover. The two poles are explicitly excluded. -/
theorem row_discriminant (r : Row) (p : ℚ)
    (h₁ : (r.e : ℚ) * p - 1 ≠ 0)
    (h₂ : (r.d : ℚ) * r.e * p - r.d - 3 ≠ 0) :
    (r.discriminantCoordinate p) ^ 2 =
      (r.ratio p) ^ 2 + r.B * r.ratio p + 1 := by
  have hs : r.ratio p * (((r.e : ℚ) * p - 1) *
      ((r.d : ℚ) * r.e * p - r.d - 3)) =
      (r.e : ℚ) / 2 * ((3 * p + 1) * (9 * p + 5)) :=
    div_mul_cancel₀ _ (mul_ne_zero h₁ h₂)
  unfold Row.discriminantCoordinate
  generalize r.ratio p = s at *
  cases r with
  | twoTwo =>
      norm_num only [Row.d, Row.e, Row.B, Nat.cast_ofNat] at hs ⊢
      linear_combination ((8 * s - 27) / 9) * hs
  | twoFour =>
      norm_num only [Row.d, Row.e, Row.B, Nat.cast_ofNat] at hs ⊢
      linear_combination ((8 * s - 27 / 2) / 9) * hs
  | fourTwo =>
      norm_num only [Row.d, Row.e, Row.B, Nat.cast_ofNat] at hs ⊢
      linear_combination ((16 * s - 27) / 9) * hs

/-- The elliptic quotient identity is checked over any characteristic-zero
field; it needs neither a postulated elliptic point nor an occurrence input. -/
theorem elliptic_quotient {K : Type*} [Field K] [CharZero K]
    (A t D : K) (ht : t + 1 ≠ 0)
    (hD : D ^ 2 = t ^ 6 + (A + 2) * t ^ 3 + 1) :
    (A * D / (t + 1) ^ 3) ^ 2 =
      (A * t / (t + 1) ^ 2) ^ 3 + 9 * (A * t / (t + 1) ^ 2) ^ 2 -
      6 * A * (A * t / (t + 1) ^ 2) + A ^ 2 := by
  field_simp [ht]
  linear_combination A ^ 2 * hD

/-- Over a field containing the chosen cubic root, the explicit quotient
coordinates satisfy the equation of the actual fixed elliptic curve.
The root and the excluded denominator remain visible in the statement. -/
theorem point_on_receiver {K : Type*} [Field K] [CharZero K]
    (r : Row) (p : ℚ) (t : K)
    (h₁ : (r.e : ℚ) * p - 1 ≠ 0)
    (h₂ : (r.d : ℚ) * r.e * p - r.d - 3 ≠ 0)
    (ht : t ^ 3 = (r.ratio p : K)) (ht₁ : t + 1 ≠ 0) :
    (r.curve.map (Rat.castHom K)).toAffine.Equation
      ((r.A : K) * t / (t + 1) ^ 2)
      ((r.A : K) * (r.discriminantCoordinate p : K) / (t + 1) ^ 3) := by
  have hD : (r.discriminantCoordinate p : K) ^ 2 =
      t ^ 6 + ((r.A : K) + 2) * t ^ 3 + 1 := by
    have hc : (r.discriminantCoordinate p : K) ^ 2 =
        (r.ratio p : K) ^ 2 + (r.B : K) * (r.ratio p : K) + 1 := by
      exact_mod_cast row_discriminant r p h₁ h₂
    rw [show t ^ 6 = (t ^ 3) ^ 2 by ring, ht]
    push_cast [Row.A]
    linear_combination hc
  have hpoint := elliptic_quotient (r.A : K) t (r.discriminantCoordinate p : K) ht₁ hD
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa [Row.curve, WeierstrassCurve.map, sub_eq_add_neg] using hpoint

/-- Every sufficiently high actual long exit supplies one of the three
fixed covers, with its rational ordinate and with both poles excluded by
the genuine positive ancestors. This is the Collatz-to-algebraic bridge. -/
theorem firstExit_receiver {n j : ℕ} {Y : ℝ} (hn : Odd n)
    (hY : 10 ≤ Y) (h : FirstExit n Y (j + 3)) :
    ∃ r : Row,
      2 ^ oddClock n j = r.d ∧ 2 ^ oddClock n (j + 1) = r.e ∧
      let p : ℚ := oddState n (j + 2)
      0 < (r.e : ℚ) * p - 1 ∧
      0 < (r.d : ℚ) * r.e * p - r.d - 3 ∧
      0 < r.ratio p ∧
      (r.discriminantCoordinate p) ^ 2 =
        (r.ratio p) ^ 2 + r.B * r.ratio p + 1 := by
  obtain ⟨hr, _⟩ := firstExit_three_rows hn hY h
  have hex : ∃ r : Row, 2 ^ oddClock n j = r.d ∧
      2 ^ oddClock n (j + 1) = r.e := by
    rcases hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨.twoTwo, by simp [h₁, Row.d], by simp [h₂, Row.e]⟩
    · exact ⟨.twoFour, by simp [h₁, Row.d], by simp [h₂, Row.e]⟩
    · exact ⟨.fourTwo, by simp [h₁, Row.d], by simp [h₂, Row.e]⟩
  obtain ⟨r, hd, he⟩ := hex
  refine ⟨r, hd, he, ?_⟩
  dsimp only
  have hx : (r.d : ℚ) * oddState n (j + 1) = 3 * oddState n j + 1 := by
    exact_mod_cast (by simpa [hd] using odd_edge n j :
      r.d * oddState n (j + 1) = 3 * oddState n j + 1)
  have hw : (r.e : ℚ) * oddState n (j + 2) = 3 * oddState n (j + 1) + 1 := by
    exact_mod_cast (by simpa [he, Nat.add_assoc] using odd_edge n (j + 1) :
      r.e * oddState n (j + 2) = 3 * oddState n (j + 1) + 1)
  have hxpos : (0 : ℚ) < oddState n j := by exact_mod_cast oddState_pos hn j
  have hwpos : (0 : ℚ) < oddState n (j + 1) := by exact_mod_cast oddState_pos hn (j + 1)
  have hppos : (0 : ℚ) < oddState n (j + 2) := by exact_mod_cast oddState_pos hn (j + 2)
  have h₁ : (0 : ℚ) < r.e * oddState n (j + 2) - 1 := by linarith
  have h₂ : (0 : ℚ) < (r.d : ℚ) * r.e * oddState n (j + 2) - r.d - 3 := by
    have hc := congrArg (fun q : ℚ => (r.d : ℚ) * q) hw
    nlinarith [hc]
  refine ⟨h₁, h₂, ?_, row_discriminant r _ (ne_of_gt h₁) (ne_of_gt h₂)⟩
  unfold Row.ratio
  have hepos : (0 : ℚ) < r.e := by cases r <;> norm_num [Row.e]
  positivity

end Langlands.CrossingThreeReceivers
