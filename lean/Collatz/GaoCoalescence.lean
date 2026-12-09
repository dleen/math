import Collatz.ShortcutPair
import Collatz.SimultaneousWindows

/-!
# Strict Gao coalescence for the ordinary Collatz map

The halving count counts the first `m` branch inputs, and strict coalescence
requires both paths to stay above one through the common endpoint. The dyadic
cutoff is exactly the printed cutoff `0 < n < 2^k - 1`.
-/

open Filter
open scoped Topology

namespace Collatz.GaoCoalescence

open ShortcutPair Terras

/-- Number of halving branches among the first `m` ordinary branch inputs. -/
def halvingCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (if Even n then 1 else 0) + halvingCount (Collatz.step n) m

/-- The recursive clock is exactly the manuscript's count of even branch inputs. -/
theorem halvingCount_eq_count (n m : ℕ) :
    halvingCount n m = Nat.count (fun j => Even (Collatz.step^[j] n)) m := by
  induction m generalizing n with
  | zero => simp [halvingCount]
  | succ m ih =>
      simp [halvingCount, Nat.count_succ', ih, Function.iterate_succ_apply, Nat.add_comm]
      congr 2

/-- Strict ordinary-map coalescence of `n,n+1` by deadline `k`. -/
def StrictBy (n k : ℕ) : Prop :=
  0 < n ∧ ∃ m ≤ k,
    Collatz.step^[m] n = Collatz.step^[m] (n + 1) ∧
    halvingCount n m = halvingCount (n + 1) m ∧
    ∀ j ≤ m, 1 < Collatz.step^[j] n ∧ 1 < Collatz.step^[j] (n + 1)

/-- Each shortcut step contains exactly one ordinary halving. -/
theorem halvingCount_shortcut_clock (h n : ℕ) :
    halvingCount n (h + oddCountZ h (n : ℤ)) = h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    have hp : ((n : ℤ) % 2 = 0) ↔ Even n := by
      rw [Nat.even_iff]
      change ((n % 2 : ℕ) : ℤ) = 0 ↔ n % 2 = 0
      exact Int.natCast_eq_zero
    by_cases hn : Even n
    · have hb : oddBitZ (n : ℤ) = 0 := by
        simp [oddBitZ, parityZ_eq_false (hp.mpr hn)]
      have ht : Collatz.shortcutStep n = Collatz.step n := by
        simp [Collatz.shortcutStep, Collatz.step, hn]
      have hm : h + 1 + oddCountZ (h + 1) (n : ℤ) =
          (h + oddCountZ h (Collatz.step n : ℤ)) + 1 := by
        simp only [oddCountZ, hb, shortcutZ_natCast, ht]
        omega
      rw [hm, halvingCount, ite_eq_left hn, ih]
      omega
    · have hb : oddBitZ (n : ℤ) = 1 := by
        simp [oddBitZ, parityZ_eq_true (fun hz => hn (hp.mp hz))]
      have he : Even (3 * n + 1) := by
        rw [Nat.even_iff] at hn ⊢
        omega
      have ht : Collatz.step (Collatz.step n) = Collatz.shortcutStep n := by
        simp [Collatz.step, Collatz.shortcutStep, hn, he]
      have hm : h + 1 + oddCountZ (h + 1) (n : ℤ) =
          (h + oddCountZ h (Collatz.shortcutStep n : ℤ)) + 1 + 1 := by
        simp only [oddCountZ, hb, shortcutZ_natCast]
        omega
      rw [hm, halvingCount, ite_eq_right hn, halvingCount]
      have he' : Even (Collatz.step n) := by simpa [Collatz.step, hn] using he
      simp only [ite_eq_left he', ht, ih]
      omega

/-- A seed larger than `2^T` stays strictly above one through ordinary time `T`. -/
theorem above_one_through (n T : ℕ) (hn : 2 ^ T < n) :
    ∀ j ≤ T, 1 < Collatz.step^[j] n := by
  intro j hj
  have hb := SimultaneousWindows.le_pow_mul_iterate n j
  have hp : 2 ^ j ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hj
  by_contra hh
  have hsmall : Collatz.step^[j] n ≤ 1 := by omega
  have hmul := Nat.mul_le_mul_left (2 ^ j) hsmall
  simp only [Nat.mul_one] at hmul
  omega

/-- Fixed-horizon symbolic absorption supplies all three strict Gao requirements. -/
theorem strictBy_of_absorption (n h k : ℕ) (hn : 2 ^ (2 * h) < n)
    (hk : 2 * h ≤ k) (ha : integerStateAt 0 1 (n : ℤ) h = absorbed) :
    StrictBy n k := by
  let m := h + oddCountZ h (n : ℤ)
  have hm : m ≤ 2 * h := by
    have := oddCountZ_le h (n : ℤ)
    dsimp [m]
    omega
  have hc : oddCountZ h (n : ℤ) = oddCountZ h ((n + 1 : ℕ) : ℤ) := by
    simpa using absorption_oddCount_eq 1 (n : ℤ) h ha
  have he := absorption_shortcut_eq 0 1 (n : ℤ) h ha
  simp only [pow_zero, one_mul] at he
  rw [shortcutZ_iterate_eq_ordinaryZ, shortcutZ_iterate_eq_ordinaryZ] at he
  have hcast : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by norm_cast
  rw [hcast, ← hc, ordinaryZ_iterate_natCast, ordinaryZ_iterate_natCast] at he
  refine ⟨(Nat.zero_le _).trans_lt hn, m, hm.trans hk,
    Int.natCast_inj.mp he, ?_, ?_⟩
  · dsimp [m]
    rw [halvingCount_shortcut_clock, hc, halvingCount_shortcut_clock]
  · intro j hj
    exact ⟨above_one_through n (2 * h) hn j (hj.trans hm),
      above_one_through (n + 1) (2 * h) (by omega) j (hj.trans hm)⟩

/-- Increasing the deadline preserves strict coalescence. -/
theorem StrictBy.mono {n k K : ℕ} (h : StrictBy n k) (hk : k ≤ K) :
    StrictBy n K := by
  obtain ⟨hn, m, hm, hrest⟩ := h
  exact ⟨hn, m, hm.trans hk, hrest⟩

/-- Strict coalescence has natural density one under every diverging deadline. -/
theorem strict_density (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    HasNatDensity {n : ℕ | StrictBy n (g n)} 1 := by
  have hB : ∀ h : ℕ, ∃ B : ℕ, ∀ n ≥ B, 2 ^ (2 * h) < n ∧ 2 * h ≤ g n := by
    intro h
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hg.eventually (eventually_ge_atTop (2 * h)))
    exact ⟨max B (2 ^ (2 * h) + 1), fun n hn =>
      ⟨by omega, hB n (by omega)⟩⟩
  choose B hB using hB
  apply HasNatDensity.of_superset_of_tendsto_one
    (A := fun h => {n : ℕ | integerStateAt 0 1 (n : ℤ) h = absorbed ∧ B h ≤ n})
    (d := fun h => 1 - Binary.survival advance (fun q => q = absorbed) h ⟨0, 1⟩)
  · intro h n hn
    exact strictBy_of_absorption n h (g n) (hB h n hn.2).1 (hB h n hn.2).2 hn.1
  · intro h
    exact (density_absorbed_by 0 1 h).inter_Ici (B h)
  · simpa using tendsto_const_nhds.sub (survival_tendsto_zero ⟨0, 1⟩)

/-- Natural density one without a deadline. -/
theorem strict_coalescence_density :
    HasNatDensity {n : ℕ | ∃ k, StrictBy n k} 1 := by
  apply HasNatDensity.of_superset_of_tendsto_one
    (A := fun _ => {n : ℕ | StrictBy n n}) (d := fun _ => 1)
  · intro _ n hn
    exact ⟨n, hn⟩
  · intro _
    exact strict_density id tendsto_id
  · exact tendsto_const_nhds

noncomputable section

/-- Gao's exact dyadic proportion: the count has strict upper endpoint `2^k-1`. -/
def dyadicProportion (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ)) * (natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) : ℝ)

private theorem dyadicProportion_eq (k : ℕ) :
    dyadicProportion k = (natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) : ℝ) /
      ((2 ^ k : ℕ) : ℝ) := by
  simp [dyadicProportion, zpow_neg, div_eq_mul_inv, mul_comm]

/-- Gao's printed dyadic density tends to one, with no additional analytic premise. -/
theorem dyadicProportion_tendsto_one : Tendsto dyadicProportion atTop (𝓝 1) := by
  have hp : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => (show k < 2 ^ k from Nat.lt_two_pow_self).le) tendsto_id
  have herr : Tendsto (fun k : ℕ => (1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hp
  have hs : Tendsto
      (fun h => 1 - Binary.survival advance (fun q => q = absorbed) h ⟨0, 1⟩)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (survival_tendsto_zero ⟨0, 1⟩)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨h, hh⟩ := ((tendsto_order.1 hs).1 b hb).exists
    let A : Set ℕ := {n : ℕ | integerStateAt 0 1 (n : ℤ) h = absorbed ∧
      2 ^ (2 * h) + 1 ≤ n}
    have hA : HasNatDensity A
        (1 - Binary.survival advance (fun q => q = absorbed) h ⟨0, 1⟩) :=
      (density_absorbed_by 0 1 h).inter_Ici (2 ^ (2 * h) + 1)
    have hl := (hA.comp hp).sub herr
    simp only [sub_zero] at hl
    have hlow := (tendsto_order.1 hl).1 b hh
    filter_upwards [hlow, eventually_ge_atTop (2 * h)] with k hk hkbound
    apply hk.trans_le
    rw [dyadicProportion_eq]
    have hsub : A ⊆ {n : ℕ | StrictBy n k} := by
      intro n hn
      exact strictBy_of_absorption n h k (by have := hn.2; omega) hkbound hn.1
    have hc : natCount A (2 ^ k) ≤ natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) + 1 := by
      have hmono := natCount_mono hsub (2 ^ k - 1)
      have hpos : 0 < 2 ^ k := by positivity
      have hsucc : natCount A (2 ^ k) ≤ natCount A (2 ^ k - 1) + 1 := by
        have heq : 2 ^ k = (2 ^ k - 1) + 1 := by omega
        conv_lhs => rw [heq]
        unfold natCount
        rw [Nat.count_succ]
        split <;> omega
      omega
    have hcR : (natCount A (2 ^ k) : ℝ) ≤
        (natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) : ℝ) + 1 := by exact_mod_cast hc
    change (natCount A (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ) -
      1 / ((2 ^ k : ℕ) : ℝ) ≤ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro b hb
    filter_upwards with k
    apply lt_of_le_of_lt _ hb
    rw [dyadicProportion_eq]
    have hc := (natCount_le {n : ℕ | StrictBy n k} (2 ^ k - 1)).trans (Nat.sub_le _ _)
    have hcR : (natCount {n : ℕ | StrictBy n k} (2 ^ k - 1) : ℝ) ≤
        ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hc
    exact (div_le_one (by positivity)).mpr hcR

/-- The consecutive pair 28,29 coalesces at time 3 with two halvings before one. -/
theorem strict_28_29 : StrictBy 28 3 := by
  refine ⟨by decide, 3, by decide, ?_, ?_, ?_⟩
  · norm_num [Collatz.step, Function.iterate_succ_apply]
  · norm_num [halvingCount, Collatz.step]
  · intro j hj
    interval_cases j <;> norm_num [Collatz.step, Function.iterate_succ_apply]


end
end Collatz.GaoCoalescence
