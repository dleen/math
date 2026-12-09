import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# The finite affine sieve for private primes at records

The parameter `u` is an offset in `Finset.range U`, so the actual parameter
is `L + u`. A slope coprime to the modulus puts all divisibility hits in at
most one residue class. First copies of excluded primes and repeated prime
powers then pay for the discarded logarithmic mass.
-/

namespace Langlands.RecordPivotSieve

open Finset
open scoped BigOperators Classical

/-- `L` is the first parameter in the interval; `u` is its offset. -/
def affineState (a L u : ℕ) : ℕ := a * (L + u) - 1

/-- Each residue class occurs either `U / m` or `U / m + 1` times. -/
theorem card_range_modEq_bounds {U m r : ℕ} (hm : 0 < m) :
    U / m ≤ ((range U).filter fun u => u ≡ r [MOD m]).card ∧
      ((range U).filter fun u => u ≡ r [MOD m]).card ≤ U / m + 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card U hm r]
  split <;> omega

private theorem affine_modEq_one {a L u m : ℕ} (ha : 0 < a) (hL : 0 < L)
    (hd : m ∣ affineState a L u) : a * (L + u) ≡ 1 [MOD m] := by
  have hmul : 1 ≤ a * (L + u) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact ((Nat.modEq_iff_dvd' hmul).2 hd).symm

/-- Divisibility by a modulus coprime to the slope has at most one hit per
complete block of that modulus, plus one for an incomplete block. -/
theorem card_affineDvd_le {a L U m : ℕ} (ha : 0 < a) (hL : 0 < L)
    (hm : 0 < m) (hc : m.Coprime a) :
    ((range U).filter fun u => m ∣ affineState a L u).card ≤ U / m + 1 := by
  by_cases hex : ∃ v ∈ range U, m ∣ affineState a L v
  · obtain ⟨v, _, hv⟩ := hex
    refine (card_le_card ?_).trans (card_range_modEq_bounds (U := U) (r := v) hm).2
    intro u hu
    obtain ⟨huU, hud⟩ := mem_filter.mp hu
    have huv : a * (L + u) ≡ a * (L + v) [MOD m] :=
      (affine_modEq_one ha hL hud).trans (affine_modEq_one ha hL hv).symm
    exact mem_filter.mpr ⟨huU, (Nat.ModEq.cancel_left_of_coprime hc huv).add_left_cancel' L⟩
  · have hempty : ((range U).filter fun u => m ∣ affineState a L u) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun u hu => ?_
      exact hex ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
    simp [hempty]

private theorem nat_div_cast_le (U : ℕ) {m : ℕ} (hm : 0 < m) :
    ((U / m : ℕ) : ℝ) ≤ (U : ℝ) / m := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
  exact_mod_cast Nat.div_mul_le_self U m

/-- The finite weight of a single divisibility event. -/
theorem sum_affineDvd_indicator_le {a L U m : ℕ} (ha : 0 < a) (hL : 0 < L)
    (hm : 0 < m) (hc : m.Coprime a) {w : ℝ} (hw : 0 ≤ w) :
    (∑ u ∈ range U, if m ∣ affineState a L u then w else 0) ≤
      ((U : ℝ) / m + 1) * w := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hw
  calc
    (((range U).filter fun u => m ∣ affineState a L u).card : ℝ) ≤
        ((U / m : ℕ) : ℝ) + 1 := by
      exact_mod_cast card_affineDvd_le (U := U) ha hL hm hc
    _ ≤ (U : ℝ) / m + 1 := add_le_add (nat_div_cast_le U hm) le_rfl

/-- The weighted bound sums over any finite set of divisibility tests. -/
theorem sum_affineDvd_weights_le {ι : Type*} (D : Finset ι) (m : ι → ℕ) (w : ι → ℝ)
    {a L U : ℕ} (ha : 0 < a) (hL : 0 < L)
    (hm : ∀ i ∈ D, 0 < m i) (hc : ∀ i ∈ D, (m i).Coprime a)
    (hw : ∀ i ∈ D, 0 ≤ w i) :
    (∑ u ∈ range U, ∑ i ∈ D, if m i ∣ affineState a L u then w i else 0) ≤
      ∑ i ∈ D, ((U : ℝ) / (m i) + 1) * w i := by
  rw [sum_comm]
  exact sum_le_sum fun i hi => sum_affineDvd_indicator_le ha hL (hm i hi) (hc i hi) (hw i hi)

/-- A prime of valuation one that lies outside the excluded modulus. -/
def HasSimpleOutside (M x : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ ¬ q ∣ M ∧ x.factorization q = 1

/-- Logarithmic mass discarded by deleting primes in `M` and all repeated
prime factors. -/
noncomputable def discardedLog (M x : ℕ) : ℝ :=
  ∑ q ∈ x.primeFactors.filter (fun q => q ∣ M ∨ x.factorization q ≠ 1),
    (x.factorization q : ℝ) * Real.log q

private theorem log_eq_sum_primeFactors (x : ℕ) :
    Real.log (x : ℝ) = ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log q := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

/-- When there is no simple prime outside `M`, all logarithmic mass is lost. -/
theorem discardedLog_eq_log_of_bad {M x : ℕ} (hbad : ¬ HasSimpleOutside M x) :
    discardedLog M x = Real.log (x : ℝ) := by
  rw [log_eq_sum_primeFactors, discardedLog]
  have hfilter : x.primeFactors.filter (fun q => q ∣ M ∨ x.factorization q ≠ 1) =
      x.primeFactors := by
    refine filter_eq_self.mpr fun q hq => ?_
    by_cases hd : q ∣ M
    · exact Or.inl hd
    · exact Or.inr fun hv => hbad ⟨q, Nat.prime_of_mem_primeFactors hq, hd, hv⟩
  rw [hfilter]

private theorem affine_prime_coprime {a L u q : ℕ} (ha : 0 < a) (hL : 0 < L)
    (hq : q.Prime) (hdiv : q ∣ affineState a L u) : q.Coprime a := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hqa
  have hmul : q ∣ a * (L + u) := dvd_mul_of_dvd_left hqa _
  have hone : (1 : ℕ) ≤ a * (L + u) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact hq.not_dvd_one ((Nat.dvd_sub_iff_right hone hmul).mp hdiv)

private def excludedPrimes (a M : ℕ) : Finset ℕ :=
  M.primeFactors.filter fun q => q.Coprime a

private def squarePrimes (a V : ℕ) : Finset ℕ :=
  (Icc 2 V.sqrt).filter fun q => q.Prime ∧ q.Coprime a

private theorem mem_excludedPrimes {a M q : ℕ} :
    q ∈ excludedPrimes a M ↔ q ∈ M.primeFactors ∧ q.Coprime a := by
  simp only [excludedPrimes, mem_filter]

private theorem mem_squarePrimes {a V q : ℕ} :
    q ∈ squarePrimes a V ↔ q ∈ Icc 2 V.sqrt ∧ q.Prime ∧ q.Coprime a := by
  simp only [squarePrimes, mem_filter]

private noncomputable def firstCopy (x q : ℕ) : ℝ :=
  if q ∣ x then Real.log q else 0

private noncomputable def higherCopies (V x q : ℕ) : ℝ :=
  ∑ e ∈ range (Nat.log 2 V), if q ^ (e + 2) ∣ x then 2 * Real.log q else 0

private theorem firstCopy_nonneg (x q : ℕ) : 0 ≤ firstCopy x q := by
  unfold firstCopy
  split <;> positivity

private theorem higherCopies_nonneg (V x q : ℕ) : 0 ≤ higherCopies V x q := by
  unfold higherCopies
  exact sum_nonneg fun _ _ => by split <;> positivity

private theorem sum_masked_le (s t : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ t, 0 ≤ f i) :
    (∑ q ∈ s, if q ∈ t then f q else 0) ≤ ∑ q ∈ t, f q := by
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2) (fun i hi _ => hf i hi)

private theorem higherCopies_bound {V x q : ℕ} (hq : q.Prime) (hx : x ≠ 0)
    (hxV : x ≤ V) (hv : 2 ≤ x.factorization q) :
    (x.factorization q : ℝ) * Real.log q ≤ higherCopies V x q := by
  have hvV : x.factorization q ≤ Nat.log 2 V := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    exact (Nat.pow_le_pow_left hq.two_le _).trans <|
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) ((hq.pow_dvd_iff_le_factorization hx).mpr le_rfl)).trans hxV
  have hvs : x.factorization q ≤ 2 * (x.factorization q - 1) := by omega
  have hvs' : (x.factorization q : ℝ) ≤ 2 * ((x.factorization q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hvs
  calc
    (x.factorization q : ℝ) * Real.log q ≤
        2 * ((x.factorization q - 1 : ℕ) : ℝ) * Real.log q :=
      mul_le_mul_of_nonneg_right hvs' (Real.log_natCast_nonneg q)
    _ = ∑ e ∈ range (x.factorization q - 1),
          if q ^ (e + 2) ∣ x then 2 * Real.log q else 0 := by
      have hsum : (∑ e ∈ range (x.factorization q - 1),
          if q ^ (e + 2) ∣ x then 2 * Real.log q else 0) =
          ∑ _e ∈ range (x.factorization q - 1), 2 * Real.log q := by
        refine sum_congr rfl fun e he => if_pos ?_
        have hlt := mem_range.mp he
        exact (hq.pow_dvd_iff_le_factorization hx).mpr (by omega)
      rw [hsum, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ higherCopies V x q := by
      unfold higherCopies
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by split <;> positivity)

private theorem discardedLog_le_charges {M V a L u : ℕ} (hM : M ≠ 0) (ha : 0 < a)
    (hL : 0 < L) (hx : affineState a L u ≠ 0) (hxV : affineState a L u ≤ V) :
    discardedLog M (affineState a L u) ≤
      (∑ q ∈ excludedPrimes a M, firstCopy (affineState a L u) q) +
      ∑ q ∈ squarePrimes a V, higherCopies V (affineState a L u) q := by
  let x := affineState a L u
  change discardedLog M x ≤ _
  calc
    discardedLog M x ≤
        (∑ q ∈ x.primeFactors, if q ∈ excludedPrimes a M then firstCopy x q else 0) +
        ∑ q ∈ x.primeFactors, if q ∈ squarePrimes a V then higherCopies V x q else 0 := by
      rw [discardedLog, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun q hqx => ?_
      have hq := Nat.prime_of_mem_primeFactors hqx
      have hqd := Nat.dvd_of_mem_primeFactors hqx
      have hcop := affine_prime_coprime ha hL hq hqd
      have hfirst : 0 ≤ (if q ∈ excludedPrimes a M then firstCopy x q else 0) := by
        split
        · exact firstCopy_nonneg x q
        · exact le_rfl
      have hhigher : 0 ≤ (if q ∈ squarePrimes a V then higherCopies V x q else 0) := by
        split
        · exact higherCopies_nonneg V x q
        · exact le_rfl
      by_cases hfail : q ∣ M ∨ x.factorization q ≠ 1
      · rw [if_pos hfail]
        by_cases hsingle : x.factorization q = 1
        · have hqM : q ∣ M := hfail.resolve_right (not_not.mpr hsingle)
          have hmem : q ∈ excludedPrimes a M :=
            mem_excludedPrimes.mpr ⟨hq.mem_primeFactors hqM hM, hcop⟩
          simp only [if_pos hmem, firstCopy, if_pos hqd, hsingle, Nat.cast_one, one_mul]
          exact le_add_of_nonneg_right hhigher
        · have hv : 2 ≤ x.factorization q := by
            have hvone : 1 ≤ x.factorization q := (hq.dvd_iff_one_le_factorization hx).mp hqd
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hvone (Ne.symm hsingle))
          have hq2 : q ^ 2 ∣ x := (hq.pow_dvd_iff_le_factorization hx).mpr hv
          have hsqrt : q ≤ V.sqrt :=
            Nat.le_sqrt'.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hq2).trans hxV)
          have hmem : q ∈ squarePrimes a V :=
            mem_squarePrimes.mpr ⟨mem_Icc.mpr ⟨hq.two_le, hsqrt⟩, hq, hcop⟩
          rw [if_pos hmem]
          exact (higherCopies_bound hq hx hxV hv).trans (le_add_of_nonneg_left hfirst)
      · rw [if_neg hfail]
        exact add_nonneg hfirst hhigher
    _ ≤ _ := add_le_add
      (sum_masked_le _ _ _ (fun q _ => firstCopy_nonneg x q))
      (sum_masked_le _ _ _ (fun q _ => higherCopies_nonneg V x q))

/-- A finite, slope independent budget for the total discarded logarithmic
mass over all `U` parameters. The prime-power part is enlarged to all
integers between `2` and `√V`. -/
noncomputable def finiteBudget (M V U : ℕ) : ℝ :=
  (∑ q ∈ M.primeFactors, ((U : ℝ) / q + 1) * Real.log q) +
    ∑ q ∈ Icc 2 V.sqrt, ∑ e ∈ range (Nat.log 2 V),
      ((U : ℝ) / (q : ℝ) ^ (e + 2) + 1) * (2 * Real.log q)

/-- The total loss estimate follows from finite residue counts and prime
factorization, without a distributional hypothesis on the parameters. -/
theorem sum_discardedLog_le_finiteBudget {M V U a L : ℕ} (hM : M ≠ 0) (ha : 0 < a)
    (hL : 0 < L) (hx : ∀ u ∈ range U, affineState a L u ≠ 0)
    (hxV : ∀ u ∈ range U, affineState a L u ≤ V) :
    (∑ u ∈ range U, discardedLog M (affineState a L u)) ≤ finiteBudget M V U := by
  calc
    (∑ u ∈ range U, discardedLog M (affineState a L u)) ≤
        ∑ u ∈ range U, ((∑ q ∈ excludedPrimes a M, firstCopy (affineState a L u) q) +
          ∑ q ∈ squarePrimes a V, higherCopies V (affineState a L u) q) := by
      exact sum_le_sum fun u hu => discardedLog_le_charges hM ha hL (hx u hu) (hxV u hu)
    _ ≤ finiteBudget M V U := by
      rw [finiteBudget, sum_add_distrib]
      apply add_le_add
      · calc
          (∑ u ∈ range U, ∑ q ∈ excludedPrimes a M, firstCopy (affineState a L u) q) ≤
              ∑ q ∈ excludedPrimes a M, ((U : ℝ) / q + 1) * Real.log q := by
            refine sum_affineDvd_weights_le _ id (fun q => Real.log q) ha hL ?_ ?_ ?_
            · exact fun _ hq => (Nat.prime_of_mem_primeFactors (mem_excludedPrimes.mp hq).1).pos
            · exact fun _ hq => (mem_excludedPrimes.mp hq).2
            · exact fun q _ => Real.log_natCast_nonneg q
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      · rw [sum_comm]
        calc
          (∑ q ∈ squarePrimes a V, ∑ u ∈ range U, higherCopies V (affineState a L u) q) ≤
              ∑ q ∈ squarePrimes a V, ∑ e ∈ range (Nat.log 2 V),
                ((U : ℝ) / (q : ℝ) ^ (e + 2) + 1) * (2 * Real.log q) := by
            refine sum_le_sum fun q hq => ?_
            have ⟨hp, hc⟩ := (mem_squarePrimes.mp hq).2
            simpa only [higherCopies, Nat.cast_pow] using
              (sum_affineDvd_weights_le (range (Nat.log 2 V)) (fun e => q ^ (e + 2))
                (fun _ => 2 * Real.log q) ha hL (U := U)
                (fun _ _ => Nat.pow_pos hp.pos) (fun e _ => Nat.Coprime.pow_left (e + 2) hc)
                (fun _ _ => by positivity))
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))

/-- A bad state contributes its entire log-height to the sieve budget. -/
theorem badCard_mul_le_finiteBudget {M V U a L : ℕ} {B : ℝ}
    (hM : M ≠ 0) (ha : 0 < a) (hL : 0 < L)
    (hx : ∀ u ∈ range U, affineState a L u ≠ 0)
    (hxV : ∀ u ∈ range U, affineState a L u ≤ V)
    (hlog : ∀ u ∈ range U, B ≤ Real.log (affineState a L u : ℝ)) :
    (((range U).filter fun u => ¬ HasSimpleOutside M (affineState a L u)).card : ℝ) * B ≤
      finiteBudget M V U := by
  let bad := (range U).filter fun u => ¬ HasSimpleOutside M (affineState a L u)
  change (bad.card : ℝ) * B ≤ _
  calc
    (bad.card : ℝ) * B = ∑ _u ∈ bad, B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ bad, discardedLog M (affineState a L u) := by
      refine sum_le_sum fun u hu => ?_
      rw [discardedLog_eq_log_of_bad (mem_filter.mp hu).2]
      exact hlog u (mem_filter.mp hu).1
    _ ≤ ∑ u ∈ range U, discardedLog M (affineState a L u) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro u _ _
      unfold discardedLog
      exact sum_nonneg fun _ _ => by positivity
    _ ≤ _ := sum_discardedLog_le_finiteBudget hM ha hL hx hxV

private theorem sum_log_primeFactors_le_log (M : ℕ) :
    (∑ q ∈ M.primeFactors, Real.log q) ≤ Real.log (M : ℝ) := by
  rw [log_eq_sum_primeFactors M]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp, hd, hM⟩ := Nat.mem_primeFactors.mp hq
  have hval : 1 ≤ M.factorization q := (hp.dvd_iff_one_le_factorization hM).mp hd
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg q) (by exact_mod_cast hval)

/-- The excluded-prime sum is split at `K`. The small primes cost at
most the harmonic sum over all integers, and large primes pay `log M / K`. -/
theorem sum_log_div_primeFactors_le {M K : ℕ} (hK : 0 < K) :
    (∑ q ∈ M.primeFactors, Real.log q / (q : ℝ)) ≤
      Real.log K * (1 + Real.log K) + Real.log M / (K : ℝ) := by
  let small := M.primeFactors.filter (fun q => q ≤ K)
  let large := M.primeFactors.filter (fun q => ¬ q ≤ K)
  have hsplit : (∑ q ∈ small, Real.log q / (q : ℝ)) +
      (∑ q ∈ large, Real.log q / (q : ℝ)) =
      ∑ q ∈ M.primeFactors, Real.log q / (q : ℝ) :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit]
  apply add_le_add
  · have hsub : small ⊆ Icc 1 K := by
      intro q hq
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos,
        (mem_filter.mp hq).2⟩
    calc
      (∑ q ∈ small, Real.log q / (q : ℝ)) ≤ ∑ q ∈ Icc 1 K, Real.log q / (q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ q ∈ Icc 1 K, Real.log K * (q : ℝ)⁻¹ := by
        refine sum_le_sum fun q hq => ?_
        have ⟨hq₁, hqK⟩ := mem_Icc.mp hq
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast hq₁) (by exact_mod_cast hqK))
          (by positivity)
      _ = Real.log K * (harmonic K : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
      _ ≤ Real.log K * (1 + Real.log K) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (Real.log_natCast_nonneg K)
  · have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    calc
      (∑ q ∈ large, Real.log q / (q : ℝ)) ≤ ∑ q ∈ large, Real.log q / (K : ℝ) := by
        refine sum_le_sum fun q hq => ?_
        have hqK : K ≤ q := (not_le.mp (mem_filter.mp hq).2).le
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg q) hK' (by exact_mod_cast hqK)
      _ = (∑ q ∈ large, Real.log q) / (K : ℝ) := by
        simp only [div_eq_mul_inv, sum_mul]
      _ ≤ Real.log M / (K : ℝ) := by
        apply div_le_div_of_nonneg_right _ hK'.le
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun q _ _ => Real.log_natCast_nonneg q)).trans (sum_log_primeFactors_le_log M)

private theorem excluded_cost_le (M U : ℕ) {K : ℕ} (hK : 0 < K) :
    (∑ q ∈ M.primeFactors, ((U : ℝ) / q + 1) * Real.log q) ≤
      (U : ℝ) * (Real.log K * (1 + Real.log K) + Real.log M / (K : ℝ)) + Real.log M := by
  calc
    (∑ q ∈ M.primeFactors, ((U : ℝ) / q + 1) * Real.log q) =
        ∑ q ∈ M.primeFactors, ((U : ℝ) * (Real.log q / (q : ℝ)) + Real.log q) := by
      refine sum_congr rfl fun _ _ => ?_
      simp only [div_eq_mul_inv]
      ring
    _ = (U : ℝ) * (∑ q ∈ M.primeFactors, Real.log q / (q : ℝ)) +
        ∑ q ∈ M.primeFactors, Real.log q := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (sum_log_div_primeFactors_le hK) (by positivity))
      (sum_log_primeFactors_le_log M)

private theorem sum_inverse_powers_le {q : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    (∑ e ∈ range N, 1 / (q : ℝ) ^ (e + 2)) ≤ 2 / (q : ℝ) ^ 2 := by
  let r : ℝ := (q : ℝ)⁻¹
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₂ : r ≤ 1 / 2 := by
    change (q : ℝ)⁻¹ ≤ 1 / 2
    rw [← one_div (q : ℝ)]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq'
  have hr₁ : r < 1 := by linarith
  have hgeom : (∑ e ∈ range N, r ^ e) ≤ 2 := by
    calc
      (∑ e ∈ range N, r ^ e) ≤ ∑' e : ℕ, r ^ e :=
        (summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum _ (fun e _ => pow_nonneg hr₀ e)
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr₀ hr₁
      _ ≤ 2 := by
        rw [← one_div]
        apply (div_le_iff₀ (sub_pos.mpr hr₁)).mpr
        linarith
  calc
    (∑ e ∈ range N, 1 / (q : ℝ) ^ (e + 2)) =
        ((q : ℝ) ^ 2)⁻¹ * ∑ e ∈ range N, r ^ e := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      change 1 / (q : ℝ) ^ (e + 2) = ((q : ℝ) ^ 2)⁻¹ * (q : ℝ)⁻¹ ^ e
      rw [one_div, pow_add, mul_inv_rev, inv_pow]
    _ ≤ ((q : ℝ) ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 / (q : ℝ) ^ 2 := by rw [div_eq_mul_inv, mul_comm]

private noncomputable def squareWeight (q : ℕ) : ℝ := 8 * (q : ℝ) ^ (-3 / 2 : ℝ)

/-- An absolute constant bounding the main contribution of repeated primes. -/
noncomputable def squareMassConstant : ℝ := ∑' q : ℕ, squareWeight q

theorem squareMassConstant_nonneg : 0 ≤ squareMassConstant :=
  tsum_nonneg (fun q => by unfold squareWeight; positivity)

private theorem squareWeight_summable : Summable squareWeight := by
  unfold squareWeight
  exact (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 8

private theorem log_div_sq_le_squareWeight {q : ℕ} (hq : 0 < q) :
    4 * (Real.log q / (q : ℝ) ^ 2) ≤ squareWeight q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow : (q : ℝ) ^ (1 / 2 : ℝ) / (q : ℝ) ^ 2 = (q : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hq', show (1 / 2 : ℝ) - 2 = -3 / 2 by norm_num]
  calc
    4 * (Real.log q / (q : ℝ) ^ 2) ≤
        4 * (((q : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / (q : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div q (by norm_num)) (by positivity)
    _ = squareWeight q := by
      rw [squareWeight, ← hpow]
      ring

private theorem power_cost_le (V U : ℕ) :
    (∑ q ∈ Icc 2 V.sqrt, ∑ e ∈ range (Nat.log 2 V),
      ((U : ℝ) / (q : ℝ) ^ (e + 2) + 1) * (2 * Real.log q)) ≤
      (U : ℝ) * squareMassConstant + (V.sqrt : ℝ) * (2 * (Nat.log 2 V : ℝ) * Real.log V) := by
  let N := Nat.log 2 V
  change (∑ q ∈ Icc 2 V.sqrt, ∑ e ∈ range N, _) ≤
    (U : ℝ) * squareMassConstant + (V.sqrt : ℝ) * (2 * (N : ℝ) * Real.log V)
  calc
    _ ≤ ∑ q ∈ Icc 2 V.sqrt, ((U : ℝ) * squareWeight q + 2 * (N : ℝ) * Real.log V) := by
      refine sum_le_sum fun q hq => ?_
      have ⟨hq₂, hqV⟩ := mem_Icc.mp hq
      have hqp : 0 < q := by omega
      have hqlog : Real.log (q : ℝ) ≤ Real.log (V : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hqp) (by exact_mod_cast hqV.trans (Nat.sqrt_le_self V))
      calc
        (∑ e ∈ range N, ((U : ℝ) / (q : ℝ) ^ (e + 2) + 1) * (2 * Real.log q)) =
            ((U : ℝ) * (∑ e ∈ range N, 1 / (q : ℝ) ^ (e + 2)) + N) * (2 * Real.log q) := by
          rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_sum]
          simp only [div_eq_mul_inv, one_mul]
        _ ≤ ((U : ℝ) * (2 / (q : ℝ) ^ 2) + N) * (2 * Real.log q) :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left (sum_inverse_powers_le hq₂ N) (by positivity)) le_rfl)
            (by positivity)
        _ = (U : ℝ) * (4 * (Real.log q / (q : ℝ) ^ 2)) + 2 * (N : ℝ) * Real.log q := by
          simp only [div_eq_mul_inv]
          ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (log_div_sq_le_squareWeight hqp) (by positivity))
          (mul_le_mul_of_nonneg_left hqlog (by positivity))
    _ = (U : ℝ) * (∑ q ∈ Icc 2 V.sqrt, squareWeight q) +
        ((Icc 2 V.sqrt).card : ℝ) * (2 * (N : ℝ) * Real.log V) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : (Icc 2 V.sqrt).card ≤ V.sqrt := by rw [Nat.card_Icc]; omega
      exact add_le_add
        (mul_le_mul_of_nonneg_left (squareWeight_summable.sum_le_tsum _
          (fun q _ => by unfold squareWeight; positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

/-- The finite budget has a uniform main term and the explicit end-of-interval
errors. Dividing by `U > 0` gives the mean discarded logarithmic mass. -/
theorem finiteBudget_le (M V U : ℕ) {K : ℕ} (hK : 0 < K) :
    finiteBudget M V U ≤
      (U : ℝ) * (Real.log K * (1 + Real.log K) + Real.log M / (K : ℝ) + squareMassConstant) +
        Real.log M + (V.sqrt : ℝ) * (2 * (Nat.log 2 V : ℝ) * Real.log V) := by
  unfold finiteBudget
  exact (add_le_add (excluded_cost_le M U hK) (power_cost_le V U)).trans_eq (by ring)

theorem finiteBudget_nonneg (M V U : ℕ) : 0 ≤ finiteBudget M V U := by
  unfold finiteBudget
  exact add_nonneg (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)

end Langlands.RecordPivotSieve
