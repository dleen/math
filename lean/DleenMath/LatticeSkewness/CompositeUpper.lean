import DleenMath.LatticeSkewness.CompositeCyclic
import DleenMath.LatticeSkewness.PrefixFilter
import DleenMath.LatticeSkewness.PrimeModulus

/-!
# Unconditional finite upper constructions from the composite filter

These are actual words, with arbitrary prescribed prefixes, full affine rank,
and a distance bound valid simultaneously for every admissible start count.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- The normalized cyclic bit filter, with the last coefficient removed. -/
theorem exists_fourClassBool_filter {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    ∃ a : Fin (4 * m - 1) → ℤ, a ⟨0, by omega⟩ = 1 ∧
      ∃ r : ZMod (cyclotomicModulus m), ∀ u : ZMod (4 * m),
        ∑ i, (a i : ZMod (cyclotomicModulus m)) *
          (intBit (fourClassBool hsq hodd (u + i.val)) : ZMod (cyclotomicModulus m)) = r := by
  classical
  let : NeZero (cyclotomicModulus m) := ⟨(cyclotomicModulus_pos hm hodd).ne'⟩
  obtain ⟨ρ, hp, hu, hw⟩ := exists_fourClass_bit_weighted_root hm hodd hsq
  have hw₀ : (∑ i, ρ ^ i.val * (fourClassBit hsq hodd ((m + 1) / 2) i : ZMod (cyclotomicModulus m))) = 0 := by
    simpa only [zero_add] using hw 0
  obtain ⟨A, hA₀, hAlast, r, hr⟩ := exists_integer_cyclicFilter_of_root
    (by omega : 2 ≤ 4 * m) ρ hp hu (fourClassBit hsq hodd ((m + 1) / 2)) hw₀
  refine ⟨fun i => A (i.val : ZMod (4 * m)), by simpa using hA₀, r, fun u => ?_⟩
  have hbit (j : ZMod (4 * m)) : intBit (fourClassBool hsq hodd j) =
      fourClassBit hsq hodd ((m + 1) / 2) j := by
    rcases fourClassBit_binary hsq hodd ((m + 1) / 2) j with h | h <;>
      simp [fourClassBool, intBit, h]
  simp_rw [hbit]
  have heq : (∑ i : Fin (4 * m), (A (i.val : ZMod (4 * m)) : ZMod (cyclotomicModulus m)) *
      (fourClassBit hsq hodd ((m + 1) / 2) (u + i.val) : ZMod (cyclotomicModulus m))) = r := by
    calc
      _ = ∑ j : ZMod (4 * m), (A j : ZMod (cyclotomicModulus m)) *
          (fourClassBit hsq hodd ((m + 1) / 2) (u + j) : ZMod (cyclotomicModulus m)) := by
        apply Fintype.sum_equiv (ZMod.finEquiv (4 * m)).toEquiv
        intro i
        simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, finEquiv_natCast]
      _ = r := hr u
  have hminus : ((4 * m - 1 : ℕ) : ZMod (4 * m)) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * m), ZMod.natCast_self, Nat.cast_one, zero_sub]
  let f : ℕ → ZMod (cyclotomicModulus m) := fun i => (A (i : ZMod (4 * m)) : ZMod (cyclotomicModulus m)) *
    (fourClassBit hsq hodd ((m + 1) / 2) (u + i) : ZMod (cyclotomicModulus m))
  change (∑ i : Fin (4 * m), f i.val) = r at heq
  change (∑ i : Fin (4 * m - 1), f i.val) = r
  rw [Fin.sum_univ_eq_sum_range] at heq ⊢
  have hs := Finset.sum_range_succ (fun i : ℕ => (A (i : ZMod (4 * m)) : ZMod (cyclotomicModulus m)) *
    (fourClassBit hsq hodd ((m + 1) / 2) (u + i) : ZMod (cyclotomicModulus m))) (4 * m - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * m), hminus, hAlast, Int.cast_zero, zero_mul, add_zero] at hs
  exact hs.symm.trans heq

/-- Lemma 3.1 instantiated with the actual squarefree reference and filter. -/
theorem fourClass_prefixEdit_upper {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) (pref : List Bool) :
    (∀ j : Fin pref.length, prefixEdit (fourClassBool hsq hodd) pref j.val = pref[j.val]) ∧
      ∀ N, pref.length + (4 * m - 1) + 2 ≤ N →
        Module.finrank ℝ (windowSpace (prefixEdit (fourClassBool hsq hodd) pref)
          (pref.length + (4 * m - 1)) N) = pref.length + (4 * m - 1) + 1 ∧
        0 < delta (prefixEdit (fourClassBool hsq hodd) pref) (pref.length + (4 * m - 1)) N ∧
        delta (prefixEdit (fourClassBool hsq hodd) pref) (pref.length + (4 * m - 1)) N ≤
          ENNReal.ofReal (1 / (cyclotomicModulus m : ℝ)) := by
  obtain ⟨a, ha, hc⟩ := exists_fourClassBool_filter hm hodd hsq
  refine ⟨prefixEdit_prefix _ pref, fun N hN => ?_⟩
  have hi := fourClassBool_affineIndependent hm hodd hsq
  exact ⟨prefixEdit_finrank (by omega) _ hi pref hN, delta_pos _ hN,
    prefixEdit_delta_upper (by omega) _ hi pref hN (cyclotomicModulus_pos hm hodd) a ha hc⟩

/-- Arbitrary widths above the base period, arbitrary prefixes fitting the
padding, and one common word for all counts. No rank or filter data are assumed. -/
theorem exists_fourClass_upper {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m)
    (ℓ : ℕ) (pref : List Bool) (hfit : pref.length + (4 * m - 1) ≤ ℓ) :
    ∃ w : ℕ → Bool, (∀ j : Fin pref.length, w j.val = pref[j.val]) ∧
      ∀ N, ℓ + 2 ≤ N → Module.finrank ℝ (windowSpace w ℓ N) = ℓ + 1 ∧
        0 < delta w ℓ N ∧ delta w ℓ N ≤ ENNReal.ofReal (1 / (cyclotomicModulus m : ℝ)) := by
  let pad := pref ++ List.replicate (ℓ - (4 * m - 1) - pref.length) false
  have hlen : pad.length + (4 * m - 1) = ℓ := by simp only [pad, List.length_append, List.length_replicate]; omega
  obtain ⟨hp, hb⟩ := fourClass_prefixEdit_upper hm hodd hsq pad
  refine ⟨prefixEdit (fourClassBool hsq hodd) pad, ?_, ?_⟩
  · intro j
    rw [prefixEdit_prefix _ pad ⟨j.val, by simp [pad]; omega⟩]
    simp [pad, j.isLt]
  · intro N hN
    rw [← hlen] at hN ⊢
    exact hb N hN

/-- The resulting unconditional bound on the unrestricted extremum. -/
theorem extremalDistance_upper_of_squarefree {m ℓ N : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m)
    (hℓ : 4 * m - 1 ≤ ℓ) (hN : ℓ + 2 ≤ N) :
    extremalDistance ℓ N ≤ ENNReal.ofReal (1 / (cyclotomicModulus m : ℝ)) := by
  obtain ⟨w, _, hw⟩ := exists_fourClass_upper hm hodd hsq ℓ [] (by simpa using hℓ)
  exact (iInf_le (fun w => delta w ℓ N) w).trans (hw N hN).2.2

/-- The prime-family upper bound with exactly the manuscript's quotient. -/
theorem extremalDistance_upper_of_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {ℓ N : ℕ} (hℓ : 4 * p - 1 ≤ ℓ) (hN : ℓ + 2 ≤ N) :
    extremalDistance ℓ N ≤ ENNReal.ofReal (1 / (((p ^ (2 * p) - 1) / (p ^ 2 - 1) : ℕ) : ℝ)) := by
  rw [← cyclotomicModulus_prime_eq p hp]
  exact extremalDistance_upper_of_squarefree (Fact.out : p.Prime).one_lt
    ((Fact.out : p.Prime).odd_of_ne_two hp) (Fact.out : p.Prime).squarefree hℓ hN

end

end DleenMath.LatticeSkewness
