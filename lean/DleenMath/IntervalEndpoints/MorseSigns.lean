import DleenMath.IntervalEndpoints.Core

/-!
# Binary signs of generalized Morse words

This file proves the combinatorial periodicity criterion used in
`thm:gaps-morse-all-p`, directly from binary digits. It does not assume or
assert the missing exclusion of unbounded two-tile rational orbits.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- The sign product truncated to the first `K` binary positions. -/
def morseSignPrefix (c : ℕ → ℤ) (K n : ℕ) : ℤ :=
  ∏ k ∈ Finset.range K, if n.testBit k then c k else 1

/-- The generalized Morse sign in the manuscript. Positions above `n` cannot
contribute, so this definition is a finite product. -/
def morseSign (c : ℕ → ℤ) (n : ℕ) : ℤ := morseSignPrefix c (n + 1) n

/-- Truncation is stable once all nonzero binary digits have been included. -/
theorem morseSignPrefix_stable (c : ℕ → ℤ) (K L n : ℕ) (hKL : K ≤ L)
    (hn : n < 2 ^ K) : morseSignPrefix c L n = morseSignPrefix c K n := by
  unfold morseSignPrefix
  symm
  apply Finset.prod_subset (Finset.range_mono hKL)
  intro k _ hk
  have hKk : K ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  have hnk : n < 2 ^ k := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hKk)
  rw [Nat.testBit_eq_false_of_lt hnk]
  rfl

/-- Any truncation above the last binary digit computes the actual sign. -/
theorem morseSign_eq_prefix (c : ℕ → ℤ) (K n : ℕ) (hn : n < 2 ^ K) :
    morseSign c n = morseSignPrefix c K n := by
  unfold morseSign
  have hnn : n < 2 ^ (n + 1) := by
    have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega
  by_cases h : K ≤ n + 1
  · exact morseSignPrefix_stable c K (n + 1) n h hn
  · exact (morseSignPrefix_stable c (n + 1) K n (by omega) hnn).symm

/-- Every binary sign is a unit with square one. -/
theorem morseSign_sq (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1) (n : ℕ) :
    morseSign c n * morseSign c n = 1 := by
  unfold morseSign morseSignPrefix
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  split_ifs
  · rcases hc k with h | h <;> simp [h]
  · norm_num

/-- At a power of two the sign reads the corresponding input sign. -/
theorem morseSign_two_pow (c : ℕ → ℤ) (t : ℕ) : morseSign c (2 ^ t) = c t := by
  rw [morseSign_eq_prefix c (t + 1) (2 ^ t) (by
    rw [pow_succ]; have := Nat.two_pow_pos t; omega)]
  unfold morseSignPrefix
  rw [Finset.prod_eq_single t]
  · simp
  · intro k _ hkt
    simp [Nat.testBit_two_pow_of_ne (Ne.symm hkt)]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- Complementary binary words multiply to the product of all their input
signs. This avoids a valuation argument in the periodicity criterion. -/
theorem morseSign_complement (c : ℕ → ℤ)
    (t n : ℕ) (hn : n < 2 ^ t) :
    morseSign c (2 ^ t - (n + 1)) * morseSign c n = ∏ k ∈ Finset.range t, c k := by
  have hsub : 2 ^ t - (n + 1) < 2 ^ t := by omega
  rw [morseSign_eq_prefix c t _ hsub, morseSign_eq_prefix c t n hn]
  unfold morseSignPrefix
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hkt : k < t := Finset.mem_range.mp hk
  rw [Nat.testBit_two_pow_sub_succ hn k]
  simp only [hkt, decide_true, Bool.true_and]
  cases n.testBit k <;> simp

/-- Eventual plus signs make the generalized Morse sign word periodic with
the explicit dyadic period `2^K`. -/
theorem morseSign_periodic_of_eventually_plus (c : ℕ → ℤ) (K : ℕ)
    (hc : ∀ k ≥ K, c k = 1) : Function.Periodic (morseSign c) (2 ^ K) := by
  have htruncate (n : ℕ) : morseSign c n = morseSignPrefix c K n := by
    unfold morseSign
    by_cases hKn : K ≤ n + 1
    · unfold morseSignPrefix
      symm
      apply Finset.prod_subset (Finset.range_mono hKn)
      intro k _ hk
      have hkK : K ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
      simp [hc k hkK]
    · exact (morseSignPrefix_stable c (n + 1) K n (by omega)
        (by have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self; omega)).symm
  intro n
  rw [htruncate, htruncate]
  unfold morseSignPrefix
  apply Finset.prod_congr rfl
  intro k hk
  rw [Nat.add_comm n, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk)]

/-- The eventual-periodicity implication in `thm:gaps-morse-all-p`.
It requires no restriction on the eventual period and no external theorem. -/
theorem morseSign_eventually_plus_of_eventually_periodic (c : ℕ → ℤ)
    (hc : ∀ k, c k = 1 ∨ c k = -1) (N d : ℕ) (hd : 0 < d)
    (hper : ∀ n ≥ N, morseSign c (n + d) = morseSign c n) :
    ∃ K, ∀ k ≥ K, c k = 1 := by
  let T := N + d + 1
  have hlarge (t : ℕ) (ht : T ≤ t) : d ≤ 2 ^ t ∧ N ≤ 2 ^ t - d := by
    have hpow : t < 2 ^ t := Nat.lt_two_pow_self
    dsimp [T] at ht
    omega
  have hprefix (t : ℕ) (ht : T ≤ t) :
      c t * morseSign c (d - 1) = ∏ k ∈ Finset.range t, c k := by
    obtain ⟨hdt, hNt⟩ := hlarge t ht
    have heq := hper (2 ^ t - d) hNt
    rw [Nat.sub_add_cancel hdt, morseSign_two_pow] at heq
    have hcomp := morseSign_complement c t (d - 1) (by omega)
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub, ← heq] at hcomp
    exact hcomp
  refine ⟨T + 1, ?_⟩
  intro k hk
  have ht : T ≤ k - 1 := by omega
  have h1 := hprefix (k - 1) ht
  have h2 := hprefix k (by omega)
  have hsucc : k = (k - 1) + 1 := by omega
  rw [hsucc, Finset.prod_range_succ] at h2
  rw [← h1] at h2
  have hsq : c (k - 1) * c (k - 1) = 1 := by
    rcases hc (k - 1) with h | h <;> simp [h]
  have hsign := morseSign_sq c hc (d - 1)
  have hnonzero : morseSign c (d - 1) ≠ 0 := by intro hz; simp [hz] at hsign
  have hmul : (c k - 1) * morseSign c (d - 1) = 0 := by
    have hcomm : (c (k - 1) * morseSign c (d - 1)) * c (k - 1) =
        morseSign c (d - 1) := by linear_combination morseSign c (d - 1) * hsq
    rw [hcomm] at h2
    rw [← hsucc] at h2
    linear_combination h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hnonzero)

/-- Exact combinatorial dichotomy for generalized Morse signs. -/
theorem morseSign_eventually_periodic_iff (c : ℕ → ℤ)
    (hc : ∀ k, c k = 1 ∨ c k = -1) :
    (∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, morseSign c (n + d) = morseSign c n) ↔
      ∃ K, ∀ k ≥ K, c k = 1 := by
  constructor
  · rintro ⟨N, d, hd, hper⟩
    exact morseSign_eventually_plus_of_eventually_periodic c hc N d hd hper
  · rintro ⟨K, hK⟩
    exact ⟨0, 2 ^ K, by positivity, fun n _ =>
      morseSign_periodic_of_eventually_plus c K hK n⟩

/-- Binary block factorization, with the tail input signs shifted by the
scale. This is the exact alignment identity in `thm:gaps-morse-all-p`. -/
theorem morseSign_block_factorization (c : ℕ → ℤ) (k j u : ℕ) (hu : u < 2 ^ k) :
    morseSign c (2 ^ k * j + u) =
      morseSign c u * morseSign (fun h => c (k + h)) j := by
  have hj : j < 2 ^ (j + 1) := by
    have : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    omega
  have hbound : 2 ^ k * j + u < 2 ^ (k + (j + 1)) := by
    rw [pow_add]
    have hpow : 0 < 2 ^ k := by positivity
    nlinarith
  rw [morseSign_eq_prefix c (k + (j + 1)) _ hbound,
    morseSign_eq_prefix c k u hu]
  unfold morseSign morseSignPrefix
  rw [Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro h hh
    rw [Nat.testBit_two_pow_mul_add j hu h]
    simp [Finset.mem_range.mp hh]
  · apply Finset.prod_congr rfl
    intro h _
    rw [Nat.testBit_two_pow_mul_add j hu (k + h)]
    simp [show ¬ k + h < k by omega]

/-- The empty binary expansion has sign one. -/
@[simp] theorem morseSign_zero (c : ℕ → ℤ) : morseSign c 0 = 1 := by
  simp [morseSign, morseSignPrefix]

/-- The parity word in calendar time associated to the paired gap word.
Each pair has odd digits at offsets zero and its selected first gap. -/
def morseParity (c : ℕ → ℤ) (g₀ g₁ n : ℕ) : ℤ :=
  if n % (g₀ + g₁) = 0 ∨ n % (g₀ + g₁) =
      (if morseSign c (n / (g₀ + g₁)) = 1 then g₀ else g₁) then 1 else 0

/-- Every calendar digit is binary. -/
theorem morseParity_binary (c : ℕ → ℤ) (g₀ g₁ n : ℕ) :
    morseParity c g₀ g₁ n = 0 ∨ morseParity c g₀ g₁ n = 1 := by
  unfold morseParity
  split_ifs <;> simp

/-- The prescribed word starts at an odd time. -/
@[simp] theorem morseParity_zero (c : ℕ → ℤ) (g₀ g₁ : ℕ) :
    morseParity c g₀ g₁ 0 = 1 := by simp [morseParity]

/-- Distinct positive gaps force a zero digit in the first pair. -/
theorem morseParity_contains_zero (c : ℕ → ℤ) (g₀ g₁ : ℕ)
    (h₀ : 0 < g₀) (h₁ : 0 < g₁) (hne : g₀ ≠ g₁) :
    ∃ n < g₀ + g₁, morseParity c g₀ g₁ n = 0 := by
  have hs : 3 ≤ g₀ + g₁ := by omega
  by_cases hg : g₀ = 1
  · refine ⟨2, by omega, ?_⟩
    unfold morseParity
    rw [Nat.mod_eq_of_lt (by omega : 2 < g₀ + g₁),
      Nat.div_eq_of_lt (by omega : 2 < g₀ + g₁), morseSign_zero]
    simp [hg]
  · refine ⟨1, by omega, ?_⟩
    unfold morseParity
    rw [Nat.mod_eq_of_lt (by omega : 1 < g₀ + g₁),
      Nat.div_eq_of_lt (by omega : 1 < g₀ + g₁), morseSign_zero]
    simp [Ne.symm hg]

/-- A period of the sign sequence gives the correctly aligned calendar
period: the number of pairs is multiplied by the pair length. -/
theorem morseParity_periodic (c : ℕ → ℤ) (g₀ g₁ d : ℕ)
    (hs : 0 < g₀ + g₁) (hper : Function.Periodic (morseSign c) d) :
    Function.Periodic (morseParity c g₀ g₁) ((g₀ + g₁) * d) := by
  intro n
  unfold morseParity
  have hdiv : (n + (g₀ + g₁) * d) / (g₀ + g₁) = n / (g₀ + g₁) + d := by
    rw [Nat.add_mul_div_left _ _ hs]
  have hmod : (n + (g₀ + g₁) * d) % (g₀ + g₁) = n % (g₀ + g₁) := by
    simp
  rw [hmod, hdiv, hper]

/-- Eventual plus signs yield periodicity of the actual parity word,
including its pair-boundary alignment. -/
theorem morseParity_periodic_of_eventually_plus (c : ℕ → ℤ) (g₀ g₁ K : ℕ)
    (hs : 0 < g₀ + g₁) (hc : ∀ k ≥ K, c k = 1) :
    Function.Periodic (morseParity c g₀ g₁) ((g₀ + g₁) * 2 ^ K) :=
  morseParity_periodic c g₀ g₁ (2 ^ K) hs
    (morseSign_periodic_of_eventually_plus c K hc)

end DleenMath.IntervalEndpoints
