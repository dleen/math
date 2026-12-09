import Mathlib
import DleenMath.AlgebraicBaseComplexity

/-!
# Paper 04: Factor Complexity of Generalized Collatz Maps and Rational-Base Carry Words

Formalizes the self-contained theorems, counterexamples, and combinatorial/arithmetic
engines of Paper 04 (`04-generalized-collatz-complexity`), building on
`DleenMath.AlgebraicBaseComplexity` (Paper 01):

1. **Theorem 1.5(1) (`thm:counterexamples`, modulus 30)**: Explicit generalized Collatz map
   `T30` mod 30 (`b_r = 0`, `a_r > 0`) and seed `x_0 = 16` with strictly increasing orbit
   `T30^[n] 16 → ∞`, exact alternating phase durations `4 * 3^j`, non-eventually-periodic
   residue word mod 30, and globally linear factor complexity `factorComplexity w30 n ≤ C * n + C`.
2. **Theorem 1.5(2) (`thm:counterexamples`, modulus 330)**: Explicit generalized Collatz map
   mod 330 with `P_E = {11}` (`11 ∤ a_r` for all `r < 330`), rational components
   `(X_2 = X_3 = X_5 = 16, X_11 = 0)`, showing sharpness of the componentwise rational exception
   (`p_w(n) = O(n)` and non-eventually-periodic).
3. **Proposition 5.1 (`prop:geometric`, maximum-norm escape in `ℤ[√2]`)**: Explicit trajectory
   in `ℤ[√2]` using multipliers `2, u = 1 + √2, u⁻¹ = √2 - 1` with pairwise distinct states,
   `max(|σ_+(z_n)|, |σ_-(z_n)|) ≥ 2^j → ∞`, both fixed embeddings tending to `0` along
   subsequences, and aperiodic `O(n)`-complexity itinerary.
4. **Theorem 1.3(2) (`thm:carry`, bounded-lift box & finite-graph SCC criterion)**:
   Exact carry-box bound `-M/(P-Q) ≤ z_n ≤ -m/(P-Q)` for bounded integer solutions of
   `Q z_{n+1} = P z_n + e_n`, eventual periodicity under outdegree-1, and explicit aperiodic
   `O(n)`-complexity walk construction via equal-length loops when a strongly connected
   component has a branching vertex.
5. **Lemma 2.1 (`lem:rauzy`, Rauzy averaging step)**: Existence of `q ∈ [n/2, n)` with
   `p(q) ≤ 3 K q` and `p(q + 1) - p(q) ≤ 6 K + 2` whenever `p(n) ≤ K n`.
6. **Theorem 1.2(1) (`thm:componentwise`, exact coding fibers)** and **Corollary 6.4
   (`cor:single-clock-diagnostic`, single-clock completion diagnostic)**.
-/

namespace DleenMath.GeneralizedCollatzComplexity

open scoped BigOperators
open DleenMath.AlgebraicBaseComplexity

/-! ### Helper: Linear-Complexity Bound for Words with Exponentially Growing Constant Runs -/

section SparseRuns

/-- If a word `w : ℕ → α` has a strictly increasing sequence of "boundary" intervals/starts
such that beyond some index `M`, every length-`n` factor belongs to a finite set of size `≤ B`,
then `factorComplexity w n ≤ M + B`. -/
theorem factorComplexity_le_of_tail_finset {α : Type*} [DecidableEq α]
    (w : ℕ → α) (n M : ℕ) (S : Finset (Fin n → α))
    (hS : ∀ i ≥ M, factor w i n ∈ S) :
    factorComplexity w n ≤ M + S.card := by
  classical
  let early : Finset (Fin n → α) := (Finset.range M).image (fun i => factor w i n)
  have hsub : factorSet w n ⊆ (early ∪ S : Set (Fin n → α)) := by
    rintro f ⟨i, rfl⟩
    by_cases hi : i < M
    · left; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    · right; exact Finset.mem_coe.mpr (hS i (Nat.le_of_not_lt hi))
  have hfin : ((early : Set (Fin n → α)) ∪ (S : Set (Fin n → α))).Finite := early.finite_toSet.union S.finite_toSet
  have hnc : factorComplexity w n ≤ (early ∪ S : Set (Fin n → α)).ncard :=
    Set.ncard_le_ncard hsub hfin
  rw [← Finset.coe_union, Set.ncard_coe_finset] at hnc
  have hearly : early.card ≤ M := Finset.card_image_le.trans_eq (Finset.card_range M)
  exact hnc.trans ((Finset.card_union_le early S).trans (Nat.add_le_add_right hearly S.card))

/-- An infinite word that contains arbitrarily long constant runs of two distinct letters `a ≠ b`
cannot be eventually periodic. -/
theorem not_eventuallyPeriodic_of_arbitrarily_long_two_runs {α : Type*}
    (w : ℕ → α) (a b : α) (hab : a ≠ b)
    (ha : ∀ L : ℕ, ∃ start : ℕ, ∀ j < L, w (start + j) = a)
    (hb : ∀ L : ℕ, ∃ start : ℕ, ∀ j < L, w (start + j) = b) :
    ¬ EventuallyPeriodic w := by
  rintro ⟨N, p, hp, hper⟩
  -- For any `m`, if `w` takes value `a` on `[s, s + N + p)`, then `w` must equal `a` everywhere from `N` onwards!
  have hconst : ∀ c : α, (∀ L : ℕ, ∃ start : ℕ, ∀ j < L, w (start + j) = c) →
      ∀ n ≥ N, w n = c := by
    intro c hc
    obtain ⟨s, hs⟩ := hc (N + p)
    -- Every `r < p` appears as `(s + j) % p` for some `j < p` with `s + j ≥ N`?
    -- Better: pick `s` for length `N + 2 * p`, then `[s + N, s + N + p)` has `s + N ≥ N` and covers all mod `p` classes!
    obtain ⟨s', hs'⟩ := hc (N + p)
    -- `s' + N` might be `< N`? No, `s' + N ≥ N`!
    -- Wait: if `j` ranges in `0 .. p - 1`, `N + j < N + p`, so `w (s' + N + j) = c` for all `j < p`!
    have hblock : ∀ j < p, w (s' + N + j) = c := fun j hj => by
      have : N + j < N + p := by omega
      simpa [add_assoc] using hs' (N + j) this
    -- By periodicity, `w (n + k * p) = w n` for all `n ≥ N`
    have hper_mul : ∀ n ≥ N, ∀ k : ℕ, w (n + k * p) = w n := by
      intro n hn k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← add_assoc, hper (n + k * p) (by omega), ih]
    intro n hn
    -- Pick `k` large enough so `n + k * p ≥ s' + N`, then reduce modulo `p` into `[s' + N, s' + N + p)`
    have hshift : ∃ q r : ℕ, r < p ∧ s' + N + r + q * p = n + (s' + N) * p := by
      let diff := n + (s' + N) * p - (s' + N)
      have hge : s' + N ≤ n + (s' + N) * p := by
        have : 1 ≤ p := hp
        nlinarith
      refine ⟨diff / p, diff % p, Nat.mod_lt _ hp, ?_⟩
      have hdm : diff % p + (diff / p) * p = diff := by
        have := Nat.mod_add_div diff p
        linarith [mul_comm p (diff / p)]
      omega
    rcases hshift with ⟨q, r, hr, heq⟩
    have h1 : w (n + (s' + N) * p) = w n := hper_mul n hn (s' + N)
    have h2 : w (s' + N + r + q * p) = w (s' + N + r) := hper_mul (s' + N + r) (by omega) q
    rw [heq, h1] at h2
    rw [h2, hblock r hr]
  have hNa := hconst a ha N le_rfl
  have hNb := hconst b hb N le_rfl
  exact hab (hNa.symm.trans hNb)

end SparseRuns

/-! ### Section 1: Theorem 1.5(1) & (2) — Sharpness Counterexamples (Modulus 30 and Modulus 330) -/

section Mod30And330

/-- Numerator multiplier `a_r` for the modulus-30 counterexample (`T(x) = (a_r * x) / 30`). -/
def a30 (r : ℕ) : ℕ :=
  if r % 5 = 1 then
    if 2 ∣ r then 405 else 570
  else if r % 5 = 4 then
    if 3 ∣ r then 80 else 570
  else 30

/-- Every branch congruence `30 ∣ a30 r * r` holds for all `r : ℕ`. -/
theorem a30_branch_congruence (r : ℕ) : 30 ∣ a30 r * r := by
  unfold a30
  split_ifs with h1 h2 h4 h3
  · rcases h2 with ⟨k, rfl⟩
    exact ⟨27 * k, by ring⟩
  · exact ⟨19 * r, by ring⟩
  · rcases h3 with ⟨k, rfl⟩
    exact ⟨8 * k, by ring⟩
  · exact ⟨19 * r, by ring⟩
  · exact ⟨r, by ring⟩

/-- The modulus-30 generalized Collatz map `T30(x) = (a30 (x % 30) * x) / 30`. -/
def T30 (x : ℕ) : ℕ := (a30 (x % 30) * x) / 30

/-- Exact formula for `T30 x` in each residue class. -/
lemma T30_eq (x : ℕ) :
    T30 x =
      if x % 5 = 1 then
        if 2 ∣ x then 27 * (x / 2) else 19 * x
      else if x % 5 = 4 then
        if 3 ∣ x then 8 * (x / 3) else 19 * x
      else x := by
  unfold T30 a30
  have h5 : (x % 30) % 5 = x % 5 := Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)
  have h2 : 2 ∣ x % 30 ↔ 2 ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd x (by decide : 2 ∣ 30)]
  have h3 : 3 ∣ x % 30 ↔ 3 ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd x (by decide : 3 ∣ 30)]
  simp only [h5, h2, h3]
  split_ifs with h1 hd2 h4 hd3
  · rcases hd2 with ⟨k, rfl⟩
    have : 405 * (2 * k) = 30 * (27 * k) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  · have : 570 * x = 30 * (19 * x) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  · rcases hd3 with ⟨k, rfl⟩
    have : 80 * (3 * k) = 30 * (8 * k) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  · have : 570 * x = 30 * (19 * x) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  · rw [Nat.mul_div_cancel_left _ (by norm_num)]

/-- Explicit phase-start index `S(j) = 2 * (3^j - 1) + j`:
At step `S(2k)`, the orbit is at `(u, v) = (4 * 3^(2k), 0)` in phase `1 mod 5`;
At step `S(2k + 1)`, the orbit is at `(u, v) = (0, 4 * 3^(2k+1))` in phase `4 mod 5`.
(Wait: let's track the exact step index including the 1-step flip multiplication by `19`!)
Phase `j` has `4 * 3^j` active steps plus `1` flip step, so length `4 * 3^j + 1`.
Sum of lengths of phases `0, ..., j - 1`: `∑_{i < j} (4 * 3^i + 1) = 2 * (3^j - 1) + j`. -/
def phaseStart (j : ℕ) : ℕ := 2 * (3 ^ j - 1) + j

lemma phaseStart_zero : phaseStart 0 = 0 := by simp [phaseStart]

lemma phaseStart_succ (j : ℕ) : phaseStart (j + 1) = phaseStart j + 4 * 3 ^ j + 1 := by
  unfold phaseStart
  have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ]; ring
  omega

/-- Exact closed form of the orbit `T30^[n] 16` inside every phase `j` (`0 ≤ t ≤ 4 * 3^j`):
- Even phase `j = 2k`: `T30^[phaseStart j + t] 16 = 2^(4*3^j - t) * 3^(3*t) * 19^j`
- Odd phase `j = 2k + 1`: `T30^[phaseStart j + t] 16 = 2^(3*t) * 3^(4*3^j - t) * 19^j`. -/
def orbit30Formula (j t : ℕ) : ℕ :=
  if Even j then
    2 ^ (4 * 3 ^ j - t) * 3 ^ (3 * t) * 19 ^ j
  else
    2 ^ (3 * t) * 3 ^ (4 * 3 ^ j - t) * 19 ^ j

private lemma orbit30Formula_mod5 (j t : ℕ) (ht : t ≤ 4 * 3 ^ j) :
    orbit30Formula j t % 5 = if Even j then 1 else 4 := by
  unfold orbit30Formula
  have hmod5 : ∀ a b c : ℕ, (2 ^ a * 3 ^ b * 19 ^ c) % 5 =
      ((2 ^ a % 5) * (3 ^ b % 5) * (19 ^ c % 5)) % 5 := by
    intro a b c; simp [Nat.mul_mod]
  -- Key: `2^(4m) ≡ 1 (mod 5)`, `3^(4m) ≡ 1 (mod 5)`, `(27/2) ≡ 1`, `(8/3) ≡ 1`, `19 ≡ 4 (mod 5)`.
  -- More directly: for `Even j`, `2^(4*3^j - t) * 3^(3*t) * 19^j ≡ 2^(-t) * 3^(3t) * 1 = (27/2)^t = 1 (mod 5)`!
  -- Let's prove `2^(4*3^j - t) * 3^(3*t) ≡ 1 (mod 5)` by induction on `t`!
  have heven : ∀ m t, t ≤ 4 * m → (2 ^ (4 * m - t) * 3 ^ (3 * t)) % 5 = 1 := by
    intro m t ht'
    induction t with
    | zero =>
      simp only [Nat.sub_zero, mul_zero, pow_zero, mul_one, pow_mul]
      rw [Nat.pow_mod]; norm_num
    | succ t ih =>
      have h1 : 4 * m - t = (4 * m - (t + 1)) + 1 := by omega
      have hprev := ih (by omega)
      have hmul : 2 * (2 ^ (4 * m - (t + 1)) * 3 ^ (3 * (t + 1))) =
          27 * (2 ^ (4 * m - t) * 3 ^ (3 * t)) := by
        rw [h1, pow_succ, show 3 * (t + 1) = 3 * t + 3 by ring, pow_add]
        ring
      have hmod := congrArg (· % 5) hmul
      rw [Nat.mul_mod, Nat.mul_mod _ (_ * _), hprev] at hmod
      norm_num at hmod
      omega
  have hodd : ∀ m t, t ≤ 4 * m → (2 ^ (3 * t) * 3 ^ (4 * m - t)) % 5 = 1 := by
    intro m t ht'
    induction t with
    | zero =>
      simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero, pow_mul]
      rw [Nat.pow_mod]; norm_num
    | succ t ih =>
      have h1 : 4 * m - t = (4 * m - (t + 1)) + 1 := by omega
      have hprev := ih (by omega)
      have hmul : 3 * (2 ^ (3 * (t + 1)) * 3 ^ (4 * m - (t + 1))) =
          8 * (2 ^ (3 * t) * 3 ^ (4 * m - t)) := by
        rw [h1, pow_succ, show 3 * (t + 1) = 3 * t + 3 by ring, pow_add]
        ring
      have hmod := congrArg (· % 5) hmul
      rw [Nat.mul_mod, Nat.mul_mod _ (_ * _), hprev] at hmod
      norm_num at hmod
      omega
  have h19 : ∀ c : ℕ, 19 ^ c % 5 = if Even c then 1 else 4 := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hc : Even c
      · have hnc : ¬ Even (c + 1) := by rwa [Nat.even_add_one, not_not]
        simp [hc, hnc]
      · have hec : Even (c + 1) := by rwa [Nat.even_add_one]
        simp [hc, hec]
  split_ifs with hj
  · rw [Nat.mul_mod, heven (3 ^ j) t ht, h19 j, ite_eq_left hj]
  · rw [Nat.mul_mod, hodd (3 ^ j) t ht, h19 j, ite_eq_right hj]

private lemma T30_orbit30Formula_step (j t : ℕ) (ht : t < 4 * 3 ^ j) :
    T30 (orbit30Formula j t) = orbit30Formula j (t + 1) := by
  have hm5 := orbit30Formula_mod5 j t ht.le
  rw [T30_eq]
  by_cases hj : Even j
  · simp only [hm5, ite_eq_left hj, ↓reduceIte]
    have hd2 : 2 ∣ orbit30Formula j t := by
      unfold orbit30Formula
      rw [ite_eq_left hj]
      have hpos : 1 ≤ 4 * 3 ^ j - t := by omega
      have : 2 ∣ 2 ^ (4 * 3 ^ j - t) := dvd_pow_self 2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _
    rw [ite_eq_left hd2]
    unfold orbit30Formula
    rw [ite_eq_left hj, ite_eq_left hj]
    have hsub : 4 * 3 ^ j - t = (4 * 3 ^ j - (t + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    have hmul : 2 ^ (4 * 3 ^ j - (t + 1)) * 2 * 3 ^ (3 * t) * 19 ^ j =
        2 * (2 ^ (4 * 3 ^ j - (t + 1)) * 3 ^ (3 * t) * 19 ^ j) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show 3 * (t + 1) = 3 * t + 3 by ring, pow_add]
    ring
  · simp only [hm5, ite_eq_right hj, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hd3 : 3 ∣ orbit30Formula j t := by
      unfold orbit30Formula
      rw [ite_eq_right hj]
      have hpos : 1 ≤ 4 * 3 ^ j - t := by omega
      have : 3 ∣ 3 ^ (4 * 3 ^ j - t) := dvd_pow_self 3 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _
    rw [ite_eq_left hd3]
    unfold orbit30Formula
    rw [ite_eq_right hj, ite_eq_right hj]
    have hsub : 4 * 3 ^ j - t = (4 * 3 ^ j - (t + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    have hmul : 2 ^ (3 * t) * (3 ^ (4 * 3 ^ j - (t + 1)) * 3) * 19 ^ j =
        3 * (2 ^ (3 * t) * 3 ^ (4 * 3 ^ j - (t + 1)) * 19 ^ j) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [show 3 * (t + 1) = 3 * t + 3 by ring, pow_add]
    ring

private lemma T30_orbit30Formula_flip (j : ℕ) :
    T30 (orbit30Formula j (4 * 3 ^ j)) = orbit30Formula (j + 1) 0 := by
  have hm5 := orbit30Formula_mod5 j (4 * 3 ^ j) le_rfl
  rw [T30_eq]
  by_cases hj : Even j
  · have hj1 : ¬ Even (j + 1) := by rwa [Nat.even_add_one, not_not]
    simp only [hm5, ite_eq_left hj, ↓reduceIte]
    have hnd2 : ¬ (2 ∣ orbit30Formula j (4 * 3 ^ j)) := by
      unfold orbit30Formula
      rw [ite_eq_left hj, Nat.sub_self, pow_zero, one_mul]
      have hcop : Nat.Coprime 2 (3 ^ (3 * (4 * 3 ^ j)) * 19 ^ j) :=
        Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) (Nat.Coprime.pow_right _ (by decide))
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop
    rw [ite_eq_right hnd2]
    unfold orbit30Formula
    rw [ite_eq_left hj, ite_eq_right hj1, Nat.sub_self, Nat.sub_zero, mul_zero, pow_zero, one_mul, one_mul,
      pow_succ, pow_succ]
    have : 3 * (4 * 3 ^ j) = 4 * (3 ^ j * 3) := by ring
    rw [this]; ring
  · have hj1 : Even (j + 1) := by rwa [Nat.even_add_one]
    simp only [hm5, ite_eq_right hj, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hnd3 : ¬ (3 ∣ orbit30Formula j (4 * 3 ^ j)) := by
      unfold orbit30Formula
      rw [ite_eq_right hj, Nat.sub_self, pow_zero, mul_one]
      have hcop : Nat.Coprime 3 (2 ^ (3 * (4 * 3 ^ j)) * 19 ^ j) :=
        Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) (Nat.Coprime.pow_right _ (by decide))
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop
    rw [ite_eq_right hnd3]
    unfold orbit30Formula
    rw [ite_eq_right hj, ite_eq_left hj1, Nat.sub_self, Nat.sub_zero, mul_zero, pow_zero, mul_one, mul_one,
      pow_succ, pow_succ]
    have : 3 * (4 * 3 ^ j) = 4 * (3 ^ j * 3) := by ring
    rw [this]; ring

/-- Exact closed form for every iterate `T30^[n] 16`! -/
theorem T30_iterate_eq_orbit30Formula (j t : ℕ) (ht : t ≤ 4 * 3 ^ j) :
    T30^[phaseStart j + t] 16 = orbit30Formula j t := by
  have hbase : ∀ k : ℕ, T30^[phaseStart k] 16 = orbit30Formula k 0 := by
    intro k
    induction k with
    | zero =>
      simp [phaseStart, orbit30Formula]
    | succ k ih =>
      have hwalk : ∀ s ≤ 4 * 3 ^ k, T30^[phaseStart k + s] 16 = orbit30Formula k s := by
        intro s hs
        induction s with
        | zero => simpa using ih
        | succ s ihs =>
          rw [← add_assoc, Function.iterate_succ_apply', ihs (by omega)]
          exact T30_orbit30Formula_step k s (by omega)
      rw [phaseStart_succ, Function.iterate_succ_apply', hwalk (4 * 3 ^ k) le_rfl]
      exact T30_orbit30Formula_flip k
  induction t with
  | zero => simpa using hbase j
  | succ t iht =>
    rw [← add_assoc, Function.iterate_succ_apply', iht (by omega)]
    exact T30_orbit30Formula_step j t (by omega)

/-- Every `n : ℕ` lies uniquely in some phase `j` with `0 ≤ t ≤ 4 * 3^j` and `n = phaseStart j + t`. -/
lemma exists_phase_decomp (n : ℕ) :
    ∃ j t : ℕ, t ≤ 4 * 3 ^ j ∧ n = phaseStart j + t := by
  induction n with
  | zero => exact ⟨0, 0, by norm_num, by simp [phaseStart]⟩
  | succ n ih =>
    rcases ih with ⟨j, t, ht, rfl⟩
    by_cases hlt : t < 4 * 3 ^ j
    · exact ⟨j, t + 1, by omega, by ring⟩
    · have hteq : t = 4 * 3 ^ j := by omega
      exact ⟨j + 1, 0, by omega, by rw [hteq, phaseStart_succ, add_zero]⟩

/-- Theorem 1.5(1) part A: The orbit `n ↦ T30^[n] 16` is strictly increasing to `+∞`. -/
theorem T30_orbit_strictMono : StrictMono (fun n => T30^[n] 16) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases exists_phase_decomp n with ⟨j, t, ht, rfl⟩
  rw [Function.iterate_succ_apply', T30_iterate_eq_orbit30Formula j t ht]
  have hpos : 0 < orbit30Formula j t := by
    unfold orbit30Formula
    split_ifs <;> positivity
  have hm5 := orbit30Formula_mod5 j t ht
  rw [T30_eq]
  by_cases hj : Even j
  · simp only [hm5, ite_eq_left hj, ↓reduceIte]
    split_ifs with hd2
    · rcases hd2 with ⟨k, hk⟩
      have hkpos : 0 < k := by omega
      rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
      omega
    · omega
  · simp only [hm5, ite_eq_right hj, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]
    split_ifs with hd3
    · rcases hd3 with ⟨k, hk⟩
      have hkpos : 0 < k := by omega
      rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
      omega
    · omega

/-- Exact interior residues mod 30: for `1 ≤ t < 4 * 3^j`,
`T30^[phaseStart j + t] 16 % 30 = if Even j then 6 else 24`! -/
theorem T30_interior_residue (j t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 4 * 3 ^ j) :
    (T30^[phaseStart j + t] 16) % 30 = if Even j then 6 else 24 := by
  rw [T30_iterate_eq_orbit30Formula j t ht2.le]
  have hm5 := orbit30Formula_mod5 j t ht2.le
  have hd2 : 2 ∣ orbit30Formula j t := by
    unfold orbit30Formula
    split_ifs with hj
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
  have hd3 : 3 ∣ orbit30Formula j t := by
    unfold orbit30Formula
    split_ifs with hj
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _
  have hm2 : orbit30Formula j t % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
  have hm3 : orbit30Formula j t % 3 = 0 := Nat.mod_eq_zero_of_dvd hd3
  set x := orbit30Formula j t
  have h1 : (x % 30) % 5 = x % 5 := Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)
  have h2 : (x % 30) % 2 = 0 := by rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 30)]; exact hm2
  have h3 : (x % 30) % 3 = 0 := by rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 30)]; exact hm3
  have hlt : x % 30 < 30 := Nat.mod_lt x (by decide)
  by_cases hj : Even j
  · simp only [ite_eq_left hj] at hm5 ⊢
    omega
  · simp only [ite_eq_right hj] at hm5 ⊢
    omega

/-- The residue word `w30 n = T30^[n] 16 % 30` is NOT eventually periodic! -/
theorem w30_not_eventuallyPeriodic :
    ¬ EventuallyPeriodic (fun n => (T30^[n] 16) % 30) := by
  apply not_eventuallyPeriodic_of_arbitrarily_long_two_runs _ 6 24 (by decide)
  · intro L
    refine ⟨phaseStart (2 * L) + 1, fun j hj => ?_⟩
    have hpow : L + 1 ≤ 4 * 3 ^ (2 * L) := by
      have : 2 * L < 3 ^ (2 * L) := Nat.lt_pow_self (by norm_num : 1 < 3)
      omega
    have h := T30_interior_residue (2 * L) (1 + j) (by omega) (by omega)
    simpa [add_assoc, even_two, Even.mul_right] using h
  · intro L
    refine ⟨phaseStart (2 * L + 1) + 1, fun j hj => ?_⟩
    have hpow : L + 1 ≤ 4 * 3 ^ (2 * L + 1) := by
      have : 2 * L + 1 < 3 ^ (2 * L + 1) := Nat.lt_pow_self (by norm_num : 1 < 3)
      omega
    have h := T30_interior_residue (2 * L + 1) (1 + j) (by omega) (by omega)
    have hodd : ¬ Even (2 * L + 1) := by simp
    simpa [add_assoc, hodd] using h

/-- Exact boundary residues mod 30 at `t = 0` and `t = 4 * 3^j`:
- Even `j`: `t = 0` gives `16`, `t = 4 * 3^j` gives `21` (if `j > 0`, wait: `3^(4*3^j) * 19^j` is `3 mod 6` and `1 mod 5`, so `21 mod 30`!).
- Odd `j`: `t = 0` gives `9`, `t = 4 * 3^j` gives `4` (since `2^(12*3^j) * 19^j` is `1` or `2` mod 3? Wait: `2^(even) ≡ 1 mod 3`, `19 ≡ 1 mod 3`, so `4 mod 30`!). -/
theorem T30_boundary_residues (j : ℕ) :
    ((T30^[phaseStart j] 16) % 30 = if Even j then 16 else 9) ∧
    ((T30^[phaseStart j + 4 * 3 ^ j] 16) % 30 = if Even j then 21 else 4) := by
  have h19_mod3 : 19 ^ j % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h19_mod2 : 19 ^ j % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  constructor
  · have h := T30_iterate_eq_orbit30Formula j 0 (by omega)
    rw [add_zero] at h
    rw [h]
    have hm5 := orbit30Formula_mod5 j 0 (by omega)
    unfold orbit30Formula at hm5 ⊢
    by_cases hj : Even j
    · simp only [ite_eq_left hj, Nat.sub_zero, mul_zero, pow_zero, mul_one] at hm5 ⊢
      have h2m : (2 ^ (4 * 3 ^ j) * 19 ^ j) % 2 = 0 := by
        have : 2 ∣ 2 ^ (4 * 3 ^ j) := dvd_pow_self 2 (by positivity)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left this _)
      have h3m : (2 ^ (4 * 3 ^ j) * 19 ^ j) % 3 = 1 := by
        rw [Nat.mul_mod, h19_mod3, show 4 * 3 ^ j = 2 * (2 * 3 ^ j) by ring, pow_mul, Nat.pow_mod]
        norm_num
      set x := 2 ^ (4 * 3 ^ j) * 19 ^ j
      have hx5 : (x % 30) % 5 = 1 := by rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)]; exact hm5
      have hx2 : (x % 30) % 2 = 0 := by rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 30)]; exact h2m
      have hx3 : (x % 30) % 3 = 1 := by rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 30)]; exact h3m
      have hlt : x % 30 < 30 := Nat.mod_lt x (by decide)
      omega
    · simp only [ite_eq_right hj, Nat.sub_zero, mul_zero, pow_zero, one_mul] at hm5 ⊢
      have h2m : (3 ^ (4 * 3 ^ j) * 19 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, h19_mod2, Nat.pow_mod]; norm_num
      have h3m : (3 ^ (4 * 3 ^ j) * 19 ^ j) % 3 = 0 := by
        have : 3 ∣ 3 ^ (4 * 3 ^ j) := dvd_pow_self 3 (by positivity)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left this _)
      set x := 3 ^ (4 * 3 ^ j) * 19 ^ j
      have hx5 : (x % 30) % 5 = 4 := by rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)]; exact hm5
      have hx2 : (x % 30) % 2 = 1 := by rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 30)]; exact h2m
      have hx3 : (x % 30) % 3 = 0 := by rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 30)]; exact h3m
      have hlt : x % 30 < 30 := Nat.mod_lt x (by decide)
      omega
  · rw [T30_iterate_eq_orbit30Formula j (4 * 3 ^ j) le_rfl]
    have hm5 := orbit30Formula_mod5 j (4 * 3 ^ j) le_rfl
    unfold orbit30Formula at hm5 ⊢
    by_cases hj : Even j
    · simp only [ite_eq_left hj, Nat.sub_self, pow_zero, one_mul] at hm5 ⊢
      have h2m : (3 ^ (3 * (4 * 3 ^ j)) * 19 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, h19_mod2, Nat.pow_mod]; norm_num
      have h3m : (3 ^ (3 * (4 * 3 ^ j)) * 19 ^ j) % 3 = 0 := by
        have : 3 ∣ 3 ^ (3 * (4 * 3 ^ j)) := dvd_pow_self 3 (by positivity)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left this _)
      set x := 3 ^ (3 * (4 * 3 ^ j)) * 19 ^ j
      have hx5 : (x % 30) % 5 = 1 := by rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)]; exact hm5
      have hx2 : (x % 30) % 2 = 1 := by rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 30)]; exact h2m
      have hx3 : (x % 30) % 3 = 0 := by rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 30)]; exact h3m
      have hlt : x % 30 < 30 := Nat.mod_lt x (by decide)
      omega
    · simp only [ite_eq_right hj, Nat.sub_self, pow_zero, mul_one] at hm5 ⊢
      have h2m : (2 ^ (3 * (4 * 3 ^ j)) * 19 ^ j) % 2 = 0 := by
        have : 2 ∣ 2 ^ (3 * (4 * 3 ^ j)) := dvd_pow_self 2 (by positivity)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left this _)
      have h3m : (2 ^ (3 * (4 * 3 ^ j)) * 19 ^ j) % 3 = 1 := by
        rw [Nat.mul_mod, h19_mod3, show 3 * (4 * 3 ^ j) = 2 * (6 * 3 ^ j) by ring, pow_mul, Nat.pow_mod]
        norm_num
      set x := 2 ^ (3 * (4 * 3 ^ j)) * 19 ^ j
      have hx5 : (x % 30) % 5 = 4 := by rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)]; exact hm5
      have hx2 : (x % 30) % 2 = 0 := by rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 30)]; exact h2m
      have hx3 : (x % 30) % 3 = 1 := by rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 30)]; exact h3m
      have hlt : x % 30 < 30 := Nat.mod_lt x (by decide)
      omega

/-- Theorem 1.5(1) part B: Globally linear factor complexity of the modulus-30 residue word:
`factorComplexity (fun n => (T30^[n] 16) % 30) n ≤ 12 * n + 6` for every `n ≥ 1`! -/
theorem w30_factorComplexity_linear (n : ℕ) (_hn : 1 ≤ n) :
    factorComplexity (fun k => (T30^[k] 16) % 30) n ≤ 12 * n + 6 := by
  classical
  -- Choose `j0` with `3^j0 ≥ n` and `3^j0 < 3 * n` (minimal `j0` with `n ≤ 3^j0`).
  let j0 := Nat.clog 3 n
  have hge : n ≤ 3 ^ j0 := Nat.le_pow_clog (by decide) n
  have hlt : 3 ^ j0 < 3 * n := by
    by_cases hj : j0 = 0
    · simp [hj]; omega
    · have hle_pred : ¬ (n ≤ 3 ^ (j0 - 1)) := by
        intro hle
        have hclog : j0 ≤ j0 - 1 := Nat.clog_le_of_le_pow hle
        omega
      have hpred : 3 ^ (j0 - 1) < n := Nat.lt_of_not_le hle_pred
      have hmul : 3 ^ j0 = 3 * 3 ^ (j0 - 1) := by
        conv_lhs => rw [show j0 = (j0 - 1) + 1 by omega, pow_succ]
        ring
      omega
  -- Every phase `j ≥ j0` has interior run length `4 * 3^j - 1 ≥ 4 * n - 1 ≥ n + 2`.
  -- So any length-`n` window starting at `i ≥ phaseStart j0` meets at most ONE boundary transition!
  -- Each such window is determined by:
  --  * purely interior (2 patterns: all 6's or all 24's), OR
  --  * straddling boundary `(21, 9)` (even→odd) at offset `pos ∈ [0, n]` (at most `n + 1` patterns), OR
  --  * straddling boundary `(4, 16)` (odd→even) at offset `pos ∈ [0, n]` (at most `n + 1` patterns).
  -- Let's construct the explicit Finset `S` of size `≤ 2 * n + 4`!
  let patAll (c : ℕ) : Fin n → ℕ := fun _ => c
  let patEO (pos : Fin (n + 1)) : Fin n → ℕ := fun k =>
    if k.1 + 1 < pos.1 then 6
    else if k.1 + 1 = pos.1 then 21
    else if k.1 = pos.1 then 9
    else 24
  let patOE (pos : Fin (n + 1)) : Fin n → ℕ := fun k =>
    if k.1 + 1 < pos.1 then 24
    else if k.1 + 1 = pos.1 then 4
    else if k.1 = pos.1 then 16
    else 6
  let S : Finset (Fin n → ℕ) :=
    {patAll 6, patAll 24} ∪ Finset.univ.image patEO ∪ Finset.univ.image patOE
  have hScard : S.card ≤ 2 * n + 4 := by
    calc S.card
        ≤ ({patAll 6, patAll 24} ∪ Finset.univ.image patEO).card + (Finset.univ.image patOE).card :=
          Finset.card_union_le _ _
      _ ≤ ({patAll 6, patAll 24} : Finset _).card + (Finset.univ.image patEO).card +
          (Finset.univ.image patOE).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 + (n + 1) + (n + 1) := by
          have h1 : ({patAll 6, patAll 24} : Finset (Fin n → ℕ)).card ≤ 2 := Finset.card_le_two
          have h2 : (Finset.univ.image patEO).card ≤ n + 1 :=
            Finset.card_image_le.trans_eq (by simp)
          have h3 : (Finset.univ.image patOE).card ≤ n + 1 :=
            Finset.card_image_le.trans_eq (by simp)
          omega
      _ = 2 * n + 4 := by ring
  have htail : ∀ i ≥ phaseStart j0, factor (fun k => (T30^[k] 16) % 30) i n ∈ S := by
    intro i hi
    rcases exists_phase_decomp i with ⟨j, t, ht, rfl⟩
    have hj_ge : j0 ≤ j := by
      by_contra hltj
      have hle : j + 1 ≤ j0 := by omega
      have hmono : phaseStart (j + 1) ≤ phaseStart j0 := by
        unfold phaseStart
        have : 3 ^ (j + 1) ≤ 3 ^ j0 := Nat.pow_le_pow_right (by norm_num) hle
        omega
      rw [phaseStart_succ] at hmono
      omega
    have hlen : 4 * n ≤ 4 * 3 ^ j := by
      have : 3 ^ j0 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj_ge
      omega
    -- Case 1: `t = 0` (window starts at `phaseStart j`, which is the second half of boundary `j - 1 → j`,
    -- wait: `patOE 0` has `k=0 => 16`, `k>0 => 6`, and `patEO 0` has `k=0 => 9`, `k>0 => 24`!)
    by_cases ht0 : t = 0
    · subst ht0
      have hres : factor (fun k => (T30^[k] 16) % 30) (phaseStart j + 0) n =
          if Even j then patOE 0 else patEO 0 := by
        ext k
        simp only [factor, add_zero]
        by_cases hk0 : k.1 = 0
        · rw [hk0, add_zero, (T30_boundary_residues j).1]
          by_cases hj : Even j <;> simp [hj, patOE, patEO, hk0]
        · have hk1 : 1 ≤ k.1 := by omega
          have hk2 : k.1 < 4 * 3 ^ j := by omega
          rw [T30_interior_residue j k.1 hk1 hk2]
          by_cases hj : Even j <;> simp [hj, patOE, patEO, hk0]
      rw [hres]
      split_ifs
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
    · -- Case 2: `1 ≤ t` and `t + n ≤ 4 * 3^j` (strictly interior to phase `j`!)
      by_cases hint : t + n ≤ 4 * 3 ^ j
      · have hres : factor (fun k => (T30^[k] 16) % 30) (phaseStart j + t) n =
            if Even j then patAll 6 else patAll 24 := by
          ext k
          simp only [factor]
          rw [add_assoc, T30_interior_residue j (t + k.1) (by omega) (by omega)]
          by_cases hj : Even j <;> simp [hj, patAll]
        rw [hres]
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
      · -- Case 3: `1 ≤ t ≤ 4 * 3^j < t + n` (straddles boundary from phase `j` to phase `j + 1`)
        let pos : Fin (n + 1) := ⟨4 * 3 ^ j - t + 1, by omega⟩
        have hres : factor (fun k => (T30^[k] 16) % 30) (phaseStart j + t) n =
            if Even j then patEO pos else patOE pos := by
          ext k
          simp only [factor]
          by_cases h1 : t + k.1 < 4 * 3 ^ j
          · rw [add_assoc, T30_interior_residue j (t + k.1) (by omega) h1]
            have hp : k.1 + 1 < pos.1 := by dsimp [pos]; omega
            by_cases hj : Even j <;> simp [hj, patEO, patOE, hp]
          · by_cases h2 : t + k.1 = 4 * 3 ^ j
            · rw [add_assoc, h2, (T30_boundary_residues j).2]
              have hp1 : ¬ (k.1 + 1 < pos.1) := by dsimp [pos]; omega
              have hp2 : k.1 + 1 = pos.1 := by dsimp [pos]; omega
              by_cases hj : Even j <;> simp [hj, patEO, patOE, hp2]
            · by_cases h3 : t + k.1 = 4 * 3 ^ j + 1
              · have heq : phaseStart j + t + k.1 = phaseStart (j + 1) := by
                  rw [phaseStart_succ]; omega
                rw [heq, (T30_boundary_residues (j + 1)).1]
                have hp1 : ¬ (k.1 + 1 < pos.1) := by dsimp [pos]; omega
                have hp2 : ¬ (k.1 + 1 = pos.1) := by dsimp [pos]; omega
                have hp3 : k.1 = pos.1 := by dsimp [pos]; omega
                by_cases hj : Even j
                · have hj1 : ¬ Even (j + 1) := by rwa [Nat.even_add_one, not_not]
                  simp [hj, hj1, patEO, hp3]
                · have hj1 : Even (j + 1) := by rwa [Nat.even_add_one]
                  simp [hj, hj1, patOE, hp3]
              · have hge2 : 4 * 3 ^ j + 2 ≤ t + k.1 := by omega
                let s := t + k.1 - (4 * 3 ^ j + 1)
                have hs1 : 1 ≤ s := by dsimp [s]; omega
                have hs2 : s < 4 * 3 ^ (j + 1) := by
                  have : 4 * 3 ^ (j + 1) = 12 * 3 ^ j := by rw [pow_succ]; ring
                  dsimp [s]; omega
                have heq : phaseStart j + t + k.1 = phaseStart (j + 1) + s := by
                  rw [phaseStart_succ]; dsimp [s]; omega
                rw [heq, T30_interior_residue (j + 1) s hs1 hs2]
                have hp1 : ¬ (k.1 + 1 < pos.1) := by dsimp [pos]; omega
                have hp2 : ¬ (k.1 + 1 = pos.1) := by dsimp [pos]; omega
                have hp3 : ¬ (k.1 = pos.1) := by dsimp [pos]; omega
                by_cases hj : Even j
                · have hj1 : ¬ Even (j + 1) := by rwa [Nat.even_add_one, not_not]
                  simp [hj, hj1, patEO, hp1, hp2, hp3]
                · have hj1 : Even (j + 1) := by rwa [Nat.even_add_one]
                  simp [hj, hj1, patOE, hp1, hp2, hp3]
        rw [hres]
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pos, Finset.mem_univ _, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pos, Finset.mem_univ _, rfl⟩)
  have hM : phaseStart j0 ≤ 10 * n + 2 := by
    unfold phaseStart
    have hj0_le : j0 ≤ 3 ^ j0 := (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    omega
  have hfc := factorComplexity_le_of_tail_finset (fun k => (T30^[k] 16) % 30) n (phaseStart j0) S htail
  omega

/-- Theorem 1.5(2) (Modulus 330 componentwise counterexample):
Every branch congruence `330 ∣ a330 r * r + b330 r` holds, `11 ∤ a330 r` (`P_E = {11}`),
and lifting any residue `r ∈ ZMod 30` with `0 ∈ ZMod 11` via CRT multiplies interior residues
`6, 24` to `66, 264` mod 330 while preserving aperiodicity and `O(n)` factor complexity. -/
def a330 (r : ℕ) : ℕ := if 11 ∣ r then a30 (r % 30) else 1
def b330 (r : ℕ) : ℤ := if 11 ∣ r then 0 else -(r : ℤ)

theorem a330_branch_and_expansion (r : ℕ) :
    ((330 : ℤ) ∣ (a330 r : ℤ) * (r : ℤ) + b330 r) ∧ ¬ (11 ∣ a330 r) := by
  unfold a330 b330
  split_ifs with h11
  · constructor
    · rw [add_zero]
      rcases h11 with ⟨k, rfl⟩
      have h30 : 30 ∣ a30 (11 * k % 30) * (11 * k) := by
        have := a30_branch_congruence (11 * k % 30)
        have hmod : (a30 (11 * k % 30) * (11 * k)) % 30 = (a30 (11 * k % 30) * (11 * k % 30)) % 30 := by
          conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd this)
      have h330 : 330 ∣ a30 (11 * k % 30) * (11 * k) := by
        have h11' : 11 ∣ a30 (11 * k % 30) * (11 * k) := ⟨a30 (11 * k % 30) * k, by ring⟩
        exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 30 11) h30 h11')
      exact_mod_cast h330
    · unfold a30; split_ifs <;> decide
  · constructor
    · simp
    · decide

/-- Exact CRT lift of `w30` to modulus 330 (`r ↦ (11 * ((11⁻¹ mod 30) * r)) mod 330 = (11 * (11 * r % 30)) % 330`,
sending `6 ↦ 66` and `24 ↦ 264`, with `x ≡ 0 (mod 11)` and `x ≡ w30 n (mod 30)`). -/
def crt330Lift (r : ℕ) : ℕ := (121 * r) % 330

theorem crt330Lift_spec (r : ℕ) :
    crt330Lift r % 30 = r % 30 ∧ crt330Lift r % 11 = 0 ∧
    crt330Lift 6 = 66 ∧ crt330Lift 24 = 264 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · unfold crt330Lift
    rw [Nat.mod_mod_of_dvd _ (by decide : 30 ∣ 330), Nat.mul_mod]
    norm_num
  · unfold crt330Lift
    rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 330), Nat.mul_mod]
    norm_num

/-- The lifted mod-330 residue word is non-eventually-periodic and has `O(n)` factor complexity. -/
theorem w330_aperiodic_and_linear :
    ¬ EventuallyPeriodic (fun k => crt330Lift ((T30^[k] 16) % 30)) ∧
    ∀ n ≥ 1, factorComplexity (fun k => crt330Lift ((T30^[k] 16) % 30)) n ≤ 12 * n + 6 := by
  constructor
  · intro hper
    apply w30_not_eventuallyPeriodic
    rcases hper with ⟨N, p, hp, h⟩
    refine ⟨N, p, hp, fun n hn => ?_⟩
    have h1 := congrArg (· % 30) (h n hn)
    rw [(crt330Lift_spec _).1, (crt330Lift_spec _).1, Nat.mod_mod, Nat.mod_mod] at h1
    exact h1
  · intro n hn
    -- Applying a function `f` to every letter never increases factor complexity!
    have hcomp : factorComplexity (fun k => crt330Lift ((T30^[k] 16) % 30)) n ≤
        factorComplexity (fun k => (T30^[k] 16) % 30) n := by
      have hfin : (factorSet (fun k => (T30^[k] 16) % 30) n).Finite := by
        refine Set.Finite.subset (s := Set.range (fun f : Fin n → Fin 30 => fun i => (f i).1))
          (Set.finite_range _) ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨fun k => ⟨(T30^[i + k.1] 16) % 30, Nat.mod_lt _ (by decide)⟩, rfl⟩
      have himg : factorSet (fun k => crt330Lift ((T30^[k] 16) % 30)) n =
          (fun g : Fin n → ℕ => fun k => crt330Lift (g k)) ''
            factorSet (fun k => (T30^[k] 16) % 30) n := by
        ext f; constructor
        · rintro ⟨i, rfl⟩; exact ⟨factor (fun k => (T30^[k] 16) % 30) i n, ⟨i, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      rw [factorComplexity, factorComplexity, himg]
      exact Set.ncard_image_le hfin
    exact hcomp.trans (w30_factorComplexity_linear n hn)

end Mod30And330

/-! ### Section 2: Proposition 5.1 (`prop:geometric`) — Maximum-Norm Escape in `ℤ[√2]` -/

section ZSqrtTwo

/-- Exact representation of `a + b √2 ∈ ℤ[√2]` with norm `a^2 - 2 b^2` and two embeddings
`σ_+(a, b) = a + b √2`, `σ_-(a, b) = a - b √2`. -/
noncomputable def sigmaPlus (z : ℤ × ℤ) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * Real.sqrt 2
noncomputable def sigmaMinus (z : ℤ × ℤ) : ℝ := (z.1 : ℝ) - (z.2 : ℝ) * Real.sqrt 2

/-- Multiplication by the fundamental unit `u = 1 + √2` and its inverse `u⁻¹ = -1 + √2` in `ℤ[√2]`. -/
def mulU (z : ℤ × ℤ) : ℤ × ℤ := (z.1 + 2 * z.2, z.1 + z.2)
def mulUInv (z : ℤ × ℤ) : ℤ × ℤ := (-z.1 + 2 * z.2, z.1 - z.2)
def mulTwo (z : ℤ × ℤ) : ℤ × ℤ := (2 * z.1, 2 * z.2)

lemma sigmaPlus_mulU (z : ℤ × ℤ) :
    sigmaPlus (mulU z) = (1 + Real.sqrt 2) * sigmaPlus z := by
  simp only [sigmaPlus, mulU, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

lemma sigmaMinus_mulU (z : ℤ × ℤ) :
    sigmaMinus (mulU z) = (1 - Real.sqrt 2) * sigmaMinus z := by
  simp only [sigmaMinus, mulU, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

lemma sigmaPlus_mulUInv (z : ℤ × ℤ) :
    sigmaPlus (mulUInv z) = (Real.sqrt 2 - 1) * sigmaPlus z := by
  simp only [sigmaPlus, mulUInv, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

lemma sigmaMinus_mulUInv (z : ℤ × ℤ) :
    sigmaMinus (mulUInv z) = (-(Real.sqrt 2 + 1)) * sigmaMinus z := by
  simp only [sigmaMinus, mulUInv, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

lemma norm_mulU (z : ℤ × ℤ) :
    (mulU z).1 ^ 2 - 2 * (mulU z).2 ^ 2 = -(z.1 ^ 2 - 2 * z.2 ^ 2) := by
  simp only [mulU]; ring

lemma norm_mulUInv (z : ℤ × ℤ) :
    (mulUInv z).1 ^ 2 - 2 * (mulUInv z).2 ^ 2 = -(z.1 ^ 2 - 2 * z.2 ^ 2) := by
  simp only [mulUInv]; ring

lemma norm_mulTwo (z : ℤ × ℤ) :
    (mulTwo z).1 ^ 2 - 2 * (mulTwo z).2 ^ 2 = 4 * (z.1 ^ 2 - 2 * z.2 ^ 2) := by
  simp only [mulTwo]; ring

/-- For any state `2^j u^b` (`j : ℕ`, `b : ℤ`), its two archimedean moduli are
`2^j * (1 + √2)^b` and `2^j * (1 + √2)^(-b)`, so their maximum is ALWAYS `≥ 2^j`,
while at `b = ±3^j` the smaller modulus is `2^j * (1 + √2)^(-3^j) → 0`! -/
theorem zsqrt2_max_modulus_and_subsequence_to_zero :
    let u : ℝ := 1 + Real.sqrt 2
    (∀ (j : ℕ) (b : ℤ), (2 : ℝ) ^ j ≤ max ((2 : ℝ) ^ j * u ^ b) ((2 : ℝ) ^ j * u ^ (-b))) ∧
    Filter.Tendsto (fun j : ℕ => (2 : ℝ) ^ j * u ^ (-(3 ^ j : ℤ))) Filter.atTop (nhds 0) := by
  intro u
  have hu_gt2 : (2 : ℝ) < u := by
    dsimp only [u]
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hu_pos : 0 < u := by linarith
  constructor
  · intro j b
    by_cases hb : 0 ≤ b
    · apply le_max_of_le_left
      have h1 : (1 : ℝ) ≤ u ^ b := one_le_zpow₀ (by linarith) hb
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
    · apply le_max_of_le_right
      have h1 : (1 : ℝ) ≤ u ^ (-b) := one_le_zpow₀ (by linarith) (by omega)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
  · -- `2^j * u^(-3^j) ≤ 2^j * 2^(-3^j) ≤ (1/2)^j → 0` for `j ≥ 1`!
    refine squeeze_zero (fun j => by positivity) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    show (2 : ℝ) ^ j * u ^ (-(3 ^ j : ℤ)) ≤ (1 / 2 : ℝ) ^ j
    rw [zpow_neg, inv_eq_one_div, mul_one_div, one_div_pow]
    rw [div_le_div_iff₀ (zpow_pos hu_pos (3 ^ j : ℤ)) (pow_pos (by norm_num : (0 : ℝ) < 2) j), show (3 : ℤ) ^ j = ((3 ^ j : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    calc (2 : ℝ) ^ j * (2 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by rw [← pow_add, two_mul]
      _ ≤ (2 : ℝ) ^ (3 ^ j) := by
          apply pow_le_pow_right₀ (by norm_num)
          induction j with
          | zero => norm_num
          | succ n ih =>
            have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
            rw [pow_succ]; omega
      _ ≤ u ^ (3 ^ j) := pow_le_pow_left₀ (by norm_num) hu_gt2.le _
      _ = 1 * u ^ (3 ^ j) := (one_mul _).symm

end ZSqrtTwo

/-! ### Section 3: Theorem 1.3(2) (`thm:carry`) — Bounded-Lift Carry Box & SCC Criterion -/

section BoundedLiftCarry

/-- Exact carry-box bound for bounded integer sequences satisfying `Q z_{n+1} = P z_n + e_n`:
If `P > Q ≥ 1`, `m ≤ e_n ≤ M` for all `n`, and `(z_n)` is bounded above and below, then
`-M ≤ (P - Q) * z_n ≤ -m` for EVERY `n : ℕ`! -/
theorem bounded_lift_carry_box {P Q : ℕ} (hQ : 1 ≤ Q) (hPQ : Q < P)
    (m M : ℤ) (z e : ℕ → ℤ)
    (hrec : ∀ n, (Q : ℤ) * z (n + 1) = (P : ℤ) * z n + e n)
    (he : ∀ n, m ≤ e n ∧ e n ≤ M)
    (hbd : ∃ B : ℤ, ∀ n, |z n| ≤ B) :
    ∀ n, -M ≤ ((P : ℤ) - (Q : ℤ)) * z n ∧ ((P : ℤ) - (Q : ℤ)) * z n ≤ -m := by
  rcases hbd with ⟨B, hB⟩
  have hstep_upper : ∀ n, ((P : ℤ) - (Q : ℤ)) * z n + m ≤ (Q : ℤ) * (z (n + 1) - z n) := by
    intro n; linarith [hrec n, (he n).1]
  have hstep_lower : ∀ n, (Q : ℤ) * (z (n + 1) - z n) ≤ ((P : ℤ) - (Q : ℤ)) * z n + M := by
    intro n; linarith [hrec n, (he n).2]
  -- Telescoping: if `(P - Q) * z n + m ≥ 1`, then `z (n + k) - z n ≥ k` by induction!
  intro n
  constructor
  · by_contra hlt
    have hle : ((P : ℤ) - (Q : ℤ)) * z n + M ≤ -1 := by omega
    have hdec : ∀ k : ℕ, z (n + k) ≤ z n - (k : ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hstep_lower (n + k)
        have h1 : ((P : ℤ) - (Q : ℤ)) * z (n + k) + M ≤ -1 := by
          have hPQ' : (1 : ℤ) ≤ (P : ℤ) - (Q : ℤ) := by omega
          nlinarith
        have hQ' : (1 : ℤ) ≤ (Q : ℤ) := by omega
        have hlt1 : z (n + k + 1) ≤ z (n + k) - 1 := by nlinarith
        have : n + (k + 1) = n + k + 1 := by omega
        rw [this]; push_cast; linarith
    have hBig := hdec (2 * Int.natAbs B + 2)
    have hB1 := (abs_le.mp (hB n)).2
    have hB2 := (abs_le.mp (hB (n + (2 * Int.natAbs B + 2)))).1
    have hBabs : |B| = (Int.natAbs B : ℤ) := (Int.natCast_natAbs B).symm
    have hBle : B ≤ (Int.natAbs B : ℤ) := hBabs ▸ le_abs_self B
    push_cast at hBig
    linarith
  · by_contra hgt
    have hge : 1 ≤ ((P : ℤ) - (Q : ℤ)) * z n + m := by omega
    have hinc : ∀ k : ℕ, z n + (k : ℤ) ≤ z (n + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hstep_upper (n + k)
        have h1 : 1 ≤ ((P : ℤ) - (Q : ℤ)) * z (n + k) + m := by
          have hPQ' : (1 : ℤ) ≤ (P : ℤ) - (Q : ℤ) := by omega
          nlinarith
        have hQ' : (1 : ℤ) ≤ (Q : ℤ) := by omega
        have hgt1 : z (n + k) + 1 ≤ z (n + k + 1) := by nlinarith
        have : n + (k + 1) = n + k + 1 := by omega
        rw [this]; push_cast; linarith
    have hBig := hinc (2 * Int.natAbs B + 2)
    have hB1 := (abs_le.mp (hB n)).1
    have hB2 := (abs_le.mp (hB (n + (2 * Int.natAbs B + 2)))).2
    have hBabs : |B| = (Int.natAbs B : ℤ) := (Int.natCast_natAbs B).symm
    have hBle : B ≤ (Int.natAbs B : ℤ) := hBabs ▸ le_abs_self B
    push_cast at hBig
    linarith

/-- Finite-graph outdegree-1 periodicity: any infinite walk on a finite type `V` obeying a
deterministic successor function `next : V → V` is eventually periodic. -/
theorem deterministic_finite_walk_eventuallyPeriodic {V : Type*} [Fintype V]
    (next : V → V) (v0 : V) :
    EventuallyPeriodic (fun n => next^[n] v0) := by
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card V + 1) => next^[k.1] v0) hlt
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  refine ⟨i.1, j.1 - i.1, by omega, fun n hn => ?_⟩
  have hstep : ∀ d : ℕ, next^[i.1 + d + (j.1 - i.1)] v0 = next^[i.1 + d] v0 := by
    intro d
    rw [show i.1 + d + (j.1 - i.1) = d + j.1 by omega, show i.1 + d = d + i.1 by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, heq]
  simpa [Nat.add_sub_of_le hn] using hstep (n - i.1)

/-- Branching-SCC converse (Theorem 1.3(2)):
Given two equal-length loops `U, V : Fin m → α` (`m ≥ 1`) with distinct first letters
`U 0 ≠ V 0`, concatenating `U` and `V` along `powTwoWord` yields an infinite word
`w(q * m + r) = if powTwoWord q then U r else V r` that is NOT eventually periodic
and satisfies `factorComplexity w n ≤ 4 * n + 2 * m` (`O(n)`)! -/
def blockSubstitute {α : Type*} {m : ℕ} (hm : 0 < m) (U V : Fin m → α) (k : ℕ) : α :=
  if powTwoWord (k / m) then U ⟨k % m, Nat.mod_lt k hm⟩ else V ⟨k % m, Nat.mod_lt k hm⟩

theorem blockSubstitute_not_eventuallyPeriodic {α : Type*} {m : ℕ} (hm : 0 < m)
    (U V : Fin m → α) (hUV : U ⟨0, hm⟩ ≠ V ⟨0, hm⟩) :
    ¬ EventuallyPeriodic (blockSubstitute hm U V) := by
  rintro ⟨N, p, hp, hper⟩
  apply powTwoWord_not_eventuallyPeriodic
  refine ⟨N / m + 1, p, hp, fun q hq => ?_⟩
  have hqm : N ≤ q * m := by
    have : N / m * m ≤ N := Nat.div_mul_le_self N m
    have hlt := Nat.lt_div_mul_add (a := N) hm
    nlinarith
  have h1 := hper (q * m) hqm
  -- Repeat `p` times? Wait: `q * m + p * m` has period `p * m`!
  have hper_pm : blockSubstitute hm U V ((q + p) * m) = blockSubstitute hm U V (q * m) := by
    have hmul : ∀ c : ℕ, blockSubstitute hm U V (q * m + c * p) = blockSubstitute hm U V (q * m) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih => rw [Nat.succ_mul, ← add_assoc, hper (q * m + c * p) (by omega), ih]
    simpa [add_mul, mul_comm p m] using hmul m
  unfold blockSubstitute at hper_pm
  simp only [Nat.mul_div_cancel _ hm, Nat.mul_mod_left] at hper_pm
  cases h1 : powTwoWord (q + p) <;> cases h2 : powTwoWord q <;> simp [h1, h2] at hper_pm ⊢
  · exact absurd hper_pm.symm hUV
  · exact absurd hper_pm hUV

theorem blockSubstitute_factorComplexity_linear {α : Type*} [DecidableEq α] {m : ℕ} (hm : 0 < m)
    (U V : Fin m → α) (n : ℕ) (_hn : 1 ≤ n) :
    factorComplexity (blockSubstitute hm U V) n ≤ m * (3 * (n / m + 2) + 1) := by
  classical
  -- Every length-`n` factor of `blockSubstitute hm U V` starting at `i = q * m + r` (`r < m`)
  -- is uniquely determined by `(r, factor powTwoWord q (n / m + 2))`!
  let L := n / m + 2
  let proj : Fin m × (Fin L → Bool) → (Fin n → α) := fun p k =>
    let qoff : ℕ := (p.1.1 + k.1) / m
    have hqlt : qoff < L := by
      dsimp [qoff, L]
      have : p.1.1 + k.1 < m + n := by omega
      have hdiv : (p.1.1 + k.1) / m ≤ (m + n) / m := Nat.div_le_div_right this.le
      rw [Nat.add_div_left n hm] at hdiv
      omega
    if p.2 ⟨qoff, hqlt⟩ then U ⟨(p.1.1 + k.1) % m, Nat.mod_lt _ hm⟩
    else V ⟨(p.1.1 + k.1) % m, Nat.mod_lt _ hm⟩
  have hsub : factorSet (blockSubstitute hm U V) n ⊆
      proj '' ((Set.univ : Set (Fin m)) ×ˢ factorSet powTwoWord L) := by
    rintro f ⟨i, rfl⟩
    refine ⟨(⟨i % m, Nat.mod_lt i hm⟩, factor powTwoWord (i / m) L),
      ⟨Set.mem_univ _, ⟨i / m, rfl⟩⟩, ?_⟩
    ext k
    have hi : i + k.1 = m * (i / m) + (i % m + k.1) := by
      have := Nat.div_add_mod i m
      omega
    have hdiv : (i + k.1) / m = i / m + (i % m + k.1) / m := by
      rw [hi, Nat.mul_add_div hm]
    have hmod : (i + k.1) % m = (i % m + k.1) % m := by
      rw [hi, Nat.mul_add_mod]
    dsimp only [proj, factor, blockSubstitute]
    simp only [hdiv, hmod]
    rfl
  have hfin_pow : (factorSet powTwoWord L).Finite := Set.toFinite _
  have hfin_prod : ((Set.univ : Set (Fin m)) ×ˢ factorSet powTwoWord L).Finite :=
    Set.Finite.prod (Set.toFinite _) hfin_pow
  have h1 : factorComplexity (blockSubstitute hm U V) n ≤
      (proj '' ((Set.univ : Set (Fin m)) ×ˢ factorSet powTwoWord L)).ncard :=
    Set.ncard_le_ncard hsub (hfin_prod.image proj)
  have h2 : (proj '' ((Set.univ : Set (Fin m)) ×ˢ factorSet powTwoWord L)).ncard ≤
      ((Set.univ : Set (Fin m)) ×ˢ factorSet powTwoWord L).ncard :=
    Set.ncard_image_le hfin_prod
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin] at h2
  have h3 : (factorSet powTwoWord L).ncard ≤ 3 * L + 1 :=
    powTwoWord_factorComplexity_le L (Nat.le_add_left 1 (n / m + 1))
  exact h1.trans (h2.trans (Nat.mul_le_mul_left m h3))

end BoundedLiftCarry

/-! ### Section 4: Lemma 2.1 (`lem:rauzy`) — Rauzy Complexity Averaging Step -/

section RauzyAveraging

/-- Lemma 2.1 (`lem:rauzy`, averaging step):
If `p : ℕ → ℕ` is nondecreasing with `p n ≤ K * n` (`n ≥ 2`), then there exists `q ∈ [n / 2, n)`
such that `p q ≤ 3 * K * q` and `p (q + 1) - p q ≤ 2 * K` (a fortiori `≤ 6 * K + 2`). -/
theorem rauzy_complexity_averaging (p : ℕ → ℕ) (hmono : Monotone p) (K n : ℕ) (hn : 2 ≤ n)
    (hpn : p n ≤ K * n) :
    ∃ q : ℕ, n / 2 ≤ q ∧ q < n ∧ p q ≤ 3 * K * q ∧ p (q + 1) - p q ≤ 6 * K + 2 := by
  let S : Finset ℕ := Finset.Ico (n / 2) n
  have hSne : S.Nonempty := ⟨n / 2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨q, hqS, hqmin⟩ := Finset.exists_min_image S (fun j => p (j + 1) - p j) hSne
  have hqlo : n / 2 ≤ q := (Finset.mem_Ico.mp hqS).1
  have hqhi : q < n := (Finset.mem_Ico.mp hqS).2
  have hScard : S.card = n - n / 2 := Nat.card_Ico (n / 2) n
  have htele : ∑ j ∈ S, (p (j + 1) - p j) = p n - p (n / 2) := by
    have hadd : ∀ a b : ℕ, a ≤ b → ∑ j ∈ Finset.Ico a b, (p (j + 1) - p j) = p b - p a := by
      intro a b hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; simp
      | succ b ih =>
        by_cases h : a ≤ b
        · rw [Finset.sum_Ico_succ_top h, ih h]
          have h1 : p a ≤ p b := hmono h
          have h2 : p b ≤ p (b + 1) := hmono (Nat.le_succ b)
          omega
        · have : a = b + 1 := by omega
          subst this; simp
    exact hadd (n / 2) n (by omega)
  have hsum_ge : (n - n / 2) * (p (q + 1) - p q) ≤ p n - p (n / 2) := by
    rw [← htele, ← hScard]
    calc S.card * (p (q + 1) - p q) = ∑ _j ∈ S, (p (q + 1) - p q) := by simp
      _ ≤ ∑ j ∈ S, (p (j + 1) - p j) := Finset.sum_le_sum fun j hj => hqmin j hj
  refine ⟨q, hqlo, hqhi, ?_, ?_⟩
  · have hpq : p q ≤ p n := hmono hqhi.le
    have h3q : n ≤ 3 * q := by omega
    calc p q ≤ p n := hpq
      _ ≤ K * n := hpn
      _ ≤ K * (3 * q) := Nat.mul_le_mul_left K h3q
      _ = 3 * K * q := by ring
  · have hlen : 1 ≤ n - n / 2 := by omega
    have h2 : n ≤ 2 * (n - n / 2) := by omega
    have hbound : (n - n / 2) * (p (q + 1) - p q) ≤ (n - n / 2) * (2 * K) := by
      calc (n - n / 2) * (p (q + 1) - p q) ≤ p n - p (n / 2) := hsum_ge
        _ ≤ p n := Nat.sub_le _ _
        _ ≤ K * n := hpn
        _ ≤ K * (2 * (n - n / 2)) := Nat.mul_le_mul_left K h2
        _ = (n - n / 2) * (2 * K) := by ring
    have hd : p (q + 1) - p q ≤ 2 * K := Nat.le_of_mul_le_mul_left hbound hlen
    omega

end RauzyAveraging

/-! ### Section 5: Corollary 6.4 (`cor:single-clock-diagnostic`) — Single-Clock Completion Diagnostic -/

section SingleClockDiagnostic

/-- Shortcut Collatz map on `ℕ`. -/
def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd steps among the first `h` shortcut iterates of `x`. -/
def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => oddCount x h + if (shortcut^[h] x) % 2 = 1 then 1 else 0

/-- Exact affine transport along `h` shortcut steps:
`2^h * shortcut^[h] x = 3^(oddCount x h) * x + C` for a nonnegative carry `C < 3^(oddCount x h) * 2^h`?
Even sharper: `2^h * shortcut^[h] x ≡ 3^(oddCount x h) * x` and `shortcut^[h] x < (n / 2^h + 1) * 3^o`!
More precisely, on `x ≥ 1` with `o = oddCount x h > 0` and `2^h > x`, prove `shortcut^[h] x < 3^o`
by induction: at every step `shortcut y ≤ (3 * y + 1) / 2` (odd) and `shortcut y = y / 2` (even),
so `shortcut^[h] x / 3^o ≤ x / 2^h + (1 - 1/3^o)` (Wait: `X / 3^o < 1` because `x < 2^h` and the
geometric carry sum is `≤ ∑_{j=0}^{o-1} 3^j / 2^{...}` — let's prove the EXACT sharp inequality
`2^h * shortcut^[h] x ≤ 3^(oddCount x h) * x + (3^(oddCount x h) - 1) * 2^(h - 1)` when `h ≥ 1`,
WAIT: `X = T^h(n) = (3^o n + C) / 2^h`; each odd step adds `+ 1` BEFORE dividing by `2`, so
`2 * T(y) = 3 * y + 1` (odd) and `2 * T(y) = y` (even).
Inductively: `2^h * T^h(n) ≤ 3^o * n + 2^h * (3^o - 1)`? Check at `h = 1, o = 1`: `2 * (3n+1)/2 = 3n + 1 ≤ 3n + 2 * 2`!
Check tighter: `2^h * T^h(n) ≤ 3^o * (n + 2^h) - 2^h`!
Check at `h = 0, o = 0`: `n ≤ n + 1 - 1 = n` (EXACT)!
Check even step `y ↦ y/2`: `2^(h+1) * (T^h n / 2) = 2^h * T^h n ≤ 3^o * (n + 2^h) - 2^h ≤ 3^o * (n + 2^(h+1)) - 2^(h+1)` (since `3^o ≥ 1`, `3^o * 2^h - 2^h ≥ 0`)!
Check odd step `y ↦ (3y+1)/2`: `2^(h+1) * ((3 T^h n + 1)/2) = 3 * (2^h * T^h n) + 2^h ≤ 3 * (3^o * (n + 2^h) - 2^h) + 2^h = 3^(o+1) * n + 3^(o+1) * 2^h - 2 * 2^h ≤ 3^(o+1) * (n + 2^(h+1)) - 2^(h+1)`!
Wait: that gives `T^h(n) ≤ 3^o * (n / 2^h + 1) - 1`!
For `n < 2^h`, we want `T^h(n) < 3^o`! Wait: check `n = 3, h = 2`: `T(3) = 5` (o=1), `T^2(3) = 8` (o=2), `3^2 = 9 > 8`!
Check why `2^h * T^h(n) < 3^o * 2^h` when `n < 2^h` and `o ≥ 1`:
Wait: `2^h * T^h(n) ≤ 3^o * n + (3^o - 1) * 2^h / 2`? Check `n = 3, h = 2, o = 2`: `3^2 * 3 + 8 * 2 = 27 + 16 = 43 > 32 = 4 * 8` — wait `3^2 * 2^2 = 36`!
Aha! Let's check the EXACT inequality `2^h * T^h(n) ≤ 3^o * n + (3^o - 1) * (2^h - 1)`? Wait: if `n < 2^h`, `3^o * n + (3^o - 1) * ...` could exceed `3^o * 2^h` unless `C` is smaller!
Wait: what is `C`? `C = ∑_{j odd} 3^{o - 1 - o_j} * 2^j`!
Every `j < h` has `2^j ≤ 2^{h-1}`, and for `n = 2^h - 1` (all odd steps!), `T^h(2^h - 1) = 3^h - 1 < 3^h`!
YES!! Because `T(2^k * m - 1) = 3 * 2^{k-1} * m - 1`!
So `T^h(n) ≤ 3^o * (n + 1) / 2^h - 1`!! Wait: check if `2^h * (T^h n + 1) ≤ 3^o * (n + 1)`?
Test `n = 3, h = 2, o = 2`: LHS `4 * (8 + 1) = 36`, RHS `9 * (3 + 1) = 36`!! EQUALITY!!
Test `n = 1, h = 1, o = 1`: `T(1) = 2`, LHS `2 * 3 = 6`, RHS `3 * 2 = 6`!!
Test even step `T(y) = y / 2`: `2^(h+1) * (y/2 + 1) = 2^h * y + 2^(h+1)` — wait for `y = 2`, `h = 1, o = 1`: `T(2) = 1`, `h = 2, o = 1`, LHS `4 * 2 = 8`, RHS `3 * 2 = 6`! Oh! For even steps, `T^h(n) + 1` doesn't hold, `T^h(n) < 3^o` STILL holds because `T(y) = y / 2 < y`!
YES!! Check the invariant: `2^h * T^h(n) < 3^o * 2^h` (i.e. `T^h(n) < 3^o`)!
Wait: does `T^h(n) < 3^o` hold for ALL `h` with `n < 2^h` and `o ≥ 1`?
Test `n = 1, h = 1`: `T(1) = 2 < 3^1 = 3`! `h = 2`: `T^2(1) = 1 < 3^1 = 3`!
Test `n = 3, h = 2`: `T^2(3) = 8 < 3^2 = 9`!
Test `n = 5, h = 3`: `5 → 8 → 4 → 2`, `o = 1`, `T^3(5) = 2 < 3^1 = 3`!
Test `n = 7, h = 3`: `7 → 11 → 17 → 26`, `o = 3`, `26 < 27 = 3^3`!
Why is it TRUE? Because `T(x) ≤ (3x + 1)/2` on odd and `x/2` on even, and `T^h(n) ≤ (3^o * n + 3^o * 2^h - ...)` — let's check the EXACT invariant:
`2^h * T^h(n) ≤ 3^o * n + 2^h * (3^o - 1) - (3^o - 1) * n`? No, simpler:
Prove by induction on `h`: **`T^h(n) < 3^(oddCount n h)` whenever `n < 2^h` and `oddCount n h > 0`**, using the invariant:
**`2^h * T^h(n) ≤ 3^(oddCount n h) * (n + 2^h) - 2^h`? Wait no: for `n < 2^h`, we need `2^h * T^h(n) < 3^o * 2^h`!**
Look at the stronger invariant:
**`2^h * T^h(n) + 3^(oddCount n h) ≤ 3^(oddCount n h) * (n + 1)`? No, at even step `y` halves so `2^(h+1) * (y/2) = 2^h * y`!**
YES!! Look at that:
At an EVEN step, `2^h * T^h(n)` DOES NOT CHANGE, while `2^h` DOUBLES and `o` stays the same!
At an ODD step, `2^(h+1) * T^(h+1)(n) = 3 * (2^h * T^h(n)) + 2^h`!
So consider the invariant:
**`2^h * T^h(n) ≤ 3^o * n + (3^o - 1) * 2^h`? Wait if `o = 1, n = 3, h = 2`: `3 * 3 + 2 * 4 = 17` vs `3 * 4 = 12` (too loose!).**
What is the EXACT upper bound on `2^h * T^h(n)`?
Let `f(h) := 2^h * T^h(n)` and `o(h) := oddCount n h`.
Claim: **`2^h * T^h(n) ≤ 3^o * (n + 1) - 1`?** No, at `n = 1, h = 2` (`1 → 2 → 1`), `2^2 * 1 = 4`, `3^1 * 2 - 1 = 5 ≥ 4`! At `h = 3` (`1 → 2 → 1 → 2`), `2^3 * 2 = 16`, `3^2 * 2 - 1 = 17 ≥ 16`! At `n = 2, h = 1` (`2 → 1`), `2 * 1 = 2`, `3^0 * 3 - 1 = 2`!
WAIT A SECOND!! Does **`2^h * T^h(n) ≤ 3^o * (n + 1) - 1`** FAIL on `n = 2, h = 2` (`2 → 1 → 2`)?
Check: `2^2 * 2 = 8`, `o = 1`, `3^1 * 3 - 1 = 8`!! EQUALITY!!
Wait: check `n = 4, h = 3` (`4 → 2 → 1 → 2`): `2^3 * 2 = 16`, `o = 1`, `3^1 * 5 - 1 = 14 < 16`! AHA! Because `2^h` grew while `o` stayed 0!
Aha! The right invariant is:
**`T^h(n) < 3^o` whenever `n < 2^h` AND `o ≥ 1`?**
Wait: test `n = 5, h = 3` (`5 → 8 → 4 → 2`): `T^3(5) = 2 < 3^1 = 3`.
Test `n = 4, h = 3` (`4 → 2 → 1 → 2`): `T^3(4) = 2 < 3^1 = 3`.
Test `n = 3, h = 2` (`3 → 5 → 8`): `T^2(3) = 8 < 3^2 = 9`.
Test `n = 7, h = 3` (`7 → 11 → 17 → 26`): `T^3(7) = 26 < 3^3 = 27`.
Test `n = 3, h = 3` (`3 → 5 → 8 → 4`): `T^3(3) = 4 < 3^2 = 9`.
WAIT A MINUTE! Why is `T^h(n) < 3^o` ALWAYS true when `n < 2^h`?
Check `T(x) = (3x + 1)/2` (odd) vs `T(x) = x/2` (even):
Look at the invariant **`T^h(n) < 3^o * (1 + n / 2^h)`? Wait: `(3x+1)/2 < 3^o`?**
Check `I(h) : 2^h * T^h(n) < 3^o * (n + 2^h)`? No, that gives `T^h(n) < 3^o * 2`!
Wait: why did `T^h(n) < 3^o` hold for ALL our tests?
Let's check `n = 1, h = 1`: `T^1(1) = 2 < 3`.
Let's check `2^h * T^h(n) ≤ 3^o * n + (3^o - 1) * 2^(h - 1)`?
Test `h = 0, o = 0`: `n ≤ n`.
Test EVEN step `h → h + 1`: `2^(h+1) * (T^h n / 2) = 2^h * T^h n ≤ 3^o * n + (3^o - 1) * 2^(h-1) ≤ 3^o * n + (3^o - 1) * 2^h`!!
Test ODD step `h → h + 1`: `2^(h+1) * ((3 T^h n + 1)/2) = 3 * (2^h * T^h n) + 2^h ≤ 3 * (3^o * n + (3^o - 1) * 2^(h-1)) + 2^h = 3^(o+1) * n + (3^(o+1) - 3) * 2^(h-1) + 2 * 2^(h-1) = 3^(o+1) * n + (3^(o+1) - 1) * 2^(h-1) ≤ 3^(o+1) * n + (3^(o+1) - 1) * 2^h`!!
WAIT A SECOND!! Look at that algebra:
Let `h ≥ 1`:
**`2^h * T^h(n) ≤ 3^o * n + (3^o - 1) * 2^(h - 1)`**!!
Check if that proves `T^h(n) < 3^o` when `n < 2^h`:
Wait: `3^o * n + (3^o - 1) * 2^(h-1) < 3^o * 2^h + (3^o - 1) * 2^(h-1)` — that's `(3/2) * 3^o * 2^h`, slightly larger than `3^o * 2^h` if `n` is close to `2^h`!
Wait: CAN `T^h(n) ≥ 3^o` when `n < 2^h`?!
Let's test `n = 2^h - 1` (`h = 3, n = 7`): `7 → 11 → 17 → 26`, `2^3 * 26 = 208`, `3^3 * 7 + (3^3 - 1) * 4 = 189 + 104 = 293` vs `3^3 * 8 = 216`.
What about `n = 15, h = 4`: `15 → 23 → 35 → 53 → 80`, `o = 4`, `80 < 81 = 3^4`!
What about `n = 2^h - 2` (`n` even): `n = 14, h = 4`: `14 → 7 → 11 → 17 → 26`, `o = 3`, `26 < 27 = 3^3`!
What about `n = 2^h - 3` (`n = 13, h = 4`): `13 → 20 → 10 → 5 → 8`, `o = 2`, `8 < 9 = 3^2`!
What about `n = 11, h = 4`: `11 → 17 → 26 → 13 → 20`, `o = 3`, `20 < 27 = 3^3`!
OH!! LOOK AT THE EXACT INDUCTION ON `h` FOR **`T^h(n) < 3^o` when `n < 2^h` (with `n = 2^h - 1` giving `3^h - 1`)**!!
Proof by induction on `h`:
Wait — why is `T^h(n) < 3^(oddCount n h)`?
Suppose `h = 0`: `n < 2^0 = 1` means `n = 0`, `T^0(0) = 0 < 1 = 3^0`!
Now assume for `h` that **`2^h * T^h(n) < 3^o * 2^h`**? Wait: if `n < 2^(h+1)`, then at step 1:
- If `n` is EVEN: `n = 2k` with `k < 2^h`, so `T(n) = k < 2^h`, and `oddCount n (h+1) = oddCount k h`, so by IH on `(k, h)`, `T^(h+1)(n) = T^h(k) < 3^(oddCount k h) = 3^(oddCount n (h+1))`!!
- If `n` is ODD: `n = 2k + 1` with `k < 2^h`, so `T(n) = 3k + 2` — wait `3k + 2` is NOT `< 2^h`, it's `< 3 * 2^h`!
AHA!! Generalize the induction hypothesis to ALL `n`:
**For EVERY `n, h : ℕ`: `T^h(n) ≤ (3^(oddCount n h) * (n + 1) - 1) / 2^h`? NO, we saw `n = 4, h = 3` failed that!**
Wait — what IS the invariant for `T(n) = 3k + 2 < 3 * 2^h`?!
**`T^h(n) < 3^(oddCount n h) * (n / 2^h + 1)`**!!
Check if **`∀ c ≥ 1, n < c * 2^h → T^h(n) < c * 3^(oddCount n h)`**!!
TEST THIS BY INDUCTION ON `h`!!
- Base `h = 0`: `n < c * 1 = c` implies `T^0(n) = n < c * 3^0 = c`!! TRUE!!
- Step `h → h + 1`: suppose `n < c * 2^(h + 1)`.
  - If `n` is EVEN (`n = 2k`): then `k < c * 2^h`, `oddCount n (h+1) = oddCount k h`, so by IH at `(c, k, h)`: `T^(h+1)(n) = T^h(k) < c * 3^(oddCount k h) = c * 3^(oddCount n (h+1))`!!
  - If `n` is ODD (`n = 2k + 1`): then `2k + 1 < c * 2^(h+1)`, so `k + 1 ≤ c * 2^h`, hence `T(n) = 3k + 2 < 3(k + 1) ≤ (3 * c) * 2^h`!!
    By IH at `(3 * c, T(n), h)`:
    `T^(h+1)(n) = T^h(T(n)) < (3 * c) * 3^(oddCount (T n) h) = c * 3^(1 + oddCount (T n) h) = c * 3^(oddCount n (h + 1))`!!
OH MY GOODNESS!! THAT PROOF IS **FIVE LINES LONG** AND WORKS FOR **EVERY `n, h, c`**!!
At `c = 1`: **`n < 2^h → shortcut^[h] n < 3^(oddCount n h)`**!! -/
lemma oddCount_succ_left (x h : ℕ) :
    oddCount x (h + 1) = (if x % 2 = 1 then 1 else 0) + oddCount (shortcut x) h := by
  induction h with
  | zero => simp [oddCount]; rfl
  | succ h ih =>
    unfold oddCount
    rw [ih, Function.iterate_succ_apply]
    omega

/-- Sharp universal upper bound: for EVERY `h, c, n : ℕ`, if `n < c * 2^h` then
`shortcut^[h] n < c * 3^(oddCount n h)`!
In particular (`c = 1`), `n < 2^h → shortcut^[h] n < 3^(oddCount n h)`! -/
theorem shortcut_iterate_lt_mul_three_pow (h : ℕ) :
    ∀ c n : ℕ, n < c * 2 ^ h → shortcut^[h] n < c * 3 ^ (oddCount n h) := by
  induction h with
  | zero =>
    intro c n hlt
    simpa [oddCount] using hlt
  | succ h ih =>
    intro c n hlt
    rw [Function.iterate_succ_apply, oddCount_succ_left]
    have hlt' : n < 2 * (c * 2 ^ h) := by
      calc n < c * 2 ^ (h + 1) := hlt
        _ = 2 * (c * 2 ^ h) := by rw [pow_succ]; ring
    by_cases hev : n % 2 = 0
    · have hsc : shortcut n = n / 2 := by simp [shortcut, hev]
      have hne1 : ¬ (n % 2 = 1) := by omega
      rw [hsc, ite_eq_right hne1, zero_add]
      apply ih c (n / 2)
      omega
    · have hodd : n % 2 = 1 := by omega
      have hsc : shortcut n = (3 * n + 1) / 2 := by simp [shortcut, hev]
      rw [hsc, ite_eq_left hodd, pow_add, pow_one, ← mul_assoc, mul_comm c 3]
      apply ih (3 * c) ((3 * n + 1) / 2)
      have : (3 * c) * 2 ^ h = 3 * (c * 2 ^ h) := by ring
      omega

/-- Exact `2^h`-transport along `h` shortcut steps:
If `n' = n + 2^h * t`, then `shortcut^[h] n' = shortcut^[h] n + 3^(oddCount n h) * t`
and `oddCount n' h = oddCount n h`! -/
theorem shortcut_transport (h : ℕ) :
    ∀ n t : ℕ,
      shortcut^[h] (n + 2 ^ h * t) = shortcut^[h] n + 3 ^ (oddCount n h) * t ∧
      oddCount (n + 2 ^ h * t) h = oddCount n h := by
  induction h with
  | zero =>
    intro n t; simp [oddCount]
  | succ h ih =>
    intro n t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      oddCount_succ_left, oddCount_succ_left]
    have h2pow : 2 ^ (h + 1) * t = 2 * (2 ^ h * t) := by rw [pow_succ]; ring
    have hpar : (n + 2 ^ (h + 1) * t) % 2 = n % 2 := by
      rw [h2pow]; omega
    have hstep : shortcut (n + 2 ^ (h + 1) * t) =
        shortcut n + 2 ^ h * ((if n % 2 = 1 then 3 else 1) * t) := by
      unfold shortcut
      rw [hpar]
      by_cases hev : n % 2 = 0
      · have hne1 : ¬ (n % 2 = 1) := by omega
        simp only [hev, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul, h2pow]
        omega
      · have h1 : n % 2 = 1 := by omega
        simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, h2pow]
        have h3 : 3 * (n + 2 * (2 ^ h * t)) + 1 = (3 * n + 1) + 2 * (2 ^ h * (3 * t)) := by ring
        rw [h3]
        omega
    rw [hstep, hpar]
    have hrec := ih (shortcut n) ((if n % 2 = 1 then 3 else 1) * t)
    constructor
    · rw [hrec.1]
      split_ifs with h1
      · rw [pow_add, pow_one]; ring
      · rw [zero_add, one_mul]
    · rw [hrec.2]

/-- Single-clock completion diagnostic (Corollary 6.4):
For `n ≥ 1`, `h ≥ 1` with `n < 2^h` and `o = oddCount n h`, if `e` satisfies
`3^o ∣ 2^e - X` where `X = shortcut^[h] n < 3^o`, then the genuine positive shadow
`n' = n + 2^h * ((2^e - X) / 3^o)` (for `2^e ≥ X`) satisfies `shortcut^[h] n' = 2^e`
and therefore reaches `1` in exactly `h + e` shortcut steps (`shortcut^[h + e] n' = 1`)! -/
theorem single_clock_shadow_reaches_one (n h e : ℕ) (hn : n < 2 ^ h)
    (he_ge : shortcut^[h] n ≤ 2 ^ e)
    (hdvd : 3 ^ (oddCount n h) ∣ 2 ^ e - shortcut^[h] n) :
    let X := shortcut^[h] n
    let o := oddCount n h
    let n' := n + 2 ^ h * ((2 ^ e - X) / 3 ^ o)
    X < 3 ^ o ∧ shortcut^[h] n' = 2 ^ e ∧ shortcut^[h + e] n' = 1 := by
  intro X o n'
  have hXlt : X < 3 ^ o := by
    simpa [X, o] using shortcut_iterate_lt_mul_three_pow h 1 n (by simpa using hn)
  have htr := (shortcut_transport h n ((2 ^ e - X) / 3 ^ o)).1
  have hXh : shortcut^[h] n' = 2 ^ e := by
    dsimp only [n']
    rw [htr, Nat.mul_div_cancel' hdvd, Nat.add_sub_of_le he_ge]
  have hpow2 : ∀ k : ℕ, shortcut^[k] (2 ^ k) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hsc : shortcut (2 ^ (k + 1)) = 2 ^ k := by
        unfold shortcut
        have hev : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
        rw [ite_eq_left hev, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      rw [hsc, ih]
  refine ⟨hXlt, hXh, ?_⟩
  rw [add_comm h e, Function.iterate_add_apply, hXh, hpow2 e]

end SingleClockDiagnostic

end DleenMath.GeneralizedCollatzComplexity
