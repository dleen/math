import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Uniform cycle arithmetic for the monomial and dyadic constructions. -/

namespace AllRankSpinAcceptability.Cycles

open Function Finset
open scoped BigOperators

/-- A cycle has both signs exactly when its scalar product is one and its
length is even. More generally e is the possible real eigenvalue of the cycle. -/
def CycleEigenvalue (length : ℕ) (phase e : ℤ) : Prop := e ^ length = phase

theorem positive_sign (l : ℕ) (p : ℤ) : CycleEigenvalue l p 1 ↔ p = 1 := by
  simp [CycleEigenvalue, eq_comm]

theorem paired_cycle_signs (l : ℕ) (he : Even l) :
    CycleEigenvalue l 1 1 ∧ CycleEigenvalue l 1 (-1) := by
  exact ⟨by simp [CycleEigenvalue], he.neg_one_pow⟩

/-- Closure of the weighted cyclic eigenvector recurrence. The last
coordinate represents the return to the first coordinate of the cycle. -/
theorem weighted_cycle_recurrence {K : Type*} [Field K] (n : ℕ)
    (z : ℕ → K) (e : K) (he : e ≠ 0) :
    (∃ v : ℕ → K, v 0 ≠ 0 ∧ v n = v 0 ∧ ∀ i < n, e * v (i+1) = z i * v i) ↔
      e ^ n = ∏ i ∈ range n, z i := by
  constructor
  · rintro ⟨v, hv, close, step⟩
    have inv : ∀ k ≤ n, e ^ k * v k = (∏ i ∈ range k, z i) * v 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [pow_succ, mul_assoc, step k (by omega), mul_left_comm,
          ih (by omega), prod_range_succ]
        ring
    apply mul_right_cancel₀ hv
    simpa only [close] using inv n le_rfl
  · intro close
    let v : ℕ → K := fun k => (e ^ k)⁻¹ * ∏ i ∈ range k, z i
    have hv : v 0 = 1 := by simp [v]
    refine ⟨v, by simp [hv], ?_, ?_⟩
    · simp [v, hv, ← close, he]
    · intro i _
      dsimp [v]
      rw [pow_succ, mul_inv_rev, prod_range_succ]
      linear_combination ((e ^ i)⁻¹ * (∏ k ∈ range i, z k) * z i) * mul_inv_cancel₀ he

/-- A cycle closed under fixed-point-free opposition has product one
for every set of phases that is inverted by opposition. -/
theorem opposed_cycle_product {ι K : Type*} [CommGroup K] (s : Finset ι)
    (o : ι → ι) (phase : ι → K)
    (inv : Function.Involutive o) (free : ∀ i, o i ≠ i)
    (closed : ∀ i ∈ s, o i ∈ s) (reciprocal : ∀ i, phase (o i) = (phase i)⁻¹) :
    ∏ i ∈ s, phase i = 1 := by
  apply Finset.prod_involution (fun i _ => o i)
  · intro i _
    simp [reciprocal]
  · exact fun i _ _ => free i
  · exact closed
  · exact fun i _ => inv i

/-- Opposition preserves the orbit after attaching an odd-period label.
The iterate equation and opposition's commutation are sufficient. -/
theorem odd_factor_preserves_opposition {α β : Type*} (f o : α → α) (g : β → β)
    (comm : Function.Commute f o) (inv : Function.Involutive o)
    (x : α) (y : β) (r m : ℕ) (hit : f^[r] x = o x)
    (period : g^[m] y = y) (hm : Odd m) :
    (fun z : α × β => (f z.1, g z.2))^[r * m] (x, y) = (o x, y) := by
  have liftIter (n : ℕ) : ∀ a b,
      (fun z : α × β => (f z.1, g z.2))^[n] (a, b) = (f^[n] a, g^[n] b) := by
    induction n with
    | zero => simp
    | succ n ih => intro a b; simp [iterate_succ_apply', ih]
  rw [liftIter]
  congr 1
  · rw [iterate_mul]
    let h := f^[r]
    have hh : h (h x) = x := by
      change f^[r] (f^[r] x) = x
      rw [hit, (comm.iterate_left r).eq, hit, inv x]
    have periodic : ∀ j : ℕ, h^[2 * j] x = x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Nat.mul_succ, iterate_add_apply]
        simpa [iterate_succ_apply', hh] using ih
    obtain ⟨j, rfl⟩ := hm
    change h^[2 * j + 1] x = o x
    rw [iterate_succ_apply', periodic]
    exact hit
  · rw [Nat.mul_comm, iterate_mul]
    clear hit
    induction r with
    | zero => rfl
    | succ r ih => rw [iterate_succ_apply', ih, period]

/-- An odd multiple of the halfway residue is again the halfway residue. -/
theorem odd_half (a m : ℕ) (hm : Odd m) :
    ((2 ^ a * m : ℕ) : ZMod (2 ^ (a + 1))) = (2 ^ a : ℕ) := by
  obtain ⟨k, rfl⟩ := hm
  rw [show 2 ^ a * (2 * k + 1) = 2 ^ (a + 1) * k + 2 ^ a by rw [pow_succ]; ring]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- Any nonzero translation on a cyclic two-power set reaches opposition. -/
theorem translation_reaches_opposition (a step : ℕ)
    (nonzero : (step : ZMod (2 ^ (a + 1))) ≠ 0) :
    ∃ r : ℕ, ((r * step : ℕ) : ZMod (2 ^ (a + 1))) = (2 ^ a : ℕ) := by
  have hstep : step ≠ 0 := by
    rintro rfl
    exact nonzero Nat.cast_zero
  obtain ⟨v, m, hm, hs⟩ := Nat.exists_eq_two_pow_mul_odd hstep
  have hv : v ≤ a := by
    by_contra! hn
    apply nonzero
    rw [ZMod.natCast_eq_zero_iff, hs]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) m
  refine ⟨2 ^ (a - v), ?_⟩
  rw [hs, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hv]
  exact odd_half a m hm

/-- In the alternate q ≡ −1 model the two parity classes cannot both
have zero translation step. The labels within each class have size 2^(a+1). -/
theorem alternate_reaches_opposition (a j : ℕ) (k : ZMod (2 ^ (a + 1)))
    (ha : 1 ≤ a) (hj : Odd j) :
    ∃ r : ℕ, (r : ZMod (2 ^ (a + 1))) * (k + j) = (2 ^ a : ℕ) ∨
      (r : ZMod (2 ^ (a + 1))) * (k - j) = (2 ^ a : ℕ) := by
  let D := 2 ^ (a + 1)
  have : NeZero D := ⟨pow_ne_zero _ (by decide)⟩
  have h (s : ZMod D) (hs : s ≠ 0) :
      ∃ r : ℕ, (r : ZMod D) * s = (2 ^ a : ℕ) := by
    have hn : (s.val : ZMod D) ≠ 0 := by simpa using hs
    obtain ⟨r, hr⟩ := translation_reaches_opposition a s.val hn
    exact ⟨r, by simpa [Nat.cast_mul] using hr⟩
  by_cases hp : k + j = 0
  · have hn : k - j ≠ 0 := by
      intro hz
      have ht : (k + j) - (k - j) = ((2 * j : ℕ) : ZMod D) := by
        push_cast
        ring
      rw [hp, hz, sub_zero, eq_comm, ZMod.natCast_eq_zero_iff] at ht
      have h4 : 4 ∣ 2 * j := (show 2 ^ 2 ∣ D from pow_dvd_pow 2 (by omega)).trans ht
      obtain ⟨m, hm⟩ := hj
      omega
    obtain ⟨r, hr⟩ := h _ hn
    exact ⟨r, Or.inr hr⟩
  · obtain ⟨r, hr⟩ := h _ hp
    exact ⟨r, Or.inl hr⟩

/-- Use unreduced natural labels, then reduce the endpoint modulo 2^(a+1). -/
def affineStep (Q j x : ℕ) := Q * x + j

private theorem affine_displacement (Q j n x y : ℕ) :
    (affineStep Q j)^[n] (x + y) = (affineStep Q j)^[n] x + Q ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, pow_succ]
    unfold affineStep
    ring

/-- Doubling the length of an affine iterate multiplies its displacement
by 1 + Q^n. For Q ≡ 1 mod 4 this increases its two-adic valuation by one. -/
theorem affine_double (Q j x n v m : ℕ) (hQ : Q ≡ 1 [MOD 4])
    (hm : Odd m) (hit : (affineStep Q j)^[n] x = x + 2 ^ v * m) (r : ℕ) :
    ∃ u : ℕ, Odd u ∧ (affineStep Q j)^[n * 2 ^ r] x = x + 2 ^ (v + r) * u := by
  induction r with
  | zero => exact ⟨m, hm, by simpa using hit⟩
  | succ r ih =>
    obtain ⟨u, hu, h⟩ := ih
    have hpow : Q ^ (n * 2 ^ r) % 4 = 1 := by
      simpa [Nat.ModEq] using hQ.pow (n * 2 ^ r)
    let k := Q ^ (n * 2 ^ r) / 4
    have hk : Q ^ (n * 2 ^ r) = 4 * k + 1 := by dsimp [k]; omega
    refine ⟨u * (2 * k + 1), hu.mul ⟨k, rfl⟩, ?_⟩
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two, iterate_add_apply]
    rw [h, affine_displacement, h, hk, ← Nat.add_assoc v r 1, pow_succ]
    ring

/-- The main affine model, Q ≡ 1 mod 4. It suffices that Q is nontrivial
modulo the label set; the offset is arbitrary. -/
theorem affine_one_mod_four (a Q j : ℕ) (hQ : Q ≡ 1 [MOD 4])
    (move : (Q : ZMod (2 ^ (a + 1))) ≠ 1) :
    ∃ x n : ℕ, ((affineStep Q j)^[n] x : ZMod (2 ^ (a + 1))) =
      (x : ZMod (2 ^ (a + 1))) + (2 ^ a : ℕ) := by
  have hpos : 0 < Q := by
    have : Q % 4 = 1 := hQ
    omega
  have someMove : ∃ x δ : ℕ, affineStep Q j x = x + δ ∧
      (δ : ZMod (2 ^ (a + 1))) ≠ 0 := by
    by_cases hj : (j : ZMod (2 ^ (a + 1))) = 0
    · refine ⟨1, Q - 1 + j, ?_, ?_⟩
      · simp [affineStep]; omega
      · rw [Nat.cast_add, hj, add_zero, Nat.cast_sub (by omega), Nat.cast_one]
        exact sub_ne_zero.mpr move
    · exact ⟨0, j, by simp [affineStep], hj⟩
  obtain ⟨x, δ, hx, hn⟩ := someMove
  have hz : δ ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  obtain ⟨v, m, hm, hδ⟩ := Nat.exists_eq_two_pow_mul_odd hz
  have hv : v ≤ a := by
    by_contra! h
    apply hn
    rw [ZMod.natCast_eq_zero_iff, hδ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) m
  obtain ⟨u, hu, he⟩ := affine_double Q j x 1 v m hQ hm (by simpa [hδ] using hx) (a-v)
  refine ⟨x, 1 * 2 ^ (a-v), ?_⟩
  rw [he, Nat.add_sub_of_le hv, Nat.cast_add, odd_half a u hu]

/-- The affine model with Q ≡ 3 mod 4. The determinant-even offset is
odd and the first double has displacement j(Q+1). -/
theorem affine_three_mod_four (a Q j : ℕ) (hQ : Q ≡ 3 [MOD 4]) (hj : Odd j)
    (notOpposite : ¬ 2 ^ (a + 1) ∣ Q + 1) :
    ∃ n : ℕ, ((affineStep Q j)^[n] 0 : ZMod (2 ^ (a + 1))) = (2 ^ a : ℕ) := by
  obtain ⟨v, m, hm, hδ⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero Q)
  change Q + 1 = 2 ^ v * m at hδ
  have hv : v ≤ a := by
    by_contra! h
    apply notOpposite
    rw [hδ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) m
  have hs : (affineStep Q j)^[2] = affineStep (Q ^ 2) ((Q + 1) * j) := by
    funext x
    simp [iterate_succ_apply', affineStep, pow_succ]
    ring
  have hQ2 : Q ^ 2 ≡ 1 [MOD 4] := (hQ.pow 2).trans (by decide)
  obtain ⟨u, hu, he⟩ :=
    affine_double (Q ^ 2) ((Q + 1) * j) 0 1 v (m * j) hQ2 (hm.mul hj)
      (by simp [affineStep, hδ, Nat.mul_assoc]) (a - v)
  refine ⟨2 * (1 * 2 ^ (a - v)), ?_⟩
  rw [iterate_mul, hs, he, zero_add, Nat.add_sub_of_le hv, odd_half a u hu]

section Dyadic

local notation "𝔽₂" => ZMod 2

/-- A shift of (X+1)² has nonzero coordinates a and a+2 in the cyclic
code. The following proves that this code separates all labels. -/
def squareGenerator {d : ℕ} (a i : ZMod d) : 𝔽₂ :=
  if i = a ∨ i = a + 2 then 1 else 0

theorem square_code_separates (d : ℕ) (hd : 4 < d) (i j : ZMod d) (diff : i ≠ j) :
    ∃ a : ZMod d, squareGenerator a i ≠ squareGenerator a j := by
  by_cases same : j = i + 2
  · have other : j ≠ i - 2 := by
      intro contra
      have hz : (4 : ZMod d) = 0 := by linear_combination contra - same
      have hdiv : d ∣ 4 := (ZMod.natCast_eq_zero_iff 4 d).mp hz
      exact Nat.not_dvd_of_pos_of_lt (by decide) hd hdiv
    refine ⟨i-2, ?_⟩
    simp [squareGenerator, other, diff.symm]
  · exact ⟨i, by simp [squareGenerator, diff.symm, same]⟩

/-- The binary Hasse derivative coefficient functions at 1, for orders 1 and 2. -/
def low (i : ℕ) : 𝔽₂ := if i % 2 = 1 then 1 else 0
def high (i : ℕ) : 𝔽₂ := if 2 ≤ i % 4 then 1 else 0

def foldCode (l : ℕ) (w : ℕ → 𝔽₂) (k r : ℕ) : 𝔽₂ :=
  ∑ t ∈ range l, w (r + k * t)

theorem fold_first_derivative (k l : ℕ) (hk : 2 ∣ k) (w : ℕ → 𝔽₂) :
    ∑ r ∈ range k, ∑ t ∈ range l, low (r + k * t) * w (r + k * t) =
      ∑ r ∈ range k, low r * foldCode l w k r := by
  have h r t : low (r + k * t) = low r := by
    have hz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hk t)
    simp [low, Nat.add_mod r (k * t) 2, hz]
  simp only [h, foldCode, mul_sum]

theorem fold_second_derivative (k l : ℕ) (hk : 4 ∣ k) (w : ℕ → 𝔽₂) :
    ∑ r ∈ range k, ∑ t ∈ range l, high (r + k * t) * w (r + k * t) =
      ∑ r ∈ range k, high r * foldCode l w k r := by
  have h r t : high (r + k * t) = high r := by
    have hz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hk t)
    simp [high, Nat.add_mod r (k * t) 4, hz]
  simp only [h, foldCode, mul_sum]

private theorem high_all_ones (m : ℕ) : ∑ r ∈ range (4 * m), high r = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega]
    simp only [sum_range_succ, ih]
    simp [high]
    decide

private theorem low_all_ones (m : ℕ) : ∑ r ∈ range (4 * m), low r = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega]
    simp only [sum_range_succ, ih]
    have h0 : (4*m) % 2 ≠ 1 := by omega
    have h1 : (4*m+1) % 2 = 1 := by omega
    have h3 : (4*m+1+1+1) % 2 = 1 := by omega
    simp [low, h0, h1, h3]
    decide

private theorem low_all_ones_two (m : ℕ) : ∑ r ∈ range (4 * m + 2), low r = 1 := by
  rw [show 4*m+2 = 4*m+1+1 by omega, sum_range_succ, sum_range_succ, low_all_ones]
  have h0 : (4*m) % 2 ≠ 1 := by omega
  have h1 : (4*m+1) % 2 = 1 := by omega
  simp [low, h0, h1]

/-- For the cycles of an even shift, k is the gcd and l the common cycle
length. A witness-negative word has first Hasse derivative zero and second
Hasse derivative one. There is a positive-product cycle, and if the cycle
lengths are odd then a negative-product cycle also exists. -/
theorem dyadic_cycle_products (k l : ℕ) (w : ℕ → 𝔽₂)
    (hk : 2 ∣ k) (hd : 4 ∣ k * l)
    (h₁ : ∑ r ∈ range k, ∑ t ∈ range l, low (r + k*t) * w (r + k*t) = 0)
    (h₂ : ∑ r ∈ range k, ∑ t ∈ range l, high (r + k*t) * w (r + k*t) = 1) :
    (∃ r < k, foldCode l w k r = 0) ∧
      (Odd l → ∃ r < k, foldCode l w k r = 1) := by
  rw [fold_first_derivative k l hk] at h₁
  have binary (x : 𝔽₂) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have foldConstant (b : 𝔽₂) (p : ℕ → 𝔽₂)
      (h : ∀ r < k, foldCode l w k r = b) :
      (∑ r ∈ range k, p r * foldCode l w k r) = ∑ r ∈ range k, p r * b :=
    sum_congr rfl fun r hr => by rw [h r (mem_range.mp hr)]
  constructor
  · by_contra! hn
    have ht r (hr : r < k) := (binary (foldCode l w k r)).resolve_left (hn r hr)
    by_cases h4 : 4 ∣ k
    · rw [fold_second_derivative k l h4, foldConstant 1 high ht] at h₂
      obtain ⟨m, hm⟩ := h4
      simp only [mul_one, hm, high_all_ones] at h₂
      exact zero_ne_one h₂
    · rw [foldConstant 1 low ht] at h₁
      have hm : k = 4 * (k / 4) + 2 := by omega
      simp only [mul_one] at h₁
      conv at h₁ => lhs; rw [hm]
      rw [low_all_ones_two] at h₁
      exact one_ne_zero h₁
  · intro hl
    have h4 : 4 ∣ k := by
      obtain ⟨m, hm⟩ := hk
      obtain ⟨v, hv⟩ := hl
      have hmod : (k*l) % 4 = (2*m) % 4 := by
        rw [hm, hv, Nat.mul_add, Nat.mul_one, show 2 * m * (2 * v) = 4 * (m*v) by ring]
        omega
      omega
    rw [fold_second_derivative k l h4] at h₂
    by_contra! hn
    have ht r (hr : r < k) := (binary (foldCode l w k r)).resolve_right (hn r hr)
    simp [foldConstant 0 high ht] at h₂

end Dyadic

end AllRankSpinAcceptability.Cycles
