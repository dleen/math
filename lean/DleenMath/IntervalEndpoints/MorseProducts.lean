import DleenMath.IntervalEndpoints.MorseSigns

/-!
# Generalized Morse products and paired-gap values

The analytic identities hold in every complete normed field, hence in
particular in the real and the 2-adic evaluations used in Paper 18.
-/
namespace DleenMath.IntervalEndpoints
open Filter
open scoped BigOperators Topology

/-- Adding a new high binary digit multiplies the corresponding sign. -/
theorem morseSign_add_two_pow (c : ℕ → ℤ) (K j : ℕ) (hj : j < 2 ^ K) :
    morseSign c (2 ^ K + j) = c K * morseSign c j := by
  have h := morseSign_block_factorization c K 1 j hj
  have htail : morseSign (fun h => c (K + h)) 1 = c K := by
    simpa using morseSign_two_pow (fun h => c (K + h)) 0
  simpa only [mul_one, htail, mul_comm, one_mul] using h

/-- The finite signed Euler product is the dyadic prefix of the sign series. -/
theorem morse_finite_product {F : Type*} [CommRing F] (c : ℕ → ℤ) (x : F) (K : ℕ) :
    (∏ k ∈ Finset.range K, (1 + (c k : F) * x ^ (2 ^ k))) =
      ∑ j ∈ Finset.range (2 ^ K), (morseSign c j : F) * x ^ j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, ih, pow_succ,
      show 2 ^ K * 2 = 2 ^ K + 2 ^ K by omega, Finset.sum_range_add]
    have hhigh : (∑ j ∈ Finset.range (2 ^ K),
        (morseSign c (2 ^ K + j) : F) * x ^ (2 ^ K + j)) =
        (∑ j ∈ Finset.range (2 ^ K), (morseSign c j : F) * x ^ j) *
          ((c K : F) * x ^ (2 ^ K)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [morseSign_add_two_pow c K j (Finset.mem_range.mp hj), Int.cast_mul, pow_add]
      ring
    rw [hhigh]
    ring

/-- The infinite signed Euler product. -/
noncomputable def morseProduct {F : Type*} [NormedField F] (c : ℕ → ℤ) (x : F) : F :=
  ∏' k : ℕ, (1 + (c k : F) * x ^ (2 ^ k))

/-- Absolute convergence of the sign series in the open unit disk. -/
theorem morse_series_summable {F : Type*} [NormedField F] [CompleteSpace F]
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1) (x : F) (hx : ‖x‖ < 1) :
    Summable (fun j : ℕ => (morseSign c j : F) * x ^ j) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx)
  intro j
  have hs := morseSign_sq c hc j
  have hsign : morseSign c j = 1 ∨ morseSign c j = -1 := mul_self_eq_one_iff.mp hs
  rcases hsign with h | h <;> simp [h, norm_pow]

/-- Absolute convergence of the signed product in the open unit disk. -/
theorem morse_product_multipliable {F : Type*} [NormedField F] [CompleteSpace F]
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1) (x : F) (hx : ‖x‖ < 1) :
    Multipliable (fun k : ℕ => 1 + (c k : F) * x ^ (2 ^ k)) := by
  apply multipliable_one_add_of_summable
  have hgeom := summable_geometric_of_lt_one (norm_nonneg x) hx
  have hinj : Function.Injective (fun k : ℕ => 2 ^ k) := by
    exact (strictMono_nat_of_lt_succ (by intro k; rw [pow_succ]; have := Nat.two_pow_pos k; omega)).injective
  have hd := hgeom.comp_injective hinj
  convert hd using 1
  ext k
  rcases hc k with h | h <;> simp [h, norm_pow]

/-- The product and the sign series have the same value, with both
convergences proved rather than supplied as hypotheses. -/
theorem morse_product_eq_series {F : Type*} [NormedField F] [CompleteSpace F]
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1) (x : F) (hx : ‖x‖ < 1) :
    morseProduct c x = ∑' j : ℕ, (morseSign c j : F) * x ^ j := by
  have hs := morse_series_summable c hc x hx
  have hp := morse_product_multipliable c hc x hx
  have htwo : Tendsto (fun K : ℕ => 2 ^ K) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.lt_two_pow_self.le) tendsto_id
  have ht := hs.hasSum.tendsto_sum_nat.comp htwo
  have htprod : Tendsto (fun K : ℕ =>
      ∏ k ∈ Finset.range K, (1 + (c k : F) * x ^ (2 ^ k))) atTop
      (𝓝 (∑' j : ℕ, (morseSign c j : F) * x ^ j)) := by
    simpa only [Function.comp_def, morse_finite_product] using ht
  exact (hp.hasProd_iff_tendsto_nat.mpr htprod).tprod_eq

/-- The paired calendar contribution in `lem:gaps-morse-value`. -/
noncomputable def pairedMorseValue {F : Type*} [NormedField F]
    (c : ℕ → ℤ) (z : F) (g₀ g₁ : ℕ) : F :=
  ∑' j : ℕ, (z ^ (g₀ + g₁)) ^ j *
    (1 + z ^ (if morseSign c j = 1 then g₀ else g₁))

/-- The exact infinite paired-gap formula in `lem:gaps-morse-value`.
This includes the 2-adic evaluation whenever `‖z‖<1`. -/
theorem paired_morse_value {F : Type*} [NormedField F] [CompleteSpace F]
    [CharZero F] (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (z : F) (g₀ g₁ : ℕ) (hx : ‖z ^ (g₀ + g₁)‖ < 1) :
    pairedMorseValue c z g₀ g₁ =
      (2 + z ^ g₀ + z ^ g₁) / (2 * (1 - z ^ (g₀ + g₁))) -
        (z ^ g₁ - z ^ g₀) / 2 * morseProduct c (z ^ (g₀ + g₁)) := by
  let x := z ^ (g₀ + g₁)
  let a := (2 + z ^ g₀ + z ^ g₁) / 2
  let b := (z ^ g₁ - z ^ g₀) / 2
  have hgeom := summable_geometric_of_norm_lt_one hx
  have hsign := morse_series_summable c hc x hx
  have hterm (j : ℕ) : x ^ j * (1 + z ^ (if morseSign c j = 1 then g₀ else g₁)) =
      a * x ^ j - b * ((morseSign c j : F) * x ^ j) := by
    have hs : morseSign c j = 1 ∨ morseSign c j = -1 :=
      mul_self_eq_one_iff.mp (morseSign_sq c hc j)
    rcases hs with h | h <;> simp only [h] <;> norm_num <;> dsimp [a, b] <;> ring
  unfold pairedMorseValue
  change (∑' j : ℕ, x ^ j * (1 + z ^ (if morseSign c j = 1 then g₀ else g₁))) = _
  simp_rw [hterm]
  rw [Summable.tsum_sub (hgeom.mul_left a) (hsign.mul_left b),
    tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one hx,
    ← morse_product_eq_series c hc x hx]
  dsimp [a, b, x]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The rationality equivalence in `lem:gaps-morse-value`, for rational
`z` in the unit interval. The norm condition chooses the evaluation field. -/
theorem paired_morse_value_rational_iff {F : Type*} [NormedField F] [CompleteSpace F]
    [CharZero F] (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (z : ℚ) (hz : 0 < z) (hz₁ : z < 1) (g₀ g₁ : ℕ) (hne : g₀ ≠ g₁)
    (hx : ‖(z : F) ^ (g₀ + g₁)‖ < 1) :
    (∃ q : ℚ, pairedMorseValue c (z : F) g₀ g₁ = (q : F)) ↔
      ∃ q : ℚ, morseProduct c ((z : F) ^ (g₀ + g₁)) = (q : F) := by
  let a : ℚ := (2 + z ^ g₀ + z ^ g₁) / (2 * (1 - z ^ (g₀ + g₁)))
  let b : ℚ := (z ^ g₁ - z ^ g₀) / 2
  have hb : b ≠ 0 := by
    dsimp [b]
    apply div_ne_zero _ (by norm_num)
    exact sub_ne_zero.mpr (fun h => hne ((pow_right_injective₀ hz (ne_of_lt hz₁)) h).symm)
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hform : pairedMorseValue c (z : F) g₀ g₁ = (a : F) -
      (b : F) * morseProduct c ((z : F) ^ (g₀ + g₁)) := by
    simpa [a, b] using paired_morse_value c hc (z : F) g₀ g₁ hx
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(a - q) / b, ?_⟩
    push_cast
    apply (eq_div_iff hbF).mpr
    rw [hform] at hq
    linear_combination -hq
  · rintro ⟨q, hq⟩
    refine ⟨a - b * q, ?_⟩
    rw [hform, hq]
    push_cast
    rfl

end DleenMath.IntervalEndpoints
