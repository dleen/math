import DleenMath.IntervalEndpoints.MahlerReciprocal
import DiophantineApproximation.ComplexityTranscendence

/-!
# Transcendence of real Morse values at reciprocal integers

The specialization result here uses the proved Adamczewski–Bugeaud complexity
criterion. Nishioka's formal-function theorem alone is not a specialization
theorem. Binary block factorization gives at most four dyadic two-tile windows
per offset, hence the required linear complexity bound.
-/

namespace DleenMath.IntervalEndpoints
open Filter

/-- At dyadic lengths the Morse word, and every letterwise image of it, has
at most four factors per possible offset within a dyadic block. -/
theorem morseSign_complexity_dyadic {α : Type*}
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1) (f : ℤ → α) (k : ℕ) :
    Function.complexity (fun n => f (morseSign c n)) (2 ^ k) ≤ 4 * 2 ^ k := by
  classical
  let L := 2 ^ k
  have hL : 0 < L := by dsimp [L]; positivity
  let tail := morseSign (fun h => c (k + h))
  let ε : Bool → ℤ := fun b => if b then 1 else -1
  have he (j : ℕ) : ε (decide (tail j = 1)) = tail j := by
    have hs : tail j = 1 ∨ tail j = -1 :=
      mul_self_eq_one_iff.mp (morseSign_sq _ (fun h => hc (k + h)) j)
    rcases hs with h | h <;> simp [ε, h]
  let g : Fin L × Bool × Bool → List α := fun z => List.ofFn fun t : Fin L =>
    f (morseSign c ((z.1.val + t.val) % L) *
      ε (if z.1.val + t.val < L then z.2.1 else z.2.2))
  have hsub : Function.factors (fun n => f (morseSign c n)) L ⊆ Set.range g := by
    rintro _ ⟨i, rfl⟩
    let r := i % L
    let j := i / L
    have hr : r < L := Nat.mod_lt _ hL
    have hi : i = L * j + r := by
      have h := Nat.mod_add_div i L
      dsimp [r, j]
      omega
    refine ⟨(⟨r, hr⟩, decide (tail j = 1), decide (tail (j + 1) = 1)), ?_⟩
    apply congrArg List.ofFn
    funext t
    dsimp [g, Function.factor]
    apply congrArg f
    by_cases ht : r + t.val < L
    · rw [ite_eq_left ht, he, Nat.mod_eq_of_lt ht]
      have hidx : i + t.val = 2 ^ k * j + (r + t.val) := by dsimp [L] at hi; omega
      rw [hidx, morseSign_block_factorization c k j _ ht]
    · have hge : L ≤ r + t.val := by omega
      have hlt : r + t.val - L < L := by omega
      have hmod : (r + t.val) % L = r + t.val - L := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      rw [ite_eq_right ht, he, hmod]
      have hidx : i + t.val = 2 ^ k * (j + 1) + (r + t.val - L) := by
        rw [Nat.mul_add, Nat.mul_one]
        dsimp [L] at hi ⊢
        omega
      rw [hidx, morseSign_block_factorization c k (j + 1) _ hlt]
  have hcard : (Set.range g).ncard ≤ 4 * L := by
    have h := Set.ncard_image_le (f := g) (s := Set.univ)
    simpa [Set.image_univ, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm,
      mul_left_comm, mul_assoc] using h
  exact (Set.ncard_le_ncard hsub (Set.finite_range g)).trans hcard

/-- The ordinary binary digits attached to the signs, placed in base `q`. -/
def morseReciprocalDigit (c : ℕ → ℤ) (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : Fin q :=
  ⟨if morseSign c n = 1 then 0 else 1, by split_ifs <;> omega⟩

private theorem morseReciprocalDigit_value
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1) (q : ℕ) (hq : 2 ≤ q) :
    morseProduct c (1 / (q : ℝ)) =
      (1 - 1 / (q : ℝ))⁻¹ - 2 * (q : ℝ) * Real.ofDigits (morseReciprocalDigit c q hq) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hx : ‖(1 / (q : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_lt_one hqpos).mpr (by exact_mod_cast (by omega : 1 < q))
  rw [morse_product_eq_series c hc _ hx]
  have hterm (n : ℕ) : (morseSign c n : ℝ) * (1 / (q : ℝ)) ^ n =
      (1 / (q : ℝ)) ^ n - 2 * (q : ℝ) * Real.ofDigitsTerm (morseReciprocalDigit c q hq) n := by
    have hs : morseSign c n = 1 ∨ morseSign c n = -1 :=
      mul_self_eq_one_iff.mp (morseSign_sq c hc n)
    rcases hs with h | h
    · simp [Real.ofDigitsTerm, morseReciprocalDigit, h]
    · simp [Real.ofDigitsTerm, morseReciprocalDigit, h, pow_succ]
      field_simp
      ring
  simp_rw [hterm]
  have hg : Summable (fun n : ℕ => (1 / (q : ℝ)) ^ n) :=
    summable_geometric_of_norm_lt_one hx
  have hd : Summable (fun n : ℕ => 2 * (q : ℝ) *
      Real.ofDigitsTerm (morseReciprocalDigit c q hq) n) :=
    (Real.summable_ofDigitsTerm (digits := morseReciprocalDigit c q hq)).mul_left _
  rw [hg.tsum_sub hd]
  rw [tsum_mul_left]
  rw [tsum_geometric_of_norm_lt_one hx]
  rfl

/-- Every nonperiodic generalized Morse product is transcendental at every
reciprocal integer point in the real unit interval. -/
theorem morseProduct_reciprocal_transcendental
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (hminus : ¬ ∃ K, ∀ k ≥ K, c k = 1) (q : ℕ) (hq : 2 ≤ q) :
    Transcendental ℚ (morseProduct c (1 / (q : ℝ))) := by
  let a := morseReciprocalDigit c q hq
  have hper : ¬ Function.IsEventuallyPeriodic a := by
    rintro ⟨N, d, hd, hper⟩
    apply hminus
    apply morseSign_eventually_plus_of_eventually_periodic c hc N d hd
    intro n hn
    have h := congrArg Fin.val (hper n hn)
    dsimp [a, morseReciprocalDigit] at h
    have hs (n : ℕ) : morseSign c n = 1 ∨ morseSign c n = -1 :=
      mul_self_eq_one_iff.mp (morseSign_sq c hc n)
    rcases hs (n + d) with h' | h' <;> rcases hs n with h'' | h'' <;> simp_all
  have hcomplex : ∃ᶠ n in atTop, (Function.complexity a n : ℝ) ≤ 4 * n := by
    apply frequently_atTop.mpr
    intro N
    refine ⟨2 ^ N, (Nat.lt_two_pow_self : N < 2 ^ N).le, ?_⟩
    let f : ℤ → Fin q := fun z => ⟨if z = 1 then 0 else 1, by split_ifs <;> omega⟩
    exact_mod_cast morseSign_complexity_dyadic c hc f N
  have ht : Transcendental ℚ (Real.ofDigits a) :=
    Real.transcendental_ofDigits_of_frequently_complexity_le hq hper hcomplex
  intro halg
  apply ht
  have h := morseReciprocalDigit_value c hc q hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have heq : Real.ofDigits a =
      ((1 - 1 / (q : ℝ))⁻¹ - morseProduct c (1 / (q : ℝ))) / (2 * (q : ℝ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hq0)).mpr
    dsimp [a]
    nlinarith
  rw [heq]
  have hconst := (isAlgebraic_ratCast ℚ ((1 - 1 / (q : ℚ))⁻¹) :
    IsAlgebraic ℚ (((1 - 1 / (q : ℚ))⁻¹ : ℚ) : ℝ))
  have hden := (isAlgebraic_ratCast ℚ (2 * q : ℚ) :
    IsAlgebraic ℚ ((2 * q : ℚ) : ℝ))
  push_cast at hconst hden
  rw [div_eq_mul_inv]
  exact (hconst.sub halg).mul hden.inv

/-- The paired Morse real values are also transcendental at `1/q`, with
distinct positive gap lengths and infinitely many negative input signs. -/
theorem pairedMorseValue_reciprocal_transcendental
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (hminus : ¬ ∃ K, ∀ k ≥ K, c k = 1)
    (q g₀ g₁ : ℕ) (hq : 2 ≤ q) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (hne : g₀ ≠ g₁) :
    Transcendental ℚ (pairedMorseValue c (1 / (q : ℝ)) g₀ g₁) := by
  let z : ℚ := 1 / q
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z < 1 := by
    dsimp [z]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < q))
  have hs : 0 < g₀ + g₁ := by omega
  have hpow : 2 ≤ q ^ (g₀ + g₁) := hq.trans (Nat.le_pow hs)
  have htrans : Transcendental ℚ (morseProduct c ((z : ℝ) ^ (g₀ + g₁))) := by
    simpa [z, one_div_pow] using
      morseProduct_reciprocal_transcendental c hc hminus (q ^ (g₀ + g₁)) hpow
  have hnorm : ‖(z : ℝ) ^ (g₀ + g₁)‖ < 1 := by
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hz)]
    exact pow_lt_one₀ (by exact_mod_cast hz.le) (by exact_mod_cast hz1) (by omega)
  let a : ℚ := (2 + z ^ g₀ + z ^ g₁) / (2 * (1 - z ^ (g₀ + g₁)))
  let b : ℚ := (z ^ g₁ - z ^ g₀) / 2
  have hb : b ≠ 0 := by
    dsimp [b]
    apply div_ne_zero _ (by norm_num)
    exact sub_ne_zero.mpr (fun h => hne ((pow_right_injective₀ hz (ne_of_lt hz1)) h).symm)
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hform : pairedMorseValue c (z : ℝ) g₀ g₁ =
      (a : ℝ) - (b : ℝ) * morseProduct c ((z : ℝ) ^ (g₀ + g₁)) := by
    simpa [a, b] using paired_morse_value c hc (z : ℝ) g₀ g₁ hnorm
  intro halg
  apply htrans
  have heq : morseProduct c ((z : ℝ) ^ (g₀ + g₁)) =
      ((a : ℝ) - pairedMorseValue c (z : ℝ) g₀ g₁) / (b : ℝ) := by
    apply (eq_div_iff hbR).mpr
    rw [hform]
    ring
  rw [heq]
  rw [div_eq_mul_inv]
  have hA : IsAlgebraic ℚ (a : ℝ) := isAlgebraic_ratCast ℚ a
  have hB : IsAlgebraic ℚ (b : ℝ) := isAlgebraic_ratCast ℚ b
  have hpa : IsAlgebraic ℚ (pairedMorseValue c (z : ℝ) g₀ g₁) := by
    simpa [z] using halg
  exact (hA.sub hpa).mul hB.inv

end DleenMath.IntervalEndpoints
