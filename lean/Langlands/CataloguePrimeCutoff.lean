import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! # A finite-prime cutoff for the full catalogue price

The catalogue is a finite set of *full labels*.  Its support map takes values in
finite sets of rational primes; it need not be injective.  In particular the
truncated sum below never identifies labels having the same small-prime part.

The only arithmetic input is a logarithmic bound on the product of each full
support.  The four-state estimate in `first-crossing-cheap-price-upper.md`
supplies this input; this module proves the ensuing cutoff inequality, not
that dynamical estimate or a smallness assertion for the truncated sum.
-/

namespace Langlands.CataloguePrimeCutoff

open Finset

/-- The price of a support with `w` nonzero prime coordinates. -/
noncomputable def price (w : ℕ) : ℝ :=
  (1 + (w : ℝ)) * Real.log (2 + (w : ℝ))

/-- The rational-prime product, rather than an ideal norm. -/
def radical (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

/-- Small coordinates, without changing the identity of their full label. -/
noncomputable def small (s : Finset ℕ) (Z : ℝ) : Finset ℕ :=
  s.filter fun p => (p : ℝ) ≤ Z

/-- The complementary coordinates. -/
noncomputable def large (s : Finset ℕ) (Z : ℝ) : Finset ℕ :=
  s.filter fun p => ¬ (p : ℝ) ≤ Z

theorem card_small_add_card_large (s : Finset ℕ) (Z : ℝ) :
    (small s Z).card + (large s Z).card = s.card := by
  classical
  exact Finset.card_filter_add_card_filter_not _

theorem price_nonneg (w : ℕ) : 0 ≤ price w := by
  unfold price
  exact mul_nonneg (by positivity) (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) w; linarith))

theorem price_mono {u v : ℕ} (h : u ≤ v) : price u ≤ price v := by
  unfold price
  apply mul_le_mul
  · exact_mod_cast Nat.add_le_add_left h 1
  · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left h 2)
  · exact Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) u; linarith)
  · positivity

private theorem log_two_add_double_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (2 + 2 * x) ≤ 2 * Real.log (2 + x) := by
  have h₁ : Real.log (2 + 2 * x) ≤ Real.log (2 * (2 + x)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h₁
  have h₂ : Real.log 2 ≤ Real.log (2 + x) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

theorem price_double_le (u : ℕ) : price (2 * u) ≤ 4 * price u := by
  have hl := log_two_add_double_le (x := (u : ℝ)) (by positivity)
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hp' : 0 ≤ Real.log (2 + 2 * (u : ℝ)) := Real.log_nonneg (by linarith)
  unfold price
  push_cast
  calc
    (1 + 2 * (u : ℝ)) * Real.log (2 + 2 * (u : ℝ)) ≤
        (2 * (1 + (u : ℝ))) * (2 * Real.log (2 + (u : ℝ))) :=
      mul_le_mul (by linarith) hl hp' (by positivity)
    _ = 4 * ((1 + (u : ℝ)) * Real.log (2 + (u : ℝ))) := by ring

/-- The discarded coordinates incur no constant baseline when their number is
zero. This is why the tail can be made arbitrarily small. -/
theorem price_add_le (u v : ℕ) :
    price (u + v) ≤ 4 * price u + 8 * (v : ℝ) * Real.log (2 + (v : ℝ)) := by
  by_cases hv : v = 0
  · simp only [hv, add_zero, Nat.cast_zero, mul_zero, zero_mul]
    nlinarith [price_nonneg u]
  have hv₁ : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv
  have hlog : 0 ≤ Real.log (2 + (v : ℝ)) := Real.log_nonneg (by linarith)
  rcases le_total v u with h | h
  · have hp := (price_mono (show u + v ≤ 2 * u by omega)).trans (price_double_le u)
    have ht : 0 ≤ 8 * (v : ℝ) * Real.log (2 + (v : ℝ)) := by positivity
    linarith
  · have hp := (price_mono (show u + v ≤ 2 * v by omega)).trans (price_double_le v)
    have hprice : price v ≤ 2 * (v : ℝ) * Real.log (2 + (v : ℝ)) := by
      unfold price
      nlinarith [mul_nonneg (sub_nonneg.mpr hv₁) hlog]
    nlinarith [price_nonneg u]

/-- A product bound controls the number of coordinates beyond an arbitrary
positive real cutoff. -/
theorem large_card_mul_log_le (s : Finset ℕ)
    (hprime : ∀ p ∈ s, Nat.Prime p) {Z : ℝ} (hZ : 0 < Z) :
    ((large s Z).card : ℝ) * Real.log Z ≤ Real.log (radical s : ℝ) := by
  classical
  have hlog : ∀ p ∈ s, 0 ≤ Real.log (p : ℝ) := by
    intro p hp
    apply Real.log_nonneg
    exact_mod_cast (hprime p hp).one_le
  have hprod : Real.log (radical s : ℝ) = ∑ p ∈ s, Real.log (p : ℝ) := by
    unfold radical
    push_cast
    exact Real.log_prod fun p hp => by exact_mod_cast (hprime p hp).ne_zero
  rw [hprod]
  calc
    ((large s Z).card : ℝ) * Real.log Z = ∑ _p ∈ large s Z, Real.log Z := by
      simp
    _ ≤ ∑ p ∈ large s Z, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hZ (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2))
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact hlog p hp

/-- The actual exponential cutoff of equation (3). Division at `d = 0` is
harmless: the associated catalogue sum is empty. -/
noncomputable def cutoff (A J : ℝ) (d : ℕ) : ℝ :=
  Real.exp (A * (d : ℝ) * Real.log (2 + J / d))

private theorem half_le_log_two_add {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) ≤ Real.log (2 + x) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
  norm_num at h
  exact h.trans (Real.log_le_log (by norm_num) (by linarith))

/-- Scalar tail estimate. The constant is uniform in `A`, `J`, `d`, and `v`.
No comparison between the number of labels and the height is required. -/
theorem tail_term_le {C A J d v : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hJ : 0 ≤ J) (hd : 0 < d) (hv : 0 ≤ v)
    (hbudget : v * (A * d * Real.log (2 + J / d)) ≤ C * J) :
    v * Real.log (2 + v) ≤ C * (4 * C + 1) * J / (A * d) := by
  let x := J / d
  let L := Real.log (2 + x)
  have hx : 0 ≤ x := div_nonneg hJ hd.le
  have hL : (1 / 2 : ℝ) ≤ L := half_le_log_two_add hx
  have hL₀ : 0 ≤ L := by linarith
  have hA₀ : 0 < A := by linarith
  have hC₀ : 0 < C := by linarith
  have hxd : x * d = J := div_mul_cancel₀ J hd.ne'
  have hb : v * (A * L) ≤ C * x := by
    apply (mul_le_mul_iff_left₀ hd).mp
    dsimp only [L, x]
    calc
      v * (A * Real.log (2 + J / d)) * d =
          v * (A * d * Real.log (2 + J / d)) := by ring
      _ ≤ C * J := hbudget
      _ = C * (J / d) * d := by rw [mul_assoc, div_mul_cancel₀ J hd.ne']
  have hAL : (1 / 2 : ℝ) ≤ A * L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hL₀]
  have hvx : v ≤ 2 * C * x := by
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hAL)]
  have hlog : Real.log (2 + v) ≤ (4 * C + 1) * L := by
    have h₁ : Real.log (2 + v) ≤ Real.log ((2 * C) * (2 + x)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by positivity) (by positivity)] at h₁
    have h₂ : Real.log (2 * C) ≤ 2 * C - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h₃ : 2 * C ≤ 4 * C * L := by
      nlinarith [mul_nonneg hC₀.le (sub_nonneg.mpr hL)]
    dsimp only [L] at h₃ ⊢
    linarith
  have hterm : v * Real.log (2 + v) * A ≤ C * (4 * C + 1) * x := by
    have h₁ := mul_le_mul_of_nonneg_left hlog hv
    have h₂ := mul_le_mul_of_nonneg_right h₁ hA₀.le
    have h₃ := mul_le_mul_of_nonneg_right hb (show 0 ≤ 4 * C + 1 by positivity)
    nlinarith
  apply (le_div_iff₀ (mul_pos hA₀ hd)).mpr
  calc
    v * Real.log (2 + v) * (A * d) =
        (v * Real.log (2 + v) * A) * d := by ring
    _ ≤ (C * (4 * C + 1) * x) * d := mul_le_mul_of_nonneg_right hterm hd.le
    _ = C * (4 * C + 1) * J := by rw [mul_assoc, hxd]

/-- The full catalogue price. Distinct indices remain distinct charges. -/
noncomputable def totalPrice {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) : ℝ := ∑ a ∈ labels, price (support a).card

/-- Truncate supports but retain the original catalogue and its multiplicities
under truncation. -/
noncomputable def truncatedPrice {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) (Z : ℝ) : ℝ :=
  ∑ a ∈ labels, price (small (support a) Z).card

theorem truncatedPrice_le_totalPrice {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) (Z : ℝ) :
    truncatedPrice labels support Z ≤ totalPrice labels support := by
  apply Finset.sum_le_sum
  intro a _
  exact price_mono (Finset.card_le_card (Finset.filter_subset _ _))

theorem totalPrice_nonneg {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) : 0 ≤ totalPrice labels support :=
  Finset.sum_nonneg fun _ _ => price_nonneg _

theorem truncatedPrice_nonneg {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) (Z : ℝ) : 0 ≤ truncatedPrice labels support Z :=
  Finset.sum_nonneg fun _ _ => price_nonneg _

/-- Uniform full-price cutoff, including the empty-catalogue case. Applying
this to the labels above the cheap-product cutoff and then adding the cheap
price proves equation (3), with explicit constants. -/
theorem totalPrice_le_truncatedPrice_add_tail {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) {C A J : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hJ : 0 ≤ J)
    (hprime : ∀ a ∈ labels, ∀ p ∈ support a, Nat.Prime p)
    (hbudget : ∀ a ∈ labels, Real.log (radical (support a) : ℝ) ≤ C * J) :
    totalPrice labels support ≤
      4 * truncatedPrice labels support (cutoff A J labels.card) +
        (8 * C * (4 * C + 1)) * J / A := by
  classical
  by_cases he : labels = ∅
  · subst labels
    simp only [totalPrice, truncatedPrice, Finset.sum_empty, mul_zero, zero_add]
    positivity
  have hd : (0 : ℝ) < labels.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  let Z := cutoff A J labels.card
  have htail : ∀ a ∈ labels,
      ((large (support a) Z).card : ℝ) * Real.log (2 + ((large (support a) Z).card : ℝ)) ≤
        C * (4 * C + 1) * J / (A * labels.card) := by
    intro a ha
    apply tail_term_le hC hA hJ hd (by positivity)
    have hh := (large_card_mul_log_le (support a) (hprime a ha)
      (Z := Z) (Real.exp_pos _)).trans (hbudget a ha)
    simpa only [Z, cutoff, Real.log_exp] using hh
  have hs : totalPrice labels support ≤
      4 * truncatedPrice labels support Z +
        8 * ∑ a ∈ labels,
          ((large (support a) Z).card : ℝ) *
            Real.log (2 + ((large (support a) Z).card : ℝ)) := by
    calc
      totalPrice labels support ≤ ∑ a ∈ labels,
          (4 * price (small (support a) Z).card +
            8 * (((large (support a) Z).card : ℝ) *
              Real.log (2 + ((large (support a) Z).card : ℝ)))) := by
        apply Finset.sum_le_sum
        intro a _
        have h := price_add_le (small (support a) Z).card (large (support a) Z).card
        rw [card_small_add_card_large] at h
        simpa only [mul_assoc] using h
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
  have ht : (∑ a ∈ labels,
      ((large (support a) Z).card : ℝ) * Real.log (2 + ((large (support a) Z).card : ℝ))) ≤
      C * (4 * C + 1) * J / A := by
    calc
      _ ≤ ∑ _a ∈ labels, C * (4 * C + 1) * J / (A * labels.card) :=
        Finset.sum_le_sum htail
      _ = C * (4 * C + 1) * J / A := by
        simp only [sum_const, nsmul_eq_mul]
        field_simp [hd.ne', show A ≠ 0 by linarith]
  calc
    totalPrice labels support ≤ 4 * truncatedPrice labels support Z +
        8 * ∑ a ∈ labels,
          ((large (support a) Z).card : ℝ) *
            Real.log (2 + ((large (support a) Z).card : ℝ)) := hs
    _ ≤ 4 * truncatedPrice labels support Z +
        8 * (C * (4 * C + 1) * J / A) :=
      add_le_add (le_refl (4 * truncatedPrice labels support Z))
        (mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 8 by norm_num))
    _ = 4 * truncatedPrice labels support (cutoff A J labels.card) +
        (8 * C * (4 * C + 1)) * J / A := by
      dsimp only [Z]
      ring

/-- The quantifier order behind the cutoff criterion: first take the limit
for each fixed `A`, then make `A` large. The filter may be any cofinal sequence
of bands. No uniform little-o estimate in `A` is assumed. -/
theorem isLittleO_iff_of_uniform_tail {ι : Type*} (l : Filter ι)
    (P J : ι → ℝ) (T : ℝ → ι → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ i, 0 ≤ P i) (hJ : ∀ i, 0 ≤ J i)
    (hT : ∀ A, 1 ≤ A → ∀ i, 0 ≤ T A i)
    (hle : ∀ A, 1 ≤ A → ∀ i, T A i ≤ P i)
    (hbound : ∀ A, 1 ≤ A → ∀ i, P i ≤ 4 * T A i + K * J i / A) :
    Asymptotics.IsLittleO l P J ↔ ∀ A, 1 ≤ A → Asymptotics.IsLittleO l (T A) J := by
  constructor
  · intro h A hA
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [h.bound hε] with i hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (hP i), abs_of_nonneg (hJ i)] at hi
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hT A hA i), abs_of_nonneg (hJ i)]
      using (hle A hA i).trans hi
  · intro h
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    let A := 1 + 2 * K / ε
    have hA : 1 ≤ A := by
      dsimp only [A]
      have hh : 0 ≤ 2 * K / ε := by positivity
      linarith
    have hA₀ : 0 < A := by linarith
    have hKA : K ≤ (ε / 2) * A := by
      have heq : (ε / 2) * A = ε / 2 + K := by
        dsimp only [A]
        field_simp [hε.ne']
      rw [heq]
      linarith
    filter_upwards [(h A hA).bound (show 0 < ε / 8 by positivity)] with i hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (hT A hA i), abs_of_nonneg (hJ i)] at hi
    have ht : K * J i / A ≤ (ε / 2) * J i := by
      apply (div_le_iff₀ hA₀).mpr
      have hh := mul_le_mul_of_nonneg_right hKA (hJ i)
      nlinarith
    have hp : P i ≤ ε * J i := by
      have hb := hbound A hA i
      linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hP i), abs_of_nonneg (hJ i)] using hp

/-- Exact fixed-`A` equivalence for the full labels and actual prime supports.
The hypotheses are the same uniform logarithmic product bound as in the finite
inequality, with one constant `C` along the chosen filter. -/
theorem totalPrice_isLittleO_iff_truncated {α ι : Type*} (l : Filter ι)
    (labels : ι → Finset α) (support : ι → α → Finset ℕ) (J : ι → ℝ)
    {C : ℝ} (hC : 1 ≤ C) (hJ : ∀ i, 0 ≤ J i)
    (hprime : ∀ i a, a ∈ labels i → ∀ p ∈ support i a, Nat.Prime p)
    (hbudget : ∀ i a, a ∈ labels i →
      Real.log (radical (support i a) : ℝ) ≤ C * J i) :
    Asymptotics.IsLittleO l (fun i => totalPrice (labels i) (support i)) J ↔
      ∀ A, 1 ≤ A → Asymptotics.IsLittleO l
        (fun i => truncatedPrice (labels i) (support i) (cutoff A (J i) (labels i).card)) J := by
  apply isLittleO_iff_of_uniform_tail l _ _ _ (K := 8 * C * (4 * C + 1))
  · have hC₀ : 0 ≤ C := by linarith
    positivity
  · intro i
    exact totalPrice_nonneg _ _
  · exact hJ
  · intro A _ i
    exact truncatedPrice_nonneg _ _ _
  · intro A _ i
    exact truncatedPrice_le_totalPrice _ _ _
  · intro A hA i
    exact totalPrice_le_truncatedPrice_add_tail _ _ hC hA (hJ i) (hprime i) (hbudget i)

/-- Labels whose full rational-prime product meets the cheap cutoff. -/
noncomputable def cheapLabels {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) (Q : ℝ) : Finset α :=
  labels.filter fun a => (radical (support a) : ℝ) ≤ Q

/-- The complementary *full labels*, before any prime truncation. -/
noncomputable def highLabels {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) (Q : ℝ) : Finset α :=
  labels.filter fun a => Q < (radical (support a) : ℝ)

theorem totalPrice_partition {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) (Q : ℝ) :
    totalPrice (cheapLabels labels support Q) support +
      totalPrice (highLabels labels support Q) support = totalPrice labels support := by
  classical
  simpa only [totalPrice, cheapLabels, highLabels, not_le] using
    Finset.sum_filter_add_sum_filter_not labels
      (fun a => (radical (support a) : ℝ) ≤ Q) (fun a => price (support a).card)

/-- Equation (3): a bound for the *whole* price with an explicit cheap input.
Here `d` is exactly the number of remaining full labels, including `d = 0`.
The value or asymptotic estimate of `U` is not assumed to follow from this
cutoff argument. -/
theorem fullPrice_le_cheap_add_truncated {α : Type*} (labels : Finset α)
    (support : α → Finset ℕ) {C A J Q U : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hJ : 0 ≤ J)
    (hprime : ∀ a ∈ labels, ∀ p ∈ support a, Nat.Prime p)
    (hbudget : ∀ a ∈ highLabels labels support Q,
      Real.log (radical (support a) : ℝ) ≤ C * J)
    (hcheap : totalPrice (cheapLabels labels support Q) support ≤ U) :
    totalPrice labels support ≤ U +
      4 * truncatedPrice (highLabels labels support Q) support
        (cutoff A J (highLabels labels support Q).card) +
      (8 * C * (4 * C + 1)) * J / A := by
  have hh := totalPrice_le_truncatedPrice_add_tail
    (highLabels labels support Q) support hC hA hJ
    (fun a ha => hprime a (Finset.mem_filter.mp ha).1) hbudget
  have hs := totalPrice_partition labels support Q
  linarith

/-- The full-band fixed-`A` criterion, conditional only on the cheap price
being little-o and the stated uniform logarithmic product bound. This does
not assert that either the cheap or the truncated prices are small on an
escaping source. -/
theorem fullPrice_isLittleO_iff_high_truncated {α ι : Type*} (l : Filter ι)
    (labels : ι → Finset α) (support : ι → α → Finset ℕ) (J Q : ι → ℝ)
    {C : ℝ} (hC : 1 ≤ C) (hJ : ∀ i, 0 ≤ J i)
    (hprime : ∀ i a, a ∈ labels i → ∀ p ∈ support i a, Nat.Prime p)
    (hbudget : ∀ i a, a ∈ highLabels (labels i) (support i) (Q i) →
      Real.log (radical (support i a) : ℝ) ≤ C * J i)
    (hcheap : Asymptotics.IsLittleO l
      (fun i => totalPrice (cheapLabels (labels i) (support i) (Q i)) (support i)) J) :
    Asymptotics.IsLittleO l (fun i => totalPrice (labels i) (support i)) J ↔
      ∀ A, 1 ≤ A → Asymptotics.IsLittleO l
        (fun i => truncatedPrice (highLabels (labels i) (support i) (Q i)) (support i)
          (cutoff A (J i) (highLabels (labels i) (support i) (Q i)).card)) J := by
  have hs : Asymptotics.IsLittleO l (fun i => totalPrice (labels i) (support i)) J ↔
      Asymptotics.IsLittleO l
        (fun i => totalPrice (highLabels (labels i) (support i) (Q i)) (support i)) J := by
    simpa only [totalPrice_partition] using
      hcheap.add_iff_right (f₂ := fun i =>
        totalPrice (highLabels (labels i) (support i) (Q i)) (support i))
  exact hs.trans (totalPrice_isLittleO_iff_truncated l
    (fun i => highLabels (labels i) (support i) (Q i)) support J hC hJ
    (fun i a ha => hprime i a (Finset.mem_filter.mp ha).1) hbudget)

end Langlands.CataloguePrimeCutoff
