import Mathlib

/-!
# Paper 24: finite total variation, variance, sieve, and count normalization

The large sieve is exposed as a bound on the sum of nonzero Fourier energies.
The deductions from that bound are elementary finite inequalities proved here.
-/

namespace Collatz.FibreEquidistribution

noncomputable section
open Finset

section Finite
variable {α : Type*} [Fintype α]

def l1 (p q : α → ℝ) : ℝ := ∑ x, |p x - q x|
def tv (p q : α → ℝ) : ℝ := l1 p q / 2

theorem l1_nonneg (p q : α → ℝ) : 0 ≤ l1 p q := sum_nonneg fun _ _ => abs_nonneg _

theorem centered_test_bound (d φ : α → ℝ) {M : ℝ}
    (hd : ∑ x, d x = 0) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ M) :
    |∑ x, d x * φ x| ≤ M / 2 * ∑ x, |d x| := by
  have he : (∑ x, d x * φ x) = ∑ x, d x * (φ x - M / 2) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hd, zero_mul, sub_zero]
  rw [he]
  calc
    _ ≤ ∑ x, |d x * (φ x - M / 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |d x| * (M / 2) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith [(hφ x).1,(hφ x).2]))
        (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

/-- Every [0,1]-valued test is controlled by the same total variation bound. -/
theorem test_le_tv (p q φ : α → ℝ) (hmass : ∑ x, p x = ∑ x, q x)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    |(∑ x, p x * φ x) - ∑ x, q x * φ x| ≤ tv p q := by
  have hd : ∑ x, (p x - q x) = 0 := by rw [sum_sub_distrib, hmass, sub_self]
  have h := centered_test_bound (fun x => p x - q x) φ hd hφ
  simp only [sub_mul, sum_sub_distrib] at h
  simpa [tv, l1, div_eq_mul_inv, mul_comm] using h

/-- The variance step preceding the additive large sieve. -/
theorem l1_sq_le_card_variance (x : α → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ Fintype.card α * ∑ i, (x i) ^ 2 := by
  simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset α)
    (f := fun _ => (1 : ℝ)) (g := fun i => (x i) ^ 2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun i _ => by simp)

/-- Forgetting a finite mark never increases full discrepancy. -/
theorem l1_mixture_le {β : Type*} [Fintype β] (w : β → ℝ) (p q : β → α → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    l1 (fun x => ∑ j, w j * p j x) (fun x => ∑ j, w j * q j x) ≤
      ∑ j, w j * l1 (p j) (q j) := by
  unfold l1
  calc
    _ = ∑ x, |∑ j, w j * (p j x - q j x)| := by
      simp_rw [mul_sub, sum_sub_distrib]
    _ ≤ ∑ x, ∑ j, |w j * (p j x - q j x)| := sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      simp_rw [abs_mul, abs_of_nonneg (hw _)]
      rw [sum_comm]
      simp_rw [mul_sum]

end Finite

/-- Averaging the square-root energy loss uses a second Cauchy--Schwarz step. -/
theorem sum_le_sqrt_energy {α : Type*} (s : Finset α) (x e : α → ℝ) {A : ℝ}
    (he : ∀ i ∈ s, x i ^ 2 ≤ e i)
    (hA : ∑ i ∈ s, e i ≤ A) :
    ∑ i ∈ s, x i ≤ Real.sqrt ((s.card : ℝ) * A) := by
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun _ => (1 : ℝ)) (g := e)
    (fun _ _ => zero_le_one) (fun i hi => (sq_nonneg (x i)).trans (he i hi))
    (by simpa using he)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hs
  have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hA hcard
  exact Real.le_sqrt_of_sq_le (hs.trans hmul)

/-- The sieve inequality (sieveineq), given the external large-sieve energy
bound. The retained discrepancy and the discarded points remain separate. -/
theorem sieve_mean_bound {α : Type*} (primes : Finset α)
    (retained energy original : α → ℝ) {N lost A : ℝ}
    (hm : 0 < (primes.card : ℝ)) (hN : 0 < N)
    (hparseval : ∀ q ∈ primes, retained q ^ 2 ≤ energy q)
    (hsieve : ∑ q ∈ primes, energy q ≤ A * N)
    (hdiscard : ∀ q ∈ primes, original q ≤ retained q / N + 2 * lost / N) :
    (∑ q ∈ primes, original q) / primes.card ≤
      Real.sqrt (A / ((primes.card : ℝ) * N)) + 2 * lost / N := by
  have hc := sum_le_sqrt_energy primes retained energy hparseval hsieve
  have hm0 := hm.ne'
  have hN0 := hN.ne'
  have hsum : (∑ q ∈ primes, original q) ≤
      (∑ q ∈ primes, retained q) / N + (primes.card : ℝ) * (2 * lost / N) := by
    simpa only [sum_add_distrib, sum_div, sum_const, nsmul_eq_mul] using sum_le_sum hdiscard
  have hAN : 0 ≤ A * N := (sum_nonneg (fun q hq =>
    (sq_nonneg (retained q)).trans (hparseval q hq))).trans hsieve
  have hsqrt : Real.sqrt ((primes.card : ℝ) * (A * N)) / (N * primes.card) =
      Real.sqrt (A / ((primes.card : ℝ) * N)) := by
    rw [← Real.sqrt_sq (le_of_lt (mul_pos hN hm)), ← Real.sqrt_div (mul_nonneg hm.le hAN)]
    congr 1
    field_simp
  apply (div_le_iff₀ hm).mpr
  have he : Real.sqrt ((primes.card : ℝ) * (A * N)) =
      Real.sqrt (A / ((primes.card : ℝ) * N)) * (N * primes.card) := by
    exact (div_eq_iff (mul_ne_zero hN0 hm0)).mp hsqrt
  have hdiv := (div_le_div_of_nonneg_right hc hN.le)
  rw [he] at hdiv
  have he' : Real.sqrt (A / ((primes.card : ℝ) * N)) * (N * primes.card) / N =
      Real.sqrt (A / ((primes.card : ℝ) * N)) * primes.card := by field_simp
  rw [he'] at hdiv
  nlinarith only [hsum,hdiv]

/-- Markov's inequality produces one exceptional set valid for all tests. -/
theorem exceptional_count {α : Type*} [DecidableEq α] (s : Finset α) (D : α → ℝ)
    {η total : ℝ} (hη : 0 < η) (hD : ∀ q ∈ s, 0 ≤ D q)
    (hs : ∑ q ∈ s, D q ≤ total) :
    (((s.filter fun q => η < D q).card : ℝ)) ≤ total / η := by
  classical
  apply (le_div_iff₀ hη).mpr
  calc
    _ = ∑ _q ∈ s.filter (fun q => η < D q), η := by simp
    _ ≤ ∑ q ∈ s.filter (fun q => η < D q), D q :=
      sum_le_sum fun q hq => (mem_filter.mp hq).2.le
    _ ≤ ∑ q ∈ s, D q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q hq _ => hD q hq)
    _ ≤ total := hs

/-- The centered-test proof of the finite interval comparison, before
normalizing by Y/q. The decomposition is its arithmetic counting input. -/
theorem interval_count_comparison {α : Type*} [Fintype α]
    (d φ : α → ℝ) {P binaryPeriod D err countDifference : ℝ}
    (hP : 0 ≤ P)
    (hd : ∑ x, d x = 0) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ P + 1)
    (hD : ∑ x, |d x| ≤ binaryPeriod * D)
    (he : |err| ≤ 2 * binaryPeriod)
    (hcount : countDifference = (∑ x, d x * φ x) + err) :
    |countDifference| ≤ (P + 1) * binaryPeriod * D / 2 + 2 * binaryPeriod := by
  rw [hcount]
  have hc := centered_test_bound d φ hd hφ
  have hm := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ (P + 1) / 2)
  have ha := abs_add_le (∑ x, d x * φ x) err
  nlinarith only [hc,hm,he,ha]

/-- Division gives the exact coefficient in Lemma (countid). -/
theorem interval_count_normalized {P B D z : ℝ} (hP : 0 < P) (hB : 0 < B)
    (h : |z| ≤ (P + 1) * B * D / 2 + 2 * B) :
    |z| / (P * B) ≤ (1 + P⁻¹) * D / 2 + 2 / P := by
  apply (div_le_iff₀ (mul_pos hP hB)).mpr
  have he : ((1 + P⁻¹) * D / 2 + 2 / P) * (P * B) =
      (P + 1) * B * D / 2 + 2 * B := by field_simp
  rwa [he]

/-- Correcting the population sizes: both integer rounding errors are visible. -/
theorem sample_size_correction {A B N M q e : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hq : 0 < q) (hB : 0 ≤ B) (hBN : B ≤ N)
    (hcount : |A - B / q| ≤ e)
    (hsize : |N / q - M| ≤ e) : |A / M - B / N| ≤ 2 * e / M := by
  have heq : A / M - B / N = (A - B / q) / M + (B / N) * (N / q - M) / M := by
    field_simp
    ring
  rw [heq]
  have hp : 0 ≤ B / N := div_nonneg hB hN.le
  have hp' : B / N ≤ 1 := (div_le_one hN).mpr hBN
  calc
    _ ≤ |(A - B / q) / M| + |(B / N) * (N / q - M) / M| := abs_add_le _ _
    _ = |A - B / q| / M + (B / N) * |N / q - M| / M := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hM, abs_of_nonneg hp]
    _ ≤ e / M + e / M := by
      gcongr
      exact (mul_le_mul_of_nonneg_left hsize hp).trans
        (by nlinarith [abs_nonneg (N / q - M), hsize])
    _ = _ := by ring

end
end Collatz.FibreEquidistribution
