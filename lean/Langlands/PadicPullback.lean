import Collatz.ShortcutPair
import Langlands.TwoSquareSynchronization
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Sharp $2$-adic Pullback Bound and Unconditional Quantitative Polynomial Synchronization
(Paper 10, Lemma `lem:pullback` and Theorem `thm:sync`)

Proves:
1. **`haar_preimage_le_of_scaled_isometry`**: on any dyadic ball `B = closedBall b (2^(-j))`,
   a `2^(-s)`-scaled isometry `f : ℤ_[2] → ℤ_[2]` satisfies `haar (B ∩ f⁻¹ E) ≤ 2^s * haar E`
   for every subset `E ⊆ ℤ_[2]`.
2. **`padic_pullback_bound` (Lemma `lem:pullback`)**: for every nonconstant `P : Polynomial ℤ`,
   with `k_P = max_{a ∈ ℤ_[2]} ord_{X=a}(P(X) - P(a))`, there exists `C > 0` such that
   `(haar (P₂⁻¹ E)).toReal ≤ C * (haar E).toReal ^ (1 / k_P)` for every `E ⊆ ℤ_[2]`.
3. **`padic_pullback_sharp`**: no exponent `α > 1 / k_P` holds uniformly over measurable `E`.
4. **`polynomial_synchronization_unconditional` (Theorem `thm:sync`)**: combining
   `Collatz.ShortcutPair.square_root_tail`, `padic_pullback_bound`, and ordinary-clock visit
   agreement gives the unconditional `O_{P, D, R}((log M)^(-1 / (2 * k_P)))` exception-fraction
   bound for every nonconstant `P ∈ ℤ[X]` with positive leading coefficient, every `D : ℤ`, and
   every `R : ℕ`, specializing to `O_{D, R}((log M)^(-1/4))` for `X^2` and `X^2 + 1`.
-/

namespace Langlands.PadicPullback

open Set MeasureTheory Metric Topology Polynomial Finset
open Collatz.ShortcutPair
open Langlands.TwoSquareSynchronization
open scoped ENNReal BigOperators

noncomputable section

local instance : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance : BorelSpace (PadicInt 2) := ⟨rfl⟩
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Dyadic Balls, Ultrametric Open Decomposition, and Scaled-Isometry Transport -/

lemma haar_closedBall (x : PadicInt 2) (n : ℕ) :
    haar (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ)))) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [← toZModPow_fiber_eq_closedBall n x]
  exact haar_cylinder n (PadicInt.toZModPow n x)

lemma haar_singleton (x : PadicInt 2) : haar ({x} : Set (PadicInt 2)) = 0 := by
  have hle : ∀ n : ℕ, haar ({x} : Set (PadicInt 2)) ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    intro n
    rw [← haar_closedBall x n]
    exact measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity)))
  have hlim : Filter.Tendsto (fun n : ℕ => ((2 : ℝ≥0∞) ^ n)⁻¹) Filter.atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨0, fun _ _ => le_top⟩
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (ENNReal.toReal_pos hε.ne' htop)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨n, fun m hm => ?_⟩
      have h1 : ((2 : ℝ≥0∞) ^ m)⁻¹ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ :=
        ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) hm)
      have h2 : ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ ε := by
        rw [← ENNReal.ofReal_toReal htop]
        have hpow : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.inv_pow]
        rw [hpow]
        exact ENNReal.ofReal_le_ofReal hn.le
      exact h1.trans h2
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

lemma closedBall_eq_cylinder (x : PadicInt 2) (n : ℕ) :
    Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ))) = cylinder n (PadicInt.toZModPow n x) :=
  (toZModPow_fiber_eq_closedBall n x).symm

lemma closedBall_eq_of_mem {x y : PadicInt 2} {r : ℝ} (hy : y ∈ Metric.closedBall x r) :
    Metric.closedBall y r = Metric.closedBall x r := by
  ext z
  simp only [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  constructor
  · intro hz
    calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by ring_nf
      _ ≤ max ‖z - y‖ ‖y - x‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ r := max_le hz hy
  · intro hz
    calc ‖z - y‖ = ‖(z - x) + -(y - x)‖ := by ring_nf
      _ ≤ max ‖z - x‖ ‖-(y - x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖z - x‖ ‖y - x‖ := by rw [norm_neg]
      _ ≤ r := max_le hz hy

/-- **Scaled-Isometry Bound on Cylinders:**
If `f` is a `2^(-s)`-scaled isometry on `B = closedBall b (2^(-j))`, then for every cylinder
`C = cylinder m a`, `haar (B ∩ f⁻¹ C) ≤ 2^s * haar C`. -/
lemma haar_preimage_cylinder_le_of_scaled_isometry {b : PadicInt 2} {j s : ℕ}
    {f : PadicInt 2 → PadicInt 2}
    (hiso : ∀ x ∈ Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ))),
            ∀ y ∈ Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ))),
            ‖f x - f y‖ = (2 : ℝ) ^ (-(s : ℤ)) * ‖x - y‖)
    (m : ℕ) (a : ZMod (2 ^ m)) :
    haar (Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ))) ∩ f ⁻¹' cylinder m a) ≤
      (2 : ℝ≥0∞) ^ s * haar (cylinder m a) := by
  set B := Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ)))
  set C := cylinder m a
  by_cases hne : (B ∩ f ⁻¹' C).Nonempty
  · obtain ⟨x₀, hx₀B, hx₀C⟩ := hne
    have hC_eq : C = Metric.closedBall (f x₀) ((2 : ℝ) ^ (-(m : ℤ))) := by
      have ha : PadicInt.toZModPow m (f x₀) = a := hx₀C
      rw [closedBall_eq_cylinder, ha]
    rw [haar_cylinder m a]
    by_cases hle : m ≤ j + s
    · calc haar (B ∩ f ⁻¹' C) ≤ haar B := measure_mono Set.inter_subset_left
        _ = ((2 : ℝ≥0∞) ^ j)⁻¹ := haar_closedBall b j
        _ = (2 : ℝ≥0∞) ^ s * ((2 : ℝ≥0∞) ^ (j + s))⁻¹ := by
            rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
                mul_comm ((2 : ℝ≥0∞) ^ j)⁻¹, ← mul_assoc,
                ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
        _ ≤ (2 : ℝ≥0∞) ^ s * ((2 : ℝ≥0∞) ^ m)⁻¹ := mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) hle)) bot_le
    · have hsub : B ∩ f ⁻¹' C ⊆ Metric.closedBall x₀ ((2 : ℝ) ^ (-((m - s : ℕ) : ℤ))) := by
        intro y ⟨hyB, hyC⟩
        rw [Set.mem_preimage, hC_eq, Metric.mem_closedBall, dist_eq_norm] at hyC
        rw [Metric.mem_closedBall, dist_eq_norm]
        rw [hiso y hyB x₀ hx₀B] at hyC
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := by positivity
        have hdiv : ‖y - x₀‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) / (2 : ℝ) ^ (-(s : ℤ)) :=
          (le_div_iff₀' hpos).mpr hyC
        have hexp : (2 : ℝ) ^ (-(m : ℤ)) / (2 : ℝ) ^ (-(s : ℤ)) =
            (2 : ℝ) ^ (-((m - s : ℕ) : ℤ)) := by
          rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rwa [hexp] at hdiv
      calc haar (B ∩ f ⁻¹' C) ≤ haar (Metric.closedBall x₀ ((2 : ℝ) ^ (-((m - s : ℕ) : ℤ)))) :=
            measure_mono hsub
        _ = ((2 : ℝ≥0∞) ^ (m - s))⁻¹ := haar_closedBall x₀ (m - s)
        _ = (2 : ℝ≥0∞) ^ s * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
            have hm_eq : m = (m - s) + s := by omega
            conv_rhs => rw [hm_eq, pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
            rw [mul_comm ((2 : ℝ≥0∞) ^ (m - s))⁻¹, ← mul_assoc,
                ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-- Every open set `U ⊆ ℤ_[2]` is a countable pairwise-disjoint union of cylinders `cylinder t.1 t.2`. -/
lemma isOpen_eq_disjoint_cylinders {U : Set (PadicInt 2)} (hU : IsOpen U) :
    ∃ (S : Set (Σ n : ℕ, ZMod (2 ^ n))),
      (∀ t ∈ S, cylinder t.1 t.2 ⊆ U) ∧
      S.PairwiseDisjoint (fun t => cylinder t.1 t.2) ∧
      U = ⋃ t ∈ S, cylinder t.1 t.2 := by
  classical
  have hex : ∀ x ∈ U, ∃ n : ℕ, Metric.closedBall x ((2 : ℝ) ^ (-(n : ℤ))) ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, (Metric.closedBall_subset_ball ?_).trans hball⟩
    simpa [one_div, zpow_neg, zpow_natCast] using hn
  let minN : ∀ x, x ∈ U → ℕ := fun x hx => Nat.find (hex x hx)
  let S : Set (Σ n : ℕ, ZMod (2 ^ n)) :=
    {t | ∃ x, ∃ hx : x ∈ U, t = ⟨minN x hx, PadicInt.toZModPow (minN x hx) x⟩}
  refine ⟨S, ?_, ?_, ?_⟩
  · rintro t ⟨x, hx, rfl⟩
    rw [← closedBall_eq_cylinder]
    exact Nat.find_spec (hex x hx)
  · rintro t₁ ⟨x₁, hx₁, rfl⟩ t₂ ⟨x₂, hx₂, rfl⟩ hne
    change Disjoint (cylinder (minN x₁ hx₁) (PadicInt.toZModPow (minN x₁ hx₁) x₁))
      (cylinder (minN x₂ hx₂) (PadicInt.toZModPow (minN x₂ hx₂) x₂))
    by_contra hnot
    rw [Set.not_disjoint_iff] at hnot
    obtain ⟨z, hz1, hz2⟩ := hnot
    rw [← closedBall_eq_cylinder] at hz1 hz2
    have hneq : minN x₁ hx₁ = minN x₂ hx₂ := by
      rcases le_total (minN x₁ hx₁) (minN x₂ hx₂) with hle | hle
      · have hpow : (2 : ℝ) ^ (-(minN x₂ hx₂ : ℤ)) ≤ (2 : ℝ) ^ (-(minN x₁ hx₁ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hx2_in : x₂ ∈ Metric.closedBall x₁ ((2 : ℝ) ^ (-(minN x₁ hx₁ : ℤ))) := by
          rw [← closedBall_eq_of_mem hz1]
          exact Metric.closedBall_subset_closedBall hpow (by simpa [Metric.mem_closedBall, dist_comm] using hz2)
        have hsub2 : Metric.closedBall x₂ ((2 : ℝ) ^ (-(minN x₁ hx₁ : ℤ))) ⊆ U := by
          rw [closedBall_eq_of_mem hx2_in]
          exact Nat.find_spec (hex x₁ hx₁)
        exact le_antisymm hle (Nat.find_min' (hex x₂ hx₂) hsub2)
      · have hpow : (2 : ℝ) ^ (-(minN x₁ hx₁ : ℤ)) ≤ (2 : ℝ) ^ (-(minN x₂ hx₂ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hx1_in : x₁ ∈ Metric.closedBall x₂ ((2 : ℝ) ^ (-(minN x₂ hx₂ : ℤ))) := by
          rw [← closedBall_eq_of_mem hz2]
          exact Metric.closedBall_subset_closedBall hpow (by simpa [Metric.mem_closedBall, dist_comm] using hz1)
        have hsub1 : Metric.closedBall x₁ ((2 : ℝ) ^ (-(minN x₂ hx₂ : ℤ))) ⊆ U := by
          rw [closedBall_eq_of_mem hx1_in]
          exact Nat.find_spec (hex x₂ hx₂)
        exact le_antisymm (Nat.find_min' (hex x₁ hx₁) hsub1) hle
    apply hne
    rw [closedBall_eq_cylinder] at hz1 hz2
    change PadicInt.toZModPow (minN x₁ hx₁) z = PadicInt.toZModPow (minN x₁ hx₁) x₁ at hz1
    change PadicInt.toZModPow (minN x₂ hx₂) z = PadicInt.toZModPow (minN x₂ hx₂) x₂ at hz2
    have hpair : ∀ (n₁ n₂ : ℕ) (a₁ : ZMod (2 ^ n₁)) (a₂ : ZMod (2 ^ n₂)),
        n₁ = n₂ → PadicInt.toZModPow n₁ z = a₁ → PadicInt.toZModPow n₂ z = a₂ →
        (⟨n₁, a₁⟩ : Σ n : ℕ, ZMod (2 ^ n)) = ⟨n₂, a₂⟩ := by
      rintro n₁ _ a₁ a₂ rfl rfl rfl; rfl
    exact hpair _ _ _ _ hneq hz1 hz2
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨⟨minN x hx, PadicInt.toZModPow (minN x hx) x⟩, ⟨x, hx, rfl⟩, ?_⟩
      change PadicInt.toZModPow (minN x hx) x = PadicInt.toZModPow (minN x hx) x
      rfl
    · rintro ⟨t, ⟨y, hy, rfl⟩, hxt⟩
      rw [← closedBall_eq_cylinder] at hxt
      exact Nat.find_spec (hex y hy) hxt

/-- **Scaled-Isometry Haar Bound for Arbitrary Subsets `E ⊆ ℤ_[2]`:**
If `f` is a `2^(-s)`-scaled isometry on `B = closedBall b (2^(-j))`, then for EVERY set
`E : Set (PadicInt 2)`, `haar (B ∩ f⁻¹ E) ≤ 2^s * haar E`. -/
theorem haar_preimage_le_of_scaled_isometry {b : PadicInt 2} {j s : ℕ}
    {f : PadicInt 2 → PadicInt 2}
    (hiso : ∀ x ∈ Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ))),
            ∀ y ∈ Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ))),
            ‖f x - f y‖ = (2 : ℝ) ^ (-(s : ℤ)) * ‖x - y‖)
    (E : Set (PadicInt 2)) :
    haar (Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ))) ∩ f ⁻¹' E) ≤
      (2 : ℝ≥0∞) ^ s * haar E := by
  set B := Metric.closedBall b ((2 : ℝ) ^ (-(j : ℤ)))
  -- First prove for every open `U`:
  have hopen : ∀ U : Set (PadicInt 2), IsOpen U → haar (B ∩ f ⁻¹' U) ≤ (2 : ℝ≥0∞) ^ s * haar U := by
    intro U hU
    obtain ⟨S, _, hdisj, hcover⟩ := isOpen_eq_disjoint_cylinders hU
    have hScnt : S.Countable := Set.to_countable S
    have hpre : B ∩ f ⁻¹' U = ⋃ t ∈ S, (B ∩ f ⁻¹' cylinder t.1 t.2) := by
      rw [hcover]; ext x; simp
    rw [hpre]
    calc haar (⋃ t ∈ S, (B ∩ f ⁻¹' cylinder t.1 t.2))
        ≤ ∑' t : S, haar (B ∩ f ⁻¹' cylinder t.1.1 t.1.2) := by
            have hbi : (⋃ t ∈ S, (B ∩ f ⁻¹' cylinder t.1 t.2)) =
                ⋃ t : S, (B ∩ f ⁻¹' cylinder t.1.1 t.1.2) := by ext x; simp
            rw [hbi]
            haveI : Countable S := hScnt.to_subtype
            exact measure_iUnion_le _
      _ ≤ ∑' t : S, (2 : ℝ≥0∞) ^ s * haar (cylinder t.1.1 t.1.2) :=
            ENNReal.tsum_le_tsum (fun t => haar_preimage_cylinder_le_of_scaled_isometry hiso t.1.1 t.1.2)
      _ = (2 : ℝ≥0∞) ^ s * ∑' t : S, haar (cylinder t.1.1 t.1.2) := ENNReal.tsum_mul_left
      _ = (2 : ℝ≥0∞) ^ s * haar U := by
            congr 1
            rw [hcover]
            have hbi : (⋃ t ∈ S, cylinder t.1 t.2) = ⋃ t : S, cylinder t.1.1 t.1.2 := by ext x; simp
            rw [hbi]
            haveI : Countable S := hScnt.to_subtype
            rw [measure_iUnion]
            · intro t₁ t₂ hne
              exact hdisj t₁.2 t₂.2 (Subtype.coe_ne_coe.mpr hne)
            · intro t
              exact measurable_cylinder t.1.1 t.1.2
  -- Upgrade to arbitrary `E` via outer regularity of finite Borel measure `haar`:
  have h2ne0 : (2 : ℝ≥0∞) ^ s ≠ 0 := by positivity
  have h2top : (2 : ℝ≥0∞) ^ s ≠ ⊤ := by finiteness
  have hinv : ((2 : ℝ≥0∞) ^ s)⁻¹ * haar (B ∩ f ⁻¹' E) ≤ haar E := by
    rw [E.measure_eq_iInf_isOpen haar]
    refine le_iInf fun U => le_iInf fun hEU => le_iInf fun hU => ?_
    have h1 : haar (B ∩ f ⁻¹' E) ≤ (2 : ℝ≥0∞) ^ s * haar U :=
      (measure_mono (Set.inter_subset_inter_right B (Set.preimage_mono hEU))).trans (hopen U hU)
    calc ((2 : ℝ≥0∞) ^ s)⁻¹ * haar (B ∩ f ⁻¹' E)
        ≤ ((2 : ℝ≥0∞) ^ s)⁻¹ * ((2 : ℝ≥0∞) ^ s * haar U) := mul_le_mul_of_nonneg_left h1 bot_le
      _ = (((2 : ℝ≥0∞) ^ s)⁻¹ * (2 : ℝ≥0∞) ^ s) * haar U := (mul_assoc _ _ _).symm
      _ = haar U := by rw [ENNReal.inv_mul_cancel h2ne0 h2top, one_mul]
  calc haar (B ∩ f ⁻¹' E)
      = (2 : ℝ≥0∞) ^ s * (((2 : ℝ≥0∞) ^ s)⁻¹ * haar (B ∩ f ⁻¹' E)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h2ne0 h2top, one_mul]
    _ ≤ (2 : ℝ≥0∞) ^ s * haar E := mul_le_mul_of_nonneg_left hinv bot_le

/-! ## Section 2: Local Multiplicity `localOrder P a` and Global `maxLocalOrder P` (`k_P`) -/

/-- Lift an integer polynomial to `ℤ_[2][X]`. -/
def toPadicPoly (P : Polynomial ℤ) : Polynomial (PadicInt 2) :=
  P.map (Int.castRingHom (PadicInt 2))

lemma toPadicPoly_eval_intCast (P : Polynomial ℤ) (m : ℤ) :
    (toPadicPoly P).eval (m : PadicInt 2) = ((P.eval m : ℤ) : PadicInt 2) := by
  unfold toPadicPoly
  rw [Polynomial.eval_map]
  simp [Polynomial.eval₂_eq_eval_map]

lemma toPadicPoly_natDegree (P : Polynomial ℤ) : (toPadicPoly P).natDegree = P.natDegree := by
  unfold toPadicPoly
  exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective _

lemma toPadicPoly_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) : toPadicPoly P ≠ 0 := by
  unfold toPadicPoly
  exact (Polynomial.map_injective _ Int.cast_injective).ne hP

lemma toPadicPoly_derivative (P : Polynomial ℤ) :
    (toPadicPoly P).derivative = toPadicPoly P.derivative := by
  unfold toPadicPoly
  exact Polynomial.derivative_map P (Int.castRingHom (PadicInt 2))

/-- Shifted polynomial `Q_a(Z) = P₂(a + Z) - P₂(a) = taylor a P₂ - C (P₂.eval a)`. -/
def shiftedPoly (P : Polynomial ℤ) (a : PadicInt 2) : Polynomial (PadicInt 2) :=
  Polynomial.taylor a (toPadicPoly P) - Polynomial.C ((toPadicPoly P).eval a)

lemma shiftedPoly_eval (P : Polynomial ℤ) (a z : PadicInt 2) :
    (shiftedPoly P a).eval z = (toPadicPoly P).eval (a + z) - (toPadicPoly P).eval a := by
  unfold shiftedPoly
  simp [Polynomial.taylor_eval, add_comm]

lemma shiftedPoly_coeff_zero (P : Polynomial ℤ) (a : PadicInt 2) :
    (shiftedPoly P a).coeff 0 = 0 := by
  unfold shiftedPoly
  simp [Polynomial.taylor_coeff_zero]

lemma shiftedPoly_coeff_one (P : Polynomial ℤ) (a : PadicInt 2) :
    (shiftedPoly P a).coeff 1 = (toPadicPoly P).derivative.eval a := by
  unfold shiftedPoly
  simp [Polynomial.taylor_coeff_one]


private lemma taylor_natDegree_eq (a : PadicInt 2) (f : Polynomial (PadicInt 2)) :
    (Polynomial.taylor a f).natDegree = f.natDegree := by
  have hcomp : Polynomial.taylor a f = f.comp (Polynomial.X + Polynomial.C a) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.taylor_eval, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
  rw [hcomp, Polynomial.natDegree_comp]
  have h1 : (Polynomial.X + Polynomial.C a : Polynomial (PadicInt 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X
    · simp [Polynomial.natDegree_C]
  rw [h1, mul_one]

lemma shiftedPoly_ne_zero {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree) (a : PadicInt 2) :
    shiftedPoly P a ≠ 0 := by
  intro h0
  have hdeg_t : (Polynomial.taylor a (toPadicPoly P)).natDegree = P.natDegree := by
    rw [taylor_natDegree_eq, toPadicPoly_natDegree]
  have h1 : Polynomial.taylor a (toPadicPoly P) = Polynomial.C ((toPadicPoly P).eval a) :=
    sub_eq_zero.mp h0
  rw [h1, Polynomial.natDegree_C] at hdeg_t
  omega

/-- Local order `ord_{X=a}(P(X) - P(a))` at `a ∈ ℤ_[2]`. -/
def localOrder (P : Polynomial ℤ) (a : PadicInt 2) : ℕ :=
  (shiftedPoly P a).natTrailingDegree

lemma localOrder_pos {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree) (a : PadicInt 2) :
    1 ≤ localOrder P a := by
  unfold localOrder
  by_contra hlt
  have h0 : (shiftedPoly P a).natTrailingDegree = 0 := by omega
  have hc0 : (shiftedPoly P a).coeff 0 ≠ 0 := by
    rw [← h0]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (shiftedPoly_ne_zero hdeg a)
  exact hc0 (shiftedPoly_coeff_zero P a)

lemma localOrder_le_natDegree {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree) (a : PadicInt 2) :
    localOrder P a ≤ P.natDegree := by
  unfold localOrder
  have h1 : (shiftedPoly P a).natTrailingDegree ≤ (shiftedPoly P a).natDegree :=
    Polynomial.natTrailingDegree_le_natDegree _
  have h2 : (shiftedPoly P a).natDegree ≤ P.natDegree := by
    unfold shiftedPoly
    calc (Polynomial.taylor a (toPadicPoly P) - Polynomial.C ((toPadicPoly P).eval a)).natDegree
        ≤ max (Polynomial.taylor a (toPadicPoly P)).natDegree
              (Polynomial.C ((toPadicPoly P).eval a)).natDegree := Polynomial.natDegree_sub_le _ _
      _ = P.natDegree := by rw [taylor_natDegree_eq, toPadicPoly_natDegree, Polynomial.natDegree_C]; omega
  exact h1.trans h2

/-- Global maximal local multiplicity `k_P = max_{a ∈ ℤ_[2]} ord_{X=a}(P(X) - P(a))`. -/
def maxLocalOrder (P : Polynomial ℤ) : ℕ :=
  sSup (Set.range (localOrder P))

lemma maxLocalOrder_spec {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree) :
    1 ≤ maxLocalOrder P ∧ maxLocalOrder P ≤ P.natDegree ∧
      (∀ a : PadicInt 2, localOrder P a ≤ maxLocalOrder P) ∧
      (∃ a₀ : PadicInt 2, localOrder P a₀ = maxLocalOrder P) := by
  have hne : (Set.range (localOrder P)).Nonempty := ⟨localOrder P 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range (localOrder P)) :=
    ⟨P.natDegree, by rintro _ ⟨a, rfl⟩; exact localOrder_le_natDegree hdeg a⟩
  have hmem : maxLocalOrder P ∈ Set.range (localOrder P) := Nat.sSup_mem hne hbdd
  obtain ⟨a₀, ha₀⟩ := hmem
  refine ⟨?_, ?_, ?_, a₀, ha₀⟩
  · rw [← ha₀]; exact localOrder_pos hdeg a₀
  · rw [← ha₀]; exact localOrder_le_natDegree hdeg a₀
  · intro a; exact le_csSup hbdd ⟨a, rfl⟩

/-- `k_P = 2` for `P(X) = X^2` and `P(X) = X^2 + 1`. -/
lemma maxLocalOrder_X_sq : maxLocalOrder (Polynomial.X ^ 2 : Polynomial ℤ) = 2 := by
  have hdeg : 1 ≤ (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by simp
  have hspec := maxLocalOrder_spec hdeg
  have hle : maxLocalOrder (Polynomial.X ^ 2 : Polynomial ℤ) ≤ 2 := by
    have := hspec.2.1; simpa using this
  have hge : 2 ≤ maxLocalOrder (Polynomial.X ^ 2 : Polynomial ℤ) := by
    have h0 : localOrder (Polynomial.X ^ 2 : Polynomial ℤ) 0 = 2 := by
      have hsh : shiftedPoly (Polynomial.X ^ 2 : Polynomial ℤ) 0 = Polynomial.X ^ 2 := by
        unfold shiftedPoly toPadicPoly
        rw [Polynomial.taylor_zero]
        simp
      unfold localOrder
      rw [hsh, Polynomial.natTrailingDegree_X_pow]
    exact le_trans (le_of_eq h0.symm) (hspec.2.2.1 0)
  omega

lemma maxLocalOrder_X_sq_add_one : maxLocalOrder (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 2 := by
  classical
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hspec := maxLocalOrder_spec (by omega : 1 ≤ (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree)
  have hle : maxLocalOrder (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ≤ 2 := by
    have := hspec.2.1; omega
  have hge : 2 ≤ maxLocalOrder (Polynomial.X ^ 2 + 1 : Polynomial ℤ) := by
    have h0 : localOrder (Polynomial.X ^ 2 + 1 : Polynomial ℤ) 0 = 2 := by
      have hsh : shiftedPoly (Polynomial.X ^ 2 + 1 : Polynomial ℤ) 0 = Polynomial.X ^ 2 := by
        unfold shiftedPoly toPadicPoly
        rw [Polynomial.taylor_zero]
        simp
      unfold localOrder
      rw [hsh, Polynomial.natTrailingDegree_X_pow]
    exact le_trans (le_of_eq h0.symm) (hspec.2.2.1 0)
  omega

/-! ## Section 3: Difference-Quotient Norm Estimates on Regular Balls and Critical Annuli -/

/-- Exact power difference `x^n - y^n = (x - y) * ∑_{t < n} x^t y^(n - 1 - t)` gives
`‖x^n - y^n‖ ≤ ‖x - y‖ * max ‖x‖ ‖y‖ ^ (n - 1)` in `ℤ_[2]`. -/
lemma norm_pow_sub_pow_le (x y : PadicInt 2) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ * (max ‖x‖ ‖y‖) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, ← geom_sum₂_mul]
    have hsum : ‖∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)‖ ≤ (max ‖x‖ ‖y‖) ^ n := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi => ?_)
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖x‖ ^ i * ‖y‖ ^ (n - i)
          ≤ (max ‖x‖ ‖y‖) ^ i * (max ‖x‖ ‖y‖) ^ (n - i) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
        _ = (max ‖x‖ ‖y‖) ^ (i + (n - i)) := (pow_add _ _ _).symm
        _ = (max ‖x‖ ‖y‖) ^ n := by rw [Nat.add_sub_cancel' hin]
    rw [mul_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)

/-- On a regular ball around `b` where `P₂'(b) ≠ 0`, `P₂` is a `2^(-s)`-scaled isometry
with `s = (P₂'.eval b).valuation` on `closedBall b (2^(-(s + 1)))`. -/
lemma regular_ball_scaled_isometry (P : Polynomial ℤ) (b : PadicInt 2)
    (hdb : (toPadicPoly P).derivative.eval b ≠ 0) :
    let s := ((toPadicPoly P).derivative.eval b).valuation
    ∀ x ∈ Metric.closedBall b ((2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ))),
    ∀ y ∈ Metric.closedBall b ((2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ))),
      ‖(toPadicPoly P).eval x - (toPadicPoly P).eval y‖ = (2 : ℝ) ^ (-(s : ℤ)) * ‖x - y‖ := by
  intro s x hx y hy
  set Q := shiftedPoly P b
  set u := x - b
  set v := y - b
  have hu : ‖u‖ ≤ (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := by
    simpa [u, Metric.mem_closedBall, dist_eq_norm] using hx
  have hv : ‖v‖ ≤ (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := by
    simpa [v, Metric.mem_closedBall, dist_eq_norm] using hy
  have hdiff : (toPadicPoly P).eval x - (toPadicPoly P).eval y = Q.eval u - Q.eval v := by
    rw [shiftedPoly_eval, shiftedPoly_eval]
    simp [u, v]
  have huv : u - v = x - y := by simp [u, v]
  rw [hdiff, ← huv]
  -- Expand `Q.eval u - Q.eval v = Q.coeff 1 * (u - v) + ∑_{i ≥ 2} Q.coeff i * (u^i - v^i)`:
  by_cases heq : u = v
  · simp [heq]
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  set d := Q.natDegree
  have hQ_eval : ∀ z : PadicInt 2, Q.eval z = ∑ i ∈ Finset.range (d + 1), Q.coeff i * z ^ i := by
    intro z
    rw [Polynomial.eval_eq_sum_range]
  have hsplit : Q.eval u - Q.eval v =
      Q.coeff 1 * (u - v) +
        ∑ i ∈ (Finset.range (d + 1)).filter (fun i => 2 ≤ i), Q.coeff i * (u ^ i - v ^ i) := by
    rw [hQ_eval u, hQ_eval v, ← Finset.sum_sub_distrib]
    have hsub : ∀ i, Q.coeff i * u ^ i - Q.coeff i * v ^ i = Q.coeff i * (u ^ i - v ^ i) :=
      fun i => (mul_sub _ _ _).symm
    simp_rw [hsub]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun i => 2 ≤ i), add_comm]
    congr 1
    -- The `< 2` terms are just `i = 0` (which is `0` since `u^0 - v^0 = 0`) and `i = 1` (if `1 ≤ d`):
    by_cases hd0 : d = 0
    · -- Actually if `d = 0`, then `Q.coeff 1 = 0`, contradicting `hdb`!
      have hc1 : Q.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [shiftedPoly_coeff_one] at hc1
      exact absurd hc1 hdb
    · have hfilt : (Finset.range (d + 1)).filter (fun i => ¬ 2 ≤ i) = {0, 1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hfilt, Finset.sum_pair (by decide)]
      simp
  have hlin : ‖Q.coeff 1 * (u - v)‖ = (2 : ℝ) ^ (-(s : ℤ)) * ‖u - v‖ := by
    rw [norm_mul, shiftedPoly_coeff_one, PadicInt.norm_eq_zpow_neg_valuation hdb]
    norm_cast
  have hhi : ‖∑ i ∈ (Finset.range (d + 1)).filter (fun i => 2 ≤ i), Q.coeff i * (u ^ i - v ^ i)‖ <
      (2 : ℝ) ^ (-(s : ℤ)) * ‖u - v‖ := by
    have hle : ‖∑ i ∈ (Finset.range (d + 1)).filter (fun i => 2 ≤ i), Q.coeff i * (u ^ i - v ^ i)‖ ≤
        (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) * ‖u - v‖ := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi => ?_)
      have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
      rw [norm_mul]
      have hc1 : ‖Q.coeff i‖ ≤ 1 := PadicInt.norm_le_one _
      have hpow := norm_pow_sub_pow_le u v i
      have hmax : max ‖u‖ ‖v‖ ≤ (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := max_le hu hv
      have hpow_le : (max ‖u‖ ‖v‖) ^ (i - 1) ≤ (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := by
        have hm1 : max ‖u‖ ‖v‖ ≤ 1 := hmax.trans (by
          exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
        calc (max ‖u‖ ‖v‖) ^ (i - 1)
            ≤ (max ‖u‖ ‖v‖) ^ 1 := pow_le_pow_of_le_one (by positivity) hm1 (by omega)
          _ = max ‖u‖ ‖v‖ := pow_one _
          _ ≤ (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := hmax
      calc ‖Q.coeff i‖ * ‖u ^ i - v ^ i‖
          ≤ 1 * (‖u - v‖ * (max ‖u‖ ‖v‖) ^ (i - 1)) :=
            mul_le_mul hc1 hpow (norm_nonneg _) zero_le_one
        _ ≤ ‖u - v‖ * (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) * ‖u - v‖ := mul_comm _ _
    have hlt : (2 : ℝ) ^ (-((s + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(s : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    exact hle.trans_lt (mul_lt_mul_of_pos_right hlt huv_pos)
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hlin]; exact ne_of_gt hhi),
      hlin, max_eq_left hhi.le]

/-- **Critical Annulus Subball Scaled Isometry:**
At a critical point `a` with `k = localOrder P a ≥ 2`, let `c = (shiftedPoly P a).coeff k ≠ 0`,
`v_c = c.valuation`, and `s = ((k : PadicInt 2)).valuation`. For every `j ≥ v_c + s + 1` and
every `x₀` in the depth-`j` annulus (`‖x₀ - a‖ = 2^(-j)`), on the subball
`B = closedBall x₀ (2^(-(j + s + 1)))`, `P₂` is a `2^(-(v_c + (k - 1)*j + s))`-scaled isometry! -/
lemma critical_annulus_subball_isometry {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree)
    (a : PadicInt 2) (hk2 : 2 ≤ localOrder P a) :
    let k := localOrder P a
    let c := (shiftedPoly P a).coeff k
    let vc := c.valuation
    let s := ((k : PadicInt 2)).valuation
    ∀ j ≥ vc + s + 1, ∀ x₀ : PadicInt 2, ‖x₀ - a‖ = (2 : ℝ) ^ (-(j : ℤ)) →
      ∀ x ∈ Metric.closedBall x₀ ((2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ))),
      ∀ y ∈ Metric.closedBall x₀ ((2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ))),
        ‖(toPadicPoly P).eval x - (toPadicPoly P).eval y‖ =
          (2 : ℝ) ^ (-((vc + (k - 1) * j + s : ℕ) : ℤ)) * ‖x - y‖ := by
  intro k c vc s j hj x₀ hx₀ x hx y hy
  set Q := shiftedPoly P a
  have hc_ne : c ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (shiftedPoly_ne_zero hdeg a)
  have hk_ne : (k : PadicInt 2) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_low : ∀ i < k, Q.coeff i = 0 := fun i hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  set u := x - a
  set v := y - a
  set u₀ := x₀ - a
  have hdiff : (toPadicPoly P).eval x - (toPadicPoly P).eval y = Q.eval u - Q.eval v := by
    rw [shiftedPoly_eval, shiftedPoly_eval]; simp [u, v]
  have huv : u - v = x - y := by simp [u, v]
  rw [hdiff, ← huv]
  by_cases heq : u = v
  · simp [heq]
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  -- Check norms of `u, v, u - u₀, v - u₀, u - v`:
  have hu_u0 : ‖u - u₀‖ ≤ (2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ)) := by
    simpa [u, u₀, Metric.mem_closedBall, dist_eq_norm, sub_sub_sub_cancel_right] using hx
  have hv_u0 : ‖v - u₀‖ ≤ (2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ)) := by
    simpa [v, u₀, Metric.mem_closedBall, dist_eq_norm, sub_sub_sub_cancel_right] using hy
  have hu0_norm : ‖u₀‖ = (2 : ℝ) ^ (-(j : ℤ)) := hx₀
  have hlt_j : (2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(j : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hu_norm : ‖u‖ = (2 : ℝ) ^ (-(j : ℤ)) := by
    have : u = u₀ + (u - u₀) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [hu0_norm]; exact ne_of_gt (hu_u0.trans_lt hlt_j)), hu0_norm,
      max_eq_left (hu_u0.trans hlt_j.le)]
  have hv_norm : ‖v‖ = (2 : ℝ) ^ (-(j : ℤ)) := by
    have : v = u₀ + (v - u₀) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [hu0_norm]; exact ne_of_gt (hv_u0.trans_lt hlt_j)), hu0_norm,
      max_eq_left (hv_u0.trans hlt_j.le)]
  have huv_le : ‖u - v‖ ≤ (2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ)) := by
    calc ‖u - v‖ = ‖(u - u₀) + -(v - u₀)‖ := by ring_nf
      _ ≤ max ‖u - u₀‖ ‖-(v - u₀)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖u - u₀‖ ‖v - u₀‖ := by rw [norm_neg]
      _ ≤ (2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ)) := max_le hu_u0 hv_u0
  -- 1. Leading degree-`k` term: `‖u^k - v^k‖ = 2^(-((k-1)*j + s)) * ‖u - v‖`!
  -- Write `u^k - v^k = (u - v) * (k * u^(k-1) + ∑_{t=0}^{k-1} u^t * (v^(k-1-t) - u^(k-1-t)))`:
  have hlead_diff : ‖u ^ k - v ^ k‖ = (2 : ℝ) ^ (-(((k - 1) * j + s : ℕ) : ℤ)) * ‖u - v‖ := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_eq : k - 1 = m := by omega
    rw [hm, ← geom_sum₂_mul]
    have hsum_split : (∑ t ∈ Finset.range (m + 1), u ^ t * v ^ (m - t)) =
        (k : PadicInt 2) * u ^ m +
          ∑ t ∈ Finset.range (m + 1), u ^ t * (v ^ (m - t) - u ^ (m - t)) := by
      have hconst : (k : PadicInt 2) * u ^ m = ∑ _t ∈ Finset.range (m + 1), u ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hm]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hpow : u ^ t * u ^ (m - t) = u ^ m := by rw [← pow_add, Nat.add_sub_cancel' htm]
      rw [mul_sub, hpow]; ring
    have hmain_norm : ‖(k : PadicInt 2) * u ^ m‖ = (2 : ℝ) ^ (-((m * j + s : ℕ) : ℤ)) := by
      rw [norm_mul, norm_pow, PadicInt.norm_eq_zpow_neg_valuation hk_ne, Nat.cast_ofNat, hu_norm,
          ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    have hrem_lt : ‖∑ t ∈ Finset.range (m + 1), u ^ t * (v ^ (m - t) - u ^ (m - t))‖ <
        (2 : ℝ) ^ (-((m * j + s : ℕ) : ℤ)) := by
      have hle : ‖∑ t ∈ Finset.range (m + 1), u ^ t * (v ^ (m - t) - u ^ (m - t))‖ ≤
          (2 : ℝ) ^ (-((m * j + s + 1 : ℕ) : ℤ)) := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun t ht => ?_)
        have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        by_cases htm_eq : t = m
        · subst htm_eq; simp; positivity
        · have hdiff_pos : 1 ≤ m - t := by omega
          rw [norm_mul, norm_pow, hu_norm]
          have hp := norm_pow_sub_pow_le v u (m - t)
          rw [hv_norm, hu_norm, max_self, norm_sub_rev v u] at hp
          calc ((2 : ℝ) ^ (-(j : ℤ))) ^ t * ‖v ^ (m - t) - u ^ (m - t)‖
              ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ t * (‖u - v‖ * ((2 : ℝ) ^ (-(j : ℤ))) ^ (m - t - 1)) :=
                mul_le_mul_of_nonneg_left hp (by positivity)
            _ ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ t *
                ((2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ (m - t - 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huv_le (by positivity)) (by positivity)
            _ = (2 : ℝ) ^ (-((m * j + s + 1 : ℕ) : ℤ)) := by
                rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul, ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul]
                rw [mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 1; zify [htm, hdiff_pos]; ring
      exact hle.trans_lt (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega))
    simp only [Nat.add_sub_cancel]
    rw [mul_comm, norm_mul, hsum_split,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmain_norm]; exact ne_of_gt hrem_lt),
        hmain_norm, max_eq_left hrem_lt.le, ← hm_eq, mul_comm]
  -- 2. Split `Q.eval u - Q.eval v = c * (u^k - v^k) + ∑_{i > k} Q.coeff i * (u^i - v^i)`:
  set d := Q.natDegree
  have hkd : k ≤ d := Polynomial.natTrailingDegree_le_natDegree Q
  have hQ_eval : ∀ z : PadicInt 2, Q.eval z = ∑ i ∈ Finset.range (d + 1), Q.coeff i * z ^ i :=
    fun z => Polynomial.eval_eq_sum_range (p := Q) (x := z)
  have hsplit : Q.eval u - Q.eval v =
      c * (u ^ k - v ^ k) +
        ∑ i ∈ (Finset.range (d + 1)).filter (fun i => k < i), Q.coeff i * (u ^ i - v ^ i) := by
    rw [hQ_eval u, hQ_eval v, ← Finset.sum_sub_distrib]
    have hsub : ∀ i, Q.coeff i * u ^ i - Q.coeff i * v ^ i = Q.coeff i * (u ^ i - v ^ i) :=
      fun i => (mul_sub _ _ _).symm
    simp_rw [hsub]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun i => k < i), add_comm]
    congr 1
    have hmemk : k ∈ (Finset.range (d + 1)).filter (fun i => ¬ k < i) := by
      simp [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_eq_single k]
    · intro i hi hik
      have hile : i < k := by simp only [Finset.mem_filter, Finset.mem_range] at hi; omega
      rw [hQ_low i hile, zero_mul]
    · intro hk'; exact absurd hmemk hk'
  have hlead_norm : ‖c * (u ^ k - v ^ k)‖ =
      (2 : ℝ) ^ (-((vc + (k - 1) * j + s : ℕ) : ℤ)) * ‖u - v‖ := by
    rw [norm_mul, PadicInt.norm_eq_zpow_neg_valuation hc_ne, Nat.cast_ofNat, hlead_diff, ← mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; push_cast; ring
  have hhi_lt : ‖∑ i ∈ (Finset.range (d + 1)).filter (fun i => k < i), Q.coeff i * (u ^ i - v ^ i)‖ <
      (2 : ℝ) ^ (-((vc + (k - 1) * j + s : ℕ) : ℤ)) * ‖u - v‖ := by
    have hle : ‖∑ i ∈ (Finset.range (d + 1)).filter (fun i => k < i), Q.coeff i * (u ^ i - v ^ i)‖ ≤
        (2 : ℝ) ^ (-((k * j : ℕ) : ℤ)) * ‖u - v‖ := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi => ?_)
      have hik : k + 1 ≤ i := (Finset.mem_filter.mp hi).2
      rw [norm_mul]
      have hc1 : ‖Q.coeff i‖ ≤ 1 := PadicInt.norm_le_one _
      have hp := norm_pow_sub_pow_le u v i
      rw [hu_norm, hv_norm, max_self] at hp
      have hpow_le : ((2 : ℝ) ^ (-(j : ℤ))) ^ (i - 1) ≤ (2 : ℝ) ^ (-((k * j : ℕ) : ℤ)) := by
        rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul]
        apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hki : (k : ℤ) ≤ ((i - 1 : ℕ) : ℤ) := by exact_mod_cast (show k ≤ i - 1 by omega)
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg j
        push_cast; nlinarith
      calc ‖Q.coeff i‖ * ‖u ^ i - v ^ i‖
          ≤ 1 * (‖u - v‖ * ((2 : ℝ) ^ (-(j : ℤ))) ^ (i - 1)) :=
            mul_le_mul hc1 hp (norm_nonneg _) zero_le_one
        _ ≤ ‖u - v‖ * (2 : ℝ) ^ (-((k * j : ℕ) : ℤ)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ (-((k * j : ℕ) : ℤ)) * ‖u - v‖ := mul_comm _ _
    have hexp_gt : vc + (k - 1) * j + s < k * j := by
      have : k * j = (k - 1) * j + j := by
        have hk1 : 1 ≤ k := by omega
        calc k * j = (k - 1 + 1) * j := by rw [Nat.sub_add_cancel hk1]
          _ = (k - 1) * j + j := by ring
      omega
    have hlt : (2 : ℝ) ^ (-((k * j : ℕ) : ℤ)) < (2 : ℝ) ^ (-((vc + (k - 1) * j + s : ℕ) : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    exact hle.trans_lt (mul_lt_mul_of_pos_right hlt huv_pos)
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hlead_norm]; exact ne_of_gt hhi_lt),
      hlead_norm, max_eq_left hhi_lt.le]

/-! ## Section 4: Sharp $2$-adic Pullback Bound (Paper 10, Lemma `lem:pullback`) -/

/-- Critical ball contribution: for any critical point `a` with `k = localOrder P a ≥ 2`, there exists
`j₀` and `C > 0` such that `(haar (closedBall a (2^(-j₀)) ∩ P₂⁻¹ E)).toReal ≤ C * (haar E).toReal^(1/k)`. -/
private lemma critical_ball_pullback_bound {P : Polynomial ℤ} (hdeg : 1 ≤ P.natDegree)
    (a : PadicInt 2) (hk2 : 2 ≤ localOrder P a) :
    let k := localOrder P a
    let f := fun x : PadicInt 2 => (toPadicPoly P).eval x
    ∃ (j₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ E : Set (PadicInt 2),
      (haar (Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E)).toReal ≤
        C * ((haar E).toReal) ^ ((1 : ℝ) / (k : ℝ)) := by
  classical
  intro k f
  set c := (shiftedPoly P a).coeff k
  set vc := c.valuation
  set s := ((k : PadicInt 2)).valuation
  set j₀ := vc + s + 1
  -- Annulus `A j = {x : ‖x - a‖ = 2^(-j)}`:
  let A : ℕ → Set (PadicInt 2) := fun j => {x | ‖x - a‖ = (2 : ℝ) ^ (-(j : ℤ))}
  -- Step 1: Bound `haar (A j ∩ f⁻¹ E) ≤ 2^(vc + 2*s + 1) * 2^((k - 1)*j) * haar E` for all `j ≥ j₀`:
  have hann_scale : ∀ j ≥ j₀, ∀ E : Set (PadicInt 2),
      (haar (A j ∩ f ⁻¹' E)).toReal ≤
        (2 : ℝ) ^ (vc + 2 * s + 1) * (2 : ℝ) ^ ((k - 1) * j) * (haar E).toReal := by
    intro j hj E
    -- Cover `A j` by at most `2^(s + 1)` balls of radius `2^(-(j + s + 1))` centered in `A j`:
    -- Specifically, `A j ⊆ closedBall a (2^(-j))`, which is partitioned into `2^(s + 1)` cylinders
    -- of depth `j + s + 1` (indexed by `r : ZMod (2^(j + s + 1))` mapping to `toZModPow j a`).
    let idxSet : Finset (ZMod (2 ^ (j + s + 1))) :=
      Finset.univ.filter (fun r => (A j ∩ cylinder (j + s + 1) r).Nonempty)
    have hidx_card : idxSet.card ≤ 2 ^ (s + 1) := by
      -- Every `r ∈ idxSet` lies inside `closedBall a (2^(-j))`, whose Haar measure is `2^(-j)`:
      have hdisj : Set.PairwiseDisjoint (↑idxSet) (fun r => cylinder (j + s + 1) r) :=
        fun r₁ _ r₂ _ hne => cylinders_disjoint (j + s + 1) hne
      have hsub : (⋃ r ∈ idxSet, cylinder (j + s + 1) r) ⊆ Metric.closedBall a ((2 : ℝ) ^ (-(j : ℤ))) := by
        intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨r, hr, hxr⟩ := hx
        obtain ⟨x₀, hx₀A, hx₀r⟩ := (Finset.mem_filter.mp hr).2
        have hcyl_eq : cylinder (j + s + 1) r = Metric.closedBall x₀ ((2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ))) := by
          rw [closedBall_eq_cylinder]; congr 1; exact hx₀r.symm
        rw [hcyl_eq] at hxr
        have hpow : (2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(j : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hx₀B : x₀ ∈ Metric.closedBall a ((2 : ℝ) ^ (-(j : ℤ))) := by
          simp [Metric.mem_closedBall, dist_eq_norm, show ‖x₀ - a‖ = (2 : ℝ) ^ (-(j : ℤ)) from hx₀A]
        rw [← closedBall_eq_of_mem hx₀B]
        exact Metric.closedBall_subset_closedBall hpow hxr
      have hm_le := measure_mono (μ := haar) hsub
      rw [haar_closedBall a j, haar_cylinder_union (j + s + 1) idxSet] at hm_le
      have hne0 : ((2 : ℝ≥0∞) ^ (j + s + 1)) ≠ 0 := by positivity
      have hneTop : ((2 : ℝ≥0∞) ^ (j + s + 1)) ≠ ⊤ := by finiteness
      have hmul : (idxSet.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (s + 1) := by
        have h1 : (idxSet.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (j + s + 1))⁻¹ * (2 : ℝ≥0∞) ^ (j + s + 1) ≤
            ((2 : ℝ≥0∞) ^ j)⁻¹ * (2 : ℝ≥0∞) ^ (j + s + 1) :=
          mul_le_mul_of_nonneg_right hm_le bot_le
        rw [mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, mul_one] at h1
        have h2 : ((2 : ℝ≥0∞) ^ j)⁻¹ * (2 : ℝ≥0∞) ^ (j + s + 1) = (2 : ℝ≥0∞) ^ (s + 1) := by
          rw [add_assoc, pow_add, ← mul_assoc,
              ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
        rwa [h2] at h1
      exact_mod_cast hmul
    -- Cover `A j ∩ f⁻¹ E` by `⋃ r ∈ idxSet, (cylinder (j + s + 1) r ∩ f⁻¹ E)`:
    have hcov : A j ∩ f ⁻¹' E ⊆ ⋃ r ∈ idxSet, (cylinder (j + s + 1) r ∩ f ⁻¹' E) := by
      intro x ⟨hxA, hxE⟩
      simp only [Set.mem_iUnion]
      refine ⟨PadicInt.toZModPow (j + s + 1) x, ?_, rfl, hxE⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxA, rfl⟩⟩
    -- On each `r ∈ idxSet`, pick `x₀ ∈ A j ∩ cylinder (j + s + 1) r`, apply scaled isometry:
    have heach : ∀ r ∈ idxSet,
        haar (cylinder (j + s + 1) r ∩ f ⁻¹' E) ≤ (2 : ℝ≥0∞) ^ (vc + (k - 1) * j + s) * haar E := by
      intro r hr
      obtain ⟨x₀, hx₀A, hx₀r⟩ := (Finset.mem_filter.mp hr).2
      have hcyl_eq : cylinder (j + s + 1) r = Metric.closedBall x₀ ((2 : ℝ) ^ (-((j + s + 1 : ℕ) : ℤ))) := by
        rw [closedBall_eq_cylinder]; congr 1; exact hx₀r.symm
      rw [hcyl_eq]
      exact haar_preimage_le_of_scaled_isometry
        (critical_annulus_subball_isometry hdeg a hk2 j hj x₀ hx₀A) E
    have hmeas_enn : haar (A j ∩ f ⁻¹' E) ≤
        (idxSet.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (vc + (k - 1) * j + s) * haar E) := by
      calc haar (A j ∩ f ⁻¹' E)
          ≤ haar (⋃ r ∈ idxSet, (cylinder (j + s + 1) r ∩ f ⁻¹' E)) := measure_mono hcov
        _ ≤ ∑ r ∈ idxSet, haar (cylinder (j + s + 1) r ∩ f ⁻¹' E) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _r ∈ idxSet, ((2 : ℝ≥0∞) ^ (vc + (k - 1) * j + s) * haar E) := Finset.sum_le_sum heach
        _ = (idxSet.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (vc + (k - 1) * j + s) * haar E) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hE_fin : haar E ≠ ⊤ := measure_ne_top haar E
    have htoReal := ENNReal.toReal_mono (by finiteness) hmeas_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat] at htoReal
    have hcardR : (idxSet.card : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by exact_mod_cast hidx_card
    calc (haar (A j ∩ f ⁻¹' E)).toReal
        ≤ (idxSet.card : ℝ) * ((2 : ℝ) ^ (vc + (k - 1) * j + s) * (haar E).toReal) := htoReal
      _ ≤ (2 : ℝ) ^ (s + 1) * ((2 : ℝ) ^ (vc + (k - 1) * j + s) * (haar E).toReal) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (2 : ℝ) ^ (vc + 2 * s + 1) * (2 : ℝ) ^ ((k - 1) * j) * (haar E).toReal := by
          rw [← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  -- Step 2: Volume bound `haar (A j ∩ f⁻¹ E) ≤ 2^(-j)`:
  have hann_vol : ∀ j : ℕ, ∀ E : Set (PadicInt 2),
      (haar (A j ∩ f ⁻¹' E)).toReal ≤ (1 / 2 : ℝ) ^ j := by
    intro j E
    have hsub : A j ∩ f ⁻¹' E ⊆ Metric.closedBall a ((2 : ℝ) ^ (-(j : ℤ))) := by
      intro x ⟨hxA, _⟩
      simp [Metric.mem_closedBall, dist_eq_norm, show ‖x - a‖ = (2 : ℝ) ^ (-(j : ℤ)) from hxA]
    have hm := measure_mono (μ := haar) hsub
    rw [haar_closedBall a j] at hm
    have htr := ENNReal.toReal_mono (by finiteness) hm
    simpa [ENNReal.toReal_inv, ENNReal.toReal_pow, one_div, inv_pow] using htr
  -- Step 3: Partition `closedBall a (2^(-j₀))` into `{a} ∪ ⋃_{j ≥ j₀} A j`:
  have hpart : Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ⊆ {a} ∪ ⋃ j : ℕ, A (j₀ + j) := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      simp only [Set.mem_iUnion, A, Set.mem_setOf_eq]
      have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
      have hnorm : ‖x - a‖ = (2 : ℝ) ^ (-((x - a).valuation : ℤ)) := by
        simpa using PadicInt.norm_eq_zpow_neg_valuation hne
      have hle : (2 : ℝ) ^ (-((x - a).valuation : ℤ)) ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) := by
        rw [← hnorm]; simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hv_ge : j₀ ≤ (x - a).valuation := by
        have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle
        omega
      refine ⟨(x - a).valuation - j₀, ?_⟩
      rw [hnorm]; congr 2; omega
  -- Step 4: Sum over `j ≥ j₀` with cutoff `J` to get `C * e^(1/k)`:
  refine ⟨j₀, (2 : ℝ) ^ (vc + 2 * s + 1) * 2 + 4, by positivity, fun E => ?_⟩
  set e := (haar E).toReal
  have he_nn : 0 ≤ e := ENNReal.toReal_nonneg
  have he_le1 : e ≤ 1 := by
    have : haar E ≤ 1 := by rw [← haar_univ]; exact measure_mono (Set.subset_univ _)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
  have htsum_bound : (haar (Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E)).toReal ≤
      ∑' j : ℕ, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal := by
    have hsubE : Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E ⊆
        {a} ∪ ⋃ j : ℕ, (A (j₀ + j) ∩ f ⁻¹' E) := by
      intro x ⟨hxB, hxE⟩
      rcases hpart hxB with rfl | hxU
      · exact Or.inl rfl
      · right; simp only [Set.mem_iUnion] at hxU ⊢
        obtain ⟨j, hj⟩ := hxU; exact ⟨j, hj, hxE⟩
    have hm1 : haar (Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E) ≤
        ∑' j : ℕ, haar (A (j₀ + j) ∩ f ⁻¹' E) := by
      calc haar (Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E)
          ≤ haar ({a} ∪ ⋃ j : ℕ, (A (j₀ + j) ∩ f ⁻¹' E)) := measure_mono hsubE
        _ ≤ haar {a} + haar (⋃ j : ℕ, (A (j₀ + j) ∩ f ⁻¹' E)) := measure_union_le _ _
        _ = haar (⋃ j : ℕ, (A (j₀ + j) ∩ f ⁻¹' E)) := by rw [haar_singleton, zero_add]
        _ ≤ ∑' j : ℕ, haar (A (j₀ + j) ∩ f ⁻¹' E) := measure_iUnion_le _
    have hsumm : Summable (fun j : ℕ => (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal) := by
      refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun j => hann_vol (j₀ + j) E) ?_
      have hg : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hg.mul_left ((1 / 2 : ℝ) ^ j₀)).congr (fun j => (pow_add (1 / 2 : ℝ) j₀ j).symm)
    have hfin_tsum : (∑' j : ℕ, haar (A (j₀ + j) ∩ f ⁻¹' E)) ≠ ⊤ := by
      rw [← lt_top_iff_ne_top]
      calc (∑' j : ℕ, haar (A (j₀ + j) ∩ f ⁻¹' E))
          ≤ ∑' j : ℕ, ((2 : ℝ≥0∞) ^ (j₀ + j))⁻¹ := ENNReal.tsum_le_tsum (fun j => by
              have hsub : A (j₀ + j) ∩ f ⁻¹' E ⊆ Metric.closedBall a ((2 : ℝ) ^ (-((j₀ + j : ℕ) : ℤ))) := by
                intro x ⟨hxA, _⟩
                simp [Metric.mem_closedBall, dist_eq_norm, show ‖x - a‖ = _ from hxA]
              exact (measure_mono hsub).trans_eq (haar_closedBall a (j₀ + j)))
        _ ≤ ∑' j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ := ENNReal.tsum_le_tsum (fun j =>
              ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by omega)))
        _ = 2 := by
            have hinv : ∀ j : ℕ, ((2 : ℝ≥0∞) ^ j)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ j := fun j => ENNReal.inv_pow
            simp_rw [hinv]
            rw [ENNReal.tsum_geometric]
            have : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              have h1 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
                rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
              exact ENNReal.sub_eq_of_eq_add (by finiteness) h1.symm
            rw [this, inv_inv]
        _ < ⊤ := by norm_num
    calc (haar (Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E)).toReal
        ≤ (∑' j : ℕ, haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal := ENNReal.toReal_mono hfin_tsum hm1
      _ = ∑' j : ℕ, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal :=
          ENNReal.tsum_toReal_eq (fun j => measure_ne_top haar _)
  by_cases he0 : e = 0
  · have hzero : ∀ j : ℕ, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal = 0 := fun j => by
      have h1 := hann_scale (j₀ + j) (by omega) E
      have h2 : 0 ≤ (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal := ENNReal.toReal_nonneg
      rw [show (haar E).toReal = 0 from he0, mul_zero] at h1; linarith
    have hts0 : (∑' j : ℕ, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal) = 0 := by simp [hzero]
    rw [hts0] at htsum_bound
    exact htsum_bound.trans (by positivity)
  · have he_pos : 0 < e := lt_of_le_of_ne he_nn (Ne.symm he0)
    -- Choose `J : ℕ` such that `2^(-J) ≤ e^(1/k) < 2^(-(J-1))`, i.e., `J = ⌊Real.logb 2 (1 / e) / k⌋₊`:
    let y : ℝ := e ^ ((1 : ℝ) / (k : ℝ))
    have hy_pos : 0 < y := Real.rpow_pos_of_pos he_pos _
    have hy_le1 : y ≤ 1 := Real.rpow_le_one he_nn he_le1 (by positivity)
    let J : ℕ := Nat.floor (Real.logb 2 (1 / y))
    have hlog_nn : 0 ≤ Real.logb 2 (1 / y) := Real.logb_nonneg (by norm_num) (one_le_one_div hy_pos hy_le1)
    have hJ_le : (J : ℝ) ≤ Real.logb 2 (1 / y) := Nat.floor_le hlog_nn
    have hJ_lt : Real.logb 2 (1 / y) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    -- Hence `2^J ≤ 1 / y < 2^(J + 1)`, so `2^(-J) < 2 * y` and `2^((k-1)*J) * e ≤ y`:
    have h2J_le : (2 : ℝ) ^ J ≤ 1 / y := by
      have h1 : (2 : ℝ) ^ (J : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (1 / y)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ_le
      rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    have h1y_lt : 1 / y < (2 : ℝ) ^ (J + 1) := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 (1 / y)) < (2 : ℝ) ^ ((J : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hJ_lt
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          show ((J : ℝ) + 1) = ((J + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
      exact h1
    have hinv2J : (1 / 2 : ℝ) ^ J ≤ 2 * y := by
      have h1 : 1 < (2 : ℝ) ^ (J + 1) * y := (div_lt_iff₀ hy_pos).mp h1y_lt
      rw [one_div, inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]
      rw [pow_succ'] at h1; linarith
    have hyk : y ^ k = e := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul he_nn, one_div_mul_cancel (by positivity), Real.rpow_one]
    have hhead_term : (2 : ℝ) ^ ((k - 1) * J) * e ≤ y := by
      have h2J_y : (2 : ℝ) ^ J * y ≤ 1 := (le_div_iff₀ hy_pos).mp h2J_le
      have hpow : ((2 : ℝ) ^ J * y) ^ (k - 1) ≤ 1 := pow_le_one₀ (by positivity) h2J_y
      rw [mul_pow, ← pow_mul, mul_comm J] at hpow
      have hy_split : y ^ (k - 1) * y = e := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), hyk]
      calc (2 : ℝ) ^ ((k - 1) * J) * e
          = ((2 : ℝ) ^ ((k - 1) * J) * y ^ (k - 1)) * y := by rw [← hy_split]; ring
        _ ≤ 1 * y := mul_le_mul_of_nonneg_right hpow hy_pos.le
        _ = y := one_mul y
    -- Split the tsum at `N = J - j₀` (so `j₀ + j < J` for `j < N`, and `j₀ + j ≥ J` for `j ≥ N`):
    set N := J - j₀
    have hsumm : Summable (fun j : ℕ => (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal) := by
      refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun j => hann_vol (j₀ + j) E) ?_
      have hg : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hg.mul_left ((1 / 2 : ℝ) ^ j₀)).congr (fun j => (pow_add (1 / 2 : ℝ) j₀ j).symm)
    have hsplit_sum : (∑' j : ℕ, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal) =
        (∑ j ∈ Finset.range N, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal) +
        (∑' j : ℕ, (haar (A (j₀ + (j + N)) ∩ f ⁻¹' E)).toReal) :=
      (Summable.sum_add_tsum_nat_add N hsumm).symm
    -- Head sum `≤ (2^(vc + 2s + 1) * 2) * y`:
    have hhead : (∑ j ∈ Finset.range N, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal) ≤
        (2 : ℝ) ^ (vc + 2 * s + 1) * 2 * y := by
      have h1 : (∑ j ∈ Finset.range N, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal) ≤
          ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (vc + 2 * s + 1) * e * ((2 : ℝ) ^ (k - 1)) ^ (j₀ + j)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := hann_scale (j₀ + j) (by omega) E
        rw [← pow_mul]
        linarith
      have hgeom : (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k - 1)) ^ (j₀ + j)) ≤ 2 * (2 : ℝ) ^ ((k - 1) * J) := by
        have hsub : (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k - 1)) ^ (j₀ + j)) ≤
            ∑ m ∈ Finset.range J, ((2 : ℝ) ^ (k - 1)) ^ m := by
          have hinj : ∀ j ∈ Finset.range N, j₀ + j ∈ Finset.range J := by
            intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          calc ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k - 1)) ^ (j₀ + j)
              = ∑ m ∈ (Finset.range N).image (fun j => j₀ + j), ((2 : ℝ) ^ (k - 1)) ^ m := by
                rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
            _ ≤ ∑ m ∈ Finset.range J, ((2 : ℝ) ^ (k - 1)) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm; exact hinj j hj) (fun _ _ _ => by positivity)
        have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
          have : 1 ≤ k - 1 := by omega
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) this
        have hgs := geom_sum_eq (ne_of_gt (by linarith : (1 : ℝ) < (2 : ℝ) ^ (k - 1))) J
        calc ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k - 1)) ^ (j₀ + j)
            ≤ ∑ m ∈ Finset.range J, ((2 : ℝ) ^ (k - 1)) ^ m := hsub
          _ = (((2 : ℝ) ^ (k - 1)) ^ J - 1) / ((2 : ℝ) ^ (k - 1) - 1) := hgs
          _ ≤ ((2 : ℝ) ^ (k - 1)) ^ J / 1 := by
              apply div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ ((k - 1) * J) := by rw [div_one, ← pow_mul]
          _ ≤ 2 * (2 : ℝ) ^ ((k - 1) * J) := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((k - 1) * J) by positivity]
      calc (∑ j ∈ Finset.range N, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal)
          ≤ (2 : ℝ) ^ (vc + 2 * s + 1) * e * ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (k - 1)) ^ (j₀ + j) := by
            rw [Finset.mul_sum]; exact h1
        _ ≤ (2 : ℝ) ^ (vc + 2 * s + 1) * e * (2 * (2 : ℝ) ^ ((k - 1) * J)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (2 : ℝ) ^ (vc + 2 * s + 1) * 2 * ((2 : ℝ) ^ ((k - 1) * J) * e) := by ring
        _ ≤ (2 : ℝ) ^ (vc + 2 * s + 1) * 2 * y :=
            mul_le_mul_of_nonneg_left hhead_term (by positivity)
    -- Tail sum `≤ 4 * y`:
    have htail : (∑' j : ℕ, (haar (A (j₀ + (j + N)) ∩ f ⁻¹' E)).toReal) ≤ 4 * y := by
      have hsumm_shift : Summable (fun j : ℕ => (haar (A (j₀ + (j + N)) ∩ f ⁻¹' E)).toReal) :=
        hsumm.comp_injective (fun _ _ h => by omega)
      have hsumm_g : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle_t : ∀ j : ℕ, (haar (A (j₀ + (j + N)) ∩ f ⁻¹' E)).toReal ≤ (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ j := by
        intro j
        calc (haar (A (j₀ + (j + N)) ∩ f ⁻¹' E)).toReal
            ≤ (1 / 2 : ℝ) ^ (j₀ + (j + N)) := hann_vol _ E
          _ ≤ (1 / 2 : ℝ) ^ (J + j) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ j := pow_add _ _ _
      calc (∑' j : ℕ, (haar (A (j₀ + (j + N)) ∩ f ⁻¹' E)).toReal)
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ j :=
            hsumm_shift.tsum_le_tsum hle_t hsumm_g
        _ = (1 / 2 : ℝ) ^ J * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
        _ = (1 / 2 : ℝ) ^ J * 2 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        _ ≤ (2 * y) * 2 := mul_le_mul_of_nonneg_right hinv2J (by norm_num)
        _ = 4 * y := by ring
    calc (haar (Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E)).toReal
        ≤ ∑' j : ℕ, (haar (A (j₀ + j) ∩ f ⁻¹' E)).toReal := htsum_bound
      _ ≤ (2 : ℝ) ^ (vc + 2 * s + 1) * 2 * y + 4 * y := by rw [hsplit_sum]; linarith
      _ = ((2 : ℝ) ^ (vc + 2 * s + 1) * 2 + 4) * y := by ring

/-- **Paper 10, Lemma `lem:pullback` (Sharp Dyadic Pullback Bound):**
For every nonconstant `P : Polynomial ℤ`, with `k_P = maxLocalOrder P`, there exists `C > 0`
such that for EVERY subset `E ⊆ ℤ_[2]`,
`(haar (P₂⁻¹ E)).toReal ≤ C * ((haar E).toReal) ^ (1 / k_P)`. -/
theorem padic_pullback_bound (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree) :
    let f := fun x : PadicInt 2 => (toPadicPoly P).eval x
    ∃ C : ℝ, 0 < C ∧ ∀ E : Set (PadicInt 2),
      (haar (f ⁻¹' E)).toReal ≤ C * ((haar E).toReal) ^ ((1 : ℝ) / (maxLocalOrder P : ℝ)) := by
  classical
  intro f
  set kP := maxLocalOrder P
  have hkP_spec := maxLocalOrder_spec hdeg
  have hkP1 : 1 ≤ kP := hkP_spec.1
  -- The critical set `Z = {a ∈ ℤ_[2] | P₂'(a) = 0}` is finite since `P₂' ≠ 0`!
  have hP'_ne : (toPadicPoly P).derivative ≠ 0 := by
    rw [toPadicPoly_derivative]
    apply toPadicPoly_ne_zero
    intro h0
    have hPne : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
    have hcoeff : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg]
      have h1 : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
      have h2 : (((P.natDegree - 1 : ℕ) : ℤ) + 1) ≠ 0 := by omega
      exact mul_ne_zero h1 h2
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff rfl
  let Z : Finset (PadicInt 2) := (toPadicPoly P).derivative.roots.toFinset
  have hZ_iff : ∀ a : PadicInt 2, a ∈ Z ↔ (toPadicPoly P).derivative.eval a = 0 := by
    intro a; simp [Z, Polynomial.mem_roots hP'_ne, Polynomial.IsRoot]
  -- Every `a ∈ Z` has `2 ≤ localOrder P a ≤ kP`, so `critical_ball_pullback_bound` gives `(j₀ a, C a)`:
  have hcrit : ∀ a ∈ Z, ∃ (j₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ E : Set (PadicInt 2),
      (haar (Metric.closedBall a ((2 : ℝ) ^ (-(j₀ : ℤ))) ∩ f ⁻¹' E)).toReal ≤
        C * ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) := by
    intro a ha
    have hda : (toPadicPoly P).derivative.eval a = 0 := (hZ_iff a).mp ha
    have hk2 : 2 ≤ localOrder P a := by
      have hk1 : 1 ≤ localOrder P a := localOrder_pos hdeg a
      by_contra hlt
      have hk_eq : localOrder P a = 1 := by omega
      have hc1 : (shiftedPoly P a).coeff 1 ≠ 0 := by
        rw [← hk_eq]
        exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (shiftedPoly_ne_zero hdeg a)
      rw [shiftedPoly_coeff_one] at hc1
      exact hc1 hda
    obtain ⟨j₀, C, hC, hbd⟩ := critical_ball_pullback_bound hdeg a hk2
    refine ⟨j₀, C, hC, fun E => ?_⟩
    have hk_le : localOrder P a ≤ kP := hkP_spec.2.2.1 a
    have he_nn : 0 ≤ (haar E).toReal := ENNReal.toReal_nonneg
    have he_le1 : (haar E).toReal ≤ 1 := by
      have : haar E ≤ 1 := by rw [← haar_univ]; exact measure_mono (Set.subset_univ _)
      exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
    have hexp_le : (1 : ℝ) / (kP : ℝ) ≤ (1 : ℝ) / (localOrder P a : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < localOrder P a)) (by exact_mod_cast hk_le)
    have hrpow : ((haar E).toReal) ^ ((1 : ℝ) / (localOrder P a : ℝ)) ≤
        ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) := by
      by_cases h0 : (haar E).toReal = 0
      · rw [h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne he_nn (Ne.symm h0)) he_le1 hexp_le
    exact (hbd E).trans (mul_le_mul_of_nonneg_left hrpow hC.le)
  choose jCrit CCrit hCCrit_pos hCCrit_bd using hcrit
  -- The remaining compact set `K = univ \ ⋃_{a ∈ Z} closedBall a (2^(-(jCrit a)))` has `P₂'(b) ≠ 0` everywhere:
  let Ucrit : Set (PadicInt 2) := ⋃ a : Z, Metric.closedBall a.1 ((2 : ℝ) ^ (-(jCrit a.1 a.2 : ℤ)))
  have hUcrit_open : IsOpen Ucrit :=
    isOpen_iUnion (fun a => IsUltrametricDist.isOpen_closedBall a.1 (by positivity))
  let K : Set (PadicInt 2) := Ucritᶜ
  have hK_compact : IsCompact K := isCompact_univ.of_isClosed_subset hUcrit_open.isClosed_compl (Set.subset_univ _)
  -- Cover `K` by regular open balls `closedBall b (2^(-(s_b + 1)))`:
  let sReg : PadicInt 2 → ℕ := fun b => ((toPadicPoly P).derivative.eval b).valuation
  have hK_cov : K ⊆ ⋃ b ∈ K, Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) :=
    fun b hb => Set.mem_biUnion hb (Metric.mem_closedBall_self (by positivity))
  obtain ⟨Fset, hFsetK, hF_fin, hFset_cov⟩ := hK_compact.elim_finite_subcover_image
    (fun b _ => IsUltrametricDist.isOpen_closedBall b (by positivity)) hK_cov
  let F : Finset (PadicInt 2) := hF_fin.toFinset
  have hFK : ∀ b ∈ F, b ∈ K := fun b hb => hFsetK (hF_fin.mem_toFinset.mp hb)
  have hFcov : K ⊆ ⋃ b ∈ F, Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hFset_cov hx)
    exact Set.mem_iUnion₂.mpr ⟨b, hF_fin.mem_toFinset.mpr hb, hxb⟩
  -- Regular ball contribution on each `b ∈ F`:
  have hreg_each : ∀ b ∈ F, ∀ E : Set (PadicInt 2),
      (haar (Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) ∩ f ⁻¹' E)).toReal ≤
        (2 : ℝ) ^ (sReg b) * ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) := by
    intro b hb E
    have hbK : b ∈ K := hFK b hb
    have hdb : (toPadicPoly P).derivative.eval b ≠ 0 := by
      intro h0
      have hbZ : b ∈ Z := (hZ_iff b).mpr h0
      exact hbK (Set.mem_iUnion.mpr ⟨⟨b, hbZ⟩, Metric.mem_closedBall_self (by positivity)⟩)
    have hiso := regular_ball_scaled_isometry P b hdb
    have hm := haar_preimage_le_of_scaled_isometry hiso E
    have htr := ENNReal.toReal_mono (by finiteness) hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at htr
    have he_nn : 0 ≤ (haar E).toReal := ENNReal.toReal_nonneg
    have he_le1 : (haar E).toReal ≤ 1 := by
      have : haar E ≤ 1 := by rw [← haar_univ]; exact measure_mono (Set.subset_univ _)
      exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
    have he_le_rpow : (haar E).toReal ≤ ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) := by
      by_cases h0 : (haar E).toReal = 0
      · rw [h0, Real.zero_rpow (by positivity)]
      · calc (haar E).toReal = ((haar E).toReal) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne he_nn (Ne.symm h0)) he_le1
                (div_le_one_of_le₀ (by exact_mod_cast hkP1) (by positivity))
    exact htr.trans (mul_le_mul_of_nonneg_left he_le_rpow (by positivity))
  -- Total constant `C = 1 + ∑_{a ∈ Z} CCrit a + ∑_{b ∈ F} 2^(sReg b)`:
  let Ctot : ℝ := 1 + (∑ a : Z, CCrit a.1 a.2) + (∑ b ∈ F, (2 : ℝ) ^ (sReg b))
  have hCtot_pos : 0 < Ctot := by
    have h1 : 0 ≤ ∑ a : Z, CCrit a.1 a.2 := Finset.sum_nonneg (fun a _ => (hCCrit_pos a.1 a.2).le)
    have h2 : 0 ≤ ∑ b ∈ F, (2 : ℝ) ^ (sReg b) := Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp only [Ctot]; linarith
  refine ⟨Ctot, hCtot_pos, fun E => ?_⟩
  have hcov_all : f ⁻¹' E ⊆
      (⋃ a : Z, (Metric.closedBall a.1 ((2 : ℝ) ^ (-(jCrit a.1 a.2 : ℤ))) ∩ f ⁻¹' E)) ∪
      (⋃ b ∈ F, (Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) ∩ f ⁻¹' E)) := by
    intro x hx
    by_cases hxU : x ∈ Ucrit
    · left
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨a, ha, hx⟩
    · right
      have hxF := hFcov hxU
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxF
      exact Set.mem_iUnion₂.mpr ⟨b, hb, hxb, hx⟩
  have hm_all : haar (f ⁻¹' E) ≤
      (∑ a : Z, haar (Metric.closedBall a.1 ((2 : ℝ) ^ (-(jCrit a.1 a.2 : ℤ))) ∩ f ⁻¹' E)) +
      (∑ b ∈ F, haar (Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) ∩ f ⁻¹' E)) := by
    calc haar (f ⁻¹' E)
        ≤ haar ((⋃ a : Z, (Metric.closedBall a.1 ((2 : ℝ) ^ (-(jCrit a.1 a.2 : ℤ))) ∩ f ⁻¹' E)) ∪
                (⋃ b ∈ F, (Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) ∩ f ⁻¹' E))) :=
          measure_mono hcov_all
      _ ≤ haar (⋃ a : Z, _) + haar (⋃ b ∈ F, _) := measure_union_le _ _
      _ ≤ (∑ a : Z, haar _) + (∑ b ∈ F, haar _) :=
          add_le_add (measure_iUnion_fintype_le _ _) (measure_biUnion_finset_le _ _)
  have hfin1 : (∑ a : Z, haar (Metric.closedBall a.1 ((2 : ℝ) ^ (-(jCrit a.1 a.2 : ℤ))) ∩ f ⁻¹' E)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top haar _)
  have hfin2 : (∑ b ∈ F, haar (Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) ∩ f ⁻¹' E)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top haar _)
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hm_all
  rw [ENNReal.toReal_add hfin1 hfin2,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top haar _),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top haar _)] at htr
  have hsum1 : ∑ a : Z, (haar (Metric.closedBall a.1 ((2 : ℝ) ^ (-(jCrit a.1 a.2 : ℤ))) ∩ f ⁻¹' E)).toReal ≤
      (∑ a : Z, CCrit a.1 a.2) * ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun a _ => hCCrit_bd a.1 a.2 E)
  have hsum2 : ∑ b ∈ F, (haar (Metric.closedBall b ((2 : ℝ) ^ (-((sReg b + 1 : ℕ) : ℤ))) ∩ f ⁻¹' E)).toReal ≤
      (∑ b ∈ F, (2 : ℝ) ^ (sReg b)) * ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun b hb => hreg_each b hb E)
  have hrpow_nn : 0 ≤ ((haar E).toReal) ^ ((1 : ℝ) / (kP : ℝ)) := by positivity
  dsimp only [Ctot]
  nlinarith

/-- **Sharpness of `1 / k_P` (Paper 10, Lemma `lem:pullback`):**
No exponent `α > 1 / k_P` satisfies `(haar (P₂⁻¹ E)).toReal ≤ C * (haar E).toReal ^ α`
uniformly over measurable sets `E ⊆ ℤ_[2]`. -/
theorem padic_pullback_sharp (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree)
    {α C : ℝ} (hα : (1 : ℝ) / (maxLocalOrder P : ℝ) < α) :
    let f := fun x : PadicInt 2 => (toPadicPoly P).eval x
    ∃ E : Set (PadicInt 2), MeasurableSet E ∧ 0 < (haar E).toReal ∧
      C * ((haar E).toReal) ^ α < (haar (f ⁻¹' E)).toReal := by
  intro f
  obtain ⟨hkP1, _, _, a₀, ha₀⟩ := maxLocalOrder_spec hdeg
  set kP := maxLocalOrder P
  set Q := shiftedPoly P a₀
  have hQ_low : ∀ i < kP, Q.coeff i = 0 := fun i hi => by
    apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    change i < localOrder P a₀
    rw [ha₀]; exact hi
  -- For EVERY `j : ℕ`, `f '' closedBall a₀ (2^(-j)) ⊆ closedBall (f a₀) (2^(-(kP * j)))`:
  have hmap : ∀ j : ℕ, Metric.closedBall a₀ ((2 : ℝ) ^ (-(j : ℤ))) ⊆
      f ⁻¹' Metric.closedBall (f a₀) ((2 : ℝ) ^ (-((kP * j : ℕ) : ℤ))) := by
    intro j x hx
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    set z := x - a₀
    have hfz : f x - f a₀ = Q.eval z := by
      dsimp only [f, Q, z]; rw [shiftedPoly_eval]; simp
    rw [hfz, Polynomial.eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => ?_)
    by_cases hik : i < kP
    · rw [hQ_low i hik, zero_mul, norm_zero]; positivity
    · rw [norm_mul, norm_pow]
      have hc1 : ‖Q.coeff i‖ ≤ 1 := PadicInt.norm_le_one _
      have hzpow : ‖z‖ ^ i ≤ (2 : ℝ) ^ (-((kP * j : ℕ) : ℤ)) := by
        calc ‖z‖ ^ i ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ i := pow_le_pow_left₀ (norm_nonneg _) hx i
          _ = (2 : ℝ) ^ (-(i * j : ℤ)) := by rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-((kP * j : ℕ) : ℤ)) := by
              apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              have : kP ≤ i := by omega
              push_cast; nlinarith
      exact (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans (by rwa [one_mul])
  -- Choose `j` large enough that `C * (2^(-(kP * j)))^α < 2^(-j)` (since `α * kP > 1`!):
  have hgap : 0 < α * (kP : ℝ) - 1 := by
    have hk_pos : (0 : ℝ) < (kP : ℝ) := by exact_mod_cast (by omega : 0 < kP)
    have := (div_lt_iff₀ hk_pos).mp hα
    linarith
  have hbase : (2 : ℝ) ^ (-(α * (kP : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htarget : 0 < (1 : ℝ) / (max C 1) := by positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one htarget hbase
  let E : Set (PadicInt 2) := Metric.closedBall (f a₀) ((2 : ℝ) ^ (-((kP * j : ℕ) : ℤ)))
  refine ⟨E, Metric.isClosed_closedBall.measurableSet, ?_, ?_⟩
  · have hE : (haar E).toReal = (1 / 2 : ℝ) ^ (kP * j) := by
      rw [haar_closedBall, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div, inv_pow]
    rw [hE]; positivity
  · have hE : (haar E).toReal = (2 : ℝ) ^ (-((kP * j : ℕ) : ℝ)) := by
      rw [haar_closedBall, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
          Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hpre : (2 : ℝ) ^ (-(j : ℝ)) ≤ (haar (f ⁻¹' E)).toReal := by
      have hm := measure_mono (μ := haar) (hmap j)
      rw [haar_closedBall] at hm
      have htr := ENNReal.toReal_mono (measure_ne_top haar _) hm
      rwa [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
           ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)] at htr
    have hpow_eq : ((haar E).toReal) ^ α = (2 : ℝ) ^ (-(j : ℝ)) * ((2 : ℝ) ^ (-(α * (kP : ℝ) - 1))) ^ j := by
      rw [hE, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hC_lt : C * ((2 : ℝ) ^ (-(α * (kP : ℝ) - 1))) ^ j < 1 := by
      have h1 : max C 1 * ((2 : ℝ) ^ (-(α * (kP : ℝ) - 1))) ^ j < 1 := by
        rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < max C 1)] at hj
      have h2 : C * ((2 : ℝ) ^ (-(α * (kP : ℝ) - 1))) ^ j ≤
          max C 1 * ((2 : ℝ) ^ (-(α * (kP : ℝ) - 1))) ^ j :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      linarith
    calc C * ((haar E).toReal) ^ α
        = (2 : ℝ) ^ (-(j : ℝ)) * (C * ((2 : ℝ) ^ (-(α * (kP : ℝ) - 1))) ^ j) := by rw [hpow_eq]; ring
      _ < (2 : ℝ) ^ (-(j : ℝ)) * 1 := mul_lt_mul_of_pos_left hC_lt (by positivity)
      _ = (2 : ℝ) ^ (-(j : ℝ)) := mul_one _
      _ ≤ (haar (f ⁻¹' E)).toReal := hpre

/-! ## Section 5: Unconditional Quantitative Polynomial Synchronization (Paper 10, Theorem `thm:sync`) -/

/-- Every ordinary Collatz step decreases a number by at most a factor of `2`: `n ≤ 2^j * step^[j] n`. -/
private lemma collatz_step_lower_bound (n j : ℕ) : n ≤ 2 ^ j * Collatz.step^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    have hstep : Collatz.step^[j] n ≤ 2 * Collatz.step (Collatz.step^[j] n) := by
      unfold Collatz.step
      split_ifs with h
      · obtain ⟨k, hk⟩ := h; rw [hk]; omega
      · omega
    exact ih.trans (Nat.mul_le_mul_left _ hstep)

/-- If two positive integers exceed `2^m * R` and meet at ordinary time `m`, then their entire
ordinary first-visit records on `[0, R]` coincide! -/
private lemma eq_visitRecord_of_ordinary_merge {R m n₁ n₂ : ℕ}
    (h1 : 2 ^ m * R < n₁) (h2 : 2 ^ m * R < n₂)
    (hmerge : Collatz.step^[m] n₁ = Collatz.step^[m] n₂) :
    visitRecord R n₁ = visitRecord R n₂ := by
  ext a
  have habove : ∀ n, 2 ^ m * R < n → ∀ j < m, R < Collatz.step^[j] n := by
    intro n hn j hj
    have hlb := collatz_step_lower_bound n j
    have h2 : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hj.le
    have hmul : 2 ^ j * R < 2 ^ j * Collatz.step^[j] n := by
      calc 2 ^ j * R ≤ 2 ^ m * R := Nat.mul_le_mul_right R h2
        _ < n := hn
        _ ≤ 2 ^ j * Collatz.step^[j] n := hlb
    exact Nat.lt_of_mul_lt_mul_left hmul
  have ha_le : a.1 ≤ R := a.2
  have hsame : ∀ k : ℕ, Collatz.step^[k] n₁ = a.1 ↔ Collatz.step^[k] n₂ = a.1 := by
    intro k
    by_cases hkm : k < m
    · have hgt1 := habove n₁ h1 k hkm
      have hgt2 := habove n₂ h2 k hkm
      omega
    · have hge : m ≤ k := by omega
      have heq : Collatz.step^[k] n₁ = Collatz.step^[k] n₂ := by
        rw [show k = (k - m) + m by omega, Function.iterate_add_apply, Function.iterate_add_apply, hmerge]
      rw [heq]
  unfold visitRecord firstVisit
  congr 1; ext t; simp [hsame]

/-- **Paper 10, Theorem `thm:sync` (Unconditional Quantitative Polynomial Synchronization):**
Let `P : Polynomial ℤ` be nonconstant (`1 ≤ P.natDegree`) with positive leading coefficient
(`0 < P.leadingCoeff`), and fix `D : ℤ` and `R : ℕ`. Then there exist `C > 0` and `M₀ ≥ 2` such
that for EVERY `M ≥ M₀`, the octave failure fraction satisfies
```
  (1 / M) * #{m ∈ [M, 2M) : visitRecord R (P(m)) ≠ visitRecord R (P(m) + D)}
    ≤ C * (Real.log M) ^ (-1 / (2 * k_P))
```
Zero external hypotheses, zero `sorry`, strictly standard axioms! -/
theorem polynomial_synchronization_unconditional (P : Polynomial ℤ)
    (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) (D : ℤ) (R : ℕ) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ 2 ≤ M₀ ∧ ∀ M ≥ M₀,
      open Classical in
      (((Finset.Ico M (2 * M)).filter (fun m : ℕ =>
          visitRecord R (P.eval (m : ℤ)).toNat ≠
          visitRecord R (P.eval (m : ℤ) + D).toNat)).card : ℝ) / (M : ℝ) ≤
        C * (Real.log (M : ℝ)) ^ (-(1 : ℝ) / (2 * (maxLocalOrder P : ℝ))) := by
  classical
  set kP := maxLocalOrder P
  have hkP1 : 1 ≤ kP := (maxLocalOrder_spec hdeg).1
  have hkP_pos : (0 : ℝ) < (kP : ℝ) := by exact_mod_cast (by omega : 0 < kP)
  -- Pull in Paper P07's unconditional square-root tail (`Collatz.ShortcutPair.square_root_tail`)
  -- and Paper 10's sharp dyadic pullback bound (`padic_pullback_bound`):
  obtain ⟨C₁, hC₁, htail⟩ := Collatz.ShortcutPair.square_root_tail
  obtain ⟨C_P, hC_P, hpull⟩ := padic_pullback_bound P hdeg
  -- Polynomial lower growth: for `B = ∑_{i < deg P} |coeff i|` and `m ≥ 2 * B + 1`, `m ≤ 2 * P(m)`!
  let B : ℕ := ∑ i ∈ Finset.range P.natDegree, (P.coeff i).natAbs
  have hP_ge : ∀ m : ℕ, 2 * B + 1 ≤ m → (m : ℤ) ≤ 2 * P.eval (m : ℤ) := by
    intro m hm
    have hm1 : 1 ≤ m := by omega
    have heval : P.eval (m : ℤ) =
        P.leadingCoeff * (m : ℤ) ^ P.natDegree +
          ∑ i ∈ Finset.range P.natDegree, P.coeff i * (m : ℤ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hlow : |∑ i ∈ Finset.range P.natDegree, P.coeff i * (m : ℤ) ^ i| ≤
        (B : ℤ) * (m : ℤ) ^ (P.natDegree - 1) := by
      calc |∑ i ∈ Finset.range P.natDegree, P.coeff i * (m : ℤ) ^ i|
          ≤ ∑ i ∈ Finset.range P.natDegree, |P.coeff i * (m : ℤ) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range P.natDegree, ((P.coeff i).natAbs : ℤ) * (m : ℤ) ^ (P.natDegree - 1) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hilt : i ≤ P.natDegree - 1 := by rw [Finset.mem_range] at hi; omega
            rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hm1) hilt)
              (Nat.cast_nonneg _)
        _ = (B : ℤ) * (m : ℤ) ^ (P.natDegree - 1) := by rw [← Finset.sum_mul]; simp [B]
    have hpow_split : (m : ℤ) ^ P.natDegree = (m : ℤ) * (m : ℤ) ^ (P.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg]
    have hpow_ge1 : (1 : ℤ) ≤ (m : ℤ) ^ (P.natDegree - 1) := one_le_pow₀ (by exact_mod_cast hm1)
    have hlc1 : (1 : ℤ) ≤ P.leadingCoeff := by omega
    have hlead : (m : ℤ) * (m : ℤ) ^ (P.natDegree - 1) ≤ P.leadingCoeff * (m : ℤ) ^ P.natDegree := by
      rw [hpow_split]; exact le_mul_of_one_le_left (by positivity) hlc1
    have hneg := neg_abs_le (∑ i ∈ Finset.range P.natDegree, P.coeff i * (m : ℤ) ^ i)
    have hdiff : ((m : ℤ) - 2 * (B : ℤ)) * (m : ℤ) ^ (P.natDegree - 1) ≥ 0 := by
      apply mul_nonneg (by omega) (by positivity)
    have hmain : (m : ℤ) * (m : ℤ) ^ (P.natDegree - 1) ≤
        2 * (P.leadingCoeff * (m : ℤ) ^ P.natDegree - (B : ℤ) * (m : ℤ) ^ (P.natDegree - 1)) := by
      nlinarith
    have hm_le : (m : ℤ) ≤ (m : ℤ) * (m : ℤ) ^ (P.natDegree - 1) :=
      le_mul_of_one_le_right (by positivity) hpow_ge1
    linarith
  -- Choose `M₀ ≥ 256` large enough so `h = Nat.log 2 M / 4 ≥ 2` and `2^(2*h) * R < P(m)` and `< P(m) + D`:
  let M₀ : ℕ := max 256 (max (2 * B + 1) (16 * (R + D.natAbs + 1) ^ 2 + 1))
  -- Constant `C` from `C_P`, `C₁`, `D`, and `h ≥ log M / (8 * log 2)`:
  let L_D : ℝ := 1 + Real.log (1 + |(D : ℝ)|)
  have hLD_pos : 0 < L_D := by
    have : 0 ≤ Real.log (1 + |(D : ℝ)|) := Real.log_nonneg (by linarith [abs_nonneg (D : ℝ)])
    dsimp only [L_D]; linarith
  let C_sync : ℝ := 2 * C_P * (C₁ * Real.sqrt (L_D * 8 * Real.log 2)) ^ ((1 : ℝ) / (kP : ℝ))
  have hCsync_pos : 0 < C_sync := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [C_sync]; positivity
  refine ⟨C_sync, M₀, hCsync_pos, by omega, fun M hM => ?_⟩
  set h := Nat.log 2 M / 4
  have hM256 : 256 ≤ M := le_trans (le_max_left _ _) hM
  have hlogM_ge8 : 8 ≤ Nat.log 2 M := by
    exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 8 ≤ M)
  have hh_ge2 : 2 ≤ h := by dsimp only [h]; omega
  have hh_pos : 1 ≤ h := by omega
  have h2_4h_le : 2 ^ (4 * h) ≤ M := by
    calc 2 ^ (4 * h) ≤ 2 ^ (Nat.log 2 M) := Nat.pow_le_pow_right (by norm_num) (by dsimp only [h]; omega)
      _ ≤ M := Nat.pow_log_le_self 2 (by omega)
  have h2h_le_M : 2 ^ h ≤ M :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : h ≤ 4 * h)).trans h2_4h_le
  -- Height check on `m ∈ [M, 2*M)`: `2^(2*h) * R < P(m)` and `2^(2*h) * R < P(m) + D` and both positive!
  have hheight : ∀ m ∈ Finset.Ico M (2 * M),
      ((2 ^ (2 * h) * R : ℕ) : ℤ) < P.eval (m : ℤ) ∧
      ((2 ^ (2 * h) * R : ℕ) : ℤ) < P.eval (m : ℤ) + D ∧
      0 < P.eval (m : ℤ) ∧ 0 < P.eval (m : ℤ) + D := by
    intro m hm
    have hmM : M ≤ m := (Finset.mem_Ico.mp hm).1
    have hPm : (m : ℤ) ≤ 2 * P.eval (m : ℤ) :=
      hP_ge m (by have : 2 * B + 1 ≤ M₀ := le_trans (le_max_left _ _) (le_max_right _ _); omega)
    have hsq : (4 * (2 ^ (2 * h) * (R + D.natAbs + 1))) ^ 2 < M ^ 2 := by
      have hM_big : 16 * (R + D.natAbs + 1) ^ 2 < M := by
        have : 16 * (R + D.natAbs + 1) ^ 2 + 1 ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      have hpow2 : (2 ^ (2 * h)) ^ 2 = 2 ^ (4 * h) := by rw [← pow_mul]; congr 1; omega
      calc (4 * (2 ^ (2 * h) * (R + D.natAbs + 1))) ^ 2
          = 2 ^ (4 * h) * (16 * (R + D.natAbs + 1) ^ 2) := by rw [← hpow2]; ring
        _ ≤ M * (16 * (R + D.natAbs + 1) ^ 2) := Nat.mul_le_mul_right _ h2_4h_le
        _ < M * M := Nat.mul_lt_mul_of_pos_left hM_big (by omega)
        _ = M ^ 2 := by ring
    have hlin : 4 * (2 ^ (2 * h) * (R + D.natAbs + 1)) < M := by nlinarith
    have h2h_ge1 : 1 ≤ 2 ^ (2 * h) := Nat.one_le_pow _ _ (by norm_num)
    have hRD : 2 * (2 ^ (2 * h) * R + D.natAbs + 1) < M := by
      have : D.natAbs + 1 ≤ 2 ^ (2 * h) * (D.natAbs + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have hD_le : -(D.natAbs : ℤ) ≤ D := by have := neg_abs_le D; rwa [Int.abs_eq_natAbs] at this
    have hRDZ : 2 * (((2 ^ (2 * h) * R : ℕ) : ℤ) + (D.natAbs : ℤ) + 1) < (m : ℤ) := by
      have : 2 * (2 ^ (2 * h) * R + D.natAbs + 1) < m := lt_of_lt_of_le hRD hmM
      exact_mod_cast this
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- Residue set `B_h = {r : ZMod (2^h) | integerStateAt 0 D (P.eval r.val) h ≠ absorbed}`:
  let Bh : Finset (ZMod (2 ^ h)) :=
    Finset.univ.filter (fun r => integerStateAt 0 D (P.eval (r.val : ℤ)) h ≠ absorbed)
  -- Every failing `m ∈ [M, 2M)` has `(m : ZMod (2^h)) ∈ Bh`:
  let failSet := (Finset.Ico M (2 * M)).filter (fun m : ℕ =>
      visitRecord R (P.eval (m : ℤ)).toNat ≠ visitRecord R (P.eval (m : ℤ) + D).toNat)
  have hfail_mem : ∀ m ∈ failSet, (m : ZMod (2 ^ h)) ∈ Bh := by
    intro m hm
    obtain ⟨hmI, hne⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2, hp1, hp2⟩ := hheight m hmI
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro habs
    -- First show `P.eval (m : ℤ)` has the same `ZMod (2^h)` residue as `P.eval ((m : ZMod (2^h)).val : ℤ)`:
    have hres_eq : ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ h)) =
        ((P.eval (((m : ZMod (2 ^ h)).val : ℕ) : ℤ) : ℤ) : ZMod (2 ^ h)) := by
      have hm_eq : ((m : ℤ) : ZMod (2 ^ h)) = ((((m : ZMod (2 ^ h)).val : ℕ) : ℤ) : ZMod (2 ^ h)) := by
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hhom : ∀ z : ℤ, ((P.eval z : ℤ) : ZMod (2 ^ h)) =
          (P.map (Int.castRingHom (ZMod (2 ^ h)))).eval (z : ZMod (2 ^ h)) := fun z => by
        rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod (2 ^ h))) z
      rw [hhom, hhom, hm_eq]
    have habs_m : integerStateAt 0 D (P.eval (m : ℤ)) h = absorbed := by
      rw [integerStateAt_congr 0 h D (P.eval (m : ℤ)) (P.eval (((m : ZMod (2 ^ h)).val : ℕ) : ℤ)) hres_eq]
      exact habs
    obtain ⟨t, ht, hmerge⟩ := absorption_same_clock D (P.eval (m : ℤ)) h hp1 hp2 habs_m
    have h2t_le : 2 ^ t * R ≤ 2 ^ (2 * h) * R :=
      Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by norm_num) ht)
    have hn1 : 2 ^ t * R < (P.eval (m : ℤ)).toNat := by omega
    have hn2 : 2 ^ t * R < (P.eval (m : ℤ) + D).toNat := by omega
    exact hne (eq_visitRecord_of_ordinary_merge hn1 hn2 hmerge)
  -- Period counting on `[M, 2M)`: `failSet.card ≤ (M / 2^h + 1) * Bh.card`:
  have hcard_le : failSet.card ≤ (M / 2 ^ h + 1) * Bh.card := by
    let q := 2 ^ h
    have hq_pos : 0 < q := by positivity
    let g : failSet → Fin (M / q + 1) × Bh := fun x =>
      (⟨(x.1 - M) / q, by
        have hxlt : x.1 < 2 * M := (Finset.mem_Ico.mp (Finset.mem_filter.mp x.2).1).2
        have hxge : M ≤ x.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp x.2).1).1
        have : (x.1 - M) / q ≤ M / q := Nat.div_le_div_right (by omega)
        omega⟩,
       ⟨(x.1 : ZMod q), hfail_mem x.1 x.2⟩)
    have hginj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      have h1 : (x.1 - M) / q = (y.1 - M) / q := congrArg (fun z => z.1.val) hxy
      have h2 : (x.1 : ZMod q) = (y.1 : ZMod q) := congrArg (fun z => z.2.val) hxy
      have hmod : x.1 % q = y.1 % q := (ZMod.natCast_eq_natCast_iff' x.1 y.1 q).mp h2
      have hxge : M ≤ x.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp x.2).1).1
      have hyge : M ≤ y.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp y.2).1).1
      have hsub_mod : (x.1 - M) % q = (y.1 - M) % q := by
        have h1' : ((x.1 - M : ℕ) : ZMod q) = ((y.1 - M : ℕ) : ZMod q) := by
          rw [Nat.cast_sub hxge, Nat.cast_sub hyge, h2]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'
      have hsub_eq : x.1 - M = y.1 - M := by
        rw [← Nat.div_add_mod (x.1 - M) q, ← Nat.div_add_mod (y.1 - M) q, h1, hsub_mod]
      omega
    have hle := Fintype.card_le_of_injective g hginj
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hle
  -- Relate `Bh.card / 2^h` to `haar (P₂⁻¹ E_h)` via `haar_cylinder_union`:
  let f : PadicInt 2 → PadicInt 2 := fun x => (toPadicPoly P).eval x
  let Eh : Set (PadicInt 2) := {x | ∀ n : ℕ, (n : ℝ) ≤ (h : ℝ) → stateAt 0 D x n ≠ absorbed}
  have hEh_eq : Eh = {x : PadicInt 2 | stateAt 0 D x h ≠ absorbed} := by
    ext x
    simp only [Eh, Set.mem_setOf_eq]
    constructor
    · intro hx; exact hx h le_rfl
    · intro hx n hn
      have hnh : n ≤ h := by exact_mod_cast hn
      exact fun hab => hx (by rw [show h = n + (h - n) by omega]; exact stateAt_absorbed_add 0 D x n (h - n) hab)
  have hcyl_sub : (⋃ r ∈ Bh, cylinder h r) ⊆ f ⁻¹' Eh := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨r, hr, hxr⟩ := hx
    have hr_bad : integerStateAt 0 D (P.eval (r.val : ℤ)) h ≠ absorbed := (Finset.mem_filter.mp hr).2
    rw [Set.mem_preimage, hEh_eq, Set.mem_setOf_eq, stateAt_eq_residue]
    -- Show `PadicInt.toZModPow h (f x) = ((P.eval (r.val : ℤ) : ℤ) : ZMod (2^h))`:
    have hfx_mod : PadicInt.toZModPow h (f x) = ((P.eval (r.val : ℤ) : ℤ) : ZMod (2 ^ h)) := by
      have hx_mod : PadicInt.toZModPow h x = r := hxr
      have hring : PadicInt.toZModPow h (f x) =
          (P.map (Int.castRingHom (ZMod (2 ^ h)))).eval (PadicInt.toZModPow h x) := by
        dsimp only [f, toPadicPoly]
        rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.eval_map]
        have hcomp : (PadicInt.toZModPow h).comp (Int.castRingHom (PadicInt 2)) =
            Int.castRingHom (ZMod (2 ^ h)) := RingHom.ext_int _ _
        rw [hcomp]
      have hhom : ((P.eval (r.val : ℤ) : ℤ) : ZMod (2 ^ h)) =
          (P.map (Int.castRingHom (ZMod (2 ^ h)))).eval ((r.val : ℤ) : ZMod (2 ^ h)) := by
        rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod (2 ^ h))) _
      have hr_cast : ((r.val : ℤ) : ZMod (2 ^ h)) = r := by simp [ZMod.natCast_zmod_val]
      rw [hring, hx_mod, hhom, hr_cast]
    have hcongr := integerStateAt_congr 0 h D ((PadicInt.toZModPow h (f x)).val : ℤ) (P.eval (r.val : ℤ)) (by
      rw [hfx_mod]; simp [ZMod.natCast_zmod_val])
    rw [hcongr]
    exact hr_bad
  have hBh_le_haar : (Bh.card : ℝ) / (2 : ℝ) ^ h ≤ (haar (f ⁻¹' Eh)).toReal := by
    have hm := measure_mono (μ := haar) hcyl_sub
    rw [haar_cylinder_union h Bh] at hm
    have htr := ENNReal.toReal_mono (measure_ne_top haar _) hm
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at htr
    exact htr
  -- Combine `hcard_le`, `hBh_le_haar`, `hpull`, and `htail`:
  have hfrac_le : (failSet.card : ℝ) / (M : ℝ) ≤ 2 * (haar (f ⁻¹' Eh)).toReal := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    have hcardR : (failSet.card : ℝ) ≤ ((M / 2 ^ h + 1 : ℕ) : ℝ) * (Bh.card : ℝ) := by exact_mod_cast hcard_le
    have hquot : ((M / 2 ^ h + 1 : ℕ) : ℝ) * (2 : ℝ) ^ h ≤ 2 * (M : ℝ) := by
      have hdiv_le : ((M / 2 ^ h : ℕ) : ℝ) * (2 : ℝ) ^ h ≤ (M : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self M (2 ^ h)
      have h2h_R : (2 : ℝ) ^ h ≤ (M : ℝ) := by exact_mod_cast h2h_le_M
      push_cast; linarith
    calc (failSet.card : ℝ) / (M : ℝ)
        ≤ (((M / 2 ^ h + 1 : ℕ) : ℝ) * (Bh.card : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_right hcardR hM_pos.le
      _ = (((M / 2 ^ h + 1 : ℕ) : ℝ) * (2 : ℝ) ^ h / (M : ℝ)) * ((Bh.card : ℝ) / (2 : ℝ) ^ h) := by
          field_simp
      _ ≤ 2 * (haar (f ⁻¹' Eh)).toReal := by
          have hfac : ((M / 2 ^ h + 1 : ℕ) : ℝ) * (2 : ℝ) ^ h / (M : ℝ) ≤ 2 :=
            (div_le_iff₀ hM_pos).mpr (by linarith)
          exact mul_le_mul hfac hBh_le_haar (by positivity) (by norm_num)
  have htail_h := (htail D (h : ℝ) (by exact_mod_cast hh_pos)).trans (min_le_right _ _)
  have hpull_h := hpull Eh
  -- Compare `h = Nat.log 2 M / 4` against `Real.log M / (8 * Real.log 2)`:
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hh_lower : Real.log (M : ℝ) / (8 * Real.log 2) ≤ (h : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hM_lt : (M : ℝ) < (2 : ℝ) ^ (Nat.log 2 M + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
    have hlog_lt : Real.log (M : ℝ) < ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_lt_log (by positivity) hM_lt
      rwa [Real.log_pow] at this
    -- Since `Nat.log 2 M ≥ 8`, `Nat.log 2 M + 1 ≤ 8 * (Nat.log 2 M / 4)`!
    have hnat_cmp : Nat.log 2 M + 1 ≤ 8 * h := by dsimp only [h]; omega
    have hreal_cmp : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 8 * (h : ℝ) := by exact_mod_cast hnat_cmp
    rw [div_le_iff₀ (by positivity)]
    calc Real.log (M : ℝ) ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.log 2 := hlog_lt.le
      _ ≤ (8 * (h : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hreal_cmp hlog2_pos.le
      _ = (h : ℝ) * (8 * Real.log 2) := by ring
  have hsqrt_le : C₁ * Real.sqrt (L_D / (h : ℝ)) ≤
      (C₁ * Real.sqrt (L_D * 8 * Real.log 2)) * (Real.log (M : ℝ)) ^ (-(1 : ℝ) / 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv_le : L_D / (h : ℝ) ≤ (L_D * 8 * Real.log 2) * (Real.log (M : ℝ))⁻¹ := by
      have hh_posR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
      calc L_D / (h : ℝ)
          ≤ L_D / (Real.log (M : ℝ) / (8 * Real.log 2)) :=
            div_le_div_of_nonneg_left hLD_pos.le (by positivity) hh_lower
        _ = (L_D * 8 * Real.log 2) * (Real.log (M : ℝ))⁻¹ := by field_simp
    have hsq := Real.sqrt_le_sqrt hdiv_le
    rw [Real.sqrt_mul (by positivity)] at hsq
    have hinv_sqrt : Real.sqrt ((Real.log (M : ℝ))⁻¹) = (Real.log (M : ℝ)) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hlogM_pos.le, ← Real.rpow_neg hlogM_pos.le]
      congr 1; ring
    rw [hinv_sqrt] at hsq
    calc C₁ * Real.sqrt (L_D / (h : ℝ))
        ≤ C₁ * (Real.sqrt (L_D * 8 * Real.log 2) * (Real.log (M : ℝ)) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = _ := by ring
  have hrpow_le : ((haar Eh).toReal) ^ ((1 : ℝ) / (kP : ℝ)) ≤
      (C₁ * Real.sqrt (L_D * 8 * Real.log 2)) ^ ((1 : ℝ) / (kP : ℝ)) *
        (Real.log (M : ℝ)) ^ (-(1 : ℝ) / (2 * (kP : ℝ))) := by
    have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg (htail_h.trans hsqrt_le) (by positivity : 0 ≤ (1 : ℝ) / (kP : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlogM_pos.le] at h1
    have hexp : (-(1 : ℝ) / 2) * ((1 : ℝ) / (kP : ℝ)) = -(1 : ℝ) / (2 * (kP : ℝ)) := by ring
    rwa [hexp] at h1
  calc (failSet.card : ℝ) / (M : ℝ)
      ≤ 2 * (haar (f ⁻¹' Eh)).toReal := hfrac_le
    _ ≤ 2 * (C_P * ((haar Eh).toReal) ^ ((1 : ℝ) / (kP : ℝ))) :=
        mul_le_mul_of_nonneg_left hpull_h (by norm_num)
    _ ≤ 2 * (C_P * ((C₁ * Real.sqrt (L_D * 8 * Real.log 2)) ^ ((1 : ℝ) / (kP : ℝ)) *
          (Real.log (M : ℝ)) ^ (-(1 : ℝ) / (2 * (kP : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hC_P.le) (by norm_num)
    _ = C_sync * (Real.log (M : ℝ)) ^ (-(1 : ℝ) / (2 * (kP : ℝ))) := by dsimp only [C_sync]; ring

/-- **Explicit Square Specializations (Paper 10, Theorem `thm:sync`):**
For `P(X) = X^2` and `P(X) = X^2 + 1`, the exception fraction is `O_{D, R}((log M)^(-1/4))`. -/
theorem quadratic_synchronization_X_sq (D : ℤ) (R : ℕ) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ 2 ≤ M₀ ∧ ∀ M ≥ M₀,
      open Classical in
      (((Finset.Ico M (2 * M)).filter (fun m : ℕ =>
          visitRecord R ((m : ℤ) ^ 2).toNat ≠
          visitRecord R ((m : ℤ) ^ 2 + D).toNat)).card : ℝ) / (M : ℝ) ≤
        C * (Real.log (M : ℝ)) ^ (-(1 : ℝ) / 4) := by
  classical
  obtain ⟨C, M₀, hC, hM₀, hbd⟩ :=
    polynomial_synchronization_unconditional (Polynomial.X ^ 2) (by simp) (by simp) D R
  rw [maxLocalOrder_X_sq] at hbd
  refine ⟨C, M₀, hC, hM₀, fun M hM => ?_⟩
  have h1 := hbd M hM
  have hexp : -(1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = -(1 : ℝ) / 4 := by norm_num
  rw [hexp] at h1
  have heq : ((Finset.Ico M (2 * M)).filter (fun m : ℕ => visitRecord R ((m : ℤ) ^ 2).toNat ≠ visitRecord R ((m : ℤ) ^ 2 + D).toNat)) = ((Finset.Ico M (2 * M)).filter (fun m : ℕ => visitRecord R ((Polynomial.X ^ 2 : Polynomial ℤ).eval (m : ℤ)).toNat ≠ visitRecord R ((Polynomial.X ^ 2 : Polynomial ℤ).eval (m : ℤ) + D).toNat)) := by ext m; simp [Polynomial.eval_pow, Polynomial.eval_X]
  rw [heq]; exact h1

theorem quadratic_synchronization_X_sq_add_one (D : ℤ) (R : ℕ) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ 2 ≤ M₀ ∧ ∀ M ≥ M₀,
      open Classical in
      (((Finset.Ico M (2 * M)).filter (fun m : ℕ =>
          visitRecord R ((m : ℤ) ^ 2 + 1).toNat ≠
          visitRecord R ((m : ℤ) ^ 2 + 1 + D).toNat)).card : ℝ) / (M : ℝ) ≤
        C * (Real.log (M : ℝ)) ^ (-(1 : ℝ) / 4) := by
  classical
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hlc : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_one]; norm_num
  obtain ⟨C, M₀, hC, hM₀, hbd⟩ :=
    polynomial_synchronization_unconditional (Polynomial.X ^ 2 + 1)
      (by omega) (by rw [hlc]; norm_num) D R
  rw [maxLocalOrder_X_sq_add_one] at hbd
  refine ⟨C, M₀, hC, hM₀, fun M hM => ?_⟩
  have h1 := hbd M hM
  have hexp : -(1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = -(1 : ℝ) / 4 := by norm_num
  rw [hexp] at h1
  have heq : ((Finset.Ico M (2 * M)).filter (fun m : ℕ => visitRecord R ((m : ℤ) ^ 2 + 1).toNat ≠ visitRecord R ((m : ℤ) ^ 2 + 1 + D).toNat)) = ((Finset.Ico M (2 * M)).filter (fun m : ℕ => visitRecord R ((Polynomial.X ^ 2 + 1 : Polynomial ℤ).eval (m : ℤ)).toNat ≠ visitRecord R ((Polynomial.X ^ 2 + 1 : Polynomial ℤ).eval (m : ℤ) + D).toNat)) := by ext m; simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [heq]; exact h1

end
end Langlands.PadicPullback
