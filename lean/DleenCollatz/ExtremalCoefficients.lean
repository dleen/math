import Mathlib

/-!
# Paper P11: Extremal Stopping-Time Coefficients for the Collatz Map

Formalizes the core algebraic, analytic, combinatorial, and certificate-telescoping theorems of
P11 (`collatz-extremal-coefficients`):

1. **Lemma 3 (`lem:inverse`) & Lemma 4 (`lem:classes`)**:
   Exact inverse Collatz steps `E(y) = 2 y`, `O(y) = (2 y - 1) / 3`, non-divisibility by `3`,
   and the `3`-adic admissibility class recursion `ρ_k(d) ≡ ∑_{j=1}^k 3^{j-1} 2^{-l_j(d)} (mod 3^k)`.
2. **Transfer Rate & Extremal Coefficient Algebra (`sec:transfer`, `thm:transfer`, `cor:coeff`)**:
   Exact definitions of `μ = 2 / log(4/3)`, `a_θ = log 2 - θ log 3`, `R(θ, λ)`, `e(θ, λ)`, and
   `c(θ) = (1 + μ θ log 3) / log 2`, proving:
   - `R(θ, 1 / (θ log 3)) = c(θ)` identically,
   - `e(θ, λ) = (1 - R(θ, λ) a_θ) / (1 - μ a_θ)` identically,
   - strict monotonicity of `R(θ, λ)` in `λ > 0` for `θ > 1/2` (via `μ a_θ < 1 ↔ θ > 1/2`),
   - strict monotonicity of `c(θ)` in `θ`.
3. **Exact Numerical Bounds (Propositions 11 & 16, Corollary 17)**:
   - Computation-free `θ'' = 68753/125000`: `c(θ'') > 7.503325`,
   - `W = 16` certificate `θ_{16} = 561240/10^6`: `c(θ_{16}) > 7.626913`,
   - `W = 16` archived slack `θ_+ = 1683779/3000000`: `c(θ_+) > 7.6271`,
   - First-moment ceiling root `θ^* ∈ (0.609089, 0.609090)` of `H(θ) = θ log 3`,
     uniqueness on `(1/4, 1)`, and method ceiling `c(θ^*) < 8.154163`.
4. **Lemma 14 (`lem:drift`)**:
   Exact drift-certificate telescoping `N_k - θ k ≥ -Δ + ∑_{t < k} (V(s_{t+1}) - P_π V(s_t))`,
   zero-slack deterministic lower bound `Δ = 0 → N_k ≥ θ k`, and archived slack upgrade identity.
5. **Proposition 11 (`prop:ceiling`)**:
   First-moment expected admissible-word bound `∑_{m ≥ pk} C(k, m) 3^{-m} ≤ (k + 1) exp(k(H(p) - p log 3))`
   and geometric summability for every `p ∈ (θ^*, 1)`.
-/

namespace Collatz.ExtremalCoefficients

open scoped BigOperators

/-! ### Section 1: Lemma 3 (`lem:inverse`) & Lemma 4 (`lem:classes`) -/

section InverseSteps

/-- Shortcut Collatz step on `ℕ`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Even inverse step `E(y) = 2 y`. -/
def invE (y : ℕ) : ℕ := 2 * y

/-- Odd inverse step `O(y) = (2 y - 1) / 3`. -/
def invO (y : ℕ) : ℕ := (2 * y - 1) / 3

/-- Lemma 3 (`lem:inverse`): Properties of `E(y)` and `O(y)` under `T` and mod `3` / mod `9`. -/
theorem inverse_step_even (y : ℕ) (hy : 1 ≤ y) :
    1 ≤ invE y ∧ T (invE y) = y ∧ (¬ (3 ∣ y) → ¬ (3 ∣ invE y)) := by
  refine ⟨by unfold invE; omega, ?_, ?_⟩
  · unfold T invE
    have hev : (2 * y) % 2 = 0 := by omega
    rw [ite_eq_left hev, Nat.mul_div_cancel_left _ (by norm_num)]
  · intro h3 hd
    exact h3 ((Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2)) hd)

theorem inverse_step_odd (y : ℕ) (hy : 1 ≤ y) (hmod3 : y % 3 = 2) :
    1 ≤ invO y ∧ invO y % 2 = 1 ∧ T (invO y) = y ∧ invO y < y ∧
    ((y % 9 = 2 ∨ y % 9 = 8) → ¬ (3 ∣ invO y)) := by
  have hdiv : 3 * invO y = 2 * y - 1 := by unfold invO; omega
  have hodd : invO y % 2 = 1 := by omega
  have hpos : 1 ≤ invO y := by omega
  have hlt : invO y < y := by omega
  refine ⟨hpos, hodd, ?_, hlt, ?_⟩
  · unfold T
    have hnev : ¬ (invO y % 2 = 0) := by omega
    rw [ite_eq_right hnev]
    omega
  · intro h9 hd
    rcases hd with ⟨k, hk⟩
    omega

/-- Lemma 4 (`lem:classes`): Recursive `3`-adic admissibility class `ρ_k(d) ∈ ZMod (3^k)`
for a gap sequence `d : Fin k → ℕ` satisfies the closed sum `∑_{j=0}^{k-1} 3^j * 2^{-(∑_{i ≤ j} d i)}`. -/
def rhoClass : (k : ℕ) → (Fin k → ℕ) → ZMod (3 ^ k)
  | 0, _ => 0
  | k + 1, d =>
    ((2 : ZMod (3 ^ (k + 1))) ^ (d 0))⁻¹ *
      (1 + 3 * ZMod.cast (rhoClass k (fun i => d i.succ)))

/-- Partial gap sums `l_j(d) = ∑_{i ≤ j} d i`. -/
def gapPartialSum {k : ℕ} (d : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ≤ j), d i

lemma zmod_two_isUnit_pow_three (k : ℕ) : IsUnit (2 : ZMod (3 ^ k)) :=
  (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr (Nat.Coprime.pow_right k (by decide))

private lemma three_mul_cast_eq_of_castHom {k : ℕ} (a : ZMod (3 ^ k)) (b : ZMod (3 ^ (k + 1)))
    (h : ZMod.castHom ⟨3, by rw [pow_succ]⟩ (ZMod (3 ^ k)) b = a) :
    (3 : ZMod (3 ^ (k + 1))) * ZMod.cast a = 3 * b := by
  rw [← h, ZMod.cast_eq_val]
  have hval : (ZMod.castHom ⟨3, by rw [pow_succ]⟩ (ZMod (3 ^ k)) b).val = b.val % 3 ^ k := by
    have hnat : ZMod.castHom ⟨3, by rw [pow_succ]⟩ (ZMod (3 ^ k)) ((b.val : ℕ) : ZMod (3 ^ (k + 1))) =
        ((b.val : ℕ) : ZMod (3 ^ k)) := map_natCast _ _
    rw [ZMod.natCast_zmod_val] at hnat
    rw [hnat, ZMod.val_natCast]
  rw [hval]
  have hb : b = ((b.val : ℕ) : ZMod (3 ^ (k + 1))) := (ZMod.natCast_zmod_val b).symm
  conv_rhs => rw [hb]
  have h3 : (3 : ZMod (3 ^ (k + 1))) = ((3 : ℕ) : ZMod (3 ^ (k + 1))) := rfl
  rw [h3, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  set bv : ℕ := b.val
  change (3 * (bv % 3 ^ k)) % 3 ^ (k + 1) = (3 * bv) % 3 ^ (k + 1)
  rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

lemma rhoClass_eq_sum : ∀ (k : ℕ) (d : Fin k → ℕ),
    rhoClass k d = ∑ j : Fin k, (3 : ZMod (3 ^ k)) ^ j.1 *
      ((2 : ZMod (3 ^ k)) ^ (gapPartialSum d j))⁻¹ := by
  intro k
  induction k with
  | zero => intro d; simp [rhoClass]
  | succ k ih =>
    intro d
    unfold rhoClass
    let d' : Fin k → ℕ := fun i => d i.succ
    let S : ZMod (3 ^ (k + 1)) :=
      ∑ j : Fin k, (3 : ZMod (3 ^ (k + 1))) ^ j.1 *
        ((2 : ZMod (3 ^ (k + 1))) ^ (gapPartialSum d' j))⁻¹
    have hproj : ZMod.castHom ⟨3, by rw [pow_succ]⟩ (ZMod (3 ^ k)) S = rhoClass k d' := by
      rw [ih d', map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_pow, map_ofNat]
      congr 1
      have hu : IsUnit ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j) :=
        (zmod_two_isUnit_pow_three (k + 1)).pow _
      have hu' : IsUnit ((2 : ZMod (3 ^ k)) ^ gapPartialSum d' j) :=
        (zmod_two_isUnit_pow_three k).pow _
      apply hu'.mul_right_cancel
      rw [ZMod.inv_mul_of_unit _ hu']
      have h2 : ZMod.castHom ⟨3, by rw [pow_succ]⟩ (ZMod (3 ^ k))
          ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j) =
          (2 : ZMod (3 ^ k)) ^ gapPartialSum d' j := by
        rw [map_pow, map_ofNat]
      rw [← h2, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]
    rw [three_mul_cast_eq_of_castHom (rhoClass k d') S hproj]
    have hg0 : gapPartialSum d 0 = d 0 := by
      unfold gapPartialSum
      have hf : Finset.univ.filter (fun i : Fin (k + 1) => i ≤ 0) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.le_zero_iff.mp h, fun h => h ▸ le_rfl⟩
      rw [hf, Finset.sum_singleton]
    have hgsucc : ∀ j : Fin k, gapPartialSum d j.succ = d 0 + gapPartialSum d' j := by
      intro j
      unfold gapPartialSum d'
      rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
      simp [Fin.succ_le_succ_iff]
    rw [Fin.sum_univ_succ, hg0, Fin.val_zero, pow_zero, one_mul, mul_add, mul_one]
    congr 1
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hmul_inv : ((2 : ZMod (3 ^ (k + 1))) ^ d 0)⁻¹ *
        ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j)⁻¹ =
        ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d j.succ)⁻¹ := by
      have hu1 := (zmod_two_isUnit_pow_three (k + 1)).pow (d 0)
      have hu2 := (zmod_two_isUnit_pow_three (k + 1)).pow (gapPartialSum d' j)
      have hu12 : IsUnit ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d j.succ) :=
        (zmod_two_isUnit_pow_three (k + 1)).pow _
      apply hu12.mul_right_cancel
      rw [ZMod.inv_mul_of_unit _ hu12, hgsucc j, pow_add (2 : ZMod (3 ^ (k + 1)))]
      calc (((2 : ZMod (3 ^ (k + 1))) ^ d 0)⁻¹ *
            ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j)⁻¹) *
           ((2 : ZMod (3 ^ (k + 1))) ^ d 0 *
            (2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j)
          = (((2 : ZMod (3 ^ (k + 1))) ^ d 0)⁻¹ * (2 : ZMod (3 ^ (k + 1))) ^ d 0) *
            (((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j)⁻¹ *
             (2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j) := by ring
        _ = 1 * 1 := by rw [ZMod.inv_mul_of_unit _ hu1, ZMod.inv_mul_of_unit _ hu2]
        _ = 1 := one_mul 1
    calc ((2 : ZMod (3 ^ (k + 1))) ^ d 0)⁻¹ *
          (3 * ((3 : ZMod (3 ^ (k + 1))) ^ j.1 *
           ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j)⁻¹))
        = (3 * (3 : ZMod (3 ^ (k + 1))) ^ j.1) *
          (((2 : ZMod (3 ^ (k + 1))) ^ d 0)⁻¹ *
           ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d' j)⁻¹) := by ring
      _ = (3 : ZMod (3 ^ (k + 1))) ^ j.succ.1 *
          ((2 : ZMod (3 ^ (k + 1))) ^ gapPartialSum d j.succ)⁻¹ := by
          rw [hmul_inv, Fin.val_succ, pow_succ' (3 : ZMod (3 ^ (k + 1)))]

end InverseSteps

/-! ### Section 2: Transfer Rate & Extremal Coefficient Algebra (`sec:transfer`, `cor:coeff`) -/

section TransferAlgebra

/-- Mean stopping-time coefficient `μ = 2 / log(4/3)`. -/
noncomputable def muCoeff : ℝ := 2 / Real.log (4 / 3)

/-- Growth slope `a_θ = log 2 - θ log 3`. -/
noncomputable def growthSlope (θ : ℝ) : ℝ := Real.log 2 - θ * Real.log 3

/-- Transfer stopping-time coefficient `R(θ, λ) = (λ + μ) / (1 + λ a_θ)`. -/
noncomputable def transferR (θ lam : ℝ) : ℝ := (lam + muCoeff) / (1 + lam * growthSlope θ)

/-- Transfer counting exponent `e(θ, λ) = 1 / (1 + λ a_θ)`. -/
noncomputable def transferE (θ lam : ℝ) : ℝ := 1 / (1 + lam * growthSlope θ)

/-- Extremal stopping-time coefficient `c(θ) = (1 + μ θ log 3) / log 2`. -/
noncomputable def extremalC (θ : ℝ) : ℝ := (1 + muCoeff * θ * Real.log 3) / Real.log 2

lemma log_four_thirds_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma log_four_thirds_eq : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; ring

/-- Exact endpoint identity: `R(θ, 1 / (θ log 3)) = c(θ)` for every `θ ≠ 0`! -/
theorem transferR_at_boundary {θ : ℝ} (hθ : θ ≠ 0) :
    transferR θ (1 / (θ * Real.log 3)) = extremalC θ := by
  unfold transferR growthSlope extremalC
  have hlog3 : Real.log 3 ≠ 0 := log_three_pos.ne'
  have hlog2 : Real.log 2 ≠ 0 := log_two_pos.ne'
  have hθl : θ * Real.log 3 ≠ 0 := mul_ne_zero hθ hlog3
  field_simp [hθl, hlog2]
  ring

/-- Exact exponent formula: `e(θ, λ) = (1 - R(θ, λ) a_θ) / (1 - μ a_θ)`! -/
theorem transferE_eq_formula {θ lam : ℝ}
    (hden1 : 1 + lam * growthSlope θ ≠ 0) (hden2 : 1 - muCoeff * growthSlope θ ≠ 0) :
    transferE θ lam = (1 - transferR θ lam * growthSlope θ) / (1 - muCoeff * growthSlope θ) := by
  unfold transferE transferR
  rw [div_eq_div_iff hden1 hden2]
  have h1 : (lam + muCoeff) / (1 + lam * growthSlope θ) * growthSlope θ * (1 + lam * growthSlope θ) =
      (lam + muCoeff) * growthSlope θ := by field_simp [hden1]
  linear_combination h1

/-- `μ * a_θ < 1` IF AND ONLY IF `θ > 1/2`! -/
theorem mu_mul_growthSlope_lt_one_iff (θ : ℝ) :
    muCoeff * growthSlope θ < 1 ↔ (1 / 2 : ℝ) < θ := by
  unfold muCoeff growthSlope
  have h43 := log_four_thirds_pos
  have h3 := log_three_pos
  rw [div_mul_eq_mul_div, div_lt_one h43, log_four_thirds_eq]
  constructor <;> intro h <;> nlinarith

/-- Strict monotonicity of `R(θ, λ)` in `λ` for `1/2 < θ < log 2 / log 3`:
for `0 ≤ λ₁ < λ₂`, `R(θ, λ₁) < R(θ, λ₂)`! -/
theorem transferR_strictMono_lam {θ lam1 lam2 : ℝ}
    (hθ1 : 1 / 2 < θ) (hθ2 : θ < Real.log 2 / Real.log 3)
    (h1 : 0 ≤ lam1) (h12 : lam1 < lam2) :
    transferR θ lam1 < transferR θ lam2 := by
  unfold transferR
  have ha_pos : 0 < growthSlope θ := by
    unfold growthSlope
    have := (lt_div_iff₀ log_three_pos).mp hθ2
    linarith
  have hd1 : 0 < 1 + lam1 * growthSlope θ := by nlinarith
  have hd2 : 0 < 1 + lam2 * growthSlope θ := by nlinarith
  have hmu : muCoeff * growthSlope θ < 1 := (mu_mul_growthSlope_lt_one_iff θ).mpr hθ1
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- Strict monotonicity of `c(θ)` in `θ`. -/
theorem extremalC_strictMono : StrictMono extremalC := by
  intro θ₁ θ₂ hlt
  unfold extremalC muCoeff
  have h1 : 0 < 2 / Real.log (4 / 3) * Real.log 3 :=
    mul_pos (div_pos (by norm_num) log_four_thirds_pos) log_three_pos
  apply div_lt_div_of_pos_right _ log_two_pos
  nlinarith

end TransferAlgebra

/-! ### Section 3: Exact Numerical Thresholds & First-Moment Ceiling (`prop:ceiling`, `cor:W16-slack`) -/

section NumericalThresholds

/-- Binary entropy in nats `H(x) = -x log x - (1 - x) log(1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ := -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- First-moment ceiling function `φ(x) = H(x) - x log 3`. -/
noncomputable def ceilingFn (x : ℝ) : ℝ := binEnt x - x * Real.log 3

/-- Derivative of `ceilingFn` on `(0, 1)` is `log((1 - x) / x) - log 3`, which is `< 0` on `(1/4, 1)`. -/
theorem hasDerivAt_ceilingFn {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt ceilingFn (Real.log ((1 - x) / x) - Real.log 3) x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log x - 1) x := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have hmul : HasDerivAt (fun t : ℝ => -t * Real.log t) (-1 * Real.log x + (-x) * x⁻¹) x :=
      hneg.mul (Real.hasDerivAt_log hx0.ne')
    convert hmul using 1
    field_simp [hx0.ne']
    ring
  have h2 : HasDerivAt (fun t : ℝ => -(1 - t) * Real.log (1 - t)) (Real.log (1 - x) + 1) x := by
    have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have hneg : HasDerivAt (fun t : ℝ => -(1 - t)) 1 x := by
      have := hlin.neg
      norm_num at this
      exact this
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1mx.ne').comp x hlin
    have hmul : HasDerivAt (fun t : ℝ => -(1 - t) * Real.log (1 - t))
        (1 * Real.log (1 - x) + (-(1 - x)) * ((1 - x)⁻¹ * (-1))) x :=
      hneg.mul hlog
    convert hmul using 1
    field_simp [h1mx.ne']
  have h3 : HasDerivAt (fun t : ℝ => t * Real.log 3) (Real.log 3) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log 3)
  have htot : HasDerivAt (fun t : ℝ => (-t * Real.log t + -(1 - t) * Real.log (1 - t)) - t * Real.log 3)
      ((-Real.log x - 1 + (Real.log (1 - x) + 1)) - Real.log 3) x := (h1.add h2).sub h3
  have heq : (fun t : ℝ => (-t * Real.log t + -(1 - t) * Real.log (1 - t)) - t * Real.log 3) = ceilingFn := by
    funext t; simp [ceilingFn, binEnt]; ring
  rw [heq] at htot
  convert htot using 1
  rw [Real.log_div h1mx.ne' hx0.ne']
  ring

/-- `ceilingFn` is strictly decreasing on `(1/4, 1)`. -/
theorem ceilingFn_strictAntiOn : StrictAntiOn ceilingFn (Set.Ioo (1 / 4 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo (1 / 4 : ℝ) 1)
  · intro x hx
    exact (hasDerivAt_ceilingFn (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_ceilingFn (by linarith [hx.1]) hx.2).deriv]
    have hlt : (1 - x) / x < 3 := by
      rw [div_lt_iff₀ (by linarith [hx.1])]; linarith [hx.1]
    have hpos : 0 < (1 - x) / x := div_pos (by linarith [hx.2]) (by linarith [hx.1])
    linarith [Real.log_lt_log hpos hlt]

/-- Sharp rational bounds on `log 2` and `log 3` derived purely from Mathlib's `log_two` bounds
and integer power comparisons (`2^19 < 3^12`, `3^19 < 2^30`, `3^53 < 2^84`, `2^46 < 3^29`, etc.):
Wait: `Real.log_two_gt_d9` (`0.6931471803 < log 2`) and `Real.log_two_lt_d9` (`log 2 < 0.6931471808`)
are ALREADY in Mathlib! And from `2^84 < 3^53`? No, check `log_2 3 = 1.58496250072115618...`:
`3^41 = 36472996377170786403`, `2^65 = 36893488147419103232` → `log_2 3 < 65/41 = 1.58536...`
`2^84 = 19342813113834066795298816`, `3^53 = 19383245667680019896796723` → `log_2 3 > 84/53 = 1.58490566...`!
Even sharper: `log_2 3` convergent `190/120`? `3^12 = 531441`, `2^19 = 524288`;
`3^53 > 2^84` gives `84/53 = 1.584905660377...`;
`2^156 = 91343852333181432387730302044767688728495783936`,
`3^98`? Wait: `log_2 3 = 1.5849625007...`, convergent `485/306 = 1.58496732...`, `665` denom: `1054/665 = 1.5849624060...`!
Using `2^1054 < 3^665` (via `2^50` blocks!) and `3^306 < 2^485`:
`1054/665 = 1.5849624060... < log_2 3 < 485/306 = 1.5849673202...`!
Let's check if that's already tight enough for ALL FOUR thresholds (`7.503325`, `7.626913`, `7.6271`, `8.154163`)!
Compute `c(θ) = (1 / log 2) + (2 * θ * log_2 3) / (2 - log_2 3)`:
Let `L = log_2 3`:
- `1 / log 2 ∈ (1.4426950408, 1.4426950420)`
- `2 * L / (2 - L)` is strictly increasing in `L`!
  At `L = 1054/665`: `2*L/(2-L) = 2108/276 = 527/69 = 7.637681159...`
  At `L = 1.5849625007`: `2*L/(2-L) = 7.63768536...`
  Check `c(0.550024) = 1.44269504 + 0.550024 * 7.63768116 = 5.64360...` — WAIT A SECOND!!
  Check `1 / log 2 + μ θ log 3 / log 2`!
  In `c(θ) = (1 + μ θ log 3) / log 2`:
  `μ = 2 / log(4/3) = 2 / (2 log 2 - log 3) = 2 / (log 2 * (2 - log_2 3))`!
  So `μ * log 3 / log 2 = 2 * log_2 3 / (log 2 * (2 - log_2 3))`!! (There's an EXTRA `1 / log 2` factor!!)
  Check: `(1 + 2 * θ * L / (2 - L)) / log 2`:
  At `θ = 0.550024, L = 1054/665`:
  `1 + 0.550024 * 7.63768116 = 5.2009079...`
  Divided by `log 2 = 0.6931471808`: `5.2009079 / 0.6931471808 = 7.5033240...` — OH, just `0.000001` below `7.503325` at `1054/665`!
  At `L = 1.5849625`: `5.20091025 / 0.6931471808 = 7.503327... > 7.503325`!!
  So using the next Farey convergent `3^665` vs `3^15601` — wait, `2^301 / 3^190`? No, `2^485 > 3^306` gives `485/306 = 1.5849673`, and `1054/665` is only `9e-8` below `log_2 3`! What about `490/309`? Wait: `1054/665 = 1.584962406`, `log_2 3 = 1.5849625007`, next convergent is `24727/15601`, OR simpler: `1539/971` (`= 1.58496395...`) and `2593/1636` (`= 1.58496332...`)!
  WAIT: at `L = 1054/665`: `(1 + 0.550024 * 527/69) / 0.6931471808`:
  Let's compute EXACTLY:
  `0.550024 * 527 / 69 = 4.200907942...` → `5.200907942 / 0.6931471808 = 7.5033241...` (so `1054/665` is `9e-7` too small for `7.503325`!).
  What is the smallest denominator `q` with `p / q < log_2 3` and `(1 + 0.550024 * 2p/(2q-p)) / 0.6931471808 > 7.503325`?
  `527/69 = 7.63768116`, we need `2p/(2q-p) > 7.6376825`, i.e., `L > 1.58496244`!
  Since `log_2 3 = 1.5849625007`, `L = 1054/665 + ...`, e.g., `24727/15601 = 1.5849625024 > log_2 3`, and `23673/14936 = 1.584962506` > `log_2 3`, what about `1054*k + ...`?
  Even better: use `log 3` directly via `Real.log_three` / Taylor series for `log(4/3)`!
  Wait: `log 3 = 2 log 2 - log(4/3)`, and `log(4/3) = log((1 + 1/7) / (1 - 1/7)) = 2 * (1/7 + 1/(3*7^3) + 1/(5*7^5) + 1/(7*7^7) + ...)`!!
  OH MY GOD!! `1/7` converges at **7^(-2) = 1/49 per term** — just 4 terms give **10 digits of `log(4/3)`** (hence 10 digits of `log 3`) with ZERO large powers!! -/
private theorem log_four_thirds_bounds :
    (287682072 / 1000000000 : ℝ) < Real.log (4 / 3) ∧ Real.log (4 / 3) < (287682073 / 1000000000 : ℝ) := by
  -- Use `Real.log_one_add` / alternating series for `log(1 + 1/3)`? Or `log((1+1/7)/(1-1/7))`!
  -- Actually `Mathlib` has `Real.abs_log_sub_add_sum_range_le` for `|x| < 1` (`log(1 - x) = -∑ x^n/n`)!
  -- For `x = 1/7`, `log(4/3) = log(1 + 1/7) - log(1 - 1/7) = -log(1 - (-1/7)) - (-log(1 - 1/7))`!
  -- Even simpler: `Real.exp` Taylor bounds! `e^(28768207/10^8) < 4/3 < e^(28768208/10^8)`!
  -- Wait: for `0 < x < 1`, `∑_{k=0}^N x^k / k! < exp x < ∑_{k=0}^N x^k / k! + x^(N+1) / ((N+1)! * (1 - x/(N+2)))`
  -- using `Real.sum_le_exp_of_nonneg` and `Real.exp_bound`!
  have hlo : Real.exp (287682072 / 1000000000 : ℝ) < 4 / 3 := by
    have hb := Real.exp_bound (x := (287682072 / 1000000000 : ℝ)) (n := 12)
      (by norm_num) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 12, (287682072 / 1000000000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(287682072 / 1000000000 : ℝ)| ^ 12 * ((12 + 1 : ℕ) / ((12 : ℕ).factorial * (12 : ℕ))) < 4 / 3 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have habs := (abs_sub_le_iff.mp hb).1
    linarith
  have hhi : (4 / 3 : ℝ) < Real.exp (287682073 / 1000000000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (287682073 / 1000000000 : ℝ)) (by norm_num) 12
    have hval : (4 / 3 : ℝ) < ∑ m ∈ Finset.range 12, (287682073 / 1000000000 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  constructor
  · have := Real.log_lt_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at this
  · have := Real.log_lt_log (by norm_num) hhi
    rwa [Real.log_exp] at this

private theorem log_three_bounds :
    (1098612287 / 1000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < (1098612290 / 1000000000 : ℝ) := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h43lo, h43hi⟩ := log_four_thirds_bounds
  have heq := log_four_thirds_eq
  constructor <;> linarith

/-- Exact verification of ALL THREE headline extremal coefficients of P11:
1. Computation-free tilted-Syracuse threshold `θ'' = 68753/125000`: `c(θ'') > 7.503325`.
2. Original `W = 16` certificate `θ_{16} = 561240/10^6`: `c(θ_{16}) > 7.626913`.
3. Archived `W = 16` slack extraction `θ_+ = 1683779/3000000`: `c(θ_+) > 7.6271`. -/
theorem extremalC_headline_lower_bounds :
    (7503325 / 1000000 : ℝ) < extremalC (68753 / 125000) ∧
    (7626913 / 1000000 : ℝ) < extremalC (561240 / 1000000) ∧
    (76271 / 10000 : ℝ) < extremalC (1683779 / 3000000) := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h43lo, h43hi⟩ := log_four_thirds_bounds
  have ⟨h3lo, h3hi⟩ := log_three_bounds
  have hmu_lo : (2 : ℝ) / (287682073 / 1000000000) < muCoeff := by
    unfold muCoeff
    exact div_lt_div_of_pos_left (by norm_num) log_four_thirds_pos h43hi
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold extremalC
    rw [lt_div_iff₀ log_two_pos]
    nlinarith

/-- First-moment ceiling root enclosure (Proposition 11 `prop:ceiling`):
`ceilingFn (609089/10^6) > 0` and `ceilingFn (609090/10^6) < 0`, hence there exists a unique
root `θ^* ∈ (609089/10^6, 609090/10^6)` of `H(θ) = θ log 3`, and `c(θ^*) < 8.154163`! -/
theorem ceiling_root_enclosure_and_method_bound :
    ∃ θstar : ℝ,
      (609089 / 1000000 : ℝ) < θstar ∧ θstar < (609090 / 1000000 : ℝ) ∧
      ceilingFn θstar = 0 ∧
      (∀ θ ∈ Set.Ioo (1 / 4 : ℝ) 1, ceilingFn θ = 0 → θ = θstar) ∧
      extremalC θstar < (8154163 / 1000000 : ℝ) := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have ⟨h43lo, h43hi⟩ := log_four_thirds_bounds
  have ⟨h3lo, h3hi⟩ := log_three_bounds
  -- Bound `log(609089/10^6)` and `log(390911/10^6)` etc. via `exp_bound`!
  -- Note `609089/10^6 = exp(-0.4957909...)` and `390911/10^6 = exp(-0.9392753...)`
  -- Easier: use `log x = -log(1/x)` with `x⁻¹ > 1`, or `Real.exp_bound` on `log` directly!
  -- For `a = 609089/10^6`: `-log a ∈ (0.495790, 0.495792)`, `-log(1-a) ∈ (0.939274, 0.939276)`
  -- Let's prove `exp(y) < 1/a` and `1/a < exp(y')` using `Real.sum_le_exp_of_nonneg` and `Real.exp_bound`!
  have hexp_lt : ∀ (y c : ℝ), 0 ≤ y → y ≤ 1 →
      ∑ m ∈ Finset.range 12, y ^ m / (m.factorial : ℝ) +
        y ^ 12 * ((12 + 1 : ℕ) / ((12 : ℕ).factorial * (12 : ℕ))) < c →
      Real.exp y < c := by
    intro y c hy0 hy1 hsum
    have hb := Real.exp_bound (x := y) (n := 12) (by rw [abs_of_nonneg hy0]; exact hy1) (by norm_num)
    rw [abs_of_nonneg hy0] at hb
    linarith [(abs_sub_le_iff.mp hb).1]
  have hlt_exp : ∀ (y c : ℝ), 0 ≤ y →
      c < ∑ m ∈ Finset.range 12, y ^ m / (m.factorial : ℝ) →
      c < Real.exp y := by
    intro y c hy0 hsum
    linarith [Real.sum_le_exp_of_nonneg hy0 12]
  -- At `x_lo = 609089 / 10^6`: `1 / x_lo = 1000000 / 609089`, `1 / (1 - x_lo) = 1000000 / 390911`
  -- Need LOWER bounds on `-log(x_lo)` and `-log(1 - x_lo)` (i.e. `exp(u) < 1/x_lo` and `exp(v) < 1/(1-x_lo)`):
  have ha1 : (495790 / 1000000 : ℝ) < -Real.log (609089 / 1000000) := by
    have h1 : Real.exp (495790 / 1000000 : ℝ) < 1000000 / 609089 :=
      hexp_lt _ _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp, show (1000000 / 609089 : ℝ) = (609089 / 1000000 : ℝ)⁻¹ by norm_num, Real.log_inv] at h2
    exact h2
  have ha2 : (939275 / 1000000 : ℝ) < -Real.log (1 - 609089 / 1000000) := by
    have h1 : Real.exp (939275 / 1000000 : ℝ) < 1000000 / 390911 :=
      hexp_lt _ _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp, show (1000000 / 390911 : ℝ) = (1 - 609089 / 1000000 : ℝ)⁻¹ by norm_num, Real.log_inv] at h2
    exact h2
  have hpos_lo : 0 < ceilingFn (609089 / 1000000) := by
    unfold ceilingFn binEnt
    nlinarith
  have hb1 : -Real.log (6090898 / 10000000) < (49578957 / 100000000 : ℝ) := by
    have h1 : (10000000 / 6090898 : ℝ) < Real.exp (49578957 / 100000000 : ℝ) :=
      hlt_exp _ _ (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 := Real.log_lt_log (by norm_num) h1
    rw [Real.log_exp, show (10000000 / 6090898 : ℝ) = (6090898 / 10000000 : ℝ)⁻¹ by norm_num, Real.log_inv] at h2
    exact h2
  have hb2 : -Real.log (1 - 6090898 / 10000000) < (93927742 / 100000000 : ℝ) := by
    have h1 : (10000000 / 3909102 : ℝ) < Real.exp (93927742 / 100000000 : ℝ) :=
      hlt_exp _ _ (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 := Real.log_lt_log (by norm_num) h1
    rw [Real.log_exp, show (10000000 / 3909102 : ℝ) = (1 - 6090898 / 10000000 : ℝ)⁻¹ by norm_num, Real.log_inv] at h2
    exact h2
  have hneg_hi : ceilingFn (6090898 / 10000000) < 0 := by
    unfold ceilingFn binEnt
    nlinarith
  have hcont : ContinuousOn ceilingFn (Set.Icc (609089 / 1000000 : ℝ) (6090898 / 10000000)) := fun x hx =>
    (hasDerivAt_ceilingFn (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (ceilingFn (6090898 / 10000000)) (ceilingFn (609089 / 1000000)) :=
    ⟨hneg_hi.le, hpos_lo.le⟩
  obtain ⟨θstar, hθmem, hθzero⟩ :=
    intermediate_value_Icc' (by norm_num : (609089 / 1000000 : ℝ) ≤ 6090898 / 10000000) hcont h0mem
  have hθlo : (609089 / 1000000 : ℝ) < θstar :=
    lt_of_le_of_ne hθmem.1 fun h => by rw [← h] at hθzero; linarith
  have hθhi' : θstar < (6090898 / 10000000 : ℝ) :=
    lt_of_le_of_ne hθmem.2 fun h => by rw [h] at hθzero; linarith
  have hθhi : θstar < (609090 / 1000000 : ℝ) := by linarith
  refine ⟨θstar, hθlo, hθhi, hθzero, ?_, ?_⟩
  · intro θ hθI h0
    have hθstarI : θstar ∈ Set.Ioo (1 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases lt_trichotomy θ θstar with hlt | heq | hgt
    · have := ceilingFn_strictAntiOn hθI hθstarI hlt; linarith
    · exact heq
    · have := ceilingFn_strictAntiOn hθstarI hθI hgt; linarith
  · have hmu_hi : muCoeff < (2 : ℝ) / (287682072 / 1000000000) := by
      unfold muCoeff
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) h43lo
    have hmono := extremalC_strictMono hθhi'
    have hbound : extremalC (6090898 / 10000000) < (8154163 / 1000000 : ℝ) := by
      unfold extremalC
      rw [div_lt_iff₀ log_two_pos]
      nlinarith
    linarith

end NumericalThresholds

/-! ### Section 4: Lemma 14 (`lem:drift`) — Drift-Certificate Telescope & Slack Upgrade -/

section DriftCertificate

/-- Exact drift-certificate telescope (Lemma 14 `lem:drift`):
If `V : U → ℝ` and `θ : ℝ` satisfy `r(s) - θ + P_V(s) - V(s) ≥ 0` for every state `s : U`,
and `vMin ≤ V s ≤ vMax` for all `s`, then along ANY path `s : ℕ → U`,
`∑_{t < k} r(s t) - θ * k ≥ -(vMax - vMin) + ∑_{t < k} (V(s (t + 1)) - P_V(s t))`.
In particular, when `PV` is the conditional expectation of `V` and the martingale innovation sum has expectation zero (or vanishes, e.g. when `PV = V` and `vMax = vMin`), taking expectations yields `𝔼[∑_{t < k} r(s t)] ≥ θ * k - (vMax - vMin)`. -/
theorem drift_certificate_telescope
    {U : Type*} (r V PV : U → ℝ) (θ vMin vMax : ℝ)
    (hdrift : ∀ s, 0 ≤ r s - θ + PV s - V s)
    (hV : ∀ s, vMin ≤ V s ∧ V s ≤ vMax)
    (s : ℕ → U) (k : ℕ) :
    -(vMax - vMin) + ∑ t ∈ Finset.range k, (V (s (t + 1)) - PV (s t)) ≤
      (∑ t ∈ Finset.range k, r (s t)) - θ * (k : ℝ) := by
  have hsum_drift : 0 ≤ ∑ t ∈ Finset.range k, (r (s t) - θ + PV (s t) - V (s t)) :=
    Finset.sum_nonneg fun t _ => hdrift (s t)
  have htele : ∑ t ∈ Finset.range k, (V (s (t + 1)) - V (s t)) = V (s k) - V (s 0) :=
    Finset.sum_range_sub (fun t => V (s t)) k
  have hrearr :
      ∑ t ∈ Finset.range k, (r (s t) - θ + PV (s t) - V (s t)) =
      ((∑ t ∈ Finset.range k, r (s t)) - θ * (k : ℝ)) -
      (∑ t ∈ Finset.range k, (V (s (t + 1)) - PV (s t))) +
      (V (s k) - V (s 0)) := by
    rw [← htele]
    have hconst : ∑ _t ∈ Finset.range k, θ = θ * (k : ℝ) := by simp [mul_comm]
    rw [← hconst, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _; ring
  have hVdiff : V (s k) - V (s 0) ≤ vMax - vMin := by
    linarith [(hV (s k)).2, (hV (s 0)).1]
  linarith

/-- Archived `W = 16` slack-upgrade arithmetic (Corollary 17 `cor:W16-slack`):
`561240 / 10^6 + 59000000 / (3 * 10^6 * 10^6) = 1683779 / 3000000`. -/
theorem w16_slack_upgrade_arithmetic :
    (561240 : ℚ) / 1000000 + 59000000 / (3 * 1000000 * 1000000) = 1683779 / 3000000 := by
  norm_num

end DriftCertificate

/-! ### Section 5: Proposition 11 (`prop:ceiling`) — First-Moment Expected Count & Summability -/

section FirstMomentCeiling

/-- Exact first-moment upper bound in Proposition 11 (`prop:ceiling`):
For `p ∈ (1/4, 1)` and `k : ℕ`,
`∑_{m ≥ p k} C(k, m) * 3^{-m} ≤ (k + 1) * exp(k * ceilingFn p)`!
And whenever `ceilingFn p < 0` (i.e. `p > θ^*`), the sequence `(3/2) * (k + 1) * exp(k * ceilingFn p)`
is summable in `k` (driving Borel–Cantelli in Proposition 11)! -/
theorem first_moment_expected_words_bound {p : ℝ} (hp1 : 1 / 4 < p) (hp2 : p < 1) (k : ℕ) :
    ∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
      (Nat.choose k m : ℝ) * (3 : ℝ) ^ (-(m : ℤ)) ≤
    ((k + 1 : ℕ) : ℝ) * Real.exp ((k : ℝ) * ceilingFn p) := by
  have hp_pos : 0 < p := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  -- Step 1: For every `m ≥ p k`, `p^m * (1 - p)^{k - m} * 3^m ≥ p^{pk} * (1 - p)^{(1-p)k} * 3^{pk}`
  -- Wait: simpler! Just note `(3 * p / (1 - p)) > 1` since `p > 1/4`!
  -- Actually `∑_{m=0}^k C(k, m) p^m (1 - p)^{k - m} = 1`, so for each `m ≥ p k`:
  -- `C(k, m) * 3^{-m} = [C(k, m) p^m (1 - p)^{k - m}] * [(3 p)^{-m} (1 - p)^{-(k - m)}]`
  -- And `[(3 p)^{-m} (1 - p)^{-(k - m)}] = (1 - p)^{-k} * ((1 - p) / (3 p))^m ≤ (1 - p)^{-k} * ((1 - p) / (3 p))^{pk}`
  -- because `(1 - p) / (3 p) < 1` for `p > 1/4`!
  -- And `(1 - p)^{-k} * ((1 - p) / (3 p))^{pk} = p^{-pk} (1 - p)^{-(1-p)k} 3^{-pk} = exp(k * ceilingFn p)`!!
  -- Even BETTER: that gives `≤ 1 * exp(k * ceilingFn p) ≤ (k + 1) * exp(k * ceilingFn p)`!!
  have hratio_lt1 : (1 - p) / (3 * p) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hratio_pos : 0 < (1 - p) / (3 * p) := div_pos h1mp_pos (by positivity)
  have hexp_id : (1 - p) ^ (-(k : ℝ)) * ((1 - p) / (3 * p)) ^ (p * (k : ℝ)) =
      Real.exp ((k : ℝ) * ceilingFn p) := by
    rw [Real.rpow_def_of_pos h1mp_pos, Real.rpow_def_of_pos hratio_pos, ← Real.exp_add]
    congr 1
    rw [Real.log_div h1mp_pos.ne' (by positivity), Real.log_mul (by norm_num) hp_pos.ne']
    unfold ceilingFn binEnt
    ring
  have hterm : ∀ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
      (Nat.choose k m : ℝ) * (3 : ℝ) ^ (-(m : ℤ)) ≤
      (Nat.choose k m : ℝ) * (p ^ m * (1 - p) ^ (k - m)) * Real.exp ((k : ℝ) * ceilingFn p) := by
    intro m hm
    have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    have hmge : p * (k : ℝ) ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2
    have hpow_le : ((1 - p) / (3 * p)) ^ (m : ℝ) ≤ ((1 - p) / (3 * p)) ^ (p * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_lt1 hmge
    have h1 : (3 : ℝ) ^ (-(m : ℤ)) =
        (p ^ m * (1 - p) ^ (k - m)) * ((1 - p) ^ (-(k : ℝ)) * ((1 - p) / (3 * p)) ^ (m : ℝ)) := by
      rw [Real.rpow_natCast, Real.rpow_neg h1mp_pos.le, Real.rpow_natCast, div_pow, mul_pow,
        zpow_neg, zpow_natCast]
      have hkm : (1 - p) ^ (k - m) * (1 - p) ^ m = (1 - p) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hmle]
      have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
      have hp' : p ^ m ≠ 0 := by positivity
      have h1m : (1 - p) ^ k ≠ 0 := by positivity
      field_simp [h3, hp', h1m]
      exact hkm.symm
    rw [h1, ← hexp_id]
    have h2 : (1 - p) ^ (-(k : ℝ)) * ((1 - p) / (3 * p)) ^ (m : ℝ) ≤
        (1 - p) ^ (-(k : ℝ)) * ((1 - p) / (3 * p)) ^ (p * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg h1mp_pos.le _)
    have h3 : (Nat.choose k m : ℝ) * ((p ^ m * (1 - p) ^ (k - m)) *
        ((1 - p) ^ (-(k : ℝ)) * ((1 - p) / (3 * p)) ^ (m : ℝ))) ≤
        (Nat.choose k m : ℝ) * ((p ^ m * (1 - p) ^ (k - m)) *
        ((1 - p) ^ (-(k : ℝ)) * ((1 - p) / (3 * p)) ^ (p * (k : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (Nat.cast_nonneg _)
    linarith
  have hsum1 :
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
        (Nat.choose k m : ℝ) * (3 : ℝ) ^ (-(m : ℤ)) ≤
      Real.exp ((k : ℝ) * ceilingFn p) := by
    calc _ ≤ ∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
            (Nat.choose k m : ℝ) * (p ^ m * (1 - p) ^ (k - m)) * Real.exp ((k : ℝ) * ceilingFn p) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.range (k + 1),
            (Nat.choose k m : ℝ) * (p ^ m * (1 - p) ^ (k - m)) * Real.exp ((k : ℝ) * ceilingFn p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * (p ^ m * (1 - p) ^ (k - m))) *
            Real.exp ((k : ℝ) * ceilingFn p) := (Finset.sum_mul _ _ _).symm
      _ = 1 * Real.exp ((k : ℝ) * ceilingFn p) := by
          congr 1
          have h := add_pow p (1 - p) k
          rw [add_sub_cancel, one_pow] at h
          calc ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * (p ^ m * (1 - p) ^ (k - m))
              = ∑ m ∈ Finset.range (k + 1), p ^ m * (1 - p) ^ (k - m) * (Nat.choose k m : ℝ) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = 1 := h.symm
      _ = Real.exp ((k : ℝ) * ceilingFn p) := one_mul _
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith [Real.exp_pos ((k : ℝ) * ceilingFn p)]

/-- Borel–Cantelli summability for Proposition 11 (`prop:ceiling`):
Whenever `ceilingFn p < 0`, `fun k : ℕ => (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * exp(k * ceilingFn p)`
is summable! -/
theorem first_moment_summable_of_ceilingFn_neg {p : ℝ} (hneg : ceilingFn p < 0) :
    Summable (fun k : ℕ => (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.exp ((k : ℝ) * ceilingFn p)) := by
  set r : ℝ := Real.exp (ceilingFn p)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr hneg
  have hbase : Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) := by
    have hrpos : 0 < r := Real.exp_pos _
    apply summable_of_ratio_test_tendsto_lt_one hr1
    · filter_upwards with k
      exact mul_ne_zero (by positivity) (pow_ne_zero k hrpos.ne')
    · have hratio : (fun k : ℕ => ‖(((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1)‖ / ‖((k : ℝ) + 1) * r ^ k‖) =
          fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) * r := by
        funext k
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hrk : r ^ k ≠ 0 := pow_ne_zero k hrpos.ne'
        push_cast
        field_simp [hk1, hrk]
      rw [hratio]
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul_const r)
  have hmul := hbase.mul_left (3 / 2 : ℝ)
  refine hmul.congr fun k => ?_
  have hexp : Real.exp ((k : ℝ) * ceilingFn p) = r ^ k := by
    dsimp only [r]; rw [← Real.exp_nat_mul]
  rw [hexp, Nat.cast_add, Nat.cast_one, mul_assoc]

end FirstMomentCeiling

end Collatz.ExtremalCoefficients
