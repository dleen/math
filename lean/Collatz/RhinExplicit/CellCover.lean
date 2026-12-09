import Collatz.PositiveDensityArchive.Erdos1135.NumberTheory.Rhin.ContinuousRemainder

/-!
# Parameterised rational certificates for Rhin's real remainder

This is an additive interface: the archived `239/1000`, cost-`20` certificate
is unchanged.  The factors, exact-millionth multiplicities, endpoint/vertex
maxima, and the upper/lower thousandth envelopes are the archive's literal
objects, including Rhin's printed `-108` quadratic (not Wu's `-104` variant).

A `RhinRemainderCover r Γ` supplies two exact rational chains and certificates.
The universal estimate is conditional on that supplied cover; the two sample
cells below are not a cover, and do not establish either improved global rate.
Proof acceptance of this new module is a separate gate.
-/

namespace Collatz
namespace RhinExplicit

open Erdos1135.NumberTheory.Rhin
open Polynomial
open scoped BigOperators

noncomputable section

/-- The archive's validity predicate with only the raw remainder rate changed.
The strict rational product inequality is the emitter's arithmetic obligation. -/
def rhinCellValidAt (r : ℚ) (c : RhinCell) : Prop :=
  c.left < c.right ∧
    2 ≤ c.left ∧ c.right ≤ 4 ∧
    (∀ i : Fin 6, 0 < rhinCellMax c i) ∧
    (∏ i : Fin 6, rhinCellMax c i ^ rhinCellExponent c i) <
      (r * c.left) ^ 1000

/-- Two closed contiguous chains, together with all the exact finite
arithmetic needed by the real-interval bridge.  No numerical sample or
unchecked table enters this interface. -/
structure RhinRemainderCover (r Γ : ℚ) where
  base_pos : 0 < r
  cost_pos : 0 < Γ
  cells23 : List RhinCell
  cells34 : List RhinCell
  chain23 : rhinCellChain 2 3 cells23
  chain34 : rhinCellChain 3 4 cells34
  valid23 : ∀ c ∈ cells23, rhinCellValidAt r c
  valid34 : ∀ c ∈ cells34, rhinCellValidAt r c
  cost23 : ∀ c ∈ cells23, rhinCellCost c ≤ Γ
  cost34 : ∀ c ∈ cells34, rhinCellCost c ≤ Γ

/-- Validity retains the strict positivity needed by the floor-loss lemma. -/
theorem rhinCellMax_pos_of_validAt
    {r : ℚ} {c : RhinCell} (hc : rhinCellValidAt r c) (i : Fin 6) :
    0 < rhinCellMax c i :=
  hc.2.2.2.1 i

/-- The below-one loss computed over `ℚ` is exactly the loss over `ℝ`. -/
theorem rhinCellCost_cast (c : RhinCell) :
    (rhinCellCost c : ℝ) =
      ∏ i : Fin 6,
        if (rhinCellMax c i : ℝ) < 1 then
          (rhinCellMax c i : ℝ)⁻¹ else 1 := by
  unfold rhinCellCost
  push_cast
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hSmall : rhinCellMax c i < (1 : ℚ)
  · have hSmallR : (rhinCellMax c i : ℝ) < 1 := by exact_mod_cast hSmall
    simp [hSmall, hSmallR]
  · have hSmallR : ¬ (rhinCellMax c i : ℝ) < 1 := by
      intro hR
      apply hSmall
      exact_mod_cast hR
    simp [hSmall, hSmallR]

/-- The public generic `cellProductBound` consumes the same rounded
exponents as the archive, now at an arbitrary nonnegative rational rate.
This holds for every natural index, including zero and all floor losses. -/
theorem literalRhinCell_product_bound_at
    (r : ℚ) (hr : 0 ≤ r) (c : RhinCell)
    (hc : rhinCellValidAt r c) (n : ℕ) :
    (∏ i : Fin 6, (rhinCellMax c i : ℝ) ^ literalRhinMultiplicity i n) ≤
      (rhinCellCost c : ℝ) * ((r : ℝ) * (c.left : ℝ)) ^ n := by
  have hLeft : 0 ≤ (c.left : ℝ) := by
    have hZeroTwo : (0 : ℚ) ≤ 2 := by norm_num
    exact_mod_cast hZeroTwo.trans hc.2.1
  have hM : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
      0 < (rhinCellMax c i : ℝ) := by
    intro i hi
    exact_mod_cast rhinCellMax_pos_of_validAt hc i
  have hUpper : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
      1 ≤ (rhinCellMax c i : ℝ) →
        1000 * literalRhinMultiplicity i n ≤ rhinCellExponent c i * n := by
    intro i hi hOne
    have hOneQ : (1 : ℚ) ≤ rhinCellMax c i := by
      apply (Rat.cast_le (K := ℝ)).mp
      simpa using hOne
    have he : rhinCellExponent c i = literalRhinUpperExponent i := by
      simp [rhinCellExponent, hOneQ]
    rw [he]
    exact literalRhinMultiplicity_upper n i
  have hLower : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
      (rhinCellMax c i : ℝ) < 1 →
        rhinCellExponent c i * n ≤ 1000 * literalRhinMultiplicity i n + 1000 := by
    intro i hi hOne
    have hOneQ : rhinCellMax c i < (1 : ℚ) := by
      apply (Rat.cast_lt (K := ℝ)).mp
      simpa using hOne
    have he : rhinCellExponent c i = literalRhinLowerExponent i := by
      simp [rhinCellExponent, not_le.mpr hOneQ]
    rw [he]
    exact literalRhinMultiplicity_lower n i
  have hCellQ := hc.2.2.2.2
  have hCellR :
      (∏ i : Fin 6, (rhinCellMax c i : ℝ) ^ rhinCellExponent c i) ≤
        ((r : ℝ) * (c.left : ℝ)) ^ 1000 := by
    have hCast :
        (((∏ i : Fin 6, rhinCellMax c i ^ rhinCellExponent c i) : ℚ) : ℝ) ≤
          (((r * c.left) ^ 1000 : ℚ) : ℝ) := by
      exact_mod_cast hCellQ.le
    simpa using hCast
  have hrReal : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have h := cellProductBound
    (Finset.univ : Finset (Fin 6))
    (fun i ↦ (rhinCellMax c i : ℝ))
    (fun i ↦ literalRhinMultiplicity i n) (rhinCellExponent c) n
    (r : ℝ) (c.left : ℝ)
    hM hUpper hLower hrReal hLeft (by simpa using hCellR)
  rw [rhinCellCost_cast]
  exact h

/-- Local continuous estimate for the production polynomial, not for a
surrogate coefficient product. -/
theorem literalRhinPolynomial_abs_le_cell_at
    (r Γ : ℚ) (hr : 0 ≤ r) (hΓ : 0 ≤ Γ)
    (c : RhinCell) (hc : rhinCellValidAt r c) (hCost : rhinCellCost c ≤ Γ)
    (n : ℕ) (x : ℝ)
    (hlx : (c.left : ℝ) ≤ x) (hxr : x ≤ (c.right : ℝ)) :
    |(literalRhinPolynomial n).eval₂ (Int.castRingHom ℝ) x| ≤
      (12 : ℝ) ^ 7 * (Γ : ℝ) * ((r : ℝ) * x) ^ n := by
  have hFactors :
      (∏ i : Fin 6, |literalRhinFactorReal x i| ^ literalRhinMultiplicity i n) ≤
        ∏ i : Fin 6, (rhinCellMax c i : ℝ) ^ literalRhinMultiplicity i n := by
    have h0 : ∀ i : Fin 6, 0 ≤ |literalRhinFactorReal x i| ^ literalRhinMultiplicity i n :=
      fun _ => by positivity
    have hle : ∀ i : Fin 6, |literalRhinFactorReal x i| ^ literalRhinMultiplicity i n ≤
        (rhinCellMax c i : ℝ) ^ literalRhinMultiplicity i n := fun i =>
      pow_le_pow_left₀ (abs_nonneg _) (literalRhinFactorReal_abs_le_cellMax c x hlx hxr i) _
    induction (Finset.univ : Finset (Fin 6)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun i _ => h0 i) ((h0 a).trans (hle a))
  have hCell := literalRhinCell_product_bound_at r hr c hc n
  have hCostR : (rhinCellCost c : ℝ) ≤ (Γ : ℝ) := by exact_mod_cast hCost
  have hLeftNonneg : 0 ≤ (c.left : ℝ) := by
    have hZeroTwo : (0 : ℚ) ≤ 2 := by norm_num
    exact_mod_cast hZeroTwo.trans hc.2.1
  have hrReal : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have hΓReal : 0 ≤ (Γ : ℝ) := by exact_mod_cast hΓ
  have hBaseLeft : (r : ℝ) * (c.left : ℝ) ≤ (r : ℝ) * x :=
    mul_le_mul_of_nonneg_left hlx hrReal
  calc
    |(literalRhinPolynomial n).eval₂ (Int.castRingHom ℝ) x| =
        (12 : ℝ) ^ 7 *
          (∏ i : Fin 6,
            |literalRhinFactorReal x i| ^ literalRhinMultiplicity i n) := by
      rw [literalRhinPolynomial_eval₂_eq_factorProduct]
      simp only [abs_mul, abs_pow, Finset.abs_prod]
      norm_num
    _ ≤ (12 : ℝ) ^ 7 *
          (∏ i : Fin 6,
            (rhinCellMax c i : ℝ) ^ literalRhinMultiplicity i n) :=
      mul_le_mul_of_nonneg_left hFactors (by positivity)
    _ ≤ (12 : ℝ) ^ 7 *
          ((rhinCellCost c : ℝ) * ((r : ℝ) * (c.left : ℝ)) ^ n) :=
      mul_le_mul_of_nonneg_left hCell (by positivity)
    _ ≤ (12 : ℝ) ^ 7 *
          ((Γ : ℝ) * ((r : ℝ) * (c.left : ℝ)) ^ n) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hCostR
          (pow_nonneg (mul_nonneg hrReal hLeftNonneg) n)) (by positivity)
    _ ≤ (12 : ℝ) ^ 7 * ((Γ : ℝ) * ((r : ℝ) * x) ^ n) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hrReal hLeftNonneg) hBaseLeft n)
          hΓReal) (by positivity)
    _ = (12 : ℝ) ^ 7 * (Γ : ℝ) * ((r : ℝ) * x) ^ n := by ring

/-- A supplied finite cover gives the all-natural-index estimate on the
entire closed real interval, including both outer endpoints and `x = 3`. -/
theorem literalRhinPolynomial_abs_le_cover
    {r Γ : ℚ} (cover : RhinRemainderCover r Γ)
    (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) 4) :
    |(literalRhinPolynomial n).eval₂ (Int.castRingHom ℝ) x| ≤
      (12 : ℝ) ^ 7 * (Γ : ℝ) * ((r : ℝ) * x) ^ n := by
  by_cases hxThree : x ≤ 3
  · obtain ⟨c, hmem, hcell⟩ :=
      exists_cell_of_chain cover.chain23 hx.1 hxThree
    exact literalRhinPolynomial_abs_le_cell_at r Γ cover.base_pos.le cover.cost_pos.le
      c (cover.valid23 c hmem) (cover.cost23 c hmem) n x hcell.1 hcell.2
  · have hThree : 3 ≤ x := le_of_not_ge hxThree
    obtain ⟨c, hmem, hcell⟩ :=
      exists_cell_of_chain cover.chain34 hThree hx.2
    exact literalRhinPolynomial_abs_le_cell_at r Γ cover.base_pos.le cover.cost_pos.le
      c (cover.valid34 c hmem) (cover.cost34 c hmem) n x hcell.1 hcell.2

/-! ### Two literal arithmetic controls, not complete covers

Endpoints are copied from the frozen `cover_e11.txt` (first cell) and
`cover_e10.txt` (last cell), respectively.  The complete tables are owned by
the additive emitter, not this interface.  `norm_num` is the same
kernel-arithmetic path used by the archived cell declarations; no
`native_decide` is used.  Acceptance/runtime of these new proofs is pending.
-/

/-- First cell of the frozen exponent-11 cover. -/
def rhinCellE11Sample : RhinCell := ⟨2, 33 / 16⟩

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Literal exponent-11 arithmetic control at rate `1159/5000`. -/
theorem rhinCellE11Sample_valid :
    rhinCellValidAt (1159 / 5000) rhinCellE11Sample := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [rhinCellE11Sample]
  · norm_num [rhinCellE11Sample]
  · norm_num [rhinCellE11Sample]
  · intro i
    fin_cases i <;> norm_num [rhinCellE11Sample, rhinCellMax, rhinQ5Rat, rhinQ6Rat]
  · norm_num [rhinCellE11Sample, rhinCellMax, rhinCellExponent,
      rhinQ5Rat, rhinQ6Rat, literalRhinUpperExponent,
      literalRhinLowerExponent, Fin.prod_univ_succ]

/-- The sample's exact below-one loss is within the frozen cap. -/
theorem rhinCellE11Sample_cost_le : rhinCellCost rhinCellE11Sample ≤ 34 := by
  norm_num [rhinCellE11Sample, rhinCellCost, rhinCellMax, rhinQ5Rat, rhinQ6Rat,
    Fin.prod_univ_succ, Matrix.vecCons, Matrix.vecEmpty]

/-- Last cell of the frozen exponent-10 cover; also checks the outer endpoint `4`. -/
def rhinCellE10Sample : RhinCell := ⟨63 / 16, 4⟩

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Literal exponent-10 arithmetic control at rate `559/2500`. -/
theorem rhinCellE10Sample_valid :
    rhinCellValidAt (559 / 2500) rhinCellE10Sample := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [rhinCellE10Sample]
  · norm_num [rhinCellE10Sample]
  · norm_num [rhinCellE10Sample]
  · intro i
    fin_cases i <;> norm_num [rhinCellE10Sample, rhinCellMax, rhinQ5Rat, rhinQ6Rat]
  · norm_num [rhinCellE10Sample, rhinCellMax, rhinCellExponent,
      rhinQ5Rat, rhinQ6Rat, literalRhinUpperExponent,
      literalRhinLowerExponent, Fin.prod_univ_succ]

/-- The second sample's exact below-one loss is within the frozen cap. -/
theorem rhinCellE10Sample_cost_le : rhinCellCost rhinCellE10Sample ≤ 34 := by
  norm_num [rhinCellE10Sample, rhinCellCost, rhinCellMax, rhinQ5Rat, rhinQ6Rat,
    Fin.prod_univ_succ, Matrix.vecCons, Matrix.vecEmpty]

end

end RhinExplicit
end Collatz
