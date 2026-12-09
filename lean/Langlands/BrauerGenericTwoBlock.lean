import Langlands.SeamBrauerTheorem
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Generic Two-Block Constant-Field Criterion (Paper 15, Proposition 3.3 / `prop:generic-two-block`)

Let `E` be a field of characteristic zero containing `F₀ = ℚ(ζ₃, ∛2, ∛3, ∛5, ∛7, ∛11)`, and let
`F(x) = (9x + 7)/8` in the rational function field `RatFunc E`. Then
```
  (A(X), B(F(X)))_3 = 0  in  Br(E(X))[3]   ↔   13 ∈ E^×3  ∧  53 ∈ E^×3.
```
Zero `sorry`, zero external axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace Langlands.BrauerGenericTwoBlock

open Polynomial BrauerGroupLaw CubicSymbolAlgebra CubicNormSplit SeamBaseField BrauerReturn

noncomputable section

/-! ## Section 1: Cubes in `F₀`, Skew-Symmetry, First-Slot Bilinearity, and Steinberg Relation -/

def root2 : F₀ :=
  ⟨RadicalField.rationalRadical 2,
    IntermediateField.subset_adjoin ℚ _ (by classical simp [SeamBaseField.generators])⟩

@[simp] theorem root2_cube : root2 ^ 3 = 2 := by
  apply Subtype.ext
  change RadicalField.rationalRadical 2 ^ 3 = (2 : ℂ)
  simpa using RadicalField.rationalRadical_cube 2

@[simp] theorem root7_cube : root7 ^ 3 = 7 := by
  apply Subtype.ext
  change RadicalField.rationalRadical 7 ^ 3 = (7 : ℂ)
  simpa using RadicalField.rationalRadical_cube 7

/-- Opposite algebra of `Symbol a b ζ` is isomorphic to `Symbol b a ζ`:
`(y)ᵐᵒᵖ` and `(x)ᵐᵒᵖ` satisfy `(x)ᵐᵒᵖ * (y)ᵐᵒᵖ = (y * x)ᵐᵒᵖ = ζ • (x * y)ᵐᵒᵖ = ζ • (y)ᵐᵒᵖ * (x)ᵐᵒᵖ`. -/
def symbolOpEquiv {F : Type*} [Field F] [CharZero F] (a b ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Symbol b a ζ ≃ₐ[F] (Symbol a b ζ)ᵐᵒᵖ := by
  let f : Symbol b a ζ →ₐ[F] (Symbol a b ζ)ᵐᵒᵖ :=
    CubicSymbolAlgebra.lift b a ζ (MulOpposite.op (y a b ζ)) (MulOpposite.op (x a b ζ))
      (by
        rw [← MulOpposite.op_pow, y_cube]
        rfl)
      (by
        rw [← MulOpposite.op_pow, x_cube]
        rfl)
      (by
        rw [← MulOpposite.op_mul, y_mul_x, MulOpposite.op_smul, MulOpposite.op_mul])
  haveI : IsSimpleRing (Symbol b a ζ) := symbol_isSimple b a ζ hb ha hζ
  haveI : Nontrivial (Symbol a b ζ) := symbol_nontrivial a b ζ hζ
  have hinj : Function.Injective f := RingHom.injective f.toRingHom
  have hdim1 : Module.finrank F (Symbol b a ζ) = 9 := finrank_eq_nine b a ζ hb ha hζ
  have hdim2 : Module.finrank F (Symbol a b ζ)ᵐᵒᵖ = 9 := by
    rw [← finrank_eq_nine a b ζ ha hb hζ]
    exact (MulOpposite.opLinearEquiv F (M := Symbol a b ζ)).finrank_eq.symm
  haveI : FiniteDimensional F (Symbol b a ζ) := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional F (Symbol a b ζ)ᵐᵒᵖ := Module.finite_of_finrank_pos (by omega)
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (by omega)).mp hinj
  exact AlgEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Skew-symmetry in `BrauerGroup F`: `[Symbol b a ζ] = [Symbol a b ζ]⁻¹`. -/
theorem symbolClass_swap {F : Type u} [Field F] [CharZero F] (a b ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass b a ζ hb ha hζ = (symbolClass a b ζ ha hb hζ)⁻¹ := by
  have h1 : symbolClass b a ζ hb ha hζ = classOf (opCSA (symbolCSA a b ζ ha hb hζ)) :=
    class_eq_of_algEquiv (symbolOpEquiv a b ζ ha hb hζ)
  exact h1

/-- First-slot bilinearity in `BrauerGroup F`: `[a₁ * a₂, b]_3 = [a₁, b]_3 * [a₂, b]_3`. -/
theorem symbolClass_mul_left {F : Type u} [Field F] [CharZero F] (a₁ a₂ b ζ : F)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass (a₁ * a₂) b ζ (mul_ne_zero ha₁ ha₂) hb hζ =
      symbolClass a₁ b ζ ha₁ hb hζ * symbolClass a₂ b ζ ha₂ hb hζ := by
  have hmul := symbolClass_mul b a₁ a₂ ζ hb ha₁ ha₂ hζ
  rw [symbolClass_swap b (a₁ * a₂) ζ hb (mul_ne_zero ha₁ ha₂) hζ,
      symbolClass_swap b a₁ ζ hb ha₁ hζ,
      symbolClass_swap b a₂ ζ hb ha₂ hζ,
      ← hmul, mul_inv_rev, mul_comm]

/-- Cube invariance in the second slot: `[a, c^3 * b]_3 = [a, b]_3`. -/
theorem symbolClass_mul_cube_right {F : Type u} [Field F] [CharZero F] (a b c ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass a (c ^ 3 * b) ζ ha (mul_ne_zero (pow_ne_zero 3 hc) hb) hζ =
      symbolClass a b ζ ha hb hζ := by
  rw [← symbolClass_mul a (c ^ 3) b ζ ha (pow_ne_zero 3 hc) hb hζ]
  have hcube : symbolClass a (c ^ 3) ζ ha (pow_ne_zero 3 hc) hζ = fieldClass F := by
    have hnorm : Algebra.norm F (algebraMap F (CubicAlgebra a) c) = c ^ 3 := by
      rw [Algebra.norm_algebraMap, Module.finrank_eq_card_basis (cubicBasis a), Fintype.card_fin]
    have e := algebraNormEquiv a ζ ha hζ (algebraMap F (CubicAlgebra a) c)
      (by rw [hnorm]; exact pow_ne_zero 3 hc)
    rw [hnorm] at e
    exact symbolClass_eq_field_of_matrixEquiv a (c ^ 3) ζ ha (pow_ne_zero 3 hc) hζ e
  have h1 : fieldClass F = (1 : BrauerGroup.{u, u} F) := rfl
  rw [hcube, h1, one_mul]

/-- Cube invariance in the first slot: `[c^3 * a, b]_3 = [a, b]_3`. -/
theorem symbolClass_mul_cube_left {F : Type u} [Field F] [CharZero F] (a b c ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass (c ^ 3 * a) b ζ (mul_ne_zero (pow_ne_zero 3 hc) ha) hb hζ =
      symbolClass a b ζ ha hb hζ := by
  rw [symbolClass_swap b (c ^ 3 * a) ζ hb (mul_ne_zero (pow_ne_zero 3 hc) ha) hζ,
      symbolClass_mul_cube_right b a c ζ hb ha hc hζ,
      ← symbolClass_swap b a ζ hb ha hζ]

/-- **Steinberg Relation in `BrauerGroup F`:** `[u, 1 - u]_3 = 1` for `u ≠ 0, 1 - u ≠ 0`. -/
theorem symbolClass_steinberg {F : Type u} [Field F] [CharZero F] (u ζ : F)
    (hu : u ≠ 0) (h1u : 1 - u ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass u (1 - u) ζ hu h1u hζ = fieldClass F := by
  have hnorm : Algebra.norm F (1 - algebraMap F (CubicAlgebra u) 1 * α u) = 1 - u := by
    simpa using norm_one_sub_mul_α u (1 : F)
  have e := algebraNormEquiv u ζ hu hζ (1 - algebraMap F (CubicAlgebra u) 1 * α u)
    (by rw [hnorm]; exact h1u)
  rw [hnorm] at e
  exact symbolClass_eq_field_of_matrixEquiv u (1 - u) ζ hu h1u hζ e

/-- **Linear-Pair Steinberg Lemma:** if `s - r = d^3` (`d ≠ 0`), then `[b - r, b - s]_3 = 1`! -/
theorem symbolClass_linear_pair_eq_one {F : Type u} [Field F] [CharZero F] (b r s d ζ : F)
    (hr : b - r ≠ 0) (hs : b - s ≠ 0) (hd : d ≠ 0) (hdiff : s - r = d ^ 3)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass (b - r) (b - s) ζ hr hs hζ = fieldClass F := by
  let u : F := (b - r) / d ^ 3
  have hu : u ≠ 0 := div_ne_zero hr (pow_ne_zero 3 hd)
  have h1u_eq : 1 - u = (b - s) / (-d) ^ 3 := by
    dsimp only [u]
    have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
    have hnd3 : (-d) ^ 3 = -d ^ 3 := by ring
    rw [hnd3]
    field_simp [hd3]
    linear_combination -hdiff
  have h1u : 1 - u ≠ 0 := by rw [h1u_eq]; exact div_ne_zero hs (pow_ne_zero 3 (neg_ne_zero.mpr hd))
  have hbr : b - r = d ^ 3 * u := by dsimp only [u]; field_simp [pow_ne_zero 3 hd]
  have hbs : b - s = (-d) ^ 3 * (1 - u) := by
    rw [h1u_eq]; field_simp [pow_ne_zero 3 (neg_ne_zero.mpr hd)]
  have h1 : symbolClass (b - r) (b - s) ζ hr hs hζ =
      symbolClass (d ^ 3 * u) ((-d) ^ 3 * (1 - u)) ζ
        (mul_ne_zero (pow_ne_zero 3 hd) hu) (mul_ne_zero (pow_ne_zero 3 (neg_ne_zero.mpr hd)) h1u) hζ := by
    simp only [hbr, hbs]
  rw [h1, symbolClass_mul_cube_left u ((-d) ^ 3 * (1 - u)) d ζ hu _ hd hζ,
      symbolClass_mul_cube_right u (1 - u) (-d) ζ hu h1u (neg_ne_zero.mpr hd) hζ]
  exact symbolClass_steinberg u ζ hu h1u hζ

/-! ## Section 2: Elementary Linear-Factor `(X - r₀)`-adic Valuation Lemma on `RatFunc E` -/

/-- Exact norm-inversion symmetry: `cubicNorm a u v w = cubicNorm a⁻¹ u (a * w) (a * v)` for `a ≠ 0`. -/
theorem cubicNorm_inv {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (u v w : F) :
    cubicNorm a u v w = cubicNorm a⁻¹ u (a * w) (a * v) := by
  unfold cubicNorm
  field_simp [ha]
  ring

/-- Polynomial multiplicity helper: for an irreducible linear factor `L = X - C r₀` over a field `E`,
if `f g h D P_A Q_A P_B Q_B ∈ E[X]` satisfy
`L ∣ P_A`, `¬ L^2 ∣ P_A`, `¬ L ∣ Q_A`, `¬ L ∣ P_B`, `¬ L ∣ Q_B`, `D ≠ 0`, and
`(f^3 * Q_A^2 + P_A * Q_A * g^3 + P_A^2 * h^3 - 3 * P_A * Q_A * f * g * h) * Q_B = D^3 * Q_A^2 * P_B`,
then `P_B.eval r₀ / Q_B.eval r₀` is a cube in `E`! -/
theorem eval_isCube_of_poly_cubicNorm {E : Type*} [Field E] (r₀ : E)
    (P_A Q_A P_B Q_B f g h D : E[X])
    (hD : D ≠ 0)
    (hPA1 : (X - C r₀) ∣ P_A) (hPA2 : ¬ (X - C r₀) ^ 2 ∣ P_A)
    (hQA : ¬ (X - C r₀) ∣ Q_A) (hPB : ¬ (X - C r₀) ∣ P_B) (hQB : ¬ (X - C r₀) ∣ Q_B)
    (heq : (f ^ 3 * Q_A ^ 2 + P_A * Q_A * g ^ 3 + P_A ^ 2 * h ^ 3 -
              3 * P_A * Q_A * f * g * h) * Q_B = D ^ 3 * Q_A ^ 2 * P_B) :
    ∃ c : E, c ^ 3 = P_B.eval r₀ / Q_B.eval r₀ := by
  set L : E[X] := X - C r₀
  have hL_prime : Prime L := Polynomial.prime_X_sub_C r₀
  have hL_ne : L ≠ 0 := hL_prime.ne_zero
  -- Factor `D = L^k * D'` with `¬ L ∣ D'` (where `k = multiplicity L D`):
  have hD_fin : FiniteMultiplicity L D := FiniteMultiplicity.of_prime_left hL_prime hD
  set k := multiplicity L D
  have hDk : L ^ k ∣ D := pow_multiplicity_dvd L D
  have hDk1 : ¬ L ^ (k + 1) ∣ D := hD_fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k)
  obtain ⟨D', hD_eq⟩ := hDk
  have hD'_ndvd : ¬ L ∣ D' := fun hd => hDk1 (by rw [hD_eq, pow_succ]; exact mul_dvd_mul_left (L ^ k) hd)
  -- Helper: `L^k` divides `f`, `g`, `h`! Prove by strong descent on `m = min(v(f), v(g), v(h)) < k`?
  -- Even simpler: prove `∀ t ≤ k, L^t ∣ f ∧ L^t ∣ g ∧ L^t ∣ h` by induction on `t`!
  have hdvd_fgh : ∀ t ≤ k, L ^ t ∣ f ∧ L ^ t ∣ g ∧ L ^ t ∣ h := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨⟨f', hf'⟩, ⟨g', hg'⟩, ⟨h', hh'⟩⟩ := ih (by omega)
      -- Substitute `f = L^t * f'`, `g = L^t * g'`, `h = L^t * h'` and cancel `L^(3*t)`!
      have hD_t : L ^ (t + 1) ∣ D := (pow_dvd_pow L ht).trans (⟨D', hD_eq⟩)
      obtain ⟨D'', hD''⟩ := hD_t
      have hcancel : (f' ^ 3 * Q_A ^ 2 + P_A * Q_A * g' ^ 3 + P_A ^ 2 * h' ^ 3 -
          3 * P_A * Q_A * f' * g' * h') * Q_B = L ^ 3 * D'' ^ 3 * Q_A ^ 2 * P_B := by
        apply mul_left_cancel₀ (pow_ne_zero (3 * t) hL_ne)
        have hlhs : L ^ (3 * t) * ((f' ^ 3 * Q_A ^ 2 + P_A * Q_A * g' ^ 3 + P_A ^ 2 * h' ^ 3 -
            3 * P_A * Q_A * f' * g' * h') * Q_B) =
            (f ^ 3 * Q_A ^ 2 + P_A * Q_A * g ^ 3 + P_A ^ 2 * h ^ 3 -
            3 * P_A * Q_A * f * g * h) * Q_B := by
          rw [hf', hg', hh']; ring
        have hrhs : L ^ (3 * t) * (L ^ 3 * D'' ^ 3 * Q_A ^ 2 * P_B) = D ^ 3 * Q_A ^ 2 * P_B := by
          rw [hD'']; ring
        rw [hlhs, hrhs]; exact heq
      -- Step A: `L ∣ f'` (reducing `hcancel` mod `L` kills every term with `P_A` and `L^3`, leaving `L ∣ f'^3 * Q_A^2 * Q_B`):
      have hf'_dvd : L ∣ f' := by
        have h1 : L ∣ f' ^ 3 * Q_A ^ 2 * Q_B := by
          have hsub : f' ^ 3 * Q_A ^ 2 * Q_B =
              L ^ 3 * D'' ^ 3 * Q_A ^ 2 * P_B -
                (P_A * Q_A * g' ^ 3 + P_A ^ 2 * h' ^ 3 - 3 * P_A * Q_A * f' * g' * h') * Q_B := by
            linear_combination hcancel
          rw [hsub]
          refine dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self L (by norm_num)) _) _) _) ?_
          refine dvd_mul_of_dvd_left (dvd_sub (dvd_add ?_ ?_) ?_) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hPA1 _) _
          · exact dvd_mul_of_dvd_left (dvd_trans hPA1 (dvd_pow_self P_A (by norm_num))) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPA1 _) _) _) _) _
        rcases hL_prime.dvd_or_dvd h1 with h1' | hQB'
        · rcases hL_prime.dvd_or_dvd h1' with hf3 | hQA2
          · exact hL_prime.dvd_of_dvd_pow hf3
          · exact absurd (hL_prime.dvd_of_dvd_pow hQA2) hQA
        · exact absurd hQB' hQB
      obtain ⟨f'', hf''⟩ := hf'_dvd
      -- Step B: `L ∣ g'` (write `P_A = L * P_A'` with `¬ L ∣ P_A'`, substitute `f' = L * f''`, cancel `L`!):
      obtain ⟨P_A', hPA'⟩ := hPA1
      have hPA'_ndvd : ¬ L ∣ P_A' := fun hd => hPA2 (by rw [hPA', sq]; exact mul_dvd_mul_left L hd)
      have hcancel2 : (L ^ 2 * f'' ^ 3 * Q_A ^ 2 + P_A' * Q_A * g' ^ 3 + L * P_A' ^ 2 * h' ^ 3 -
          3 * L * P_A' * Q_A * f'' * g' * h') * Q_B = L ^ 2 * D'' ^ 3 * Q_A ^ 2 * P_B := by
        apply mul_left_cancel₀ hL_ne
        have hlhs : L * ((L ^ 2 * f'' ^ 3 * Q_A ^ 2 + P_A' * Q_A * g' ^ 3 + L * P_A' ^ 2 * h' ^ 3 -
            3 * L * P_A' * Q_A * f'' * g' * h') * Q_B) =
            (f' ^ 3 * Q_A ^ 2 + P_A * Q_A * g' ^ 3 + P_A ^ 2 * h' ^ 3 -
            3 * P_A * Q_A * f' * g' * h') * Q_B := by
          rw [hf'', hPA']; ring
        have hrhs : L * (L ^ 2 * D'' ^ 3 * Q_A ^ 2 * P_B) = L ^ 3 * D'' ^ 3 * Q_A ^ 2 * P_B := by ring
        rw [hlhs, hrhs]; exact hcancel
      have hg'_dvd : L ∣ g' := by
        have h1 : L ∣ P_A' * Q_A * g' ^ 3 * Q_B := by
          have hsub : P_A' * Q_A * g' ^ 3 * Q_B =
              L ^ 2 * D'' ^ 3 * Q_A ^ 2 * P_B -
                (L ^ 2 * f'' ^ 3 * Q_A ^ 2 + L * P_A' ^ 2 * h' ^ 3 - 3 * L * P_A' * Q_A * f'' * g' * h') * Q_B := by
            linear_combination hcancel2
          rw [hsub]
          refine dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self L (by norm_num)) _) _) _) ?_
          refine dvd_mul_of_dvd_left (dvd_sub (dvd_add ?_ ?_) ?_) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self L (by norm_num)) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _) _
        rcases hL_prime.dvd_or_dvd h1 with h1' | hQB'
        · rcases hL_prime.dvd_or_dvd h1' with h2' | hg3
          · rcases hL_prime.dvd_or_dvd h2' with hPA_d | hQA_d
            · exact absurd hPA_d hPA'_ndvd
            · exact absurd hQA_d hQA
          · exact hL_prime.dvd_of_dvd_pow hg3
        · exact absurd hQB' hQB
      obtain ⟨g'', hg''⟩ := hg'_dvd
      -- Step C: `L ∣ h'` (substitute `g' = L * g''`, cancel `L` once more!):
      have hcancel3 : (L * f'' ^ 3 * Q_A ^ 2 + L ^ 2 * P_A' * Q_A * g'' ^ 3 + P_A' ^ 2 * h' ^ 3 -
          3 * L * P_A' * Q_A * f'' * g'' * h') * Q_B = L * D'' ^ 3 * Q_A ^ 2 * P_B := by
        apply mul_left_cancel₀ hL_ne
        have hrhs : L * (L * D'' ^ 3 * Q_A ^ 2 * P_B) = L ^ 2 * D'' ^ 3 * Q_A ^ 2 * P_B := by ring
        rw [hrhs]
        calc L * ((L * f'' ^ 3 * Q_A ^ 2 + L ^ 2 * P_A' * Q_A * g'' ^ 3 + P_A' ^ 2 * h' ^ 3 -
              3 * L * P_A' * Q_A * f'' * g'' * h') * Q_B)
            = (L ^ 2 * f'' ^ 3 * Q_A ^ 2 + P_A' * Q_A * g' ^ 3 + L * P_A' ^ 2 * h' ^ 3 -
              3 * L * P_A' * Q_A * f'' * g' * h') * Q_B := by rw [hg'']; ring
          _ = L ^ 2 * D'' ^ 3 * Q_A ^ 2 * P_B := hcancel2
      have hh'_dvd : L ∣ h' := by
        have h1 : L ∣ P_A' ^ 2 * h' ^ 3 * Q_B := by
          have hsub : P_A' ^ 2 * h' ^ 3 * Q_B =
              L * D'' ^ 3 * Q_A ^ 2 * P_B -
                (L * f'' ^ 3 * Q_A ^ 2 + L ^ 2 * P_A' * Q_A * g'' ^ 3 - 3 * L * P_A' * Q_A * f'' * g'' * h') * Q_B := by
            linear_combination hcancel3
          rw [hsub]
          refine dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _) _) ?_
          refine dvd_mul_of_dvd_left (dvd_sub (dvd_add ?_ ?_) ?_) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self L (by norm_num)) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _) _
        rcases hL_prime.dvd_or_dvd h1 with h1' | hQB'
        · rcases hL_prime.dvd_or_dvd h1' with hPA2' | hh3
          · exact absurd (hL_prime.dvd_of_dvd_pow hPA2') hPA'_ndvd
          · exact hL_prime.dvd_of_dvd_pow hh3
        · exact absurd hQB' hQB
      obtain ⟨h'', hh''⟩ := hh'_dvd
      refine ⟨⟨f'', by rw [hf', hf'', pow_succ]; ring⟩,
              ⟨g'', by rw [hg', hg'', pow_succ]; ring⟩,
              ⟨h'', by rw [hh', hh'', pow_succ]; ring⟩⟩
  -- Now cancel `L^(3*k)` and evaluate at `r₀`!
  obtain ⟨⟨f', hf'⟩, ⟨g', hg'⟩, ⟨h', hh'⟩⟩ := hdvd_fgh k le_rfl
  have hred : (f' ^ 3 * Q_A ^ 2 + P_A * Q_A * g' ^ 3 + P_A ^ 2 * h' ^ 3 -
      3 * P_A * Q_A * f' * g' * h') * Q_B = D' ^ 3 * Q_A ^ 2 * P_B := by
    apply mul_left_cancel₀ (pow_ne_zero (3 * k) hL_ne)
    have hlhs : L ^ (3 * k) * ((f' ^ 3 * Q_A ^ 2 + P_A * Q_A * g' ^ 3 + P_A ^ 2 * h' ^ 3 -
        3 * P_A * Q_A * f' * g' * h') * Q_B) =
        (f ^ 3 * Q_A ^ 2 + P_A * Q_A * g ^ 3 + P_A ^ 2 * h ^ 3 -
        3 * P_A * Q_A * f * g * h) * Q_B := by
      rw [hf', hg', hh']; ring
    have hrhs : L ^ (3 * k) * (D' ^ 3 * Q_A ^ 2 * P_B) = D ^ 3 * Q_A ^ 2 * P_B := by
      rw [hD_eq]; ring
    rw [hlhs, hrhs]; exact heq
  have hev := congrArg (Polynomial.eval r₀) hred
  have hPA0 : P_A.eval r₀ = 0 := Polynomial.dvd_iff_isRoot.mp hPA1
  have hQA0 : Q_A.eval r₀ ≠ 0 := fun h0 => hQA (Polynomial.dvd_iff_isRoot.mpr h0)
  have hQB0 : Q_B.eval r₀ ≠ 0 := fun h0 => hQB (Polynomial.dvd_iff_isRoot.mpr h0)
  have hD'0 : D'.eval r₀ ≠ 0 := fun h0 => hD'_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, hPA0, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero,
    mul_zero] at hev
  refine ⟨f'.eval r₀ / D'.eval r₀, ?_⟩
  rw [div_pow]
  field_simp [hD'0, hQB0]
  have hQA2 : Q_A.eval r₀ ^ 2 ≠ 0 := pow_ne_zero 2 hQA0
  apply mul_right_cancel₀ hQA2
  linear_combination hev

/-- Lift from `RatFunc E` to `eval_isCube_of_poly_cubicNorm`! -/
theorem eval_isCube_of_ratFunc_cubicNorm {E : Type*} [Field E] (r₀ : E)
    (P_A Q_A P_B Q_B : E[X])
    (hQA_ne : Q_A ≠ 0) (hQB_ne : Q_B ≠ 0)
    (hPA1 : (X - C r₀) ∣ P_A) (hPA2 : ¬ (X - C r₀) ^ 2 ∣ P_A)
    (hQA : ¬ (X - C r₀) ∣ Q_A) (hPB : ¬ (X - C r₀) ∣ P_B) (hQB : ¬ (X - C r₀) ∣ Q_B)
    {u v w : RatFunc E}
    (hnorm : cubicNorm (algebraMap E[X] (RatFunc E) P_A / algebraMap E[X] (RatFunc E) Q_A) u v w =
      algebraMap E[X] (RatFunc E) P_B / algebraMap E[X] (RatFunc E) Q_B) :
    ∃ c : E, c ^ 3 = P_B.eval r₀ / Q_B.eval r₀ := by
  -- Express `u = u.num / u.denom`, etc., with common denominator `D = u.denom * v.denom * w.denom ≠ 0`:
  set D : E[X] := u.denom * v.denom * w.denom
  have huD : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have hvD : v.denom ≠ 0 := RatFunc.denom_ne_zero v
  have hwD : w.denom ≠ 0 := RatFunc.denom_ne_zero w
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero huD hvD) hwD
  set f : E[X] := u.num * v.denom * w.denom
  set g : E[X] := u.denom * v.num * w.denom
  set h : E[X] := u.denom * v.denom * w.num
  have hmap_inj : Function.Injective (algebraMap E[X] (RatFunc E)) := RatFunc.algebraMap_injective E
  have hDm : algebraMap E[X] (RatFunc E) D ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hD
  have hQAm : algebraMap E[X] (RatFunc E) Q_A ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hQA_ne
  have hQBm : algebraMap E[X] (RatFunc E) Q_B ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hQB_ne
  have hu_eq : u = algebraMap E[X] (RatFunc E) f / algebraMap E[X] (RatFunc E) D := by
    rw [← RatFunc.num_div_denom u]
    have hv0 : algebraMap E[X] (RatFunc E) v.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hvD
    have hw0 : algebraMap E[X] (RatFunc E) w.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hwD
    have hu0 : algebraMap E[X] (RatFunc E) u.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr huD
    simp only [f, D, map_mul]; field_simp [hu0, hv0, hw0]
  have hv_eq : v = algebraMap E[X] (RatFunc E) g / algebraMap E[X] (RatFunc E) D := by
    rw [← RatFunc.num_div_denom v]
    have hv0 : algebraMap E[X] (RatFunc E) v.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hvD
    have hw0 : algebraMap E[X] (RatFunc E) w.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hwD
    have hu0 : algebraMap E[X] (RatFunc E) u.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr huD
    simp only [g, D, map_mul]; field_simp [hu0, hv0, hw0]
  have hw_eq : w = algebraMap E[X] (RatFunc E) h / algebraMap E[X] (RatFunc E) D := by
    rw [← RatFunc.num_div_denom w]
    have hv0 : algebraMap E[X] (RatFunc E) v.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hvD
    have hw0 : algebraMap E[X] (RatFunc E) w.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hwD
    have hu0 : algebraMap E[X] (RatFunc E) u.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr huD
    simp only [h, D, map_mul]; field_simp [hu0, hv0, hw0]
  rw [hu_eq, hv_eq, hw_eq] at hnorm
  unfold cubicNorm at hnorm
  have hpoly_map : algebraMap E[X] (RatFunc E)
      ((f ^ 3 * Q_A ^ 2 + P_A * Q_A * g ^ 3 + P_A ^ 2 * h ^ 3 -
        3 * P_A * Q_A * f * g * h) * Q_B) =
      algebraMap E[X] (RatFunc E) (D ^ 3 * Q_A ^ 2 * P_B) := by
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat]
    field_simp [hDm, hQAm, hQBm] at hnorm
    linear_combination hnorm
  exact eval_isCube_of_poly_cubicNorm r₀ P_A Q_A P_B Q_B f g h D hD hPA1 hPA2 hQA hPB hQB
    (hmap_inj hpoly_map)

/-! ## Section 3: Main Theorem — Paper 15 Proposition 3.3 (`prop:generic-two-block`) -/

/-- The generic first-block charge `A(X) = (X + 1) / (X + 5)` and second-block charge
`B(F(X)) = B((9X + 7)/8)` in `RatFunc E` are nonzero over any characteristic-zero field `E`. -/
lemma generic_charges_ne_zero (E : Type u) [Field E] [CharZero E] :
    let Xr : RatFunc E := RatFunc.X
    middleA Xr ≠ 0 ∧ middleB (returnMap Xr) ≠ 0 := by
  intro Xr
  have hX_eq : algebraMap E[X] (RatFunc E) X = Xr := RatFunc.algebraMap_X
  have hX_poly : ∀ (a b : E), a ≠ 0 →
      algebraMap E (RatFunc E) a * Xr + algebraMap E (RatFunc E) b ≠ 0 := by
    intro a b ha h0
    have hpoly : algebraMap E[X] (RatFunc E) (C a * X + C b) = 0 := by
      rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, hX_eq]
      exact h0
    have h1 : (C a * X + C b : E[X]) = 0 := RatFunc.algebraMap_injective E (by rw [hpoly, map_zero])
    have hc : (C a * X + C b : E[X]).coeff 1 = a := by simp
    rw [h1] at hc; simp at hc; exact ha hc.symm
  have h1 : Xr + 1 ≠ 0 := by
    have := hX_poly 1 1 one_ne_zero; simpa using this
  have h5 : Xr + 5 ≠ 0 := by
    have := hX_poly 1 5 one_ne_zero; rw [map_one, one_mul, map_ofNat] at this; exact this
  have hnumB : returnMap Xr + 10 ≠ 0 := by
    have := hX_poly (9 / 8) (87 / 8) (by norm_num)
    have heq : returnMap Xr + 10 =
        algebraMap E (RatFunc E) (9 / 8) * Xr + algebraMap E (RatFunc E) (87 / 8) := by
      unfold returnMap; simp only [map_div₀, map_ofNat]; ring
    rwa [heq]
  have hdenB : 3 * returnMap Xr + 1 ≠ 0 := by
    have := hX_poly (27 / 8) (29 / 8) (by norm_num)
    have heq : 3 * returnMap Xr + 1 =
        algebraMap E (RatFunc E) (27 / 8) * Xr + algebraMap E (RatFunc E) (29 / 8) := by
      unfold returnMap; simp only [map_div₀, map_ofNat]; ring
    rwa [heq]
  exact ⟨div_ne_zero h1 h5, div_ne_zero (mul_ne_zero (by norm_num) hnumB) hdenB⟩

/-- **Paper 15, Proposition 3.3 (`prop:generic-two-block`, Generic Two-Block Constant-Field Criterion):**
For every characteristic-zero field `E` containing `F₀ = ℚ(ζ₃, ∛2, ∛3, ∛5, ∛7, ∛11)`, in the
rational function field `RatFunc E` with `F(X) = (9X + 7)/8`:
```
  (A(X), B(F(X)))_3 = 0  in  Br(E(X))[3]   ↔   (∃ c₁ : E, c₁^3 = 13) ∧ (∃ c₂ : E, c₂^3 = 53).
``` -/
theorem generic_two_block_criterion (E : Type u) [Field E] [CharZero E] [Algebra F₀ E] :
    let Xr : RatFunc E := RatFunc.X
    let ζ : RatFunc E := algebraMap E (RatFunc E) (phase E)
    have hne := generic_charges_ne_zero E
    have hζ : ζ ^ 2 + ζ + 1 = 0 := by
      dsimp only [ζ]; rw [← map_pow, ← map_add, ← map_one (algebraMap E (RatFunc E)), ← map_add, phase_relation E, map_zero]
    symbolClass (middleA Xr) (middleB (returnMap Xr)) ζ hne.1 hne.2 hζ = fieldClass (RatFunc E) ↔
      (∃ c₁ : E, c₁ ^ 3 = 13) ∧ (∃ c₂ : E, c₂ ^ 3 = 53) := by
  intro Xr ζ hne hζ
  -- Cube roots of 2, 3, 7 inside `E` (from `F₀ ⊂ E`):
  let r2 : E := algebraMap F₀ E root2
  let r3 : E := algebraMap F₀ E root3
  let r7 : E := algebraMap F₀ E root7
  have hr2 : r2 ^ 3 = 2 := by dsimp only [r2]; rw [← map_pow, root2_cube, map_ofNat]
  have hr3 : r3 ^ 3 = 3 := by dsimp only [r3]; rw [← map_pow, root3_cube, map_ofNat]
  have hr7 : r7 ^ 3 = 7 := by dsimp only [r7]; rw [← map_pow, root7_cube, map_ofNat]
  have hr2_ne : r2 ≠ 0 := fun h => by rw [h] at hr2; norm_num at hr2
  have hr3_ne : r3 ≠ 0 := fun h => by rw [h] at hr3; norm_num at hr3
  have hr7_ne : r7 ≠ 0 := fun h => by rw [h] at hr7; norm_num at hr7
  constructor
  · -- Reverse direction: `[A(X), B(F(X))]_3 = 1` implies `13 ∈ E^×3` and `53 ∈ E^×3`.
    intro hsplit
    -- First prove `cubicPolynomial (middleA Xr)` is irreducible over `RatFunc E` (since `A(X)` is not a cube!):
    have hnot_cube : ∀ t : RatFunc E, t ^ 3 ≠ middleA Xr := by
      intro t ht
      -- Clear denominators: `t.num^3 * (X + 5) = t.denom^3 * (X + 1)`, compare multiplicity of `X + 1`!
      have hmap_inj := RatFunc.algebraMap_injective E
      have hA_eq : middleA Xr =
          algebraMap E[X] (RatFunc E) (X + C (1 : E)) / algebraMap E[X] (RatFunc E) (X + C (5 : E)) := by
        unfold middleA; rw [map_add, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_one, map_ofNat]
      have hX5_ne : (X + C (5 : E) : E[X]) ≠ 0 := Polynomial.X_add_C_ne_zero 5
      have hX5m : algebraMap E[X] (RatFunc E) (X + C (5 : E)) ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr hX5_ne
      have htd : t.denom ≠ 0 := RatFunc.denom_ne_zero t
      have htdm : algebraMap E[X] (RatFunc E) t.denom ≠ 0 := (map_ne_zero_iff _ hmap_inj).mpr htd
      rw [← RatFunc.num_div_denom t, div_pow, hA_eq] at ht
      have hpoly_m : algebraMap E[X] (RatFunc E) (t.num ^ 3 * (X + C (5 : E))) =
          algebraMap E[X] (RatFunc E) (t.denom ^ 3 * (X + C (1 : E))) := by
        simp only [map_mul, map_pow]
        field_simp [htdm, hX5m] at ht
        exact ht
      have hpoly := hmap_inj hpoly_m
      have hL_prime : Prime (X - C (-1 : E)) := Polynomial.prime_X_sub_C (-1)
      have hX1_eq : (X + C (1 : E) : E[X]) = X - C (-1 : E) := by simp [sub_neg_eq_add]
      have htn_ne : t.num ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num), zero_mul] at hpoly
        exact mul_ne_zero (pow_ne_zero 3 htd) (Polynomial.X_add_C_ne_zero 1) hpoly.symm
      have hndvd5 : ¬ (X - C (-1 : E)) ∣ (X + C (5 : E)) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C]
        norm_num
      -- Compute `multiplicity (X - C (-1))` on both sides of `hpoly`: `3 * v(num) = 3 * v(denom) + 1`, impossible!
      have hm1 : multiplicity (X - C (-1 : E)) (t.num ^ 3 * (X + C (5 : E))) =
          3 * multiplicity (X - C (-1 : E)) t.num := by
        rw [multiplicity_mul hL_prime (FiniteMultiplicity.of_prime_left hL_prime (mul_ne_zero (pow_ne_zero 3 htn_ne) hX5_ne)),
            multiplicity_eq_zero_of_not_dvd hndvd5, add_zero,
            FiniteMultiplicity.multiplicity_pow hL_prime (FiniteMultiplicity.of_prime_left hL_prime htn_ne)]
      have hm2 : multiplicity (X - C (-1 : E)) (t.denom ^ 3 * (X + C (1 : E))) =
          3 * multiplicity (X - C (-1 : E)) t.denom + 1 := by
        rw [multiplicity_mul hL_prime (FiniteMultiplicity.of_prime_left hL_prime (mul_ne_zero (pow_ne_zero 3 htd) (Polynomial.X_add_C_ne_zero 1))),
            hX1_eq, multiplicity_self (FiniteMultiplicity.of_prime_left hL_prime hL_prime.ne_zero),
            FiniteMultiplicity.multiplicity_pow hL_prime (FiniteMultiplicity.of_prime_left hL_prime htd)]
      have hmeq : multiplicity (X - C (-1 : E)) (t.num ^ 3 * (X + C (5 : E))) =
          multiplicity (X - C (-1 : E)) (t.denom ^ 3 * (X + C (1 : E))) := congrArg _ hpoly
      omega
    have hirr : Irreducible (cubicPolynomial (middleA Xr)) :=
      X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 3) hnot_cube
    -- Extract norm witness `u, v, w : RatFunc E` via `CubicNonSplit.norm_of_symbol_stable_equiv`!
    have hrel : IsBrauerEquivalent (symbolCSA (middleA Xr) (middleB (returnMap Xr)) ζ hne.1 hne.2 hζ)
        (fieldCSA (RatFunc E)) := Quotient.exact hsplit
    obtain ⟨m₁, m₂, hm₁, _, ⟨e⟩⟩ := hrel
    obtain ⟨q, hq⟩ := CubicNonSplit.norm_of_symbol_stable_equiv (middleA Xr) (middleB (returnMap Xr)) ζ
      hirr hζ (finrank_eq_nine _ _ _ hne.1 hne.2 hζ) (Nat.pos_of_ne_zero hm₁) e
    let u := (cubicBasis (middleA Xr)).repr q 0
    let v := (cubicBasis (middleA Xr)).repr q 1
    let w := (cubicBasis (middleA Xr)).repr q 2
    have hq_eq : q = u • 1 + v • α (middleA Xr) + w • α (middleA Xr) ^ 2 := cubic_coordinates (middleA Xr) q
    rw [hq_eq, norm_coordinates] at hq
    -- Express `A = (X + 1)/(X + 5)` and `B(F(X)) = (18*X + 174)/(27*X + 29)` as ratios of polynomials in `E[X]`:
    set P_A : E[X] := X + C 1
    set Q_A : E[X] := X + C 5
    set P_B : E[X] := C 18 * X + C 174
    set Q_B : E[X] := C 27 * X + C 29
    have hA_rat : middleA Xr = algebraMap E[X] (RatFunc E) P_A / algebraMap E[X] (RatFunc E) Q_A := by
      unfold middleA; dsimp only [P_A, Q_A]; rw [map_add, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_one, map_ofNat]
    have hB_rat : middleB (returnMap Xr) = algebraMap E[X] (RatFunc E) P_B / algebraMap E[X] (RatFunc E) Q_B := by
      unfold middleB returnMap
      dsimp only [P_B, Q_B]
      rw [map_add, map_add, map_mul, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
          RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
          map_ofNat, map_ofNat, map_ofNat, map_ofNat]
      have h8 : (8 : RatFunc E) ≠ 0 := by norm_num
      have hden1 : 3 * ((9 * Xr + 7) / 8) + 1 ≠ 0 := by
        have := hne.2; unfold middleB returnMap at this; exact (div_ne_zero_iff.mp this).2
      have hden2 : (27 : RatFunc E) * Xr + 29 ≠ 0 := by
        intro h0
        have : 3 * ((9 * Xr + 7) / 8) + 1 = ((27 : RatFunc E) * Xr + 29) / 8 := by ring
        rw [h0, zero_div] at this
        exact hden1 this
      field_simp [h8, hden2]
      ring
    -- 1. Evaluate at `r₀ = -1` (simple zero of `P_A = X + 1`) → `78 = 6 * 13` is a cube → `13 ∈ E^×3`:
    have h78 : ∃ c : E, c ^ 3 = 78 := by
      have h := eval_isCube_of_ratFunc_cubicNorm (-1 : E) P_A Q_A P_B Q_B
        (Polynomial.X_add_C_ne_zero 5)
        (by intro h0; have := congrArg (fun p : E[X] => p.coeff 1) h0; simp [Q_B] at this)
        (by rw [show P_A = X - C (-1 : E) by simp [P_A, sub_neg_eq_add]])
        (by
          rw [show P_A = X - C (-1 : E) by simp [P_A, sub_neg_eq_add]]
          intro hdvd
          have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero (-1))
          simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hdeg_le)
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; simp [Q_A]; norm_num)
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; simp [P_B]; norm_num)
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; simp [Q_B]; norm_num)
        (by rw [← hA_rat, ← hB_rat]; exact hq)
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      rw [hc]; simp [P_B, Q_B]; norm_num
    -- 2. Apply `cubicNorm_inv` to `A⁻¹ = (X + 5)/(X + 1)` at `r₀ = -5` → `-42/53` is a cube → `53 ∈ E^×3`:
    have h53_ratio : ∃ c : E, c ^ 3 = (-42 : E) / 53 := by
      have hq_inv : cubicNorm (algebraMap E[X] (RatFunc E) Q_A / algebraMap E[X] (RatFunc E) P_A)
          u (middleA Xr * w) (middleA Xr * v) =
          algebraMap E[X] (RatFunc E) P_B / algebraMap E[X] (RatFunc E) Q_B := by
        have hinv_eq : (middleA Xr)⁻¹ = algebraMap E[X] (RatFunc E) Q_A / algebraMap E[X] (RatFunc E) P_A := by
          rw [hA_rat, inv_div]
        rw [← hinv_eq, ← cubicNorm_inv hne.1, ← hB_rat]
        exact hq
      have h := eval_isCube_of_ratFunc_cubicNorm (-5 : E) Q_A P_A P_B Q_B
        (Polynomial.X_add_C_ne_zero 1)
        (by intro h0; have := congrArg (fun p : E[X] => p.coeff 1) h0; simp [Q_B] at this)
        (by rw [show Q_A = X - C (-5 : E) by simp [Q_A, sub_neg_eq_add]])
        (by
          rw [show Q_A = X - C (-5 : E) by simp [Q_A, sub_neg_eq_add]]
          intro hdvd
          have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero (-5))
          simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hdeg_le)
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; simp [P_A]; norm_num)
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; simp [P_B]; norm_num)
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; simp [Q_B]; norm_num)
        hq_inv
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      rw [hc]; simp [P_B, Q_B]; norm_num
    obtain ⟨c78, hc78⟩ := h78
    obtain ⟨c53, hc53⟩ := h53_ratio
    refine ⟨⟨c78 / (r2 * r3), ?_⟩, ⟨-(r2 * r3 * r7) / c53, ?_⟩⟩
    · rw [div_pow, mul_pow, hc78, hr2, hr3]; norm_num
    · have hc53_ne : c53 ≠ 0 := by intro h0; rw [h0] at hc53; norm_num at hc53
      have hneg : (-(r2 * r3 * r7)) ^ 3 = -(r2 ^ 3 * r3 ^ 3 * r7 ^ 3) := by ring
      rw [div_pow, hneg, hr2, hr3, hr7, hc53]
      norm_num
  · -- Forward direction: `13 = c₁^3` and `53 = c₂^3` in `E` implies `[A(X), B(F(X))]_3 = 1`!
    rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    -- Work in `b := (Xr + 1) / 2`:
    set b : RatFunc E := (Xr + 1) / 2
    have hlin_ne : ∀ r : E, b - algebraMap E (RatFunc E) r ≠ 0 := by
      intro r h0
      have h1 : algebraMap E[X] (RatFunc E) (C (1 / 2 : E) * X + C (1 / 2 - r : E)) = 0 := by
        simp only [map_add, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
            map_sub, map_div₀, map_one, map_ofNat]
        have hXr : (RatFunc.X : RatFunc E) = Xr := rfl
        rw [hXr, ← h0]; dsimp only [b]; change (1 : RatFunc E) / 2 * Xr + (1 / 2 - algebraMap E (RatFunc E) r) = (Xr + 1) / 2 - algebraMap E (RatFunc E) r; ring
      have hpoly : (C (1 / 2 : E) * X + C (1 / 2 - r : E) : E[X]) = 0 :=
        RatFunc.algebraMap_injective E (by rw [h1, map_zero])
      have hc := congrArg (fun p : E[X] => p.coeff 1) hpoly
      simp at hc
    -- Four linear factors `f0 = b - 0`, `f2 = b - (-2)`, `g1 = b - (-13/3)`, `g2 = b - (-1/27)`:
    set f0 : RatFunc E := b - algebraMap E (RatFunc E) 0
    set f2 : RatFunc E := b - algebraMap E (RatFunc E) (-2)
    set g1 : RatFunc E := b - algebraMap E (RatFunc E) (-13 / 3)
    set g2 : RatFunc E := b - algebraMap E (RatFunc E) (-1 / 27)
    have hf0 : f0 ≠ 0 := hlin_ne 0
    have hf2 : f2 ≠ 0 := hlin_ne (-2)
    have hg1 : g1 ≠ 0 := hlin_ne (-13 / 3)
    have hg2 : g2 ≠ 0 := hlin_ne (-1 / 27)
    -- Express `middleA Xr = f0 * f2⁻¹` and `middleB (returnMap Xr) = (r2/r3)^3 * (g1 * g2⁻¹)`:
    have hA_fac : middleA Xr = f0 * f2⁻¹ := by
      unfold middleA
      have h2 : (2 : RatFunc E) ≠ 0 := by norm_num
      have h5 : Xr + 5 ≠ 0 := by
        have := hne.1; unfold middleA at this; exact (div_ne_zero_iff.mp this).2
      have hf2' : (Xr + 1) / 2 + 2 ≠ 0 := by
        have := hf2; dsimp only [f2, b] at this
        rwa [map_neg, map_ofNat, sub_neg_eq_add] at this
      dsimp only [f0, f2, b]
      rw [map_zero, sub_zero, map_neg, map_ofNat, sub_neg_eq_add, ← div_eq_mul_inv,
          div_eq_div_iff h5 hf2']
      ring
    have hB_fac : middleB (returnMap Xr) =
        (algebraMap E (RatFunc E) (r2 / r3)) ^ 3 * (g1 * g2⁻¹) := by
      have hcube23 : (algebraMap E (RatFunc E) (r2 / r3)) ^ 3 = (2 : RatFunc E) / 3 := by
        rw [← map_pow, div_pow, hr2, hr3, map_div₀, map_ofNat, map_ofNat]
      rw [hcube23]
      unfold middleB returnMap
      dsimp only [g1, g2, b]
      have hg1_s : algebraMap E (RatFunc E) (-13 / 3 : E) = -(13 : RatFunc E) / 3 := by
        rw [map_div₀, map_neg, map_ofNat, map_ofNat]
      have hg2_s : algebraMap E (RatFunc E) (-1 / 27 : E) = -(1 : RatFunc E) / 27 := by
        rw [map_div₀, map_neg, map_one, map_ofNat]
      rw [hg1_s, hg2_s]
      have hden1 : 3 * ((9 * Xr + 7) / 8) + 1 ≠ 0 := by
        have := hne.2; unfold middleB returnMap at this; exact (div_ne_zero_iff.mp this).2
      have hden2 : (Xr + 1) / 2 - -(1 : RatFunc E) / 27 ≠ 0 := by
        rw [← hg2_s]; exact hg2
      field_simp [hden1, hden2]; ring
    -- All four linear pairs vanish by `symbolClass_linear_pair_eq_one`!
    have hpair01 : symbolClass f0 g1 ζ hf0 hg1 hζ = fieldClass (RatFunc E) :=
      symbolClass_linear_pair_eq_one b (algebraMap E (RatFunc E) 0) (algebraMap E (RatFunc E) (-13 / 3))
        (algebraMap E (RatFunc E) (-c₁ / r3)) ζ hf0 hg1
        (by
          have hc1_ne : c₁ ≠ 0 := by intro h0; rw [h0] at hc₁; norm_num at hc₁
          exact (map_ne_zero_iff _ (algebraMap E (RatFunc E)).injective).mpr (div_ne_zero (neg_ne_zero.mpr hc1_ne) hr3_ne))
        (by
          rw [← map_sub, ← map_pow]
          apply congrArg (algebraMap E (RatFunc E))
          have hneg : (-c₁ / r3) ^ 3 = -(c₁ ^ 3) / r3 ^ 3 := by ring
          rw [hneg, hc₁, hr3]; ring) hζ
    have hpair02 : symbolClass f0 g2 ζ hf0 hg2 hζ = fieldClass (RatFunc E) :=
      symbolClass_linear_pair_eq_one b (algebraMap E (RatFunc E) 0) (algebraMap E (RatFunc E) (-1 / 27))
        (algebraMap E (RatFunc E) (-1 / 3)) ζ hf0 hg2
        (by exact (map_ne_zero_iff _ (algebraMap E (RatFunc E)).injective).mpr (by norm_num))
        (by rw [← map_sub, ← map_pow]; congr 1; norm_num) hζ
    have hpair21 : symbolClass f2 g1 ζ hf2 hg1 hζ = fieldClass (RatFunc E) :=
      symbolClass_linear_pair_eq_one b (algebraMap E (RatFunc E) (-2)) (algebraMap E (RatFunc E) (-13 / 3))
        (algebraMap E (RatFunc E) (-r7 / r3)) ζ hf2 hg1
        (by exact (map_ne_zero_iff _ (algebraMap E (RatFunc E)).injective).mpr (div_ne_zero (neg_ne_zero.mpr hr7_ne) hr3_ne))
        (by
          rw [← map_sub, ← map_pow]
          apply congrArg (algebraMap E (RatFunc E))
          have hneg : (-r7 / r3) ^ 3 = -(r7 ^ 3) / r3 ^ 3 := by ring
          rw [hneg, hr7, hr3]; ring) hζ
    have hpair22 : symbolClass f2 g2 ζ hf2 hg2 hζ = fieldClass (RatFunc E) :=
      symbolClass_linear_pair_eq_one b (algebraMap E (RatFunc E) (-2)) (algebraMap E (RatFunc E) (-1 / 27))
        (algebraMap E (RatFunc E) (c₂ / 3)) ζ hf2 hg2
        (by
          have hc2_ne : c₂ ≠ 0 := by intro h0; rw [h0] at hc₂; norm_num at hc₂
          exact (map_ne_zero_iff _ (algebraMap E (RatFunc E)).injective).mpr (div_ne_zero hc2_ne (by norm_num)))
        (by rw [← map_sub, ← map_pow, div_pow, hc₂]; congr 1; norm_num) hζ
    -- Helper: `[a, b⁻¹]_3 = [a, b]_3⁻¹` and `[a⁻¹, b]_3 = [a, b]_3⁻¹`:
    have hinv_r : ∀ (a b' : RatFunc E) (ha : a ≠ 0) (hb' : b' ≠ 0),
        symbolClass a b'⁻¹ ζ ha (inv_ne_zero hb') hζ = (symbolClass a b' ζ ha hb' hζ)⁻¹ := by
      intro a b' ha hb'
      apply eq_inv_of_mul_eq_one_left
      rw [symbolClass_mul a b'⁻¹ b' ζ ha (inv_ne_zero hb') hb' hζ]
      have hmul1 : b'⁻¹ * b' = 1 := inv_mul_cancel₀ hb'
      have h1 : symbolClass a (b'⁻¹ * b') ζ ha (mul_ne_zero (inv_ne_zero hb') hb') hζ =
          symbolClass a 1 ζ ha one_ne_zero hζ := by congr 1
      rw [h1, symbolClass_one a ζ ha hζ]
    have hinv_l : ∀ (a b' : RatFunc E) (ha : a ≠ 0) (hb' : b' ≠ 0),
        symbolClass a⁻¹ b' ζ (inv_ne_zero ha) hb' hζ = (symbolClass a b' ζ ha hb' hζ)⁻¹ := by
      intro a b' ha hb'
      rw [symbolClass_swap b' a⁻¹ ζ hb' (inv_ne_zero ha) hζ, hinv_r b' a hb' ha,
          ← symbolClass_swap b' a ζ hb' ha hζ]
    -- Combine via bilinearity + cube invariance!
    have hstep1 : symbolClass (middleA Xr) (middleB (returnMap Xr)) ζ hne.1 hne.2 hζ =
        symbolClass (f0 * f2⁻¹) ((algebraMap E (RatFunc E) (r2 / r3)) ^ 3 * (g1 * g2⁻¹)) ζ
          (mul_ne_zero hf0 (inv_ne_zero hf2))
          (mul_ne_zero (pow_ne_zero 3 ((map_ne_zero_iff _ (algebraMap E (RatFunc E)).injective).mpr (div_ne_zero hr2_ne hr3_ne)))
            (mul_ne_zero hg1 (inv_ne_zero hg2))) hζ := by
      congr 1
    rw [hstep1,
        symbolClass_mul_cube_right (f0 * f2⁻¹) (g1 * g2⁻¹) (algebraMap E (RatFunc E) (r2 / r3)) ζ (mul_ne_zero hf0 (inv_ne_zero hf2)) (mul_ne_zero hg1 (inv_ne_zero hg2)) ((map_ne_zero_iff _ (algebraMap E (RatFunc E)).injective).mpr (div_ne_zero hr2_ne hr3_ne)) hζ,
        symbolClass_mul_left f0 f2⁻¹ (g1 * g2⁻¹) ζ hf0 (inv_ne_zero hf2) (mul_ne_zero hg1 (inv_ne_zero hg2)) hζ,
        ← symbolClass_mul f0 g1 g2⁻¹ ζ hf0 hg1 (inv_ne_zero hg2) hζ,
        ← symbolClass_mul f2⁻¹ g1 g2⁻¹ ζ (inv_ne_zero hf2) hg1 (inv_ne_zero hg2) hζ,
        hinv_r f0 g2 hf0 hg2, hinv_l f2 g1 hf2 hg1, hinv_l f2 g2⁻¹ hf2 (inv_ne_zero hg2),
        hinv_r f2 g2 hf2 hg2, hpair01, hpair02, hpair21, hpair22]
    change (1 : BrauerGroup.{u, u} (RatFunc E)) * 1⁻¹ * (1⁻¹ * 1⁻¹⁻¹) = 1
    simp

end
end Langlands.BrauerGenericTwoBlock
