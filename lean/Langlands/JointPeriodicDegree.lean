import Langlands.JointPeriodicCoordinates
import Langlands.JointPeriodicMinpoly
import Langlands.JointPeriodicPolynomial
import Langlands.HistoryASDescent
import Mathlib.FieldTheory.LinearDisjoint

/-!
# Joint degree from short additive independence

The relative minimal polynomial of `y` over `Base(x)`, translated by `y`,
divides a polynomial over the finite constant field. Its positive coefficients
therefore lie in `F₂`, and its support is additive. A degree drop would express
its constant term as a short additive polynomial in `y`. That constant term
has a Frobenius difference in `Base`; the generalized coordinate descent
expresses it as a short additive polynomial in `x`, contradicting the supplied
mixed additive independence. No normal closure or Galois action is assumed.

The proof separates six obligations:
1. The known equation for `y` bounds its relative minimal degree by `2^q`.
2. Translating that minimal polynomial gives finite-field coefficients;
   the Hasse-derivative argument gives additive support.
3. A degree drop writes its constant term as a nonzero Frobenius row of
   width `q` in `y`.
4. That constant term has its `2^q`-Frobenius difference in the base.
5. Reduced coordinates in `x` therefore give a Frobenius row of width `p`.
6. Short additive independence contradicts the two-row relation; the tower
   formula then gives the joint degree.

The algebraic steps use only the displayed equations inside the Laurent field.
Actual orbit information enters only through short additive independence.
The coordinate proof uses the common iterate `p*q`; replacing it by the least
common multiple would not strengthen the constant-field conclusion.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.JointPeriodicDegree
open Langlands.History
open Langlands.JointPeriodicPolynomial

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- The precise additive-independence interface supplied by disjoint actual
history supports and the two least-period conditions. -/
def ShortAdditiveIndependent (x y : Laurent) (p q : ℕ) : Prop :=
  ∀ (P Q : ℕ → Base) (R : Base),
    (∑ i ∈ Finset.range p, algebraMap Base Laurent (P i) * x ^ (2 ^ i)) +
      (∑ j ∈ Finset.range q, algebraMap Base Laurent (Q j) * y ^ (2 ^ j)) =
        algebraMap Base Laurent R →
      (∀ i < p, P i = 0) ∧ ∀ j < q, Q j = 0

/-- Short additive independence prevents any degree drop on adjoining the
second periodic generator. -/
theorem relative_minpoly_natDegree_eq (x y : Laurent) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (a b : Base)
    (hx : IsIntegral Base x) (hy : IsIntegral Base y)
    (hminx : minpoly Base x = Polynomial.X ^ (2 ^ p) + Polynomial.X + Polynomial.C a)
    (hyq : y ^ (2 ^ q) + y = algebraMap Base Laurent b)
    (hfree : ShortAdditiveIndependent x y p q) :
    (minpoly (IntermediateField.adjoin Base {x}) y).natDegree = 2 ^ q := by
  let E := IntermediateField.adjoin Base {x}
  let : Algebra Base E := E.toSubalgebra.algebra
  let : Algebra F₂ E := ((algebraMap Base E).comp (algebraMap F₂ Base)).toAlgebra
  let : CharP E 2 := charP_of_injective_ringHom (algebraMap F₂ E).injective 2
  let m := minpoly E y
  have hyE : IsIntegral E y := hy.tower_top
  have hyqE : y ^ (2 ^ q) + y =
      algebraMap E Laurent (algebraMap Base E b) := by simpa using hyq
  have hH := JointPeriodicMinpoly.minpoly_hasseDeriv_eq_C y hyE q hq
    (algebraMap Base E b) hyqE
  let M : E[X] := Polynomial.X ^ (2 ^ q) + Polynomial.X + Polynomial.C (algebraMap Base E b)
  have hroot : Polynomial.aeval y M = 0 := by
    simp only [M, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hyqE]
    exact CharTwo.add_self_eq_zero _
  have hq2 : 1 < 2 ^ q := one_lt_pow₀ (by decide) hq.ne'
  have hMdeg : M.natDegree = 2 ^ q := by
    dsimp only [M]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hq2
  have hM0 : M ≠ 0 := by
    intro hz
    simp [hz] at hMdeg
    exact (pow_ne_zero q (by decide : (2 : ℕ) ≠ 0)) hMdeg.symm
  have hle : m.natDegree ≤ 2 ^ q := by
    have h := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E y hM0 hroot)
    simpa only [hMdeg] using h
  apply Nat.le_antisymm hle
  by_contra! hsmall
  have hsupp := bounded_support_of_hasse m q hsmall hH
  have hpos : 0 < m.natDegree := minpoly.natDegree_pos hyE
  have htop : m.coeff m.natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero hyE)
  obtain ⟨s, hsq, hs⟩ := hsupp m.natDegree hpos.ne' htop
  have hcoeff (i : ℕ) : ∃ c : F₂, m.coeff (2 ^ i) = algebraMap F₂ E c :=
    JointPeriodicMinpoly.minpoly_coeff_constant y hyE q hq
      (algebraMap Base E b) hyqE (2 ^ i) (by positivity)
  choose c hc using hcoeff
  let c₀ : E := m.coeff 0
  have hscalarE (c : F₂) : algebraMap E Laurent (algebraMap F₂ E c) =
      algebraMap F₂ Laurent c := by
    exact congrArg (fun f : F₂ →+* Laurent => f c)
      (Subsingleton.elim ((algebraMap E Laurent).comp (algebraMap F₂ E)) (algebraMap F₂ Laurent))
  have hscalarB (c : F₂) : algebraMap Base Laurent (algebraMap F₂ Base c) =
      algebraMap F₂ Laurent c := by
    exact congrArg (fun f : F₂ →+* Laurent => f c)
      (Subsingleton.elim ((algebraMap Base Laurent).comp (algebraMap F₂ Base)) (algebraMap F₂ Laurent))
  have hcy : (c₀ : Laurent) =
      ∑ i ∈ Finset.range q, algebraMap F₂ Laurent (c i) * y ^ (2 ^ i) := by
    have he := aeval_eq_constant_add_frobenius_sum m y q hsupp
    rw [minpoly.aeval] at he
    simp only [hc, hscalarE] at he
    exact CharTwo.add_eq_zero.mp he.symm
  let b₀ : Base := ∑ i ∈ Finset.range q, algebraMap F₂ Base (c i) * b ^ (2 ^ i)
  have hcq : (c₀ : Laurent) ^ (2 ^ q) + (c₀ : Laurent) = algebraMap Base Laurent b₀ := by
    rw [hcy, frobenius_difference_sum, hyq]
    simp only [b₀, map_sum, map_mul, map_pow, hscalarB]
  obtain ⟨g, hg, hgdeg⟩ := exists_reduced_polynomial_of_mem_adjoin x (c₀ : Laurent) hx c₀.property
  have hgd : g.natDegree < 2 ^ p := by
    rw [hminx, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt] at hgdeg
    · simpa using hgdeg
    · simpa using (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hp.ne')
  have hgH := JointPeriodicCoordinates.coordinate_hasseDeriv_eq_C x p q hp hq a hminx
    g hgd b₀ (by simpa only [hg] using hcq)
  have hgsupp := bounded_support_of_hasse g p hgd hgH
  have hgval := aeval_eq_constant_add_frobenius_sum g x p hgsupp
  rw [hg] at hgval
  have hrelation :
      (∑ i ∈ Finset.range p, algebraMap Base Laurent (g.coeff (2 ^ i)) * x ^ (2 ^ i)) +
        (∑ i ∈ Finset.range q, algebraMap Base Laurent (algebraMap F₂ Base (c i)) * y ^ (2 ^ i)) =
          algebraMap Base Laurent (g.coeff 0) := by
    simp only [hscalarB]
    rw [← hcy, hgval]
    simp only [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have hz := (hfree (fun i => g.coeff (2 ^ i)) (fun i => algebraMap F₂ Base (c i))
    (g.coeff 0) hrelation).2 s hsq
  have hcs : c s = 0 := (algebraMap F₂ Base).injective (by simpa using hz)
  apply htop
  rw [hs, hc, hcs, map_zero]

/-- The joint field has the product degree once short additive independence
rules out a relative minimal-polynomial drop. -/
theorem joint_finrank (x y : Laurent) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (a b : Base)
    (hx : IsIntegral Base x) (hy : IsIntegral Base y)
    (hminx : minpoly Base x = Polynomial.X ^ (2 ^ p) + Polynomial.X + Polynomial.C a)
    (hyq : y ^ (2 ^ q) + y = algebraMap Base Laurent b)
    (hfree : ShortAdditiveIndependent x y p q) :
    Module.finrank Base ↥(IntermediateField.adjoin Base {x} ⊔
      IntermediateField.adjoin Base {y}) = 2 ^ (p + q) := by
  let : Module Base Laurent := Algebra.toModule
  let E := IntermediateField.adjoin Base {x}
  let : Algebra Base E := E.toSubalgebra.algebra
  let : IsScalarTower Base E Laurent := IntermediateField.isScalarTower_mid' E
  let F := IntermediateField.adjoin E {y}
  let : Algebra Base F := IntermediateField.algebra' F
  let : IsScalarTower Base E F := IntermediateField.isScalarTower F
  let : Module Base E := Algebra.toModule
  let : Module E F := Algebra.toModule
  let : Module Base F := Algebra.toModule
  let : Module.Free Base E := Module.Free.of_divisionRing Base E
  let : Module.Free E F := Module.Free.of_divisionRing E F
  let : FiniteDimensional Base E := IntermediateField.adjoin.finiteDimensional hx
  have hyE : IsIntegral E y := hy.tower_top
  let : FiniteDimensional E F := IntermediateField.adjoin.finiteDimensional hyE
  have hdimE : Module.finrank Base E = 2 ^ p := by
    rw [IntermediateField.adjoin.finrank hx, hminx, add_assoc,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hp.ne')
  have hdimF : Module.finrank E F = 2 ^ q := by
    rw [IntermediateField.adjoin.finrank hyE]
    exact relative_minpoly_natDegree_eq x y p q hp hq a b hx hy hminx hyq hfree
  change Module.finrank Base ↥(E ⊔ IntermediateField.adjoin Base {y}) = _
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup Base E ({y} : Set Laurent)]
  change Module.finrank Base F = _
  rw [← Module.finrank_mul_finrank Base E F, hdimE, hdimF, ← pow_add]

end Langlands.JointPeriodicDegree
