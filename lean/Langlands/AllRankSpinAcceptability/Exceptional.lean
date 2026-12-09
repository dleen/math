import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# The rank-three exceptional obstruction

The normalizer calculation for an actual exceptional group is an input.
The determinant-one pair inverter and the basis obstruction are proved here.
-/

namespace AllRankSpinAcceptability.Exceptional

open Matrix

abbrev Vector := Fin 3 → ZMod 3
abbrev Matrix3 := Matrix (Fin 3) (Fin 3) (ZMod 3)

private theorem annihilator (u v : Vector) :
    ∃ l : Vector, ∃ i : Fin 3, l ⬝ᵥ u = 0 ∧ l ⬝ᵥ v = 0 ∧ l i ≠ 0 := by
  revert u v
  decide +kernel

/-- Invert the two vectors by fixing one line transverse to an annihilating plane. -/
theorem pair_inverter (u v : Vector) :
    ∃ M : Matrix3, M.det = 1 ∧ M *ᵥ u = -u ∧ M *ᵥ v = -v := by
  obtain ⟨l, i, hu, hv, hi⟩ := annihilator u v
  let c : Vector := fun j => if j = i then (l i)⁻¹ else 0
  have hc : l ⬝ᵥ c = 1 := by
    simp [dotProduct, c, mul_ite, hi]
  let d : Vector := fun j => -2 * c j
  let A : Matrix (Fin 3) (Fin 1) (ZMod 3) := Matrix.replicateCol _ d
  let B : Matrix (Fin 1) (Fin 3) (ZMod 3) := Matrix.replicateRow _ l
  let M : Matrix3 := -(1 + A * B)
  have hd : l ⬝ᵥ d = -2 := by
    calc
      l ⬝ᵥ d = -2 * (l ⬝ᵥ c) := by
        simp only [dotProduct, Finset.mul_sum, d]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = -2 := by rw [hc, mul_one]
  have hdet : M.det = 1 := by
    rw [show M = -(1 + A * B) from rfl, Matrix.det_neg, Matrix.det_one_add_mul_comm,
      Matrix.det_unique]
    have hentry : (B * A) 0 0 = -2 := hd
    change (-1 : ZMod 3) ^ 3 * (((1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) + B * A) 0 0) = 1
    simp only [Matrix.add_apply, Matrix.one_apply_eq, hentry]
    decide
  have invert (w : Vector) (hw : l ⬝ᵥ w = 0) : M *ᵥ w = -w := by
    have zero : B *ᵥ w = 0 := by
      funext j
      exact hw
    simp [M, Matrix.neg_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, zero]
  exact ⟨M, hdet, invert u hu, invert v hv⟩

/-- Standard basis vectors for the ordered triple. -/
def axis (i : Fin 3) : Vector := fun j => if j = i then 1 else 0

theorem no_basis_inverter (M : Matrix3) (detOne : M.det = 1) :
    ¬ ∀ i : Fin 3, M *ᵥ axis i = -axis i := by
  intro h
  have he : M = -1 := by
    ext j i
    have hh := congrFun (h i) j
    simpa [axis, Matrix.mulVec, dotProduct, mul_ite, Matrix.one_apply] using hh
  rw [he, Matrix.det_neg, Matrix.det_one] at detOne
  exact (by decide : ¬ (-1 : ZMod 3) ^ Fintype.card (Fin 3) * 1 = 1) detOne

/-- The target group supplies the exact conjugation action of the normalizer.
A conjugator on the basis normalizes the subgroup because the basis generates it. -/
structure NormalizerAction (G : Type*) [Group G] (embedding : Multiplicative Vector →* G) where
  realize : ∀ M : Matrix3, M.det = 1 → ∃ g : G, ∀ v : Vector,
    g * embedding (Multiplicative.ofAdd v) * g⁻¹ =
      embedding (Multiplicative.ofAdd (M *ᵥ v))
  detect : ∀ g : G, (∀ v : Vector, ∃ w : Vector,
    g * embedding (Multiplicative.ofAdd v) * g⁻¹ = embedding (Multiplicative.ofAdd w)) →
      ∃ M : Matrix3, M.det = 1 ∧ ∀ v : Vector,
        g * embedding (Multiplicative.ofAdd v) * g⁻¹ =
          embedding (Multiplicative.ofAdd (M *ᵥ v))

theorem ordered_pair_conjugacy {G : Type*} [Group G]
    {e : Multiplicative Vector →* G} (N : NormalizerAction G e) (u v : Vector) :
    ∃ g : G, g * e (Multiplicative.ofAdd u) * g⁻¹ = e (Multiplicative.ofAdd (-u)) ∧
      g * e (Multiplicative.ofAdd v) * g⁻¹ = e (Multiplicative.ofAdd (-v)) := by
  obtain ⟨M, hdet, hu, hv⟩ := pair_inverter u v
  obtain ⟨g, hg⟩ := N.realize M hdet
  exact ⟨g, hu ▸ hg u, hv ▸ hg v⟩

theorem no_ordered_triple_conjugacy {G : Type*} [Group G]
    {e : Multiplicative Vector →* G} (N : NormalizerAction G e)
    (inj : Function.Injective e) :
    ¬ ∃ g : G, ∀ i : Fin 3,
      g * e (Multiplicative.ofAdd (axis i)) * g⁻¹ = e (Multiplicative.ofAdd (-axis i)) := by
  rintro ⟨g, hg⟩
  let c : Vector → G := fun v => g * e (Multiplicative.ofAdd v) * g⁻¹
  let t : Vector → G := fun v => e (Multiplicative.ofAdd (-v))
  have hc (a b : Vector) : c (a + b) = c a * c b := by
    change g * e (Multiplicative.ofAdd a * Multiplicative.ofAdd b) * g⁻¹ = _
    simp only [map_mul, c]
    group
  have ht (a b : Vector) : t (a + b) = t a * t b := by
    simp only [t, neg_add]
    exact map_mul e (Multiplicative.ofAdd (-a)) (Multiplicative.ofAdd (-b))
  have heq (i : Fin 3) : c (axis i) = t (axis i) := hg i
  have same (i : Fin 3) (b : ZMod 3) : c (b • axis i) = t (b • axis i) := by
    fin_cases b
    · change c ((0 : ZMod 3) • axis i) = t ((0 : ZMod 3) • axis i)
      rw [zero_smul]
      simp [c, t, show Multiplicative.ofAdd (0 : Vector) = 1 from rfl]
    · change c ((1 : ZMod 3) • axis i) = t ((1 : ZMod 3) • axis i)
      rw [one_smul, heq]
    · have he : (2 : ZMod 3) • axis i = axis i + axis i := by rw [two_smul]
      change c ((2 : ZMod 3) • axis i) = t ((2 : ZMod 3) • axis i)
      rw [he, hc, ht, heq]
  obtain ⟨M, hm, hM⟩ := N.detect g (fun v => ⟨-v, by
    have he : v = v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2 := by
      funext i
      fin_cases i <;> simp [axis]
    change c v = t v
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    rw [hc, hc, ht, ht, same, same, same]⟩)
  apply no_basis_inverter M hm
  intro i
  exact inj ((hM (axis i)).symm.trans (hg i))

/-- Inflation through a surjective quotient carries the same pair obstruction
to a triple of chosen preimages. The Weil quotient is supplied separately. -/
theorem inflate_pairs_and_triple {G Γ : Type*} [Group G] [Group Γ]
    {e : Multiplicative Vector →* G} (N : NormalizerAction G e)
    (inj : Function.Injective e) (q : Γ →* Multiplicative Vector)
    (surj : Function.Surjective q) :
    (∀ x y : Γ, ∃ g : G,
      g * e (q x) * g⁻¹ = e (q x)⁻¹ ∧ g * e (q y) * g⁻¹ = e (q y)⁻¹) ∧
    (∃ x : Fin 3 → Γ, ¬ ∃ g : G, ∀ i, g * e (q (x i)) * g⁻¹ = e (q (x i))⁻¹) := by
  constructor
  · intro x y
    simpa using ordered_pair_conjugacy N (Multiplicative.toAdd (q x))
      (Multiplicative.toAdd (q y))
  · choose x hx using fun i : Fin 3 => surj (Multiplicative.ofAdd (axis i))
    refine ⟨x, ?_⟩
    rintro ⟨g, hg⟩
    apply no_ordered_triple_conjugacy N inj
    refine ⟨g, fun i => ?_⟩
    simpa [hx i] using hg i

end AllRankSpinAcceptability.Exceptional
