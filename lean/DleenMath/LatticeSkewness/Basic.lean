import Mathlib

/-!
# Binary windows and their affine row space

Definitions from Paper 26, Section 1. Infinite input sequences are used so that
restriction to any finite number of starts needs no boundary casts.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- A length-`ℓ` window, represented by the positions occupied by ones. -/
def window (w : ℕ → Bool) (ℓ u : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i => w (u + i.val)

/-- Pairwise distinct windows at the first `N` starts. -/
def DistinctWindows (w : ℕ → Bool) (ℓ N : ℕ) : Prop :=
  Function.Injective (fun u : Fin N => window w ℓ u.val)

/-- Bit value in the real numbers. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The Euclidean row vector of a shifted input. -/
def bitRow (w : ℕ → Bool) (N i : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun u => bit (w (u.val + i)))

/-- All evaluations of affine functions on a finite family of cube vertices. -/
def affineSpace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → Finset ι) : Submodule ℝ (EuclideanSpace ℝ κ) where
  carrier := {v | ∃ c : ℝ, ∃ a : ι → ℝ, ∀ u, v u = c + ∑ i ∈ x u, a i}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro v z ⟨c, a, hv⟩ ⟨d, b, hz⟩
    refine ⟨c + d, a + b, fun u => ?_⟩
    simp only [PiLp.add_apply, hv, hz, Pi.add_apply, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro r v ⟨c, a, hv⟩
    refine ⟨r * c, r • a, fun u => ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul, hv, Pi.smul_apply]
    rw [mul_add, Finset.mul_sum]

/-- The augmented window row space `V_w`. -/
def windowSpace (w : ℕ → Bool) (ℓ N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  affineSpace (fun u => window w ℓ u.val)

/-- An integral coordinate vector in Euclidean space. -/
def intVector {κ : Type*} [Fintype κ] (z : κ → ℤ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun u => (z u : ℝ))

/-- The relation lattice, as an integer submodule in the ambient Euclidean space. -/
def relationLattice (w : ℕ → Bool) (ℓ N : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin N)) :=
  (windowSpace w ℓ N).orthogonal.restrictScalars ℤ ⊓
    Submodule.span ℤ (Set.range (fun u : Fin N => EuclideanSpace.single u (1 : ℝ)))

/-- Extended distance, retaining the manuscript's `+∞` convention. -/
def delta (w : ℕ → Bool) (ℓ N : ℕ) : ENNReal :=
  ⨅ z : {z : Fin N → ℤ // intVector z ∉ windowSpace w ℓ N},
    Metric.infEDist (intVector z.val) (windowSpace w ℓ N : Set _)

/-- The unrestricted extremum at a fixed width and number of starts. -/
def extremalDistance (ℓ N : ℕ) : ENNReal := ⨅ w : ℕ → Bool, delta w ℓ N

/-- The extremum restricted to pairwise distinct windows. -/
def distinctExtremalDistance (ℓ N : ℕ) : ENNReal :=
  ⨅ w : {w : ℕ → Bool // DistinctWindows w ℓ N}, delta w.val ℓ N

/-- The pigeonhole assertion in Proposition 1.3. -/
theorem distinctWindows_card_le {w : ℕ → Bool} {ℓ N : ℕ}
    (h : DistinctWindows w ℓ N) : N ≤ 2 ^ ℓ := by
  have := Fintype.card_le_of_injective _ h
  simpa using this

/-- A positive period below the number of starts contradicts distinctness
(the final paragraph proving Theorem 1.1 in Section 7). -/
theorem distinctWindows_not_period {w : ℕ → Bool} {ℓ N p : ℕ}
    (h : DistinctWindows w ℓ N) (hp : 0 < p) (hpN : p < N)
    (hperiod : ∀ j, j + p < N + ℓ - 1 → w (j + p) = w j) : False := by
  have hN : 0 < N := lt_trans hp hpN
  have he : window w ℓ 0 = window w ℓ p := by
    ext i
    simp only [window, Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
    rw [Nat.add_comm p i.val, hperiod i.val (by omega)]
  have := h (show (fun u : Fin N => window w ℓ u.val) ⟨0, hN⟩ =
      (fun u : Fin N => window w ℓ u.val) ⟨p, hpN⟩ from he)
  have := congrArg Fin.val this
  change 0 = p at this
  omega

end

end DleenMath.LatticeSkewness
