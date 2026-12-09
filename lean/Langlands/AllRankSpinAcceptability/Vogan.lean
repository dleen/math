import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Instances.Complex
import Mathlib.Tactic

/-!
# The split D₅ control

The five coordinates are recorded in the character lattice of
C₄² × Gₘ. A root is represented by two distinct coordinate indices and
two signs. The torus action on the two surviving root coordinates is
then computed separately from the ambient proper Weyl action.
-/

namespace AllRankSpinAcceptability.Vogan

open Matrix

abbrev Character := ZMod 4 × ZMod 4 × ℤ

def lambda : Fin 5 → Character :=
  ![(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (0, 0, 0)]

def norm : Character := (0, 0, 1)

def signed {A : Type*} [Neg A] (negative : Bool) (x : A) : A :=
  if negative then -x else x

/-- Restriction of the root with labels i < j and signs s and t. -/
def restrictRoot (i j : Fin 5) (s t : Bool) : Character :=
  signed s (lambda i) + signed t (lambda j)

theorem forty_roots :
    (Finset.univ.filter fun r : (Fin 5 × Fin 5) × Bool × Bool => r.1.1 < r.1.2).card = 40 :=
  by decide

theorem no_fixed_root (i j : Fin 5) (s t : Bool) (h : i < j) :
    restrictRoot i j s t ≠ 0 := by
  revert i j s t
  decide +kernel

theorem precisely_two_norm_roots (i j : Fin 5) (s t : Bool) (h : i < j) :
    restrictRoot i j s t = norm ↔ i = 3 ∧ j = 4 ∧ s = false := by
  revert i j s t
  decide +kernel

theorem weyl_group_cardinality :
    Fintype.card (Equiv.Perm (Fin 5)) *
      (Finset.univ.filter fun f : Fin 5 → Bool =>
        (Finset.univ.filter fun i => f i = true).card % 2 = 0).card = 1920 := by
  rw [Fintype.card_perm]
  decide +kernel

/-- Pointwise matches are forced except for a sign change on the trivial axis. -/
theorem signed_coordinate_match (i j : Fin 5) (s : Bool) :
    signed s (lambda j) = lambda i ↔ j = i ∧ (s = false ∨ i = 4) := by
  revert i j s
  decide +kernel

def evenFlips (f : Fin 5 → Bool) : Prop :=
  Even (Finset.univ.filter fun i => f i = true).card

theorem weyl_isotropy (p : Equiv.Perm (Fin 5)) (f : Fin 5 → Bool)
    (proper : evenFlips f) (fixed : ∀ i, signed (f i) (lambda (p i)) = lambda i) :
    p = 1 ∧ f = fun _ => false := by
  have h (i : Fin 5) := (signed_coordinate_match i (p i) (f i)).mp (fixed i)
  refine ⟨Equiv.ext (fun i => (h i).1), ?_⟩
  have hf (i : Fin 5) (hi : i ≠ 4) : f i = false := (h i).2.resolve_right hi
  have h4 : f 4 = false := by
    by_contra hn
    have ht : f 4 = true := Bool.eq_true_of_not_eq_false hn
    have hs : Finset.univ.filter (fun i => f i = true) = {4} := by
      ext i
      by_cases h : i = 4
      · simp [h, ht]
      · simp [h, hf i h]
    simp [evenFlips, hs] at proper
  funext i
  by_cases hi : i = 4
  · simpa [hi] using h4
  · exact hf i hi

/-- Flip the first and last hyperbolic axes. This is the proper Weyl exchange. -/
def exchange (i : Fin 5) : Bool := (i == 0) || (i == 4)

theorem exchange_proper : evenFlips exchange := by
  unfold evenFlips
  rw [even_iff_two_dvd]
  decide

theorem exchange_norm_roots :
    restrictRoot 3 4 (exchange 3) (exchange 4) = norm ∧
    restrictRoot 3 4 (exchange 3) (!exchange 4) = norm := by decide

theorem exchange_moves_lambda : signed (exchange 0) (lambda 0) ≠ lambda 0 := by decide

theorem exterior_exchange_fixes_lambda :
    ∀ i : Fin 5, signed (i == 4) (lambda i) = lambda i := by decide +kernel

/-- Coordinates in the ordered root spaces e₄−e₅ and e₄+e₅. -/
def scale (a b : ℂˣ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (↑(a * b⁻¹) * v.1, ↑(a * b) * v.2)

theorem first_root_orbit (v : ℂ × ℂ) :
    (∃ a b : ℂˣ, scale a b (1, 0) = v) ↔ v.1 ≠ 0 ∧ v.2 = 0 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [scale]
  · rintro ⟨hn, hz⟩
    exact ⟨Units.mk0 _ hn, 1, by exact Prod.ext (by simp [scale]) (by simpa [scale] using hz.symm)⟩

theorem second_root_orbit (v : ℂ × ℂ) :
    (∃ a b : ℂˣ, scale a b (0, 1) = v) ↔ v.1 = 0 ∧ v.2 ≠ 0 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [scale]
  · rintro ⟨hz, hn⟩
    exact ⟨Units.mk0 _ hn, 1, by exact Prod.ext (by simpa [scale] using hz.symm) (by simp [scale])⟩

open scoped Pointwise in
theorem root_lines_finrank :
    Module.finrank ℂ (ℂ ∙ ((1, 0) : ℂ × ℂ)) = 1 ∧
      Module.finrank ℂ (ℂ ∙ ((0, 1) : ℂ × ℂ)) = 1 := by
  constructor
  · exact finrank_span_singleton (by simp)
  · exact finrank_span_singleton (by simp)

theorem root_lines_intersect (v : ℂ × ℂ) :
    v.2 = 0 ∧ v.1 = 0 ↔ v = 0 := by
  constructor
  · rintro ⟨h₂, h₁⟩
    exact Prod.ext h₁ h₂
  · rintro rfl
    simp

theorem quartic_real_axis (a b : ZMod 4) :
    2 * a = 0 ∨ 2 * b = 0 ∨ 2 * (a + b) = 0 := by
  revert a b
  decide +kernel

/-- The two trivial axes are the only repeated defining weight. -/
theorem defining_weight_collision (i j : Fin 5) (a b : Bool) :
    signed a (lambda i) = signed b (lambda j) ↔ i = j ∧ (a = b ∨ i = 4) := by
  revert i j a b
  decide +kernel

/-- Commutation with the common diagonal family forces every off-weight
coefficient to vanish. The evaluations need only separate unequal weights. -/
theorem centralizer_preserves_weights {K ι W : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (weight : ι → W)
    (eval : W → W → K) (separates : ∀ u v, u ≠ v → ∃ w, eval w u ≠ eval w v)
    (centralizes : ∀ w, A * Matrix.diagonal (eval w ∘ weight) =
      Matrix.diagonal (eval w ∘ weight) * A) (i j : ι) (diff : weight i ≠ weight j) :
    A i j = 0 := by
  obtain ⟨w, hw⟩ := separates (weight i) (weight j) diff
  have h := congrArg (fun M : Matrix ι ι K => M i j) (centralizes w)
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply] at h
  have hz : (eval w (weight j) - eval w (weight i)) * A i j = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hw.symm)

/-- On the two trivial weight lines a proper hyperbolic-plane isometry
is diagonal. Thus none of the proper centralizer can exchange the lines. -/
theorem hyperbolic_plane_proper_diagonal {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1)
    (isometry : Aᵀ * !![0, 1; 1, 0] * A = !![0, 1; 1, 0]) :
    A 0 1 = 0 ∧ A 1 0 = 0 := by
  rw [Matrix.det_fin_two] at hdet
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) isometry
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) isometry
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) isometry
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h00 h11
  have had : A 0 0 * A 1 1 = 1 := by linear_combination (h01 + hdet) / 2
  have ha : A 0 0 ≠ 0 := by intro h; rw [h, zero_mul] at had; exact zero_ne_one had
  have hd : A 1 1 ≠ 0 := by intro h; rw [h, mul_zero] at had; exact zero_ne_one had
  have hac : A 0 0 * A 1 0 = 0 := by linear_combination h00 / 2
  have hbd : A 0 1 * A 1 1 = 0 := by linear_combination h11 / 2
  exact ⟨(mul_eq_zero.mp hbd).resolve_right hd, (mul_eq_zero.mp hac).resolve_left ha⟩

private theorem punctured_line_closure (f : ℂ → ℂ × ℂ) (hf : Continuous f)
    (closed : IsClosed (Set.range f)) :
    closure (f '' ({0}ᶜ : Set ℂ)) = Set.range f := by
  apply subset_antisymm (closure_minimal (Set.image_subset_range _ _) closed)
  have h : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton _
  have hi := image_closure_subset_closure_image (s := ({0}ᶜ : Set ℂ)) hf
  simpa [h.closure_eq] using hi

/-- The complex closures of the two punctured root lines meet just at zero. -/
theorem root_orbit_closures :
    closure {v : ℂ × ℂ | ∃ a b : ℂˣ, scale a b (1, 0) = v} ∩
      closure {v : ℂ × ℂ | ∃ a b : ℂˣ, scale a b (0, 1) = v} = {0} := by
  have h₁ : {v : ℂ × ℂ | ∃ a b : ℂˣ, scale a b (1, 0) = v} =
      (fun z : ℂ => (z, 0)) '' ({0}ᶜ : Set ℂ) := by
    ext v
    change (∃ a b : ℂˣ, scale a b (1, 0) = v) ↔ _
    rw [first_root_orbit]
    constructor
    · rintro ⟨hn, hz⟩
      exact ⟨v.1, hn, Prod.ext rfl hz.symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, rfl⟩
  have h₂ : {v : ℂ × ℂ | ∃ a b : ℂˣ, scale a b (0, 1) = v} =
      (fun z : ℂ => (0, z)) '' ({0}ᶜ : Set ℂ) := by
    ext v
    change (∃ a b : ℂˣ, scale a b (0, 1) = v) ↔ _
    rw [second_root_orbit]
    constructor
    · rintro ⟨hz, hn⟩
      exact ⟨v.2, hn, Prod.ext hz.symm rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨rfl, hz⟩
  have hr₁ : Set.range (fun z : ℂ => (z, (0 : ℂ))) = {v | v.2 = 0} := by
    ext v
    exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun hv => ⟨v.1, Prod.ext rfl hv.symm⟩⟩
  have hr₂ : Set.range (fun z : ℂ => ((0 : ℂ), z)) = {v | v.1 = 0} := by
    ext v
    exact ⟨fun ⟨_, h⟩ => (congrArg Prod.fst h).symm, fun hv => ⟨v.2, Prod.ext hv.symm rfl⟩⟩
  have hc₁ := punctured_line_closure (fun z : ℂ => (z, (0 : ℂ)))
    (continuous_id.prodMk continuous_const)
    (by rw [hr₁]; exact isClosed_eq continuous_snd continuous_const)
  have hc₂ := punctured_line_closure (fun z : ℂ => ((0 : ℂ), z))
    (continuous_const.prodMk continuous_id)
    (by rw [hr₂]; exact isClosed_eq continuous_fst continuous_const)
  rw [h₁, h₂, hc₁, hc₂, hr₁, hr₂]
  exact Set.ext root_lines_intersect

section AmbientMatrices

abbrev Axis := Fin 10
abbrev IntegralMatrix := Matrix Axis Axis ℤ

/-- The first five axes are isotropic; axis i+5 is dual to axis i. -/
def hyperbolicForm : IntegralMatrix := Matrix.of fun i j => if i + 5 = j then 1 else 0

def minusRoot : IntegralMatrix := Matrix.single 3 4 1 - Matrix.single 9 8 1
def plusRoot : IntegralMatrix := Matrix.single 3 9 1 - Matrix.single 4 8 1

def properExchange : Equiv.Perm Axis := Equiv.swap 0 5 * Equiv.swap 4 9

def exchangeMatrix : IntegralMatrix := properExchange.permMatrix ℤ

theorem exchange_determinant_one : exchangeMatrix.det = 1 := by
  simp [exchangeMatrix, properExchange]

theorem exchange_isometry : exchangeMatrixᵀ * hyperbolicForm * exchangeMatrix = hyperbolicForm := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem root_vectors_nilpotent :
    minusRoot ≠ 0 ∧ plusRoot ≠ 0 ∧ minusRoot * minusRoot = 0 ∧ plusRoot * plusRoot = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun M : IntegralMatrix => M 3 4) h
    exact (by decide : minusRoot 3 4 ≠ 0) this
  · intro h
    have := congrArg (fun M : IntegralMatrix => M 3 9) h
    exact (by decide : plusRoot 3 9 ≠ 0) this
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem root_vectors_skew_adjoint :
    minusRootᵀ * hyperbolicForm + hyperbolicForm * minusRoot = 0 ∧
      plusRootᵀ * hyperbolicForm + hyperbolicForm * plusRoot = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem proper_exchange_root_vectors :
    exchangeMatrix * minusRoot * exchangeMatrixᵀ = plusRoot := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end AmbientMatrices

end AllRankSpinAcceptability.Vogan
