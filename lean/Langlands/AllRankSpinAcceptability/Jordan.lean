import Langlands.AllRankSpinAcceptability.Fiber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Jordan blocks and the SO₆ control

The determinant-product lemma is separated from the passage from a
skew-adjoint logarithm to its chain multiplicity spaces. The explicit
four-dimensional negative primary space can be checked directly by
commuting with its nilpotent part and preserving its Gram matrix.
-/

namespace AllRankSpinAcceptability.Jordan

open Matrix
open scoped BigOperators

/-- The determinant calculation after passage to the multiplicity spaces.
The dimensions with nonzero multiplicity are indexed by the finset s. -/
theorem odd_block_necessary (s : Finset ℕ) (e : ℕ → ℤ)
    (signs : ∀ d ∈ s, e d = 1 ∨ e d = -1)
    (improper : ∏ d ∈ s, e d ^ d = -1) :
    ∃ d ∈ s, Odd d := by
  by_contra! h
  have he (d : ℕ) (hd : d ∈ s) : e d ^ d = 1 := by
    rcases signs d hd with hp | hn
    · rw [hp, one_pow]
    · rw [hn, (h d hd).neg_one_pow]
  rw [Finset.prod_eq_one he] at improper
  norm_num at improper

/-- Reversal of one odd multiplicity chain contributes precisely one sign bit. -/
theorem odd_chain_reversal (s : Finset ℕ) (d : ℕ) (hd : d ∈ s) (odd : Odd d) :
    (∏ k ∈ s, (if k = d then (-1 : ℤ) else 1) ^ k) = -1 := by
  rw [Finset.prod_eq_single d]
  · simpa using odd.neg_one_pow (α := ℤ)
  · intro b _ hb
    simp [hb]
  · exact fun h => (h hd).elim

/-- At the determinant-product stage, orientation reversal is possible
exactly when a nonzero chain multiplicity has odd block length. -/
theorem orientation_iff_odd_block (s : Finset ℕ) :
    (∃ e : ℕ → ℤ, (∀ d ∈ s, e d = 1 ∨ e d = -1) ∧
      (∏ d ∈ s, e d ^ d) = -1) ↔ ∃ d ∈ s, Odd d := by
  constructor
  · rintro ⟨e, hs, h⟩
    exact odd_block_necessary s e hs h
  · rintro ⟨d, hd, ho⟩
    refine ⟨fun k => if k = d then -1 else 1, ?_, odd_chain_reversal s d hd ho⟩
    intro k _
    by_cases h : k = d <;> simp [h]

section ChainForms

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (N : Module.End K V)
variable (skew : ∀ x y, B (N x) y = -B x (N y))

include skew

theorem move_skew_power (d : ℕ) (x y : V) :
    B ((N ^ d) x) y = (-1 : K) ^ d * B x ((N ^ d) y) := by
  induction d generalizing y with
  | zero => simp
  | succ d ih =>
    calc
      B ((N ^ (d+1)) x) y = B (N ((N ^ d) x)) y := by rw [pow_succ', mul_apply_eq_comp]
      _ = -B ((N ^ d) x) (N y) := skew _ _
      _ = (-1 : K) ^ (d+1) * B x ((N ^ (d+1)) y) := by
        rw [ih, pow_succ' (-1 : K), pow_succ N, mul_apply_eq_comp]
        ring

/-- The chain pairing is symmetric for an odd block length and changes
sign under transposition for an even block length. -/
theorem chain_pairing_transpose (sym : B.IsSymm) (d : ℕ) (x y : V) :
    B y ((N ^ d) x) = (-1 : K) ^ d * B x ((N ^ d) y) :=
  (sym.eq _ _).trans (move_skew_power B N skew d x y)

/-- For a nondegenerate symmetric form the orthogonal complement of a
kernel of a skew-adjoint power is its image. -/
theorem orthogonal_kernel_power [FiniteDimensional K V]
    (nd : B.Nondegenerate) (d : ℕ) :
    B.orthogonal (LinearMap.ker (N ^ d)) = LinearMap.range (N ^ d) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨v, rfl⟩
    intro y hy
    have h := move_skew_power B N skew d y v
    rw [LinearMap.mem_ker] at hy
    rw [hy, B.zero_left, zero_eq_mul] at h
    exact h.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · rw [B.finrank_orthogonal nd]
    have h := LinearMap.finrank_range_add_finrank_ker (N ^ d)
    omega

/-- The concrete radical calculation for the chain space of length d+1.
The denominator is expressed as pairs of vectors, so the statement gives
both descent and nondegeneracy of the induced pairing on the quotient. -/
theorem chain_pairing_radical [FiniteDimensional K V] (sym : B.IsSymm)
    (nd : B.Nondegenerate) (d : ℕ) (v : V) (hv : (N ^ (d+1)) v = 0) :
    (∀ y, (N ^ (d+1)) y = 0 → B v ((N ^ d) y) = 0) ↔
      ∃ x y : V, (N ^ d) x = 0 ∧ (N ^ (d+2)) y = 0 ∧ v = x + N y := by
  constructor
  · intro h
    have ho : (N ^ d) v ∈ B.orthogonal (LinearMap.ker (N ^ (d+1))) := by
      intro y hy
      rw [chain_pairing_transpose B N skew sym d v y, h y hy, mul_zero]
    rw [orthogonal_kernel_power B N skew nd] at ho
    obtain ⟨y, hy⟩ := ho
    refine ⟨v - N y, y, ?_, ?_, by simp⟩
    · rw [map_sub, ← mul_apply_eq_comp, ← pow_succ, hy, sub_self]
    · rw [show d+2 = (d+1)+1 by omega, pow_succ', mul_apply_eq_comp, hy,
        ← mul_apply_eq_comp, ← pow_succ', hv]
  · rintro ⟨x, y, hx, _, rfl⟩ z hz
    have h₁ : B x ((N ^ d) z) = 0 := by
      have h := move_skew_power B N skew d x z
      rw [hx, B.zero_left, zero_eq_mul] at h
      exact h.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have h₂ : B (N y) ((N ^ d) z) = 0 := by
      rw [skew, ← mul_apply_eq_comp, ← pow_succ', hz, map_zero, neg_zero]
    rw [B.add_left, h₁, h₂, add_zero]

end ChainForms

section SO6

variable (K : Type*) [CommRing K]

abbrev Two := Fin 2
abbrev Four := Two ⊕ Two
abbrev Six := Two ⊕ Four

/-- Coordinates are the two chain heads, followed by the two tails.
In the paper's coordinates take the basis (−e₁, f₂, e₂, f₁). -/
def negativeNilpotent : Matrix Four Four K := fromBlocks 0 1 0 0

def alternatingPair : Matrix Two Two K := !![0, -1; 1, 0]

def negativeForm : Matrix Four Four K :=
  fromBlocks 0 (alternatingPair K) (alternatingPair K)ᵀ 0

def negativePrimary : Matrix Four Four K := fromBlocks (-1) (negativeNilpotent K).toBlocks₁₂ 0 (-1)

def exampleMatrix : Matrix Six Six K := fromBlocks 1 0 0 (negativePrimary K)

def exampleForm : Matrix Six Six K := fromBlocks 1 0 0 (negativeForm K)

theorem negative_nilpotent_squared : negativeNilpotent K * negativeNilpotent K = 0 := by
  simp [negativeNilpotent, fromBlocks_multiply, fromBlocks_zero]

theorem negative_nilpotent_two_chains :
    (negativeNilpotent K).toBlocks₁₂ = 1 ∧ (negativeNilpotent K).toBlocks₂₁ = 0 := by
  simp [negativeNilpotent]

theorem example_det_one : (exampleMatrix K).det = 1 := by
  simp [exampleMatrix, negativePrimary, det_fromBlocks_zero₂₁, det_neg]

theorem example_preserves_form :
    (exampleMatrix K)ᵀ * exampleForm K * exampleMatrix K = exampleForm K := by
  have skew : (alternatingPair K)ᵀ = -alternatingPair K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alternatingPair]
  simp [exampleMatrix, exampleForm, negativePrimary, negativeNilpotent, negativeForm,
    fromBlocks_transpose, fromBlocks_multiply, skew]

theorem example_charpoly :
    (exampleMatrix K).charpoly = (Polynomial.X - 1)^2 * (Polynomial.X + 1)^4 := by
  rw [exampleMatrix, charpoly_fromBlocks_zero₂₁, negativePrimary, charpoly_fromBlocks_zero₂₁]
  have oneDiag : (1 : Matrix Two Two K) = diagonal (fun _ => 1) := (diagonal_one).symm
  have negDiag : (-1 : Matrix Two Two K) = diagonal (fun _ => -1) := by rw [oneDiag, diagonal_neg]
  rw [negDiag, oneDiag, charpoly_diagonal, charpoly_diagonal]
  simp
  ring

/-- No element of the orthogonal centralizer of the negative primary
operator has negative determinant. This proof does not use semisimplicity. -/
theorem negative_centralizer_proper (H : Matrix Four Four K)
    (comm : H * negativeNilpotent K = negativeNilpotent K * H)
    (orth : Hᵀ * negativeForm K * H = negativeForm K) :
    H.det = 1 := by
  let A := H.toBlocks₁₁
  let B := H.toBlocks₁₂
  let C := H.toBlocks₂₁
  let D := H.toBlocks₂₂
  have decompose : H = fromBlocks A B C D := (fromBlocks_toBlocks H).symm
  rw [decompose, negativeNilpotent, fromBlocks_multiply, fromBlocks_multiply] at comm
  have hc : C = 0 := by simpa using ((fromBlocks_inj.mp comm).1).symm
  have hd : A = D := by simpa using (fromBlocks_inj.mp comm).2.1
  have hb : H = fromBlocks A B 0 A := by rw [hc, ← hd] at decompose; exact decompose
  rw [hb, negativeForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at orth
  have cross : Aᵀ * alternatingPair K * A = alternatingPair K := by
    simpa using (fromBlocks_inj.mp orth).2.1
  have hdA : A.det = 1 := by
    have h := congrArg (fun M : Matrix Two Two K => M 1 0) cross
    simp [alternatingPair, Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [Matrix.det_fin_two]
    linear_combination h
  rw [hb, det_fromBlocks_zero₂₁, hdA, mul_one]

theorem negative_primary_shift :
    negativePrimary K = -1 + negativeNilpotent K := by
  rw [← fromBlocks_one (α := K) (l := Two) (m := Two), fromBlocks_neg]
  simp [negativePrimary, negativeNilpotent, fromBlocks_add]

theorem negative_primary_centralizer_proper (H : Matrix Four Four K)
    (comm : H * negativePrimary K = negativePrimary K * H)
    (orth : Hᵀ * negativeForm K * H = negativeForm K) :
    H.det = 1 := by
  apply negative_centralizer_proper K H _ orth
  simpa [negative_primary_shift, Matrix.mul_add, Matrix.add_mul] using comm

/-- The matrix calculation supplies the sign-space input for the local table:
the positive space has two length-one blocks, the negative one two
length-two blocks. Only the exterior reflection survives for the full
operator. Both operations survive for its semisimple part. -/
theorem so6_sign_control :
    Allowed True False (1, 0) ∧ ¬ Allowed True False (0, 1) ∧
      Allowed True True (0, 1) := by
  simp [allowed_exterior_reflection, allowed_negative_lift]

end SO6

end AllRankSpinAcceptability.Jordan
