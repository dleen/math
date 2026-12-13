import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Local tests with an untouched index

A product-coordinate model motivated by OAI.NumberTheory.ABC.Cost.FocusAct
and FocusSpec at openai/math revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
This file is independent of OAI. It proves identities about actual test
outputs and a wire dimension bound in the exact case.
-/

open scoped Kronecker

namespace MarkedShiftTensor

variable {K A R H V B : Type*} [Field K] [Fintype H] [Fintype V]
variable (f : A → B → V → K) (g : H → B → V → H → K)

/-- The input row h is consumed at the second site, which outputs t.
The first site sees only a. The third index r is untouched. -/
def act (Z : A → R → H → K) (a : A) (r : R) (t : H) (b c : B) : K :=
  ∑ v, ∑ h, f a b v * g t c v h * Z a r h

theorem scale_untouched (Z : A → R → H → K) (d : R → K)
    (a : A) (r : R) (t : H) (b c : B) :
    act f g (fun x y h => d y * Z x y h) a r t b c = d r * act f g Z a r t b c := by
  simp only [act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq B]

/-- The two errors reconstruct the entire ideal output on the marked overlap. -/
theorem overlap (U C : A → R → H → K) (d p : R → K)
    (agree : ∀ a r h, d r * U a r h = p r * C a r h)
    (a : A) (r : R) (t : H) (b c : B) :
    d r * act f g U a r t b c -
      p r * (act f g C a r t b c - C a r t * (if b = c then 1 else 0)) =
    p r * C a r t * (if b = c then 1 else 0) := by
  have he : d r * act f g U a r t b c = p r * act f g C a r t b c := by
    rw [← scale_untouched, ← scale_untouched]
    simp_rw [agree]
  rw [he]
  ring

/-- A test observed on the diagonal of its row coordinate. -/
def reads (M : Matrix A H K) : Prop :=
  ∀ a h b c, (∑ v, f a b v * g h c v h) =
    M a h * (if b = c then 1 else 0)

/-- If the row index is uniquely determined by a and r, a nonzero entry
can be cancelled to read the mask. -/
theorem reads_of_isolated (M : Matrix A H K) (tag : A → H → R)
    (Z : A → R → H → K)
    (nz : ∀ a h, Z a (tag a h) h ≠ 0)
    (off : ∀ a h j, j ≠ h → Z a (tag a h) j = 0)
    (test : ∀ a h b c, act f g Z a (tag a h) h b c =
      M a h * (if b = c then 1 else 0) * Z a (tag a h) h) :
    reads f g M := by
  intro a h b c
  apply mul_right_cancel₀ (nz a h)
  rw [← test, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  symm
  apply Finset.sum_eq_single_of_mem h (Finset.mem_univ _)
  intro j _ hj
  rw [off a h j hj, mul_zero]

omit [Fintype H] in
theorem mask_factor (M : Matrix A H K) (test : reads f g M) :
    (Matrix.of fun i : A × B => fun v => f i.1 i.2 v) *
      (Matrix.of fun v => fun j : H × B => g j.1 j.2 v j.1) =
        M ⊗ₖ (1 : Matrix B B K) := by
  ext ⟨a, b⟩ ⟨h, c⟩
  simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply]
    using test a h b c

variable [Fintype A] [DecidableEq A] [Fintype B]

/-- Any full row rank mask forces a wire with a separate packet per row. -/
theorem wire_bound (M : Matrix A H K) (D : Matrix H A K) (inv : M * D = 1)
    (test : reads f g M) :
    Fintype.card A * Fintype.card B ≤ Fintype.card V := by
  let P := Matrix.of fun i : A × B => fun v => f i.1 i.2 v
  let Q := Matrix.of fun v => fun j : H × B => g j.1 j.2 v j.1
  let I : Matrix B B K := 1
  have h : P * Q * (D ⊗ₖ I) = 1 := by
    rw [show P * Q = M ⊗ₖ I from mask_factor f g M test, ← Matrix.mul_kronecker_mul, inv]
    simp only [I, Matrix.one_mul, Matrix.one_kronecker_one]
  calc
    _ = (1 : Matrix (A × B) (A × B) K).rank := by rw [Matrix.rank_one, Fintype.card_prod]
    _ = (P * Q * (D ⊗ₖ I)).rank := by rw [h]
    _ ≤ (P * Q).rank := Matrix.rank_mul_le_left _ _
    _ ≤ P.rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_le_card_width _

omit [Fintype A] [DecidableEq A] [Fintype V] in
/-- A rank factorization of a desired mask implements the full action
on arbitrary inputs. No isolated-entry hypothesis is needed here. -/
theorem mask_converse {J : Type*} [Fintype J] [DecidableEq H]
    (L : Matrix A J K) (D : Matrix J H K)
    (Z : A → R → H → K) (a : A) (r : R) (t : H) (b c : B) :
    act (fun x b' (v : J × B) => if b' = v.2 then L x v.1 else 0)
        (fun t' c' v h => if v.2 = c' ∧ h = t' then D v.1 h else 0)
        Z a r t b c =
    (L * D) a t * (if b = c then 1 else 0) * Z a r t := by
  classical
  simp only [act, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · by_cases hbc : b = c <;> simp [hbc]
    · intro h _ hne
      simp [hne]
  · intro x _ hne
    simp [Ne.symm hne]

end MarkedShiftTensor
