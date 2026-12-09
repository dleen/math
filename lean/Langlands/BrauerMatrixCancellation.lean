import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Cancellation of a matrix stabilization against a scalar field

The diagonal corner `Eᵢᵢ Mₙ(A) Eᵢᵢ` is `A`. Under a matrix splitting,
its image is the algebra of endomorphisms of the range of the image of
`Eᵢᵢ`. Restriction and extension through this projection give explicit
inverse algebra maps. A basis of that range then gives the unstabilized
matrix splitting.
-/

namespace Langlands.BrauerMatrixCancellation

noncomputable section

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

section Corner

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F V]

/-- The image of one entry in the chosen diagonal corner. -/
def block (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) (a : A) : Module.End F V :=
  e (Matrix.single i i a)

def projector (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) : Module.End F V :=
  block e i 1

abbrev CornerSpace (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) :=
  LinearMap.range (projector e i)

theorem block_add (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) (a b : A) :
    block e i (a + b) = block e i a + block e i b := by
  simp [block, Matrix.single_add]

theorem block_smul (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) (r : F) (a : A) :
    block e i (r • a) = r • block e i a := by
  simp [block, ← Matrix.smul_single]

theorem block_mul (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) (a b : A) :
    block e i (a * b) = block e i a * block e i b := by
  simp [block, ← map_mul]

theorem projector_block (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) (a : A) :
    projector e i * block e i a = block e i a := by
  rw [projector, ← block_mul, one_mul]

theorem block_projector (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) (a : A) :
    block e i a * projector e i = block e i a := by
  rw [projector, ← block_mul, mul_one]

theorem projector_idempotent (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) :
    IsIdempotentElem (projector e i) := by
  change projector e i * block e i 1 = block e i 1
  exact projector_block e i 1

theorem projector_fixes (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι)
    (z : CornerSpace e i) : projector e i (z : V) = z :=
  (LinearMap.IsIdempotentElem.mem_range_iff (projector_idempotent e i)).mp z.property

/-- Restrict the diagonal corner's operators to the range of its identity. -/
def cornerLinear (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) :
    A →ₗ[F] Module.End F (CornerSpace e i) where
  toFun a :=
    { toFun z := ⟨block e i a z, ⟨block e i a z, by
        change (projector e i * block e i a) (z : V) = block e i a z
        rw [projector_block]⟩⟩
      map_add' z w := by apply Subtype.ext; exact map_add (block e i a) (z : V) (w : V)
      map_smul' r z := by apply Subtype.ext; exact map_smul (block e i a) r (z : V) }
  map_add' a b := by
    ext z
    change block e i (a + b) (z : V) = block e i a z + block e i b z
    rw [block_add]
    rfl
  map_smul' r a := by
    ext z
    change block e i (r • a) (z : V) = r • block e i a z
    rw [block_smul]
    rfl

/-- The restricted diagonal-corner action is a unital algebra morphism. -/
def cornerHom (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) :
    A →ₐ[F] Module.End F (CornerSpace e i) :=
  AlgHom.ofLinearMap (cornerLinear e i)
    (by ext z; exact projector_fixes e i z)
    (by
      intro a b
      ext z
      change block e i (a * b) (z : V) = block e i a (block e i b z)
      rw [block_mul]
      rfl)

@[simp] theorem cornerHom_apply (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι)
    (a : A) (z : CornerSpace e i) :
    ((cornerHom e i a z : CornerSpace e i) : V) = block e i a z := rfl

theorem cornerHom_injective (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) :
    Function.Injective (cornerHom e i) := by
  intro a b hab
  have hblock : block e i a = block e i b := by
    ext z
    have h := congrArg (fun T : Module.End F (CornerSpace e i) =>
      ((T ((projector e i).rangeRestrict z) : CornerSpace e i) : V)) hab
    change block e i a (projector e i z) = block e i b (projector e i z) at h
    simpa only [← Module.End.mul_apply, block_projector] using h
  have h := congrArg (fun M : Matrix ι ι A => M i i) (e.injective hblock)
  simpa using h

/-- Every operator in the image corner is determined by one diagonal entry. -/
theorem block_symm_entry (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι)
    (T : Module.End F V) :
    block e i (e.symm T i i) = projector e i * T * projector e i := by
  calc
    block e i (e.symm T i i) =
        e (Matrix.single i i 1 * e.symm T * Matrix.single i i 1) := by
      simp [block]
    _ = projector e i * T * projector e i := by
      rw [map_mul, map_mul, e.apply_symm_apply]
      rfl

theorem cornerHom_surjective (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) :
    Function.Surjective (cornerHom e i) := by
  intro T
  let extT : Module.End F V :=
    (CornerSpace e i).subtype.comp (T.comp (projector e i).rangeRestrict)
  refine ⟨e.symm extT i i, ?_⟩
  ext z
  change block e i (e.symm extT i i) (z : V) = (T z : V)
  rw [block_symm_entry]
  change projector e i (extT (projector e i z)) = (T z : V)
  rw [projector_fixes]
  have hp : (projector e i).rangeRestrict (z : V) = z := by
    apply Subtype.ext
    exact projector_fixes e i z
  change projector e i ((T ((projector e i).rangeRestrict z) : CornerSpace e i) : V) = _
  rw [hp, projector_fixes]

/-- A diagonal corner of a full endomorphism algebra is itself the full
endomorphism algebra of the corresponding projection range. -/
def cornerEquiv (e : Matrix ι ι A ≃ₐ[F] Module.End F V) (i : ι) :
    A ≃ₐ[F] Module.End F (CornerSpace e i) :=
  AlgEquiv.ofBijective (cornerHom e i) ⟨cornerHom_injective e i, cornerHom_surjective e i⟩

end Corner

section MatrixCancellation

variable {u v : ℕ}

/-- The dimension of the image of one diagonal idempotent in a stable splitting. -/
def stableDegree (hu : 0 < u)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F) : ℕ :=
  Module.finrank F (CornerSpace (e.trans Matrix.toLinAlgEquiv') (⟨0, hu⟩ : Fin u))

/-- A scalar-matrix splitting of a positive-size matrix stabilization yields
an actual matrix splitting of the original algebra. -/
def matrixEquivOfStableEquiv (hu : 0 < u)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F) :
    A ≃ₐ[F] Matrix (Fin (stableDegree hu e)) (Fin (stableDegree hu e)) F :=
  (cornerEquiv (e.trans Matrix.toLinAlgEquiv') (⟨0, hu⟩ : Fin u)).trans
    (LinearMap.toMatrixAlgEquiv
      (Module.finBasis F (CornerSpace (e.trans Matrix.toLinAlgEquiv') (⟨0, hu⟩ : Fin u))))

theorem exists_matrixEquiv_of_stableEquiv (hu : 0 < u)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F) :
    ∃ d : ℕ, Nonempty (A ≃ₐ[F] Matrix (Fin d) (Fin d) F) :=
  ⟨stableDegree hu e, ⟨matrixEquivOfStableEquiv hu e⟩⟩

theorem stableDegree_square (hu : 0 < u)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F) :
    stableDegree hu e * stableDegree hu e = Module.finrank F A := by
  have h := (matrixEquivOfStableEquiv hu e).toLinearEquiv.finrank_eq
  simpa [Module.finrank_matrix] using h.symm

theorem stableDegree_size (hu : 0 < u)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F) :
    u * stableDegree hu e = v := by
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_matrix, Module.finrank_matrix, ← stableDegree_square hu e] at h
  apply Nat.pow_left_injective (n := 2) (by decide)
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h

theorem stableDegree_pos (hu : 0 < u) (hv : 0 < v)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F) :
    0 < stableDegree hu e := by
  have h := stableDegree_size hu e
  by_contra hn
  have hd : stableDegree hu e = 0 := by omega
  rw [hd, mul_zero] at h
  omega

theorem exists_pos_matrixEquiv_of_stableEquiv (hu : 0 < u) (hv : 0 < v)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (A ≃ₐ[F] Matrix (Fin d) (Fin d) F) :=
  ⟨stableDegree hu e, stableDegree_pos hu hv e, ⟨matrixEquivOfStableEquiv hu e⟩⟩

/-- In dimension nine the unstabilized matrix size must be exactly three. -/
def matrixThreeEquivOfStableEquiv (hu : 0 < u)
    (e : Matrix (Fin u) (Fin u) A ≃ₐ[F] Matrix (Fin v) (Fin v) F)
    (hdim : Module.finrank F A = 9) : A ≃ₐ[F] Matrix (Fin 3) (Fin 3) F := by
  have hsq : stableDegree hu e * stableDegree hu e = 9 := by
    rw [stableDegree_square, hdim]
  have hd : stableDegree hu e = 3 :=
    Nat.pow_left_injective (n := 2) (by decide) (by simpa [pow_two] using hsq)
  exact (matrixEquivOfStableEquiv hu e).trans
    (Matrix.reindexAlgEquiv F F (finCongr hd))

end MatrixCancellation

end

end Langlands.BrauerMatrixCancellation
