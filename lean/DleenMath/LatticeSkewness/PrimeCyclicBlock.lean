import DleenMath.LatticeSkewness.PrimeBitSpectrum
import DleenMath.LatticeSkewness.PolynomialFilter

/-!
# The nonsingular clean binary Hankel block of Section 5
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

theorem primePairBit_hankel_kernel_rat (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (c : ZMod 4 × ZMod p → ℚ)
    (hc : ∀ u, ∑ v, (primePairBit p (u + v) : ℚ) * c v = 0) : c = 0 := by
  have hcℂ (u : ZMod 4 × ZMod p) :
      ∑ v, (primePairBit p (u + v) : ℂ) * (c v : ℂ) = 0 := by exact_mod_cast hc u
  have hz := primePairBit_hankel_kernel_eq_zero p hp (fun v => (c v : ℂ)) hcℂ
  funext v
  have h := congrFun hz v
  change c v = 0
  change (c v : ℂ) = 0 at h
  exact_mod_cast h

def primePairCyclicMatrix (p : ℕ) [Fact p.Prime] :
    Matrix (ZMod 4 × ZMod p) (ZMod 4 × ZMod p) ℚ :=
  fun u v => (primePairBit p (u + v) : ℚ)

theorem primePairCyclicMatrix_det_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (primePairCyclicMatrix p).det ≠ 0 := by
  have hk : (primePairCyclicMatrix p).mulVecLin.ker = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro c hc
    apply primePairBit_hankel_kernel_rat p hp c
    intro u
    exact congrFun hc u
  have hu : IsUnit (primePairCyclicMatrix p) :=
    Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hk)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

def primeNaturalEquiv (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Fin (4 * p) ≃ ZMod 4 × ZMod p :=
  (ZMod.finEquiv (4 * p)).toEquiv.trans
    (fourClassCRT ((Fact.out : p.Prime).odd_of_ne_two hp)).toEquiv

theorem primeNaturalEquiv_apply (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (i : Fin (4 * p)) :
    primeNaturalEquiv p hp i = ((i.val : ZMod 4), (i.val : ZMod p)) := by
  simp only [primeNaturalEquiv, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
  rw [finEquiv_natCast]
  exact map_natCast _ _

def primeCyclicBit (p : ℕ) [Fact p.Prime] (j : ℕ) : ℤ :=
  primePairBit p ((j : ZMod 4), (j : ZMod p))

/-- The clean columns `1,...,4p` of the periodic binary Hankel reference. -/
def primeCleanBlock (p : ℕ) [Fact p.Prime] : Matrix (Fin (4 * p)) (Fin (4 * p)) ℚ :=
  fun i j => (primeCyclicBit p (i.val + j.val + 1) : ℚ)

theorem primeCleanBlock_det_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (primeCleanBlock p).det ≠ 0 := by
  let e := primeNaturalEquiv p hp
  let e' := e.trans (Equiv.addRight (1 : ZMod 4 × ZMod p))
  have heq : primeCleanBlock p = (primePairCyclicMatrix p).submatrix e e' := by
    ext i j
    change (primeCyclicBit p (i.val + j.val + 1) : ℚ) =
      (primePairBit p (e i + (e j + 1)) : ℚ)
    rw [show e i = ((i.val : ZMod 4), (i.val : ZMod p)) from primeNaturalEquiv_apply p hp i,
      show e j = ((j.val : ZMod 4), (j.val : ZMod p)) from primeNaturalEquiv_apply p hp j]
    unfold primeCyclicBit
    congr 2
    ext <;> simp [add_assoc]
  intro hz
  have hnon := abs_ne_zero.mpr (primePairCyclicMatrix_det_ne_zero p hp)
  apply hnon
  rw [← Matrix.abs_det_submatrix_equiv_equiv e e' (primePairCyclicMatrix p), ← heq, hz, abs_zero]

end

end DleenMath.LatticeSkewness
