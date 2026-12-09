import DleenMath.LatticeSkewness.PrefixBridge
import DleenMath.LatticeSkewness.PolynomialFilter

/-!
# From an invertible cyclic bit matrix to affine independence
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- Removing one cyclic shift and adjoining the constant preserves independence. -/
theorem cyclicAffineIndependent_of_kernel {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (b : ZMod n → Bool) (hS : (∑ j, bit (b j)) ≠ 0)
    (hk : ∀ a : ZMod n → ℝ, (∀ u, ∑ j, bit (b (u + j)) * a j = 0) → a = 0) :
    CyclicAffineIndependent n b := by
  classical
  intro c a ha
  let S := ∑ j, bit (b j)
  let A : ZMod n → ℝ := fun j => if h : j.val < n - 1 then a ⟨j.val, h⟩ else 0
  have hA (u : ZMod n) : (∑ j, bit (b (u + j)) * A j) =
      ∑ i, a i * bit (b (u + i.val)) := by
    have heq : (∑ j, bit (b (u + j)) * A j) =
        ∑ i : Fin n, bit (b (u + i.val)) * A (i.val : ZMod n) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv n).toEquiv
      intro i
      rw [show (ZMod.finEquiv n).toEquiv i = (i.val : ZMod n) from finEquiv_natCast n i]
    rw [heq]
    have he : (∑ i : Fin n, bit (b (u + i.val)) * A (i.val : ZMod n)) =
        (∑ i : Fin (n - 1), bit (b (u + i.val)) * a i) := by
      cases n with
      | zero => omega
      | succ k =>
        rw [Fin.sum_univ_castSucc]
        simp [A, ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hd : (fun j => A j + c / S) = 0 := by
    apply hk
    intro u
    rw [show (∑ j, bit (b (u + j)) * (A j + c / S)) =
        (∑ j, bit (b (u + j)) * A j) + (∑ j, bit (b (u + j))) * (c / S) from by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]]
    rw [hA, cyclic_sum_shift (fun j => bit (b j)) u]
    have hcancel : S * (c / S) = c := by dsimp [S]; field_simp
    change (∑ i, a i * bit (b (u + i.val))) + S * (c / S) = 0
    rw [hcancel, add_comm]
    exact ha u
  have hlast : ((n - 1 : ℕ) : ZMod n).val = n - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hcz := congrFun hd ((n - 1 : ℕ) : ZMod n)
  have hc : c = 0 := by
    have hdiv : c / S = 0 := by simpa [A, hlast] using hcz
    exact (div_eq_zero_iff.mp hdiv).resolve_right hS
  refine ⟨hc, ?_⟩
  funext i
  have hz := congrFun hd (i.val : ZMod n)
  simpa [A, ZMod.val_natCast, Nat.mod_eq_of_lt (show i.val < n by omega), i.isLt, hc] using hz

end

end DleenMath.LatticeSkewness
