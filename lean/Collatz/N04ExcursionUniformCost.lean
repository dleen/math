import Collatz.ShortcutPairReturn
import Collatz.ShortcutPairDiscountTail

/-!
# Offset-uniform discounted and survival budgets for one excursion

The existing actual-kernel return barrier applies with killing at the first
ordinary level-zero arrival. Its bound depends on the starting level and
the discount, with no offset moment. This is the finite binary source budget
for one excursion, excluding later level-zero coasts.
-/

namespace Collatz.N04ExcursionUniformCost

noncomputable section

open Collatz.ShortcutPair
open scoped Classical

def ZeroLevel (p : State) : Prop := p.level = 0

theorem excursion_discount_le_barrier {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (N : ℕ) (p : State) :
    Binary.discountCost advance ZeroLevel β (fun _ => 1 - β) N p ≤
      Return.returnBarrier (1 - β) p := by
  have hc0 : 0 < 1 - β := by linarith
  have hc1 : 1 - β ≤ 1 := by linarith
  apply Binary.discounted_comparison advance ZeroLevel hβ0 hβ1
    (u := Binary.discountCost advance ZeroLevel β (fun _ => 1 - β) N)
    (F := Return.returnBarrier (1 - β))
    (fun q => (Binary.discountCost_nonneg_le_one advance ZeroLevel hβ0 hβ1.le N q).2)
    (fun q => Return.returnBarrier_nonneg hc0.le q)
    (fun q hq => by
      rw [Binary.discountCost_stop advance ZeroLevel β (fun _ => 1 - β) N hq]
      exact Return.returnBarrier_nonneg hc0.le q)
    (fun q hq => Binary.discountCost_subsolution advance ZeroLevel hβ0 hβ1.le N q hq)
  intro q hq
  have hp : 0 < q.level := Nat.pos_of_ne_zero hq
  have h := Return.returnBarrier_supersolution hc0 hc1 hp
  have he : 1 - (1 - β) = β := by ring
  simpa only [he, Binary.avg, mul_div_assoc] using h

/-- Finite discounted positive-level clock, uniform over every signed offset. -/
theorem excursion_discount_le_sqrt {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (N : ℕ) (p : State) :
    Binary.discountCost advance ZeroLevel β (fun _ => 1 - β) N p ≤
      21 * (p.level : ℝ) * Real.sqrt (1 - β) :=
  (excursion_discount_le_barrier hβ0 hβ1 N p).trans
    (Return.returnBarrier_le (by linarith) (by linarith) p)

/-- The actual finite killed excursion survival has an offset-free square-root
bound. No holding typicality, global departure moment, or N04 tail is used. -/
theorem excursion_survival_uniform (n : ℕ) (hn : 0 < n) (D : ℤ) :
    Binary.survival advance ZeroLevel n ⟨1, D⟩ ≤
      84 * Real.sqrt (1 / (2 * (n : ℝ))) := by
  have hβ0 := Binary.tailDiscount_nonneg hn
  have hβ1 := Binary.tailDiscount_lt_one hn
  have hb := excursion_discount_le_sqrt hβ0 hβ1 n (⟨1, D⟩ : State)
  have hs := Binary.survival_le_four_discountCost advance ZeroLevel hn (⟨1, D⟩ : State)
  have he : 1 - Binary.tailDiscount n = 1 / (2 * (n : ℝ)) := by
    unfold Binary.tailDiscount
    ring
  rw [he] at hb hs
  simp only [Nat.cast_one, mul_one] at hb
  linarith

end
end Collatz.N04ExcursionUniformCost
