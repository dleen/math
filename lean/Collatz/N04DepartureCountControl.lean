import Collatz.ShortcutPairReturnMoment
import Collatz.N04ExcursionUniformCost

/-!
# Positive-level comparison without a physical-time reward

A bounded positive-level subharmonic function with a boundary moment majorant
is bounded by the checked return-moment potential. An independent artificial
discount tends to zero; no expected departure count is assumed.
-/

namespace Collatz.N04DepartureCountControl

noncomputable section

open Filter Collatz.ShortcutPair Collatz.N04ExcursionUniformCost
open scoped Topology Classical

theorem positive_no_cost_majorant (u : State → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : ∀ q, u q ≤ 1)
    (hpos : ∀ q, 0 < q.level → u q ≤ Binary.avg advance u q)
    (hboundary : ∀ D : ℤ, u ⟨0, D⟩ ≤ A + B * Real.sqrt |(D : ℝ)|)
    (p : State) : u p ≤ A + B * ReturnMoment.returnMoment p := by
  have heps {ε : ℝ} (he0 : 0 < ε) (he1 : ε ≤ 1) :
      u p ≤ Return.returnBarrier ε p + A + B * ReturnMoment.returnMoment p := by
    let F (q : State) := Return.returnBarrier ε q + A + B * ReturnMoment.returnMoment q
    apply Binary.discounted_comparison advance ZeroLevel
      (by linarith : 0 ≤ 1 - ε) (by linarith : 1 - ε < 1)
      (u := u) (F := F) hu
      (fun q => by
        dsimp [F]
        have hr := Return.returnBarrier_nonneg he0.le q
        have hm := ReturnMoment.returnMoment_nonneg q
        positivity)
      (fun q hq => by
        cases q with
        | mk s D =>
          change s = 0 at hq
          subst s
          simpa only [F, Return.returnBarrier_zero (cost := ε) (p := ⟨0, D⟩) rfl,
            ReturnMoment.returnMoment_zero_level,
            zero_add] using hboundary D)
      (fun q hq => by
        have hp := hpos q (Nat.pos_of_ne_zero hq)
        have hm : Binary.avg advance u q ≤ 1 := by
          simpa only [Binary.avg_const] using Binary.avg_mono advance hu q
        nlinarith)
    intro q hq
    have hp : 0 < q.level := Nat.pos_of_ne_zero hq
    have hb := Return.returnBarrier_supersolution he0 he1 hp
    have hmoment := ReturnMoment.returnMoment_superharmonic hp
    have hm0 : 0 ≤ Binary.avg advance ReturnMoment.returnMoment q :=
      Binary.avg_nonneg advance ReturnMoment.returnMoment_nonneg q
    have ha : (1 - ε) * A ≤ A := by nlinarith
    have hmb : B * Binary.avg advance ReturnMoment.returnMoment q ≤
        B * ReturnMoment.returnMoment q := mul_le_mul_of_nonneg_left hmoment hB
    have hdiscount : (1 - ε) * (B * Binary.avg advance ReturnMoment.returnMoment q) ≤
        B * ReturnMoment.returnMoment q := by
      have hnonneg := mul_nonneg hB hm0
      nlinarith
    dsimp [F, Binary.avg] at hb hmoment hdiscount ⊢
    nlinarith
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    apply h.congr'
    exact Eventually.of_forall (fun n => by
      change 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) + 1)
      rw [Nat.cast_add, Nat.cast_one])
  have hlim : Tendsto (fun n : ℕ =>
      21 * (p.level : ℝ) * Real.sqrt (1 / ((n : ℝ) + 1)) +
        A + B * ReturnMoment.returnMoment p) atTop (𝓝 (A + B * ReturnMoment.returnMoment p)) := by
    simpa using ((hε.sqrt.const_mul (21 * (p.level : ℝ))).add_const A).add_const
      (B * ReturnMoment.returnMoment p)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  apply Eventually.of_forall
  intro n
  have hn0 : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h := (heps hn0 hn1).trans
    (add_le_add (add_le_add (Return.returnBarrier_le hn0 hn1 p) le_rfl) le_rfl)
  exact h

end
end Collatz.N04DepartureCountControl
