import Mathlib

/-!
# Analytic normalization and the two-parameter tail squeeze

The reflection/central-binomial limit is an explicit upstream premise here.
This module proves its change of physical scale and the limiting squeeze;
neither a finite-walk estimate nor an interface is called the actual N04 result.
-/

namespace Collatz.N04WalkTail

open Filter
open scoped Topology

/-- Exact cancellation used when a square-root tail is rescaled. -/
theorem sqrt_scale_cancel {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    Real.sqrt a * Real.sqrt (t / a) = Real.sqrt t := by
  rw [Real.sqrt_div ht]
  have hne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
  field_simp

/-- An arbitrary positive change of deadline preserves the exact coefficient. -/
theorem scaled_tail_limit (p : ℝ → ℝ) (c : ℝ)
    (hp : Tendsto (fun t => Real.sqrt t * p t) atTop (𝓝 c))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.sqrt t * p (t / a)) atTop
      (𝓝 (Real.sqrt a * c)) := by
  have htime : Tendsto (fun t : ℝ => t / a) atTop atTop :=
    (tendsto_div_const_atTop_of_pos ha).2 tendsto_id
  have h := (hp.comp htime).const_mul (Real.sqrt a)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp
  rw [← mul_assoc, sqrt_scale_cancel ha ht]

/-- The walk coefficient and physical mean two give exactly `2 / sqrt π`. -/
theorem mean_two_coefficient :
    Real.sqrt 2 * Real.sqrt (2 / Real.pi) = 2 / Real.sqrt Real.pi := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    Real.sqrt 2 * (Real.sqrt 2 / Real.sqrt Real.pi) =
        (Real.sqrt 2) ^ 2 / Real.sqrt Real.pi := by ring
    _ = 2 / Real.sqrt Real.pi := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- First take the time limit at each fixed pair of parameters, then send
the parameters to their endpoints. This makes the order of limits explicit. -/
theorem tendsto_of_parameter_squeezes
    {ι : Type*} {l : Filter ι} [NeBot l]
    (f : ι → ℝ) (lower upper : ℕ → ι → ℝ) (a b : ℕ → ℝ) (c : ℝ)
    (hlower : ∀ m, Tendsto (lower m) l (𝓝 (a m)))
    (hupper : ∀ m, Tendsto (upper m) l (𝓝 (b m)))
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c))
    (hlo : ∀ m, ∀ᶠ t in l, lower m t ≤ f t)
    (hup : ∀ m, ∀ᶠ t in l, f t ≤ upper m t) :
    Tendsto f l (𝓝 c) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨m, hm⟩ := ((tendsto_order.1 ha).1 x hx).exists
    filter_upwards [(tendsto_order.1 (hlower m)).1 x hm, hlo m] with t ht hbound
    exact ht.trans_le hbound
  · intro x hx
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hb).2 x hx).exists
    filter_upwards [(tendsto_order.1 (hupper m)).2 x hm, hup m] with t ht hbound
    exact hbound.trans_lt ht

end Collatz.N04WalkTail
