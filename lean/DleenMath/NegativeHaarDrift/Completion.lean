import DleenMath.NegativeHaarDrift.GeneralExact
import Mathlib.RingTheory.PowerSeries.PiTopology

/-! # Fixed-divisor branches on the actual power-series completion -/
namespace DleenMath.NegativeHaarDrift.Completion
open scoped Classical PowerSeries.WithPiTopology
open PowerSeries
variable {k : Type*} [Field k]

noncomputable def head (b : ℕ) (f : PowerSeries k) : Fin b → k := fun i => coeff i f
noncomputable def tail (b : ℕ) (f : PowerSeries k) : PowerSeries k := mk fun n => coeff (n + b) f
noncomputable def low {b : ℕ} (r : Fin b → k) : PowerSeries k := ∑ i : Fin b, monomial i (r i)
noncomputable def join {b : ℕ} (r : Fin b → k) (g : PowerSeries k) : PowerSeries k := low r + X ^ b * g

@[simp] theorem coeff_tail (b n : ℕ) (f : PowerSeries k) : coeff n (tail b f) = coeff (n + b) f := by
  simp [tail]

theorem coeff_low {b : ℕ} (r : Fin b → k) (n : ℕ) :
    coeff n (low r) = if h : n < b then r ⟨n, h⟩ else 0 := by
  simp only [low, map_sum, coeff_monomial]
  by_cases hn : n < b
  · rw [dite_eq_left hn, Finset.sum_eq_single (⟨n, hn⟩ : Fin b)]
    · simp
    · intro i _ hi
      rw [ite_eq_right]
      intro he
      apply hi
      exact Fin.ext he.symm
    · intro hh
      exact (hh (Finset.mem_univ _)).elim
  · rw [dite_eq_right hn]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro he
    have := i.isLt
    omega

@[simp] theorem head_low {b : ℕ} (r : Fin b → k) : head b (low r) = r := by
  funext i
  simp [head, coeff_low, i.isLt]

@[simp] theorem tail_low {b : ℕ} (r : Fin b → k) : tail b (low r) = 0 := by
  ext n
  simp [coeff_low]

@[simp] theorem tail_X_pow (b : ℕ) (f : PowerSeries k) : tail b (X ^ b * f) = f := by
  ext n
  simp [coeff_X_pow_mul]

theorem tail_add (b : ℕ) (f g : PowerSeries k) : tail b (f + g) = tail b f + tail b g := by
  ext n
  simp

@[simp] theorem head_join {b : ℕ} (r : Fin b → k) (g : PowerSeries k) : head b (join r g) = r := by
  funext i
  simp [head, join, coeff_low, coeff_X_pow_mul', i.isLt, Nat.not_le.mpr i.isLt]

@[simp] theorem tail_join {b : ℕ} (r : Fin b → k) (g : PowerSeries k) : tail b (join r g) = g := by
  rw [join, tail_add, tail_low, tail_X_pow, zero_add]

theorem low_head (b : ℕ) (f : PowerSeries k) : low (head b f) = (f.trunc b : PowerSeries k) := by
  ext n
  simp only [coeff_low, Polynomial.coeff_coe, coeff_trunc, head]
  split_ifs <;> rfl

@[simp] theorem join_head_tail (b : ℕ) (f : PowerSeries k) : join (head b f) (tail b f) = f := by
  rw [join, low_head, add_comm]
  exact (eq_X_pow_mul_shift_add_trunc b f).symm

noncomputable def splitHom (b : ℕ) : PowerSeries k →+ (Fin b → k) × PowerSeries k where
  toFun f := (head b f, tail b f)
  map_zero' := by ext <;> simp [head]
  map_add' f g := by ext <;> simp [head, tail]

theorem split_surjective (b : ℕ) : Function.Surjective (splitHom (k := k) b) := by
  rintro ⟨r, g⟩
  exact ⟨join r g, by simp [splitHom]⟩

noncomputable def oneResidue (b : ℕ) : Fin b → k := head b 1
noncomputable def multiplier (b p : ℕ) (r : Fin b → k) : PowerSeries k :=
  if r = 0 ∨ r = oneResidue b then 1 + X ^ (b * p) else 1
noncomputable def U (b p : ℕ) (f : PowerSeries k) : PowerSeries k :=
  tail b (multiplier b p (head b f) * f)
noncomputable def branch (b p : ℕ) (r : Fin b → k) (g : PowerSeries k) : PowerSeries k :=
  multiplier b p r * g + tail b (multiplier b p r * low r)

/-- The exact affine branch in the completion coordinate. -/
theorem U_join (b p : ℕ) (r : Fin b → k) (g : PowerSeries k) : U b p (join r g) = branch b p r g := by
  rw [U, head_join, join, mul_add, tail_add]
  have he : multiplier b p r * (X ^ b * g) = X ^ b * (multiplier b p r * g) := by ring
  rw [he, tail_X_pow, branch, add_comm]

theorem U_split (b p : ℕ) (f : PowerSeries k) :
    U b p f = branch b p (head b f) (tail b f) := by
  conv_lhs => rw [← join_head_tail b f]
  rw [U_join]

theorem multiplier_isUnit {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (r : Fin b → k) :
    IsUnit (multiplier b p r) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  unfold multiplier
  split_ifs <;> simp [Nat.mul_ne_zero hb.ne' hp.ne']

theorem branch_bijective {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (r : Fin b → k) :
    Function.Bijective (branch b p r : PowerSeries k → PowerSeries k) := by
  obtain ⟨u, hu⟩ := multiplier_isUnit hb hp r
  constructor
  · intro f g he
    unfold branch at he
    have hh := add_right_cancel he
    rw [← hu] at hh
    exact mul_left_cancel₀ (Units.ne_zero u) hh
  · intro g
    refine ⟨↑u⁻¹ * (g - tail b (multiplier b p r * low r)), ?_⟩
    unfold branch
    rw [← hu, ← mul_assoc]
    simp

/-- Local expansion, in its exact algebraic valuation form: on one residue
class the output difference is the input difference divided by `X^b`,
then multiplied by a unit. -/
theorem branch_difference (b p : ℕ) (r : Fin b → k) (f g : PowerSeries k) :
    U b p (join r f) - U b p (join r g) = multiplier b p r * (f - g) := by
  rw [U_join, U_join, branch, branch]
  ring

section Topology
variable [TopologicalSpace k]

theorem continuous_of_coeff {A : Type*} [TopologicalSpace A] (f : A → PowerSeries k)
    (h : ∀ n, Continuous fun a => coeff n (f a)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro a
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
  intro n
  exact (h n).continuousAt

theorem continuous_head (b : ℕ) : Continuous (head (k := k) b) := by
  apply continuous_pi
  intro i
  exact PowerSeries.WithPiTopology.continuous_coeff k i

theorem continuous_tail (b : ℕ) : Continuous (tail (k := k) b) := by
  apply continuous_of_coeff
  intro n
  simpa only [coeff_tail] using PowerSeries.WithPiTopology.continuous_coeff k (n + b)

theorem continuous_split (b : ℕ) : Continuous (splitHom (k := k) b) :=
  (continuous_head b).prodMk (continuous_tail b)

instance powerSeriesCompact [CompactSpace k] : CompactSpace (PowerSeries k) := by
  have hc : Continuous (PowerSeries.mk : (ℕ → k) → PowerSeries k) := by
    apply continuous_of_coeff
    intro n
    simpa only [PowerSeries.coeff_mk] using (continuous_apply n : Continuous fun f : ℕ → k => f n)
  have hs : Function.Surjective (PowerSeries.mk : (ℕ → k) → PowerSeries k) := by
    intro f
    refine ⟨fun n => coeff n f, ?_⟩
    ext n
    simp
  exact ⟨by rw [← hs.range_eq]; exact isCompact_range hc⟩

variable [DiscreteTopology k]

theorem continuous_branch (b p : ℕ) (r : Fin b → k) : Continuous (branch b p r : PowerSeries k → PowerSeries k) := by
  unfold branch
  exact (continuous_const.mul continuous_id).add continuous_const

theorem continuous_U (b p : ℕ) : Continuous (U (k := k) b p) := by
  have hc : Continuous (fun z : (Fin b → k) × PowerSeries k => branch b p z.1 z.2) :=
    continuous_prod_of_discrete_left.mpr (continuous_branch b p)
  have he : U (k := k) b p = (fun z : (Fin b → k) × PowerSeries k => branch b p z.1 z.2) ∘ splitHom b := by
    funext f
    exact U_split b p f
  rw [he]
  exact hc.comp (continuous_split b)
end Topology

end DleenMath.NegativeHaarDrift.Completion
