import Collatz.N04RawCompact
import Mathlib

/-!
# Injectivity of the literal continuous N04 exponent

An element in the kernel of the continuous exponent brings its entire
two-adic scalar ideal into that kernel: first use integer scalar multiples,
then density. A nonzero two-adic integer is a unit times a power of two.
That would put a nonzero ordinary power of two in the kernel, contradicting
the ordinary characteristic-zero value of the exponent.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set Filter Topology

theorem threePow_scalar_eq_one {s : Z2} (hs : threePow s = 1) (a : Z2) :
    threePow (a * s) = 1 := by
  have hc : Continuous (fun x : Z2 => threePow (x * s)) :=
    continuous_threePow.comp (continuous_id.mul continuous_const)
  have hconst : Continuous (fun _ : Z2 => (1 : Z2)) := continuous_const
  have heq := PadicInt.denseRange_natCast.equalizer hc hconst (funext fun n => by
    change threePow ((n : Z2) * s) = 1
    have hn := threeChar.map_nsmul_eq_pow n s
    change threePow (n • s) = threePow s ^ n at hn
    simpa only [nsmul_eq_mul, hs, one_pow] using hn)
  exact congrFun heq a

/-- The continuous exponent has no nonzero two-adic period. -/
theorem threePow_eq_one_iff (s : Z2) : threePow s = 1 ↔ s = 0 := by
  constructor
  · intro hpow
    by_contra hs
    let u : Z2ˣ := PadicInt.unitCoeff hs
    have hspec : s = (u : Z2) * (2 : Z2) ^ s.valuation :=
      PadicInt.unitCoeff_spec hs
    have heq : (↑u⁻¹ : Z2) * s = (2 : Z2) ^ s.valuation := by
      calc
        (↑u⁻¹ : Z2) * s = (↑u⁻¹ : Z2) * ((u : Z2) * (2 : Z2) ^ s.valuation) :=
          congrArg (fun x : Z2 => (↑u⁻¹ : Z2) * x) hspec
        _ = (2 : Z2) ^ s.valuation := by simp [← mul_assoc]
    have hp := threePow_scalar_eq_one hpow (↑u⁻¹ : Z2)
    rw [heq] at hp
    have hcast : threePow (((2 ^ s.valuation : ℕ) : Z2)) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hp
    rw [threePow_natCast] at hcast
    have hnat : (3 : ℕ) ^ (2 ^ s.valuation) = 1 := by exact_mod_cast hcast
    have hgt : 1 < (3 : ℕ) ^ (2 ^ s.valuation) := by
      exact one_lt_pow₀ (by norm_num) (by positivity)
    omega
  · intro hs
    rw [hs, threePow_zero]

theorem threePow_injective : Function.Injective threePow := by
  intro s t hst
  have hkernel : threePow (s - t) = 1 := by
    rw [sub_eq_add_neg, threePow_add, hst, threePow_mul_neg]
  exact sub_eq_zero.mp ((threePow_eq_one_iff (s - t)).mp hkernel)

end
end Collatz.N04RawCompact
