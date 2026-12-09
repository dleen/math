import Collatz.N04FinitePrecision
import Collatz.ShortcutPairValuation

/-!
# Finite-residue holding potentials

The existing integer holding potential depends only on residues modulo `2^e`.
This gives a continuous bounded potential on Z2 for the compact holding bridge.
The actual one-step and expected holding estimates are subsequent consumers.
-/

namespace Collatz.N04CompactHolding

noncomputable section

open Collatz.ShortcutPair Collatz.ShortcutPair.Valuation Collatz.N04RawCompact

theorem dvd_iff_of_dvd_sub {a x y : ℤ} (h : a ∣ x - y) : a ∣ x ↔ a ∣ y := by
  constructor
  · intro hx
    have hy := dvd_sub hx h
    have heq : x - (x - y) = y := by ring
    simpa only [heq] using hy
  · intro hy
    have hx := dvd_add hy h
    have heq : y + (x - y) = x := by ring
    simpa only [heq] using hx

/-- Truncated integer valuation is constant on the literal residue cells. -/
theorem holdingBound_congr_of_pow_dvd_sub (e : ℕ) (x y : ℤ)
    (hcongr : (2 : ℤ) ^ e ∣ x - y) : holdingBound e x = holdingBound e y := by
  have hdiv := dvd_iff_of_dvd_sub hcongr
  by_cases hx : (2 : ℤ) ^ e ∣ x
  · rw [holdingBound_of_high ((pow_dvd_iff e x).mp hx),
      holdingBound_of_high ((pow_dvd_iff e y).mp (hdiv.mp hx))]
  · have hn : x ≠ 0 := by
      intro hz
      exact hx (by simp [hz])
    have hlow : v x < e := by
      have h := (pow_dvd_iff e x).not.mp hx
      omega
    have hδ : (2 : ℤ) ^ (v x + 1) ∣ x - y :=
      (pow_dvd_pow (2 : ℤ) (by omega : v x + 1 ≤ e)).trans hcongr
    have hδ₀ : (2 : ℤ) ^ v x ∣ x - y :=
      (pow_dvd_pow (2 : ℤ) (by omega : v x ≤ e)).trans hcongr
    have hy : (2 : ℤ) ^ v x ∣ y :=
      (dvd_iff_of_dvd_sub hδ₀).mp (pow_v_dvd x)
    have hny : ¬(2 : ℤ) ^ (v x + 1) ∣ y := by
      intro h
      exact pow_succ_v_not_dvd hn ((dvd_iff_of_dvd_sub hδ).mpr h)
    have hval : v y = v x := v_eq_of_dvd_not_dvd hy hny
    have hne : y ≠ 0 := by
      intro hz
      exact hny (by simp [hz])
    rw [holdingBound_of_low hn hlow,
      holdingBound_of_low hne (by rw [hval]; exact hlow), hval]

/-- A literal finite-residue extension; zero residues receive the high cap. -/
def compactHolding (e : ℕ) (D : Z2) : ℕ :=
  holdingBound e ((dyadicResidue e D).val : ℤ)

theorem compactHolding_le (e : ℕ) (D : Z2) : compactHolding e D ≤ e + 2 :=
  holdingBound_le e _

theorem compactHolding_pos {e : ℕ} (he : 0 < e) (D : Z2) :
    1 ≤ compactHolding e D := holdingBound_pos he _

theorem compactHolding_precision (e : ℕ) {D E : Z2}
    (h : dyadicResidue e D = dyadicResidue e E) :
    compactHolding e D = compactHolding e E := by
  simp only [compactHolding, h]

theorem continuous_compactHolding (e : ℕ) : Continuous (compactHolding e) :=
  (continuous_of_discreteTopology : Continuous
    (fun d : ZMod (2 ^ e) => holdingBound e (d.val : ℤ))).comp (continuous_toZModPow e)

/-- The compact finite-residue potential agrees with the existing integer one. -/
theorem compactHolding_intCast (e : ℕ) (x : ℤ) :
    compactHolding e (x : Z2) = holdingBound e x := by
  let y : ℤ := ((dyadicResidue e (x : Z2)).val : ℤ)
  have hmod : (y : ZMod (2 ^ e)) = (x : ZMod (2 ^ e)) := by
    dsimp [y]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, map_intCast]
  have hd : (2 : ℤ) ^ e ∣ x - y := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub y x (2 ^ e)).mp hmod
  exact (holdingBound_congr_of_pow_dvd_sub e x y hd).symm

/-- Exact integer halving is respected by its two-adic embedding. -/
theorem halfP_intCast_of_even {x : ℤ} (hx : Even x) :
    halfP (x : Z2) = ((x / 2 : ℤ) : Z2) := by
  have hi : (2 : ℤ) ∣ x := even_iff_two_dvd.mp hx
  have hp : (2 : Z2) ∣ (x : Z2) := by
    rcases hi with ⟨k, hk⟩
    refine ⟨(k : Z2), ?_⟩
    exact_mod_cast hk
  have hhalf : (2 : ℤ) * (x / 2) = x := by
    rcases hx with ⟨k, hk⟩
    omega
  have hc : (2 : Z2) * ((x / 2 : ℤ) : Z2) = (x : Z2) := by
    exact_mod_cast hhalf
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [two_mul_halfP hp, hc]

end
end Collatz.N04CompactHolding
