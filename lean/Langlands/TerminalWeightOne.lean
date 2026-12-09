import Langlands.AbsolutePacketConjugates
import Langlands.TamePacket
import Langlands.EisensteinResidueEigenweight
import Langlands.EisensteinThetaCoefficients
import Langlands.EisensteinThetaModularity

/-! A supported literal mark character on the calibrated terminating family
produces an actual weight-one cusp form. The modular function is the binary
Eisenstein theta sum of finite residue data bound to that *same* rational
radicand by cubic reciprocity; its first q-expansion coefficient is one. -/
noncomputable section
namespace Langlands.TerminalWeightOne
open BrauerPacketAssembly BrauerTameSteering EisensteinThetaSeries EisensteinThetaCoefficients
open EisensteinDiscriminantModule UpperHalfPlane

universe u
def labelAt {r : ℕ} (n : ℕ) (clocks : Fin r → ℕ) : Option (Fin r) → ℚ
  | none => firstRatio (Collatz.shortcutStep n)
  | some i => delayedRatio ((Collatz.shortcutStep^[clocks i]) n)

theorem datum_level_odd (a : ℤ) (ha : 0 < a) (h2 : ¬ (2:ℤ) ∣ a) :
    Odd (EisensteinResidueDatum.modulus a) := by
  unfold EisensteinResidueDatum.modulus
  rw [Int.natAbs_mul]
  apply Odd.mul (by decide)
  rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
  intro e
  apply h2
  have H : (2 : ℤ) ∣ (a.natAbs : ℤ) := by exact_mod_cast e
  simpa only [Int.natCast_natAbs,abs_of_pos ha] using H

/-- The class-field-theoretic binding and holomorphic cusp form are
witnesses, not premises. The level displayed here is sufficient, not minimal. -/
structure AttachedTheta (q : ℚ) where
  nonzero : q ≠ 0
  data : CubicResidueDatum q nonzero
  level : ℕ
  level_pos : 0 < level
  form : CuspForm (gamma1Real level) 1
  theta_eq : (form : ℍ → ℂ) = data.normalizedTheta
  first_coefficient : (qExpansion 1 (form : ℍ → ℂ)).coeff 1 = 1

theorem attached_of_good {q : ℚ} (h : GoodRepresentative q) : Nonempty (AttachedTheta q) := by
  classical
  obtain ⟨a,s,hpos,hs,h2,h3,h13,hq⟩ := h
  have hne : q ≠ 0 := by rw [hq]; exact mul_ne_zero (by exact_mod_cast hpos.ne') (pow_ne_zero _ hs)
  let C := EisensteinResidueDatum.datum q hne a h3 s hs hq
  obtain ⟨u, hu, he⟩ := EisensteinResidueEigenweight.datum_has_normOne_nontrivial
    q hne a h3 s hs hq h13
  have odd : Odd C.modulus := datum_level_odd a hpos h2
  let laws := EisensteinThetaModularity.thetaCuspLaws C odd u hu he
  refine ⟨{
    nonzero := hne
    data := C
    level := 12*largeModulus C.modulus
    level_pos := by
      have := C.modulus_pos
      simp only [largeModulus,smallModulus]
      positivity
    form := cuspFormOfLaws C _ laws
    theta_eq := rfl
    first_coefficient := normalizedTheta_first C
  }⟩

/-- All the objects belong to a single terminating path. This includes
both directions of the modes in the complete log profile and actual
weight-one cusp forms defined by the cubic characters of those same marks. -/
theorem complete_terminal_weight_one_packet (L : Type u) [Field L] [CharZero L]
    [Algebra SeamBaseField.F₀ L] [Algebra ℚ L] [FiniteDimensional ℚ L] (r : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n t : ℕ) (clocks : Fin r → ℕ) (_ : CompleteTerminalPacket L n t clocks ε),
      ∀ m : Option (Fin r), Nonempty (AttachedTheta (labelAt n clocks m)) := by
  obtain ⟨n,t,clocks,⟨P⟩,hfirst,hlater⟩ := TamePacket.exists_tame_complete_packet L r ε hε
  exact ⟨n,t,clocks,P, fun m => by
    cases m with
    | none => exact attached_of_good hfirst
    | some i => exact attached_of_good (hlater i)⟩

end Langlands.TerminalWeightOne
