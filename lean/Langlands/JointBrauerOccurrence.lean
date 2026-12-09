import Langlands.TerminalHecke
import Langlands.SeamBrauerTheorem
import Langlands.FullHaarPacket

/-! The joint-occurrence theorem at the stated automorphic scope. The
two assertions concern the same globally labelled mark ratios, with the
second read at a later seam in the arbitrary-rank assertion. -/
noncomputable section
namespace Langlands.JointBrauerOccurrence
open scoped IntermediateField
open RadicalField BrauerSpectrumSupport BrauerPacketAssembly
open EisensteinThetaSeries TerminalWeightOne

/-- The rational radicands used in the cusp-form statement are exactly
the ratios in the terminal Fourier labels (including their constants). -/
theorem label_eq_profile_ratio {r : ℕ} (n : ℕ) (clocks : Fin r → ℕ)
    (hlate : ∀ i, 1 < clocks i) (m : Option (Fin r)) :
    labelAt n clocks m =
      markCube (orbitMiddle n (modeSite clocks m)) 0 /
        markCube (orbitMiddle n (modeSite clocks m)) (modeRight m) := by
  cases m with
  | none => rfl
  | some i =>
    have e : clocks i - 1 + 1 = clocks i := by have := hlate i; omega
    simp only [labelAt, BrauerTameSteering.delayedRatio, orbitMiddle, modeSite, modeRight,e]

/-- Requested full statement. Same-site vanishing, independent classes,
a complete first-hit trajectory, the full Haar Fourier coefficients, all
absolute conjugates, and normalized weight-one cusp eigenforms with actual
finite-field root-count traces at every good prime are proved together.
There are no prime, trajectory, modularity, or coefficient-limit premises. -/
theorem joint_occurrence (L : Type u) [Field L] [CharZero L] [Algebra SeamBaseField.F₀ L]
    [Algebra ℚ L] [FiniteDimensional ℚ L] (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∀ x : ℕ, SeamBrauerTheorem.markPair L x x = 0) ∧
    ∃ (n t : ℕ) (clocks : Fin r → ℕ),
      FirstHitOne n t ∧ 0<n ∧ StrictMono clocks ∧
      (∀ i, 1 < clocks i) ∧ (∀ m : Option (Fin r), modeSite clocks m ∈ terminalSites n t) ∧
      LinearIndependent (ZMod 3) (fun i =>
        SeamBrauerTheorem.markPair L (Collatz.shortcutStep n) ((Collatz.shortcutStep^[clocks i]) n)) ∧
      (∀ f : ℚ⟮terminalProduct n t⟯ →ₐ[ℚ] ℂ,
        ‖f (IntermediateField.AdjoinSimple.gen ℚ (terminalProduct n t)) - 1‖ < ε) ∧
      ∀ m : Option (Fin r),
        FullHaarPacket.coefficient n t (modeSite clocks m) 0 (modeRight m) ≠ 0 ∧
        FullHaarPacket.coefficient n t (modeSite clocks m) (modeRight m) 0 ≠ 0 ∧
        ∃ hq : labelAt n clocks m ≠ 0,
          ActualWeightOneModularity (labelAt n clocks m) hq := by
  obtain ⟨n,t,c,P,hforms⟩ := TerminalHecke.terminal_hecke_packet L r ε hε
  refine ⟨SeamBrauerTheorem.same_site_marks_vanish L,n,t,c,P.first_hit,P.source_pos,P.clocks_ordered,
    P.clocks_late,P.selected_sites,P.brauer_independent,AbsolutePacketConjugates.packet_absolute P,?_⟩
  intro m
  exact ⟨(FullHaarPacket.selected_nonzero P m).1,(FullHaarPacket.selected_nonzero P m).2,hforms m⟩

end Langlands.JointBrauerOccurrence
