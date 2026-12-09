import DleenCollatz.PrescribedContinuations.EightGapCertificateData

/-! # Paper 25: the eight-gap certificate on all positive lifts -/

namespace Collatz.PrescribedContinuations

/-- The certified eight-gap encoder works on every positive integer lift,
not only on canonical residues. -/
theorem eight_gap_encoder (y : ℕ) (hy : 0 < y) (hu : y % 3 ≠ 0) :
    ∃ gs : List ℕ, gs.length = 8 ∧ gs.sum ≤ 21 ∧ PositiveUnitChain gs y := by
  let y₀ := y % 19683
  have h₀ : y₀ % 3 ≠ 0 := by simpa [y₀, Nat.mod_mod_of_dvd y (by norm_num : 3 ∣ 19683)] using hu
  obtain ⟨gs,hlen,hcost,hpos,z,hchain,hz⟩ :=
    eight_gap_residue_cover y₀ (Nat.mod_lt _ (by decide)) h₀
  have hlift := inverse_chain_lift hchain ((y/19683 : ℕ) : ℤ)
  have hy_eq : (y₀ : ℤ)+3^(gs.length+1)*(y/19683 : ℕ) = y := by
    rw [hlen]
    dsimp [y₀]
    exact_mod_cast (Nat.mod_add_div y 19683)
  rw [hy_eq] at hlift
  refine ⟨gs,hlen,hcost,inverse_chain_positive_units hpos (by exact_mod_cast hy) ?_ hlift⟩
  rw [mul_assoc]
  omega

end Collatz.PrescribedContinuations
