import DleenCollatz.WholeDescentBenford.Fourier

/-! # Paper 23: literal joint discrepancy and source-transfer corollaries -/

namespace Collatz.WholeDescentBenford

open Finset Filter
open scoped Topology Classical

theorem jointMass_bounds (B : ℝ) (j n : ℕ) (u : Fin j → Bool) (a b : ℝ) :
    0 ≤ jointMass B j n u a b ∧ jointMass B j n u a b ≤ 1 := by
  constructor
  · unfold jointMass; positivity
  · apply le_trans _ (wordMass_bounds j n u).2
    unfold jointMass wordMass
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro k hk
    split_ifs <;> norm_num

theorem fairMass_bounds (j : ℕ) : 0 ≤ fairMass j ∧ fairMass j ≤ 1 := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  constructor
  · unfold fairMass; positivity
  · unfold fairMass
    exact (div_le_one₀ (by positivity)).mpr hp

def jointErrors (B : ℝ) (j n : ℕ) : Set ℝ :=
  {d | ∃ (u : Fin j → Bool) (a b : ℝ), UnitInterval a b ∧
    d = |jointMass B j n u a b - fairMass j * (b - a)|}

theorem jointErrors_nonempty (B : ℝ) (j n : ℕ) : (jointErrors B j n).Nonempty :=
  ⟨_, (fun _ => false), 0, 1, by norm_num [UnitInterval], rfl⟩

theorem jointErrors_le_one (B : ℝ) (j n : ℕ) : ∀ d ∈ jointErrors B j n, d ≤ 1 := by
  rintro d ⟨u, a, b, hab, rfl⟩
  have hm := jointMass_bounds B j n u a b
  have hf := fairMass_bounds j
  obtain ⟨ha, hab, hb⟩ := hab
  have htarget : 0 ≤ fairMass j * (b - a) ∧ fairMass j * (b - a) ≤ 1 := by
    constructor
    · exact mul_nonneg hf.1 (sub_nonneg.mpr hab)
    · nlinarith
  rw [abs_le]
  constructor <;> linarith

theorem jointErrors_bounded (B : ℝ) (j n : ℕ) : BddAbove (jointErrors B j n) :=
  ⟨1, jointErrors_le_one B j n⟩

/-- Literal finite-word maximum / interval supremum from Theorem `thm:joint`. -/
noncomputable def jointDiscrepancy (B : ℝ) (j n : ℕ) : ℝ := sSup (jointErrors B j n)

theorem jointDiscrepancy_nonneg (B : ℝ) (j n : ℕ) : 0 ≤ jointDiscrepancy B j n := by
  obtain ⟨d, hd⟩ := jointErrors_nonempty B j n
  have hnonneg : 0 ≤ d := by obtain ⟨u, a, b, hab, rfl⟩ := hd; positivity
  exact hnonneg.trans (le_csSup (jointErrors_bounded B j n) hd)

theorem jointDiscrepancy_le_one (B : ℝ) (j n : ℕ) : jointDiscrepancy B j n ≤ 1 := by
  apply csSup_le (jointErrors_nonempty B j n)
  exact jointErrors_le_one B j n

theorem jointDiscrepancy_bad_iff (B ε : ℝ) (j n : ℕ) :
    ε < |jointDiscrepancy B j n| ↔
      ∃ (u : Fin j → Bool) (a b : ℝ), UnitInterval a b ∧
        ε < |jointMass B j n u a b - fairMass j * (b - a)| := by
  rw [abs_of_nonneg (jointDiscrepancy_nonneg B j n)]
  change ε < sSup (jointErrors B j n) ↔ _
  rw [lt_csSup_iff (jointErrors_bounded B j n) (jointErrors_nonempty B j n)]
  constructor
  · rintro ⟨d, ⟨u, a, b, hab, rfl⟩, hd⟩
    exact ⟨u, a, b, hab, hd⟩
  · rintro ⟨u, a, b, hab, hd⟩
    exact ⟨_, ⟨u, a, b, hab, rfl⟩, hd⟩

theorem jointLaw_iff_discrepancy (B : ℝ) (j : ℕ) :
    JointLaw B j ↔ ConvergesInDensity (jointDiscrepancy B j) 0 := by
  simp only [JointLaw, ConvergesInDensity, Vanishes, sub_zero, jointDiscrepancy_bad_iff]

/-- Full interval-uniform joint law on every positive-density restriction. -/
theorem JointLaw.relative {B : ℝ} {j : ℕ} (h : JointLaw B j)
    {A : Set ℕ} {d : ℝ} (hA : Terras.HasNatDensity A d) (hd : 0 < d) :
    Vanishes (restrictedNaturalSource A) (fun _ n => jointDiscrepancy B j n) := by
  simpa only [sub_zero] using relative_density_transfer
    ((jointLaw_iff_discrepancy B j).mp h) hA hd

/-- Prime / semiprime / squarefree-semiprime version, with sieve and
observable-stability inputs explicitly required. -/
theorem JointLaw.thin {B : ℝ} {j : ℕ} (h : JointLaw B j)
    (kind : ThinKind) (hin : ThinDistributionInput kind)
    (hstable : Vanishes hin.coupling (fun X n =>
      jointDiscrepancy B j (hin.original X n) - jointDiscrepancy B j (hin.translated X n))) :
    Vanishes (thinSource kind) (fun _ n => jointDiscrepancy B j n) :=
  thin_source_transfer kind hin ((jointLaw_iff_discrepancy B j).mp h) hstable

end Collatz.WholeDescentBenford
