import DleenCollatz.PrescribedContinuations.SeventeenFortiethsData

/-!
# Paper 25's seventeen-fortieths endpoint certificate

The strict arc margins give the endpoint enclosure on 2,194 classes of
`m + 1` modulo 4,374. The same classes work for both signs and both
ensembles. This formalizes the endpoint conclusion of
`three:eight-table` and `three:certified-endpoints` using depths 7 and 8.
-/

namespace Collatz.PrescribedContinuations

open Filter Finset Topology
open SeventeenFortiethsData (passes passes_sound)

/-- The residue classes with certified strict margins, within one full period. -/
def firstParitySeventeenFortiethsClasses : Finset ℕ :=
  (range 4374).filter fun e => passes e = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem firstParitySeventeenFortiethsClasses_card :
    firstParitySeventeenFortiethsClasses.card = 2194 := by
  decide +kernel

private theorem eventually_endpoints (X : ℕ → ℝ)
    (h₀ : ∀ m, 0 ≤ X m) (h₁ : ∀ m, X m ≤ 1)
    (hArc : ∀ J e (f : Filter ℕ) [NeBot f], f ≤ atTop →
      (∀ᶠ m in f, (m+1) % headPeriod J = e % headPeriod J) →
        headArcLimit J e (2/3) ≤ liminf X f ∧ liminf X f ≤ limsup X f ∧
          limsup X f ≤ 1-headArcLimit J e (2/3)) :
    ∀ᶠ m in atTop, (m+1) % 4374 ∈ firstParitySeventeenFortiethsClasses →
      (17/40 : ℝ) ≤ X m ∧ X m ≤ 23/40 := by
  have hEach : ∀ᶠ m in atTop, ∀ e ∈ firstParitySeventeenFortiethsClasses, (m+1) % 4374 = e →
      (17/40 : ℝ) ≤ X m ∧ X m ≤ 23/40 := by
    rw [eventually_all_finset]
    intro e he
    obtain ⟨J, hJ, hmargin⟩ := passes_sound (mem_filter.mp he).2
    let S : Set ℕ := {m | (m+1) % 4374 = e}
    let f := atTop ⊓ 𝓟 S
    apply (eventually_inf_principal (f := atTop) (s := S)).mp
    change ∀ᶠ m in f, (17/40 : ℝ) ≤ X m ∧ X m ≤ 23/40
    by_cases hn : NeBot f
    · have : NeBot f := hn
      have hd : headPeriod J ∣ 4374 := by
        change 2 * 3^(J-1) ∣ 2 * 3^7
        exact Nat.mul_dvd_mul_left _ (pow_dvd_pow (3 : ℕ) (by omega))
      have hclass : ∀ᶠ m in f, m ∈ S :=
        (show f ≤ 𝓟 S from inf_le_right) (mem_principal_self S)
      have hmod : ∀ᶠ m in f, (m+1) % headPeriod J = e % headPeriod J := by
        filter_upwards [hclass] with m hm
        change (m+1) % 4374 = e at hm
        simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (· % headPeriod J) hm
      have h := hArc J e f inf_le_left hmod
      have hlo := eventually_lt_of_lt_liminf (hmargin.trans_le h.1)
        ⟨0, eventually_map.mpr (Eventually.of_forall h₀)⟩
      have hhi := eventually_lt_of_limsup_lt
        (h.2.2.trans_lt (show 1-headArcLimit J e (2/3) < 23/40 by linarith))
        ⟨1, eventually_map.mpr (Eventually.of_forall h₁)⟩
      exact (hlo.and hhi).mono fun _ hw => ⟨hw.1.le, hw.2.le⟩
    · simp [not_neBot.mp hn]
  filter_upwards [hEach] with m hm he
  exact hm _ he rfl

/-- The certified classes work eventually along any exact-weight sequence
of asymptotic density (2/3), for either sign. -/
theorem firstParity_seventeen_fortieths_exact {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {k : ℕ → ℕ} (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 (2/3))) :
    ∀ᶠ m in atTop, (m+1) % 4374 ∈ firstParitySeventeenFortiethsClasses →
      (17/40 : ℝ) ≤ exactParityMass σ hσ true m (k m) ∧
      exactParityMass σ hσ true m (k m) ≤ 23/40 :=
  eventually_endpoints _ (fun m => exactParityMass_nonneg σ hσ true m (k m))
    (fun m => exactParityMass_le_one σ hσ true m (k m)) (fun J e _ _ hf he =>
      exact_headArc_limiting_enclosure hs hσ (by norm_num) (by norm_num)
        (exactWeight_eventually_le (by norm_num) hk) hk J e hf he)

/-- The certified classes work eventually in the upper-weight ensemble
at density (2/3), for either sign. -/
theorem firstParity_seventeen_fortieths_upper {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ) :
    ∀ᶠ m in atTop, (m+1) % 4374 ∈ firstParitySeventeenFortiethsClasses →
      (17/40 : ℝ) ≤ upperParityMass σ hσ true (2/3) m ∧
      upperParityMass σ hσ true (2/3) m ≤ 23/40 :=
  eventually_endpoints _ (upperParityMass_nonneg σ hσ true (2/3))
    (upperParityMass_le_one σ hσ true (by norm_num)) (fun J e _ _ hf he =>
      upper_headArc_limiting_enclosure hs hσ (by norm_num) (by norm_num) J e hf he)

end Collatz.PrescribedContinuations
