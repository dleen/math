import Collatz.TerminalRoot

namespace Collatz.TerminalRoot
open scoped BigOperators

abbrev Label := {k : ℕ // 2 ≤ k}

def shell (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))

noncomputable def shellCount (v j : ℕ) : ℕ := by
  classical
  exact ((shell j).filter (Basin v)).card

noncomputable def shellMass (v j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j * shellCount v j

private noncomputable def hit (v n : ℕ) : ℝ := by
  classical
  exact if Basin v n then 1 else 0

private noncomputable def powerHit (n : ℕ) : ℝ := by
  classical
  exact if IsPowerOfTwo n then 1 else 0

private theorem hit_summable (n : ℕ) : Summable (fun k : Label => hit (root k) n) := by
  classical
  by_cases h : ∃ k : Label, Basin (root k) n
  · obtain ⟨k, hk⟩ := h
    apply summable_of_ne_finset_zero (s := {k})
    intro l hl
    have hne : l ≠ k := by simpa using hl
    have hn : ¬ Basin (root l) n := by
      intro hh
      exact hne (Subtype.ext (terminal_label_unique l.property k.property hh hk))
    simp [hit, hn]
  · have hn : ∀ k : Label, ¬ Basin (root k) n := by simpa using h
    simp [hit, hn]

private theorem hit_partition (n : ℕ) :
    hit 1 n = powerHit n + ∑' k : Label, hit (root k) n := by
  classical
  by_cases hp : IsPowerOfTwo n
  · have hb : Basin 1 n := basin_partition.mpr (Or.inl hp)
    have hz : ∀ k : Label, hit (root k) n = 0 := by
      intro k
      simp [hit, power_basin_disjoint k.property hp]
    simp only [hz, tsum_zero]
    simp [hit, powerHit, hp, hb]
  · by_cases hb : Basin 1 n
    · obtain ⟨k, hk, hkn⟩ := (basin_partition.mp hb).resolve_left hp
      let l : Label := ⟨k, hk⟩
      have hs : (∑' m : Label, hit (root m) n) = 1 := by
        rw [tsum_eq_single l]
        · simp [hit, l, hkn]
        · intro m hm
          have hn : ¬ Basin (root m) n := by
            intro hh
            exact hm (Subtype.ext (terminal_label_unique m.property hk hh hkn))
          simp [hit, hn]
      rw [hs]
      simp [hit, powerHit, hb, hp]
    · have hz : ∀ k : Label, hit (root k) n = 0 := by
        intro k
        have hn : ¬ Basin (root k) n := fun h => hb (basin_trans h (root_basin_one k.property))
        simp [hit, hn]
      simp only [hz, tsum_zero]
      simp [hit, powerHit, hb, hp]

theorem power_in_shell_iff {n j : ℕ} (hn : n ∈ shell j) :
    IsPowerOfTwo n ↔ n = 2 ^ j := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    have hjh : j ≤ h := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hlo
    have hhj : h < j + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hhi
    congr 1
    omega
  · rintro rfl
    exact ⟨j, rfl⟩

private theorem shellCount_eq_sum (v j : ℕ) :
    (shellCount v j : ℝ) = ∑ n ∈ shell j, hit v n := by
  classical
  simp [shellCount, hit, Finset.sum_boole]

theorem shell_count_partition (j : ℕ) :
    (shellCount 1 j : ℝ) = 1 + ∑' k : Label, (shellCount (root k) j : ℝ) := by
  classical
  rw [shellCount_eq_sum]
  simp_rw [hit_partition]
  rw [Finset.sum_add_distrib]
  have hp : (∑ n ∈ shell j, powerHit n) = 1 := by
    have he : ∀ n ∈ shell j, powerHit n =
        if n = 2 ^ j then (1 : ℝ) else 0 := fun n hn => by simp only [powerHit, power_in_shell_iff hn]
    rw [Finset.sum_congr rfl he]
    have hj : 2 ^ j ∈ shell j := by
      apply Finset.mem_Ico.mpr
      exact ⟨le_rfl, Nat.pow_lt_pow_right (by omega) (by omega)⟩
    simp [hj]
  rw [hp]
  congr 1
  rw [← Summable.tsum_finsetSum (fun n _ => hit_summable n)]
  apply tsum_congr
  intro k
  exact (shellCount_eq_sum (root k) j).symm

theorem shell_identity (j : ℕ) :
    shellMass 1 j = (2 : ℝ)⁻¹ ^ j + ∑' k : Label, shellMass (root k) j := by
  unfold shellMass
  rw [shell_count_partition, mul_add, mul_one, tsum_mul_left]

end Collatz.TerminalRoot
