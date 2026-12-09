import Collatz.Terras.Density.NaturalDensity

/-! Elementary natural-density tools, using the repository's `[0,N)` convention. -/
namespace Collatz.BrownianMotion
open Filter Topology
open Terras
noncomputable section

abbrev HasDensity := Terras.HasNatDensity
abbrev frequency := Terras.natCountingRatio

theorem frequency_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ frequency A N := by
  unfold frequency natCountingRatio
  positivity

theorem frequency_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : frequency A N ≤ frequency B N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast natCount_mono h N

theorem density_mono {A B : Set ℕ} {a b : ℝ} (hA : HasDensity A a)
    (hB : HasDensity B b) (h : A ⊆ B) : a ≤ b :=
  le_of_tendsto_of_tendsto hA hB (Filter.Eventually.of_forall (frequency_mono h))

theorem density_nonneg {A : Set ℕ} {a : ℝ} (h : HasDensity A a) : 0 ≤ a :=
  ge_of_tendsto h (Filter.Eventually.of_forall (frequency_nonneg A))

theorem density_le_one {A : Set ℕ} {a : ℝ} (h : HasDensity A a) : a ≤ 1 :=
  le_of_tendsto h (natCountingRatio_le_one_eventually A)

theorem frequency_union (A B : Set ℕ) (h : Disjoint A B) (N : ℕ) :
    frequency (A ∪ B) N = frequency A N + frequency B N := by
  classical
  have hc : natCount (A ∪ B) N = natCount A N + natCount B N := by
    simp only [natCount_eq_count]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
      have hd : ¬(N ∈ A ∧ N ∈ B) := fun hh => Set.disjoint_left.1 h hh.1 hh.2
      by_cases ha : N ∈ A <;> by_cases hb : N ∈ B <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simp only [frequency, natCountingRatio, hc, Nat.cast_add, add_div]

theorem frequency_compl (A : Set ℕ) {N : ℕ} (hN : 0 < N) :
    frequency Aᶜ N = 1 - frequency A N := by
  have h := frequency_union A Aᶜ disjoint_compl_right N
  have hu : frequency (Set.univ : Set ℕ) N = 1 := by
    simp [frequency, natCountingRatio, natCount_eq_count, hN.ne']
  rw [Set.union_compl_self, hu] at h
  linarith

theorem density_compl {A : Set ℕ} {a : ℝ} (hA : HasDensity A a) : HasDensity Aᶜ (1 - a) := by
  apply ((tendsto_const_nhds.sub hA).congr')
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (frequency_compl A hN).symm

theorem frequency_decomposition (A B : Set ℕ) (N : ℕ) :
    frequency A N = frequency (A ∩ B) N + frequency (A \ B) N := by
  have he : (A ∩ B) ∪ (A \ B) = A := by ext n; simp
  rw [← he, frequency_union _ _ (by apply Set.disjoint_left.2; intro n h h'; exact h'.2 h.2)]
  rw [he]

/-- Convergence follows by arbitrarily tight density bounds; no density of
`S` is part of the hypotheses. -/
theorem density_of_sandwich (S : Set ℕ) (L U : ℕ → Set ℕ) (a b : ℕ → ℝ) (d : ℝ)
    (hL : ∀ k, HasDensity (L k) (a k)) (hU : ∀ k, HasDensity (U k) (b k))
    (ha : Tendsto a atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 d))
    (hlo : ∀ k, L k ⊆ S) (hhi : ∀ k, S ⊆ U k) : HasDensity S d := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨k, hk⟩ := Filter.Eventually.exists ((tendsto_order.1 ha).1 c hc)
    filter_upwards [(tendsto_order.1 (hL k)).1 c hk] with N hN
    exact hN.trans_le (frequency_mono (hlo k) N)
  · intro c hc
    obtain ⟨k, hk⟩ := Filter.Eventually.exists ((tendsto_order.1 hb).2 c hc)
    filter_upwards [(tendsto_order.1 (hU k)).2 c hk] with N hN
    exact (frequency_mono (hhi k) N).trans_lt hN

/-- Increasing finite-bottom truncations determine the density if the
complementary minimum tails tend to zero. -/
theorem density_of_truncations (A : Set ℕ) (E : ℕ → Set ℕ) (q : ℕ → ℝ)
    (hmono : Monotone E) (hE : ∀ R, HasDensity (E R)ᶜ (q R))
    (hq : Tendsto q atTop (𝓝 0))
    (hfinite : ∀ R, ∃ a, HasDensity (A ∩ E R) a) :
    ∃ a, HasDensity A a ∧ ∀ R, ∃ aR, HasDensity (A ∩ E R) aR ∧
      0 ≤ a - aR ∧ a - aR ≤ q R := by
  choose a ha using hfinite
  have hamono : Monotone a := by
    intro R S hRS
    exact density_mono (ha R) (ha S) (fun n hn => ⟨hn.1, hmono hRS hn.2⟩)
  have hbound : BddAbove (Set.range a) := ⟨1, by rintro _ ⟨R, rfl⟩; exact density_le_one (ha R)⟩
  have hat : Tendsto a atTop (𝓝 (⨆ R, a R)) := tendsto_atTop_ciSup hamono hbound
  have upper (R : ℕ) : HasDensity ((A ∩ E R) ∪ (E R)ᶜ) (a R + q R) :=
    (ha R).union_of_disjoint (hE R) (by
      apply Set.disjoint_left.2
      intro n hn hn'
      exact hn' hn.2)
  have hA : HasDensity A (⨆ R, a R) := density_of_sandwich A
    (fun R => A ∩ E R) (fun R => (A ∩ E R) ∪ (E R)ᶜ) a
    (fun R => a R + q R) (⨆ R, a R) ha upper hat (by simpa using hat.add hq)
    (fun _ _ hn => hn.1) (by intro R n hn; by_cases h : n ∈ E R; exact Or.inl ⟨hn, h⟩; exact Or.inr h)
  refine ⟨_, hA, fun R => ⟨a R, ha R, ?_, ?_⟩⟩
  · exact sub_nonneg.mpr (density_mono (ha R) hA (fun _ hn => hn.1))
  · have h := density_mono hA (upper R) (by
      intro n hn
      by_cases h : n ∈ E R
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr h)
    linarith

/-- The same squeeze, allowing each comparison to fail on a finite prefix. -/
theorem density_of_eventual_sandwich (S : Set ℕ) (L U : ℕ → Set ℕ) (a b : ℕ → ℝ) (d : ℝ)
    (hL : ∀ k, HasDensity (L k) (a k)) (hU : ∀ k, HasDensity (U k) (b k))
    (ha : Tendsto a atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 d))
    (hlo : ∀ k, ∀ᶠ n in atTop, n ∈ L k → n ∈ S)
    (hhi : ∀ k, ∀ᶠ n in atTop, n ∈ S → n ∈ U k) : HasDensity S d := by
  have hB : ∀ k, ∃ B, ∀ n ≥ B, (n ∈ L k → n ∈ S) ∧ (n ∈ S → n ∈ U k) := by
    intro k
    exact eventually_atTop.1 ((hlo k).and (hhi k))
  choose B hB using hB
  apply density_of_sandwich S (fun k => {n | n ∈ L k ∧ B k ≤ n})
    (fun k => {n | n ∈ U k ∧ B k ≤ n} ∪ Set.Iio (B k)) a b d
  · intro k
    exact (hL k).inter_Ici (B k)
  · intro k
    have hf : HasDensity (Set.Iio (B k)) 0 := hasNatDensity_zero_of_subset_Iio (by intro n hn; exact hn)
    simpa only [add_zero] using ((hU k).inter_Ici (B k)).union_of_disjoint hf (by
      apply Set.disjoint_left.2
      intro n hn hn'
      exact (not_lt_of_ge hn.2) hn')
  · exact ha
  · exact hb
  · intro k n hn
    exact (hB k n hn.2).1 hn.1
  · intro k n hn
    by_cases h : B k ≤ n
    · exact Or.inl ⟨(hB k n h).2 hn, h⟩
    · exact Or.inr (show n < B k from Nat.lt_of_not_ge h)

theorem density_congr_eventually {A B : Set ℕ} {a : ℝ} (hA : HasDensity A a)
    (heq : ∀ᶠ n in atTop, n ∈ A ↔ n ∈ B) : HasDensity B a := by
  apply density_of_eventual_sandwich B (fun _ => A) (fun _ => A) (fun _ => a) (fun _ => a) a
    (fun _ => hA) (fun _ => hA) tendsto_const_nhds tendsto_const_nhds
  · intro _; exact heq.mono (fun _ h => h.mp)
  · intro _; exact heq.mono (fun _ h => h.mpr)

theorem density_diff {A B : Set ℕ} {a b : ℝ} (hA : HasDensity A a)
    (hB : HasDensity B b) (hBA : B ⊆ A) : HasDensity (A \ B) (a - b) := by
  have he : A ∩ B = B := Set.inter_eq_right.mpr hBA
  apply (hA.sub hB).congr'
  apply Filter.Eventually.of_forall
  intro N
  have h := frequency_decomposition A B N
  rw [he] at h
  linarith

end
end Collatz.BrownianMotion
