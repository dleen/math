import Mathlib

/-!
# Paper 20: forward factors of a height-one floor profile

Ported from the companion `Collatz/X218/FactorCount.lean`. Equal carry counts
determine the floor vector because the carry sets are nested. The zero offset
never carries; this strengthens the original `M+1` bound to the manuscript's
`M` possible floor vectors. `factor_count_sharp` combines those vectors with
the length-`M` defect blocks. No coprimality or periodicity is required.
-/

namespace Collatz.FlatCycles.PrefixCount

open Finset

/-! ## Factors and blocks -/

/-- The length-`n` factor of `w` read from position `t`. -/
def fac (w : ℕ → Bool) (t n : ℕ) : List Bool :=
  (List.range n).map fun l => w (t + l)

/-- The length-`m` defect block `d s, …, d (s + m - 1)`. -/
def dblock (d : ℕ → ℕ) (s m : ℕ) : List ℕ :=
  (List.range m).map fun j => d (s + j)

theorem fac_eq_iff {w : ℕ → Bool} {t t' n : ℕ} :
    fac w t n = fac w t' n ↔ ∀ l < n, w (t + l) = w (t' + l) := by
  simp [fac, List.map_inj_left, List.mem_range]

theorem dblock_eq_iff {d : ℕ → ℕ} {s s' m : ℕ} :
    dblock d s m = dblock d s' m ↔ ∀ j < m, d (s + j) = d (s' + j) := by
  simp [dblock, List.map_inj_left, List.mem_range]

/-- If `g` determines `f` on `S`, the image of `f` is no larger than that of `g`. -/
theorem card_image_le_of_determined {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ S, ∀ b ∈ S, g a = g b → f a = f b) :
    (S.image f).card ≤ (S.image g).card := by
  have h1 : S.image f = (S.image fun a => (g a, f a)).image Prod.snd := by
    simp [Finset.image_image, Function.comp_def]
  have h2 : S.image g = (S.image fun a => (g a, f a)).image Prod.fst := by
    simp [Finset.image_image, Function.comp_def]
  have h3 : ((S.image fun a => (g a, f a)).image Prod.fst).card
      = (S.image fun a => (g a, f a)).card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    have hg : g a = g b := huv
    rw [hg, h a ha b hb hg]
  rw [h1, h2, h3]
  exact Finset.card_image_le

/-! ## Carry arithmetic -/

/-- `⌊(s + j)K/R⌋ = ⌊sK/R⌋ + ⌊(sK mod R + jK)/R⌋`. -/
theorem phase_div_shift {K R : ℕ} (hR : 0 < R) (s j : ℕ) :
    (s + j) * K / R = s * K / R + (s * K % R + j * K) / R := by
  have h := Nat.div_add_mod (s * K) R
  have e : (s + j) * K = (s * K % R + j * K) + R * (s * K / R) := by
    rw [add_mul]; omega
  rw [e, Nat.add_mul_div_left _ _ hR]
  omega

/-- A residue `r < R` carries at most once: `⌊(r + a)/R⌋ ≤ ⌊a/R⌋ + 1`. -/
theorem phase_div_le_succ {R : ℕ} (hR : 0 < R) {r : ℕ} (hr : r < R) (a : ℕ) :
    (r + a) / R ≤ a / R + 1 := by
  have h1 := Nat.div_add_mod a R
  have h2 := Nat.mod_lt a hR
  have h3 : r + a < (a / R + 2) * R := by nlinarith
  have h4 := (Nat.div_lt_iff_lt_mul hR).mpr h3
  omega

/-- The indices `j < M` at which the residue `r` carries. -/
def carrySet (K R M r : ℕ) : Finset ℕ :=
  (range M).filter fun j => j * K / R < (r + j * K) / R

theorem carrySet_card_le (K R M r : ℕ) : (carrySet K R M r).card ≤ M := by
  unfold carrySet
  exact (card_filter_le _ _).trans (card_range M).le

/-- The zero offset never carries, so a nonempty vector has fewer than `M` carries. -/
theorem carrySet_card_lt {K R M r : ℕ} (_hR : 0 < R) (hr : r < R) (hM : 0 < M) :
    (carrySet K R M r).card < M := by
  have hsub : carrySet K R M r ⊆ (range M).erase 0 := by
    intro j hj
    have hmem := mem_filter.mp hj
    apply mem_erase.mpr
    refine ⟨?_, hmem.1⟩
    intro hj0
    subst j
    simp only [zero_mul, add_zero, Nat.div_eq_of_lt hr] at hmem
    exact (Nat.not_lt_zero _) hmem.2
  have hc := card_le_card hsub
  have he : ((range M).erase 0).card = M-1 := by simp [Finset.card_erase_of_mem, hM]
  rw [he] at hc
  omega

theorem carrySet_mono {K R M r r' : ℕ} (h : r ≤ r') :
    carrySet K R M r ⊆ carrySet K R M r' := by
  intro j hj
  simp only [carrySet, mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_lt_of_le hj.2 (Nat.div_le_div_right (by omega))⟩

/-- **The carry count determines the carry pattern.**  Two residues below `R`
whose carry sets on `j < M` have the same size have the same carries
`⌊(r + jK)/R⌋` for every `j < M`. -/
theorem carry_eq_of_card_eq {K R M r r' : ℕ} (hR : 0 < R) (hr : r < R) (hr' : r' < R)
    (hc : (carrySet K R M r).card = (carrySet K R M r').card) :
    ∀ j < M, (r + j * K) / R = (r' + j * K) / R := by
  have key : ∀ u v : ℕ, u < R → v < R → u ≤ v →
      (carrySet K R M u).card = (carrySet K R M v).card →
      ∀ j < M, (u + j * K) / R = (v + j * K) / R := by
    intro u v hu hv huv hcard j hj
    have heq : carrySet K R M u = carrySet K R M v :=
      Finset.eq_of_subset_of_card_le (carrySet_mono huv) hcard.ge
    have hlo1 : j * K / R ≤ (u + j * K) / R := Nat.div_le_div_right (by omega)
    have hlo2 : j * K / R ≤ (v + j * K) / R := Nat.div_le_div_right (by omega)
    have hhi1 := phase_div_le_succ hR hu (j * K)
    have hhi2 := phase_div_le_succ hR hv (j * K)
    have hiff : j ∈ carrySet K R M u ↔ j ∈ carrySet K R M v := by rw [heq]
    simp only [carrySet, mem_filter, mem_range] at hiff
    by_cases h1 : j * K / R < (u + j * K) / R
    · have h2 := (hiff.mp ⟨hj, h1⟩).2
      omega
    · have h2 : ¬ j * K / R < (v + j * K) / R := fun h => h1 (hiff.mpr ⟨hj, h⟩).2
      omega
  rcases le_total r r' with h | h
  · exact key r r' hr hr' h hc
  · intro j hj
    exact (key r' r hr' hr h hc.symm j hj).symm

/-! ## Lemma P -/

section LemmaP

variable {K R M n c₀ : ℕ} {d p : ℕ → ℕ} {w : ℕ → Bool}

/-- **The ones of a factor.**  For `l < n`, `p s + l` is a one exactly when it
is `p (s + j)` for some `j < M`, i.e. when the carry and the two defects
satisfy `l + d (s + j) = d s + ⌊(sK mod R + jK)/R⌋`. -/
theorem one_iff (hR : 0 < R) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s, p s + d s = s * K / R + c₀) (hmono : StrictMono p)
    (hw : ∀ t, w t = true ↔ ∃ s, p s = t) (hM : (n + 1) * R ≤ M * K)
    (s : ℕ) {l : ℕ} (hl : l < n) :
    w (p s + l) = true ↔ ∃ j < M, l + d (s + j) = d s + (s * K % R + j * K) / R := by
  rw [hw]
  constructor
  · rintro ⟨s', hs'⟩
    have hss' : s ≤ s' := hmono.le_iff_le.mp (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, s' = s + j := ⟨s' - s, by omega⟩
    have h1 := hp (s + j)
    have h2 := hp s
    have h3 := phase_div_shift (K := K) hR s j
    have hV : l + d (s + j) = d s + (s * K % R + j * K) / R := by omega
    refine ⟨j, ?_, hV⟩
    have hlo : j * K / R ≤ (s * K % R + j * K) / R := Nat.div_le_div_right (by omega)
    have hjn : j * K / R < n + 1 := by
      have := hd (s + j)
      omega
    have hjK : j * K < (n + 1) * R := (Nat.div_lt_iff_lt_mul hR).mp hjn
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hjK hM)
  · rintro ⟨j, _, hj⟩
    refine ⟨s + j, ?_⟩
    have h1 := hp (s + j)
    have h2 := hp s
    have h3 := phase_div_shift (K := K) hR s j
    omega

/-- The factor at `p s` is determined by the carry pattern of `sK mod R` on
`j < M` and the defect block of length `M` at `s`. -/
theorem fac_eq_of_phase (hR : 0 < R) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s, p s + d s = s * K / R + c₀) (hmono : StrictMono p)
    (hw : ∀ t, w t = true ↔ ∃ s, p s = t) (hM : (n + 1) * R ≤ M * K) {s s' : ℕ}
    (hV : ∀ j < M, (s * K % R + j * K) / R = (s' * K % R + j * K) / R)
    (hB : dblock d s M = dblock d s' M) : fac w (p s) n = fac w (p s') n := by
  rw [dblock_eq_iff] at hB
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, zero_mul] at hM
      have := Nat.mul_pos (show 0 < n + 1 by omega) hR
      omega
    · exact h
  have h0 := hB 0 hM0
  simp only [add_zero] at h0
  rw [fac_eq_iff]
  intro l hl
  rw [Bool.eq_iff_iff, one_iff hR hd hp hmono hw hM s hl, one_iff hR hd hp hmono hw hM s' hl]
  constructor
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    have := hB j hj
    have := hV j hj
    omega
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    have := hB j hj
    have := hV j hj
    omega

/-- Lemma `lem:phase`, sharp `J` floor-vector count (zero offset is fixed). -/
theorem factor_count_sharp (hR : 0 < R) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s, p s + d s = s * K / R + c₀) (hmono : StrictMono p)
    (hw : ∀ t, w t = true ↔ ∃ s, p s = t) (hM : (n + 1) * R ≤ M * K) (S : Finset ℕ) :
    (S.image fun s => fac w (p s) n).card
      ≤ M * (S.image fun s => dblock d s M).card := by
  have hM0 : 0 < M := by
    by_contra h
    have : M = 0 := by omega
    rw [this, zero_mul] at hM
    have := Nat.mul_pos (show 0 < n+1 by omega) hR
    omega
  calc
    _ ≤ (S.image fun s => ((carrySet K R M (s*K%R)).card, dblock d s M)).card := by
      apply card_image_le_of_determined
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact fac_eq_of_phase hR hd hp hmono hw hM
        (carry_eq_of_card_eq hR (Nat.mod_lt _ hR) (Nat.mod_lt _ hR) hab.1) hab.2
    _ ≤ (range M ×ˢ S.image fun s => dblock d s M).card := by
      apply card_le_card
      intro u hu
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
      exact mem_product.mpr ⟨mem_range.mpr (carrySet_card_lt hR (Nat.mod_lt _ hR) hM0),
        mem_image.mpr ⟨s, hs, rfl⟩⟩
    _ = _ := by rw [card_product, card_range]

end LemmaP

end Collatz.FlatCycles.PrefixCount
