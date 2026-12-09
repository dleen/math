import DleenMath.IntervalEndpoints.CollisionBounds

/-!
# Labelled collision states and the occupancy transfer

A column consists of two subsets of the eight labelled paths. Configurations
remember the actual occupied labels, rather than only their cardinalities.
This connects the finite transfer to labelled sparse binary words.
-/
namespace DleenMath.IntervalEndpoints.CollisionModel
open scoped BigOperators
abbrev Mask := Finset (Fin 8)
abbrev Column := Mask × Mask

structure Config where
  leftNew : Mask
  leftOld : Mask
  rightNew : Mask
  rightOld : Mask
  carry : ℤ

def Valid (two : Bool) (s : Config) : Prop :=
  Disjoint s.leftNew s.leftOld ∧ Disjoint s.rightNew s.rightOld ∧
  (two = false → s.leftOld = ∅ ∧ s.rightOld = ∅) ∧
  ∃ k : ℤ, -2 ≤ k ∧ k ≤ 2 ∧ s.carry = 2 * k

def initial : Config := ⟨∅, ∅, ∅, ∅, 0⟩

theorem initial_valid (two : Bool) : Valid two initial := by
  refine ⟨by simp [initial], by simp [initial], ?_, ⟨0, by omega, by omega, rfl⟩⟩
  intro _
  exact ⟨rfl, rfl⟩

def freeLeft (s : Config) : Mask := Finset.univ \ (s.leftNew ∪ s.leftOld)
def freeRight (s : Config) : Mask := Finset.univ \ (s.rightNew ∪ s.rightOld)
def choices (s : Config) : Finset Column := (freeLeft s).powerset ×ˢ (freeRight s).powerset

def error (c : Column) : ℤ := (c.1.card : ℤ) - c.2.card

def passes (s : Config) (c : Column) : Prop := (s.carry + error c) % 5 = 0
instance (s : Config) (c : Column) : Decidable (passes s c) := inferInstanceAs
  (Decidable ((s.carry + error c) % 5 = 0))

def advance (two : Bool) (s : Config) (c : Column) : Config :=
  ⟨c.1, if two then s.leftNew else ∅, c.2, if two then s.rightNew else ∅,
    2 * ((s.carry + error c) / 5)⟩

theorem mask_card_le (A : Mask) : A.card ≤ 8 := by simpa using Finset.card_le_univ A

theorem disjoint_card_le (A B : Mask) (h : Disjoint A B) : A.card + B.card ≤ 8 := by
  have hh := mask_card_le (A ∪ B)
  rwa [Finset.card_union_of_disjoint h] at hh

theorem choice_subsets (s : Config) (c : Column) (hc : c ∈ choices s) :
    c.1 ⊆ freeLeft s ∧ c.2 ⊆ freeRight s := by
  simpa only [choices, Finset.mem_product, Finset.mem_powerset] using hc

theorem advance_valid (two : Bool) (s : Config) (hs : Valid two s) (c : Column)
    (hc : c ∈ choices s) (hp : passes s c) : Valid two (advance two s c) := by
  obtain ⟨hL, hR⟩ := choice_subsets s c hc
  have hleft : Disjoint c.1 s.leftNew := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := (Finset.mem_sdiff.mp (hL hi)).2
    exact h (Finset.mem_union_left _ hj)
  have hright : Disjoint c.2 s.rightNew := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := (Finset.mem_sdiff.mp (hR hi)).2
    exact h (Finset.mem_union_left _ hj)
  have he : -8 ≤ error c ∧ error c ≤ 8 := by
    have h1 := mask_card_le c.1
    have h2 := mask_card_le c.2
    dsimp [error]
    omega
  obtain ⟨k, hk0, hk1, hkc⟩ := hs.2.2.2
  have hz : -4 ≤ s.carry ∧ s.carry ≤ 4 := by omega
  have hd : 5 ∣ s.carry + error c := Int.dvd_of_emod_eq_zero hp
  obtain ⟨q, hq⟩ := hd
  have hqdiv : (s.carry + error c) / 5 = q := by rw [hq]; simp
  refine ⟨?_, ?_, ?_, ⟨q, by omega, by omega, ?_⟩⟩
  · cases two <;> simp_all [advance]
  · cases two <;> simp_all [advance]
  · intro ht
    simp [advance, ht]
  · simp [advance, hqdiv]

def historyRank (two : Bool) (A B : Mask) : ℕ :=
  if two then MomentTransfer.pairRank A.card B.card else A.card

theorem pairRank_lt : ∀ a b : Fin 9, a.val + b.val ≤ 8 →
    MomentTransfer.pairRank a.val b.val < 45 := by decide

theorem historyRank_lt (two : Bool) (A B : Mask) (h : Disjoint A B) :
    historyRank two A B < MomentTransfer.historyCount two := by
  have ha := mask_card_le A
  have hb := mask_card_le B
  cases two with
  | false => simpa [historyRank, MomentTransfer.historyCount] using (show A.card < 9 by omega)
  | true => exact pairRank_lt ⟨A.card, by omega⟩ ⟨B.card, by omega⟩ (disjoint_card_le A B h)

theorem historyRank_decode (two : Bool) (A B : Mask) (h : Disjoint A B)
    (he : two = false → B = ∅) :
    MomentTransfer.history two (historyRank two A B) = (A.card, B.card) := by
  cases two with
  | false => simp [MomentTransfer.history, historyRank, he rfl]
  | true =>
    have ha := mask_card_le A
    have hb := mask_card_le B
    exact MomentTransfer.pairRank_history ⟨A.card, by omega⟩ ⟨B.card, by omega⟩
      (disjoint_card_le A B h)

def encode (two : Bool) (s : Config) : ℕ :=
  (historyRank two s.leftNew s.leftOld * MomentTransfer.historyCount two +
    historyRank two s.rightNew s.rightOld) * 5 + (s.carry / 2 + 2).toNat

private theorem code_digits (two : Bool) (a b z : ℕ)
    (ha : a < MomentTransfer.historyCount two) (hb : b < MomentTransfer.historyCount two)
    (hz : z < 5) :
    let i := (a * MomentTransfer.historyCount two + b) * 5 + z
    i < MomentTransfer.stateCount two ∧
    i / (MomentTransfer.historyCount two * 5) = a ∧
    i / 5 % MomentTransfer.historyCount two = b ∧ i % 5 = z := by
  cases two <;> simp only [MomentTransfer.historyCount, MomentTransfer.stateCount, Bool.false_eq_true,
    ite_false, ite_true] at * <;> omega

theorem encode_properties (two : Bool) (s : Config) (hs : Valid two s) :
    encode two s < MomentTransfer.stateCount two ∧
    MomentTransfer.leftHistory two (encode two s) = (s.leftNew.card, s.leftOld.card) ∧
    MomentTransfer.rightHistory two (encode two s) = (s.rightNew.card, s.rightOld.card) ∧
    MomentTransfer.carryValue (encode two s) = s.carry := by
  have hL := historyRank_lt two s.leftNew s.leftOld hs.1
  have hR := historyRank_lt two s.rightNew s.rightOld hs.2.1
  obtain ⟨k, hk0, hk1, hkc⟩ := hs.2.2.2
  have hz : (s.carry / 2 + 2).toNat < 5 := by omega
  have h := code_digits two _ _ _ hL hR hz
  change encode two s < MomentTransfer.stateCount two ∧
    encode two s / (MomentTransfer.historyCount two * 5) = historyRank two s.leftNew s.leftOld ∧
    encode two s / 5 % MomentTransfer.historyCount two = historyRank two s.rightNew s.rightOld ∧
    encode two s % 5 = (s.carry / 2 + 2).toNat at h
  refine ⟨h.1, ?_, ?_, ?_⟩
  · dsimp [MomentTransfer.leftHistory]
    rw [h.2.1]
    exact historyRank_decode two _ _ hs.1 (fun ht => (hs.2.2.1 ht).1)
  · dsimp [MomentTransfer.rightHistory]
    rw [h.2.2.1]
    exact historyRank_decode two _ _ hs.2.1 (fun ht => (hs.2.2.1 ht).2)
  · have hmod := h.2.2.2
    dsimp [MomentTransfer.carryValue]
    omega

theorem free_card (two : Bool) (s : Config) (hs : Valid two s) :
    (freeLeft s).card = MomentTransfer.availableLeft two (encode two s) ∧
    (freeRight s).card = MomentTransfer.availableRight two (encode two s) := by
  obtain ⟨_, hL, hR, _⟩ := encode_properties two s hs
  simp only [freeLeft, freeRight, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hs.1, Finset.card_union_of_disjoint hs.2.1]
  simp [MomentTransfer.availableLeft, MomentTransfer.availableRight, hL, hR]

theorem encode_advance (two : Bool) (s : Config) (hs : Valid two s) (c : Column) :
    encode two (advance two s c) =
      MomentTransfer.nextState two (encode two s) c.1.card c.2.card := by
  obtain ⟨_, hL, hR, hz⟩ := encode_properties two s hs
  rw [MomentTransfer.nextState, hL, hR, hz]
  simp only [encode, advance, historyRank, MomentTransfer.shiftedHistory]
  have he : 2 * ((s.carry + error c) / 5) / 2 = (s.carry + error c) / 5 := by omega
  rw [he]
  have he' : s.carry + error c = s.carry + (c.1.card : ℤ) - c.2.card := by dsimp [error]; ring
  rw [he']
  cases two <;> simp

@[simp] theorem encode_initial (two : Bool) : encode two initial = 2 := by
  cases two <;> decide

theorem passes_encode (two : Bool) (s : Config) (hs : Valid two s) (c : Column) :
    passes s c ↔ MomentTransfer.passes (encode two s) c.1.card c.2.card := by
  have hz := (encode_properties two s hs).2.2.2
  unfold passes MomentTransfer.passes
  rw [hz]
  have he : s.carry + error c = s.carry + (c.1.card : ℤ) - c.2.card := by dsimp [error]; ring
  rw [he]

/-- Sum by occupancies: the binomial coefficients count labelled choices. -/
theorem sum_powerset_by_card (A : Mask) (f : ℕ → ℕ) :
    ∑ B ∈ A.powerset, f B.card =
      ∑ h ∈ Finset.range (A.card + 1), A.card.choose h * f h := by
  rw [Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro h _
  simpa using Finset.sum_powersetCard h A f

theorem sum_choices_by_card (s : Config) (f : ℕ → ℕ → ℕ) :
    ∑ c ∈ choices s, f c.1.card c.2.card =
      ∑ h ∈ Finset.range ((freeLeft s).card + 1),
        ∑ l ∈ Finset.range ((freeRight s).card + 1),
          (freeLeft s).card.choose h * (freeRight s).card.choose l * f h l := by
  rw [choices, Finset.sum_product]
  rw [show (∑ A ∈ (freeLeft s).powerset, ∑ B ∈ (freeRight s).powerset, f A.card B.card) =
    ∑ h ∈ Finset.range ((freeLeft s).card + 1),
      (freeLeft s).card.choose h * (∑ B ∈ (freeRight s).powerset, f h B.card) from
        sum_powerset_by_card (freeLeft s) (fun h => ∑ B ∈ (freeRight s).powerset, f h B.card)]
  simp_rw [sum_powerset_by_card, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Labelled histories accepted by the genuine carry filter. -/
def words (two : Bool) (s : Config) : ℕ → Finset (List Column)
  | 0 => {[]}
  | n + 1 => (choices s).biUnion fun c =>
      if passes s c then (words two (advance two s c) n).image (c :: ·) else ∅

theorem words_length (two : Bool) (s : Config) (n : ℕ) (w : List Column)
    (hw : w ∈ words two s n) : w.length = n := by
  induction n generalizing s w with
  | zero => simpa [words] using hw
  | succ n ih =>
    obtain ⟨c, hc, hw⟩ := Finset.mem_biUnion.mp hw
    split_ifs at hw with hp
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      simpa using congrArg Nat.succ (ih _ _ hv)
    · simp at hw

theorem card_words_succ (two : Bool) (s : Config) (n : ℕ) :
    (words two s (n + 1)).card = ∑ c ∈ choices s,
      if passes s c then (words two (advance two s c) n).card else 0 := by
  classical
  have hd : (↑(choices s) : Set Column).PairwiseDisjoint (fun c =>
      if passes s c then (words two (advance two s c) n).image (c :: ·) else ∅) := by
    intro c hc d hd hne
    apply Finset.disjoint_left.mpr
    intro w hwc hwd
    dsimp only at hwc hwd
    split_ifs at hwc with hp
    · split_ifs at hwd with hq
      · obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hwc
        obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp hwd
        exact hne (List.cons.inj (hve.trans hue.symm)).1
      · simp at hwd
    · simp at hwc
  rw [words, Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro c hc
  split_ifs
  · exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · simp

/-- The full labelled-history count equals the paper's occupancy iterate. -/
theorem card_words_eq_iterate (two : Bool) (s : Config) (hs : Valid two s) (n : ℕ) :
    (words two s n).card = MomentTransfer.iterate two n (encode two s) := by
  induction n generalizing s with
  | zero => simp [words, MomentTransfer.iterate]
  | succ n ih =>
    let F (h l : ℕ) := if MomentTransfer.passes (encode two s) h l then
      MomentTransfer.iterate two n (MomentTransfer.nextState two (encode two s) h l) else 0
    have he : (words two s (n + 1)).card = ∑ c ∈ choices s, F c.1.card c.2.card := by
      rw [card_words_succ]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases hp : passes s c
      · rw [ite_eq_left hp, ih _ (advance_valid two s hs c hc hp), encode_advance two s hs c]
        exact (ite_eq_left ((passes_encode two s hs c).mp hp)).symm
      · rw [ite_eq_right hp]
        exact (ite_eq_right (fun h => hp ((passes_encode two s hs c).mpr h))).symm
    rw [he, sum_choices_by_card]
    obtain ⟨hL, hR⟩ := free_card two s hs
    rw [hL, hR, MomentTransfer.iterate, MomentTransfer.apply]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro l hl
    dsimp [F]
    split_ifs <;> simp

end DleenMath.IntervalEndpoints.CollisionModel
