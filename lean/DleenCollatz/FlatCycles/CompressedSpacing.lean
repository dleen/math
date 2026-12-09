import DleenCollatz.FlatCycles.Spacing
import DleenCollatz.FlatCycles.PhaseEncoding

/-! # Paper 20: separated supports on the list of double steps -/

namespace Collatz.FlatCycles.CompressedSpacing

open Finset PrefixCount Spacing PhaseEncoding

/-- All subsets of a finite interval with the indicated rank separation. -/
def separatedSupports (G L : ℕ) : Finset (Finset ℕ) :=
  (range L).powerset.filter fun A => ∀ a ∈ A, ∀ b ∈ A, a < b → G ≤ b-a

theorem mem_separatedSupports {G L : ℕ} {A : Finset ℕ} :
    A ∈ separatedSupports G L ↔ A ⊆ range L ∧
      ∀ a ∈ A, ∀ b ∈ A, a < b → G ≤ b-a := by
  simp only [separatedSupports, mem_filter, mem_powerset]

/-- The recurrence bound counts all separated supports, not just translated windows. -/
theorem card_separatedSupports_le (G L : ℕ) : (separatedSupports G L).card ≤ fG G L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    cases L with
    | zero =>
      have he : separatedSupports G 0 = {∅} := by
        ext A
        simp only [mem_separatedSupports, range_zero, subset_empty, mem_singleton]
        constructor
        · exact And.left
        · intro hA
          subst A
          simp
      simp [he, fG_zero]
    | succ m =>
      let T := separatedSupports G (m+1)
      let T₀ := T.filter fun A => m ∉ A
      let T₁ := T.filter fun A => m ∈ A
      have hcover : T = T₀ ∪ T₁ := by ext A; simp [T₀, T₁]; tauto
      have h0 : T₀ ⊆ separatedSupports G m := by
        intro A hA
        obtain ⟨hAT, hmA⟩ := mem_filter.mp hA
        obtain ⟨hAr, hsep⟩ := mem_separatedSupports.mp hAT
        apply mem_separatedSupports.mpr
        refine ⟨?_, hsep⟩
        intro a ha
        have hh := mem_range.mp (hAr ha)
        have hne : a ≠ m := by intro h; exact hmA (h ▸ ha)
        exact mem_range.mpr (by omega)
      have h1 : T₁.image (fun A => A.erase m) ⊆ separatedSupports G (m-(G-1)) := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        obtain ⟨hAT, hmA⟩ := mem_filter.mp hA
        obtain ⟨hAr, hsep⟩ := mem_separatedSupports.mp hAT
        apply mem_separatedSupports.mpr
        constructor
        · intro a ha
          obtain ⟨hne, haA⟩ := mem_erase.mp ha
          have har := mem_range.mp (hAr haA)
          have ham : a < m := by omega
          have hg := hsep a haA m hmA ham
          exact mem_range.mpr (by omega)
        · intro a ha b hb hab
          exact hsep a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
      have hi : Set.InjOn (fun A : Finset ℕ => A.erase m) T₁ := by
        intro A hA B hB he
        have hmA := (mem_filter.mp hA).2
        have hmB := (mem_filter.mp hB).2
        change A.erase m = B.erase m at he
        rw [← insert_erase hmA, ← insert_erase hmB, he]
      have hc0 := (card_le_card h0).trans (ih m (by omega))
      have hc1 : T₁.card ≤ fG G (m-(G-1)) := by
        rw [← card_image_of_injOn hi]
        exact (card_le_card h1).trans (ih _ (by omega))
      rw [fG_succ]
      have hc := card_union_le T₀ T₁
      rw [← hcover] at hc
      exact hc.trans (Nat.add_le_add hc0 hc1)

/-- Number of double steps through column `j`, with rank zero reserved for the origin. -/
def rank (K R r j : ℕ) : ℕ := (r+j*(K-R))/R

theorem floor_eq_column_add_rank {K R r : ℕ} (hR : 0 < R) (hK : R ≤ K) (j : ℕ) :
    (r+j*K)/R = j+rank K R r j := by
  have he : r+j*K = (r+j*(K-R))+R*j := by
    have hk := Nat.sub_add_cancel hK
    nlinarith
  rw [he, Nat.add_mul_div_left _ _ hR]
  unfold rank
  omega

theorem rank_monotone (K R r : ℕ) : Monotone (rank K R r) := by
  intro a b hab
  apply Nat.div_le_div_right
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (K-R) hab) r

theorem rank_increment_lower {K R r a t : ℕ} (hR : 0 < R) :
    rank K R r a+t*(K-R)/R ≤ rank K R r (a+t) := by
  unfold rank
  have h1 := Nat.div_mul_le_self (r+a*(K-R)) R
  have h2 := Nat.div_mul_le_self (t*(K-R)) R
  apply (Nat.le_div_iff_mul_le hR).mpr
  nlinarith

theorem rank_lt_length {K R r M j : ℕ} (hR : 0 < R) (hr : r < R) (hj : j < M) :
    rank K R r j < (M-1)*(K-R)/R+2 := by
  have h1 := rank_monotone K R r (show j ≤ M-1 by omega)
  have h2 := phase_div_le_succ hR hr ((M-1)*(K-R))
  unfold rank at h1 ⊢
  omega

/-- Each selected noninitial defect ends a double step. -/
theorem selected_rank_step {K R c₀ G : ℕ} {d p : ℕ → ℕ}
    (hR : 0 < R) (hK : R ≤ K) (hG : 2 ≤ G)
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, p s+d s = s*K/R+c₀)
    (hmono : StrictMono p)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a)
    {s j : ℕ} (hj : 0 < j) (hjd : d (s+j) = 1) :
    rank K R (s*K%R) (j-1) < rank K R (s*K%R) j := by
  have hprev : d (s+(j-1)) = 0 := by
    have hbd := hd (s+(j-1))
    by_contra hne
    have hh := hsep (s+(j-1)) (s+j) (by omega) (by omega) hjd
    omega
  have hdouble := defect_requires_double_step hp hmono (s+(j-1)) hprev
    (by simpa only [show s+(j-1)+1 = s+j by omega] using hjd)
  have he0 := phase_div_shift (K := K) hR s (j-1)
  have he1 := phase_div_shift (K := K) hR s j
  have hf0 := floor_eq_column_add_rank (r := s*K%R) hR hK (j-1)
  have hf1 := floor_eq_column_add_rank (r := s*K%R) hR hK j
  rw [show s+(j-1)+1 = s+j by omega] at hdouble
  omega

/-- Original-clock separation becomes separation in double-step ranks. -/
theorem selected_rank_gap {K R c₀ G : ℕ} {d p : ℕ → ℕ}
    (hR : 0 < R) (hK : R ≤ K) (hG : 2 ≤ G)
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, p s+d s = s*K/R+c₀)
    (hmono : StrictMono p)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a)
    {s a b : ℕ} (hab : a < b) (ha : d (s+a) = 1) (hb : d (s+b) = 1) :
    (G-1)*(K-R)/R+1 ≤ rank K R (s*K%R) b-rank K R (s*K%R) a := by
  have hgap := hsep (s+a) (s+b) (by omega) ha hb
  have hstep := selected_rank_step hR hK hG hd hp hmono hsep (show 0 < b by omega) hb
  have hinc := rank_increment_lower (K := K) (r := s*K%R) (a := a) (t := b-1-a) hR
  have ht : a+(b-1-a) = b-1 := by omega
  rw [ht] at hinc
  have hq : (G-1)*(K-R)/R ≤ (b-1-a)*(K-R)/R :=
    Nat.div_le_div_right (Nat.mul_le_mul_right (K-R) (by omega))
  omega

/-- A support compressed to its known double-step ranks. -/
def compressed (K R M : ℕ) (d : ℕ → ℕ) (s : ℕ) : Finset ℕ :=
  (support d s M).image (rank K R (s*K%R))

theorem compressed_mem {K R M c₀ G : ℕ} {d p : ℕ → ℕ}
    (hR : 0 < R) (hK : R ≤ K) (hG : 2 ≤ G)
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, p s+d s = s*K/R+c₀)
    (hmono : StrictMono p)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a) (s : ℕ) :
    compressed K R M d s ∈ separatedSupports ((G-1)*(K-R)/R+1) ((M-1)*(K-R)/R+2) := by
  apply mem_separatedSupports.mpr
  constructor
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (rank_lt_length hR (Nat.mod_lt _ hR) (mem_range.mp (mem_filter.mp hj).1))
  · intro a ha b hb hab
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    have hjk : j < k := by
      by_contra h
      have hh := rank_monotone K R (s*K%R) (show k ≤ j by omega)
      omega
    exact selected_rank_gap hR hK hG hd hp hmono hsep hjk (mem_filter.mp hj).2 (mem_filter.mp hk).2

/-- Equal floor keys give exactly the same rank map on the observed columns. -/
theorem rank_eq_of_key {K R M a b : ℕ} (hR : 0 < R) (hK : R ≤ K)
    (hk : (carrySet K R M (a*K%R)).card = (carrySet K R M (b*K%R)).card) :
    ∀ j < M, rank K R (a*K%R) j = rank K R (b*K%R) j := by
  intro j hj
  have hv := carry_eq_of_card_eq hR (Nat.mod_lt _ hR) (Nat.mod_lt _ hR) hk j hj
  rw [floor_eq_column_add_rank hR hK, floor_eq_column_add_rank hR hK] at hv
  omega

/-- Compression is lossless once the mechanical floor vector is fixed. -/
theorem support_eq_of_compressed {K R M c₀ G : ℕ} {d p : ℕ → ℕ}
    (hR : 0 < R) (hK : R ≤ K) (hG : 2 ≤ G)
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, p s+d s = s*K/R+c₀)
    (hmono : StrictMono p)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a)
    {a b : ℕ}
    (hk : (carrySet K R M (a*K%R)).card = (carrySet K R M (b*K%R)).card)
    (hc : compressed K R M d a = compressed K R M d b) : support d a M = support d b M := by
  have forward : ∀ a b : ℕ,
      (carrySet K R M (a*K%R)).card = (carrySet K R M (b*K%R)).card →
      compressed K R M d a = compressed K R M d b → support d a M ⊆ support d b M := by
    intro a b hk hc j hj
    have hjM := mem_range.mp (mem_filter.mp hj).1
    have hcomp : rank K R (a*K%R) j ∈ compressed K R M d b := by
      rw [← hc]
      exact mem_image.mpr ⟨j, hj, rfl⟩
    obtain ⟨k, hkS, he⟩ := mem_image.mp hcomp
    have hkM := mem_range.mp (mem_filter.mp hkS).1
    have hmaps := rank_eq_of_key hR hK hk
    have hkj : k = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep := selected_rank_step hR hK hG hd hp hmono hsep (s := a)
          (show 0 < j by omega) (mem_filter.mp hj).2
        have hmon := rank_monotone K R (a*K%R) (show k ≤ j-1 by omega)
        have hrank := hmaps k hkM
        omega
      · have hstep := selected_rank_step hR hK hG hd hp hmono hsep (s := b)
          (show 0 < k by omega) (mem_filter.mp hkS).2
        have hmon := rank_monotone K R (b*K%R) (show j ≤ k-1 by omega)
        have hrank := hmaps j hjM
        omega
    simpa only [hkj] using hkS
  exact subset_antisymm (forward a b hk hc) (forward b a hk.symm hc.symm)

/-- Lemma `lem:spacing`: count supports only on the known list of double steps. -/
theorem compressed_factor_count {K R M n c₀ G : ℕ} {d p : ℕ → ℕ} {w : ℕ → Bool}
    (hR : 0 < R) (hK : R ≤ K) (hG : 2 ≤ G)
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, p s+d s = s*K/R+c₀)
    (hmono : StrictMono p) (hw : ∀ t, w t = true ↔ ∃ s, p s = t)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a)
    (hM : (n+1)*R ≤ M*K) (T : Finset ℕ) :
    (T.image fun s => fac w (p s) n).card ≤
      M*fG ((G-1)*(K-R)/R+1) ((M-1)*(K-R)/R+2) := by
  have hM0 : 0 < M := by
    by_contra h
    have hz : M = 0 := by omega
    rw [hz, zero_mul] at hM
    nlinarith
  let code := fun s => ((carrySet K R M (s*K%R)).card, compressed K R M d s)
  have hdet : ∀ a ∈ T, ∀ b ∈ T, code a = code b → fac w (p a) n = fac w (p b) n := by
    intro a _ b _ hab
    have hk := congrArg Prod.fst hab
    have hc := congrArg Prod.snd hab
    exact fac_eq_of_phase hR hd hp hmono hw hM
      (carry_eq_of_card_eq hR (Nat.mod_lt _ hR) (Nat.mod_lt _ hR) hk)
      (block_eq_of_support_eq hd (support_eq_of_compressed hR hK hG hd hp hmono hsep hk hc))
  have hsub : T.image code ⊆ range M ×ˢ
      separatedSupports ((G-1)*(K-R)/R+1) ((M-1)*(K-R)/R+2) := by
    intro z hz
    obtain ⟨s, _, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (carrySet_card_lt hR (Nat.mod_lt _ hR) hM0),
      compressed_mem hR hK hG hd hp hmono hsep s⟩
  have hcount := (card_image_le_of_determined T _ _ hdet).trans (card_le_card hsub)
  rw [card_product, card_range] at hcount
  exact hcount.trans (Nat.mul_le_mul_left M (card_separatedSupports_le _ _))

/-- Both support counts in Lemma `lem:spacing`, with the same sharp floor-vector factor. -/
theorem double_step_factor_count {K R M n c₀ G : ℕ} {d p : ℕ → ℕ} {w : ℕ → Bool}
    (hR : 0 < R) (hK : R ≤ K) (hG : 2 ≤ G)
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, p s+d s = s*K/R+c₀)
    (hmono : StrictMono p) (hw : ∀ t, w t = true ↔ ∃ s, p s = t)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a)
    (hM : (n+1)*R ≤ M*K) (T : Finset ℕ) :
    (T.image fun s => fac w (p s) n).card ≤
      M*min (fG G M) (fG ((G-1)*(K-R)/R+1) ((M-1)*(K-R)/R+2)) := by
  have h1 := separated_prefix_count hR hd hsep hp hmono hw hM T
  have h2 := compressed_factor_count hR hK hG hd hp hmono hw hsep hM T
  by_cases hle : fG G M ≤ fG ((G-1)*(K-R)/R+1) ((M-1)*(K-R)/R+2)
  · simpa only [min_eq_left hle] using h1
  · simpa only [min_eq_right (le_of_not_ge hle)] using h2

end Collatz.FlatCycles.CompressedSpacing
