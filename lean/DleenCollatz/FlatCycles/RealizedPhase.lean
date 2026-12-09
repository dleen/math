import DleenCollatz.FlatCycles.ActualPrefixes

/-! # The weighted phase budget over keys actually realized by the starting phases -/

namespace Collatz.FlatCycles.PhaseEncoding
open Finset PrefixCount

/-- Only keys reached by the specified set of odd starting indices. -/
def realizedKeys (K R M S : ℕ) (T : Finset ℕ) : Finset (ℕ × Finset ℕ) :=
  T.image fun a => key K R M S (a*K%R)

/-- The precise realized-key weighted sum in `eq:prefix`. -/
def realizedBudget (K R M S : ℕ) (T : Finset ℕ) : ℕ :=
  ∑ k ∈ realizedKeys K R M S T, 2^k.2.card

theorem realizedKeys_subset {K R M S : ℕ} (hR : 0 < R) (T : Finset ℕ) :
    realizedKeys K R M S T ⊆ keys K R M S := by
  rintro k hk
  obtain ⟨a, _, rfl⟩ := mem_image.mp hk
  exact mem_image.mpr ⟨a*K%R, mem_range.mpr (Nat.mod_lt _ hR), rfl⟩

theorem realizedBudget_le_budget {K R M S : ℕ} (hR : 0 < R) (T : Finset ℕ) :
    realizedBudget K R M S T ≤ budget K R M S :=
  sum_le_sum_of_subset (realizedKeys_subset hR T)

theorem realized_factor_count {K R M n c₀ S : ℕ} {d p : ℕ → ℕ} {w : ℕ → Bool}
    (hR : 0 < R) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s, p s+d s = s*K/R+c₀) (hmono : StrictMono p)
    (hw : ∀ t, w t = true ↔ ∃ s, p s = t) (hM : (n+1)*R ≤ M*K)
    (hphase : ∀ i, d i = 1 → i*K%R < S) (T : Finset ℕ) :
    (T.image fun s => fac w (p s) n).card ≤ realizedBudget K R M S T := by
  let code := fun s => (key K R M S (s*K%R), support d s M)
  have hdet : ∀ a ∈ T, ∀ b ∈ T, code a = code b → fac w (p a) n = fac w (p b) n := by
    intro a _ b _ hab
    have hk := congrArg (fun c => c.1.1) hab
    have hs := congrArg Prod.snd hab
    apply fac_eq_of_phase hR hd hp hmono hw hM
    · exact carry_eq_of_card_eq hR (Nat.mod_lt _ hR) (Nat.mod_lt _ hR) hk
    · exact block_eq_of_support_eq hd hs
  have hbound : (T.image code).card ≤
      ((realizedKeys K R M S T).biUnion fun k => k.2.powerset.image fun b => (k,b)).card := by
    apply card_le_card
    intro c hc
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
    apply mem_biUnion.mpr
    refine ⟨key K R M S (s*K%R), mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    exact mem_image.mpr ⟨support d s M, mem_powerset.mpr (support_subset_allowed hphase), rfl⟩
  have hsum : ((realizedKeys K R M S T).biUnion fun k => k.2.powerset.image fun b => (k,b)).card ≤
      realizedBudget K R M S T := by
    apply (card_biUnion_le).trans
    unfold realizedBudget
    apply sum_le_sum
    intro k _
    exact (card_image_le).trans_eq (card_powerset k.2)
  exact (card_image_le_of_determined T _ _ hdet).trans (hbound.trans hsum)


/-- The realized sum has the same `2M·2^N` bound as its all-residue enlargement. -/
theorem realizedBudget_le {K R M S N : ℕ} (hR : 0 < R) (hM : 0 < M) (hS : S ≤ R)
    (hN : ∀ r < R, (allowed K R M S r).card ≤ N) (T : Finset ℕ) :
    realizedBudget K R M S T ≤ 2*M*2^N :=
  (realizedBudget_le_budget hR T).trans (budget_le hR hM hS hN)

end Collatz.FlatCycles.PhaseEncoding

namespace Collatz.FlatCycles.OddCycle
variable {R : ℕ} [NeZero R]

/-- Lemma `lem:phase`, with the sum restricted to distinct keys realized in the cycle. -/
theorem realized_phase_prefix_bound (C : OddCycle R) (i : ZMod R)
    {d : ℕ → ℕ} {n M S lo hi : ℕ}
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, C.clock i s+d s = s*C.period/R)
    (hphase : ∀ s, d s = 1 → s*C.period%R < S)
    (hM : (n+1)*R ≤ M*C.period)
    (hmem : ∀ j, C.state j ∈ Set.Icc lo hi) (hspan : hi-lo < 2^n) :
    R ≤ PhaseEncoding.realizedBudget C.period R M S (Finset.range R) := by
  have hh := PhaseEncoding.realized_factor_count (c₀ := 0) (NeZero.pos R) hd
    (fun s => by simpa only [Nat.add_zero] using hp s) (C.clock_strictMono i)
    (C.parityWord_ones i) hM hphase (Finset.range R)
  rwa [C.actual_factor_card i hmem hspan] at hh

end Collatz.FlatCycles.OddCycle
