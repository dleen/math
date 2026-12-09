import DleenCollatz.FlatCycles.PrefixCount

/-!
# Paper 20: the phase-restricted prefix code

The key contains the mechanical floor vector (encoded by its carry count) and
the allowed defect positions. For each key, only subsets of that allowed set
need be counted. This is the weighted sum in `eq:prefix`.
-/

namespace Collatz.FlatCycles.PhaseEncoding

open Finset PrefixCount

/-- Unit-defect support in a length-`M` window. -/
def support (d : ℕ → ℕ) (s M : ℕ) : Finset ℕ :=
  (range M).filter fun j => d (s+j) = 1

/-- Allowed defect sites at an integer phase `r/R`, with support width `S/R`. -/
def allowed (K R M S r : ℕ) : Finset ℕ :=
  (range M).filter fun j => (r+j*K)%R < S

/-- The joint floor-vector / support key, retaining the half-open endpoint convention. -/
def key (K R M S r : ℕ) : ℕ × Finset ℕ :=
  ((carrySet K R M r).card, allowed K R M S r)

/-- All phase keys, without a coprimality assumption. -/
def keys (K R M S : ℕ) : Finset (ℕ × Finset ℕ) :=
  (range R).image (key K R M S)

/-- Sum over distinct keys, as in the manuscript's individual-period checks. -/
def budget (K R M S : ℕ) : ℕ := ∑ k ∈ keys K R M S, 2^k.2.card

theorem block_eq_of_support_eq {d : ℕ → ℕ} (hd : ∀ s, d s ≤ 1) {a b M : ℕ}
    (hs : support d a M = support d b M) : dblock d a M = dblock d b M := by
  apply dblock_eq_iff.mpr
  intro j hj
  have he : j ∈ support d a M ↔ j ∈ support d b M := by rw [hs]
  simp only [support, mem_filter, mem_range, hj, true_and] at he
  have ha := hd (a+j)
  have hb := hd (b+j)
  omega

theorem support_subset_allowed {d : ℕ → ℕ} {K R M S s : ℕ}
    (hphase : ∀ i, d i = 1 → i*K%R < S) :
    support d s M ⊆ allowed K R M S (s*K%R) := by
  intro j hj
  obtain ⟨hjM, hjd⟩ := mem_filter.mp hj
  apply mem_filter.mpr
  refine ⟨hjM, ?_⟩
  have hh := hphase (s+j) hjd
  have he : (s*K%R+j*K)%R = (s+j)*K%R := by
    simp only [add_mul, Nat.add_mod, Nat.mod_mod]
  rw [he]
  exact hh

/-- The weighted key sum bounds actual factors of every height-one floor schedule. -/
theorem factor_count {K R M n c₀ S : ℕ} {d p : ℕ → ℕ} {w : ℕ → Bool}
    (hR : 0 < R) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s, p s+d s = s*K/R+c₀) (hmono : StrictMono p)
    (hw : ∀ t, w t = true ↔ ∃ s, p s = t) (hM : (n+1)*R ≤ M*K)
    (hphase : ∀ i, d i = 1 → i*K%R < S) (T : Finset ℕ) :
    (T.image fun s => fac w (p s) n).card ≤ budget K R M S := by
  let code := fun s => (key K R M S (s*K%R), support d s M)
  have hdet : ∀ a ∈ T, ∀ b ∈ T, code a = code b → fac w (p a) n = fac w (p b) n := by
    intro a _ b _ hab
    have hk := congrArg (fun c => c.1.1) hab
    have hs := congrArg Prod.snd hab
    apply fac_eq_of_phase hR hd hp hmono hw hM
    · exact carry_eq_of_card_eq hR (Nat.mod_lt _ hR) (Nat.mod_lt _ hR) hk
    · exact block_eq_of_support_eq hd hs
  have hbound : (T.image code).card ≤
      ((keys K R M S).biUnion fun k => k.2.powerset.image fun b => (k,b)).card := by
    apply card_le_card
    intro c hc
    obtain ⟨s, _, rfl⟩ := mem_image.mp hc
    apply mem_biUnion.mpr
    refine ⟨key K R M S (s*K%R), mem_image.mpr ⟨s*K%R, mem_range.mpr (Nat.mod_lt _ hR), rfl⟩, ?_⟩
    exact mem_image.mpr ⟨support d s M, mem_powerset.mpr (support_subset_allowed hphase), rfl⟩
  have hsum : ((keys K R M S).biUnion fun k => k.2.powerset.image fun b => (k,b)).card ≤
      budget K R M S := by
    apply (card_biUnion_le).trans
    unfold budget
    apply sum_le_sum
    intro k _
    exact (card_image_le).trans_eq (card_powerset k.2)
  exact (card_image_le_of_determined T _ _ hdet).trans (hbound.trans hsum)

/-- Once a visit bound is known, each realized key has at most `2^N` lift choices. -/
theorem budget_le_keys_mul {K R M S N : ℕ}
    (hN : ∀ r < R, (allowed K R M S r).card ≤ N) :
    budget K R M S ≤ (keys K R M S).card*2^N := by
  apply (sum_le_card_nsmul (keys K R M S) (fun k => 2^k.2.card) (2^N) ?_).trans_eq (by simp)
  intro k hk
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
  exact Nat.pow_le_pow_right (by decide) (hN r (mem_range.mp hr))

end Collatz.FlatCycles.PhaseEncoding
