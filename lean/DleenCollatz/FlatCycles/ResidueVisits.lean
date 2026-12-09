import DleenCollatz.FlatCycles.BreakBudget
import DleenCollatz.FlatCycles.RationalGrid

/-! # Certified occupation counts from a rational slope enclosure and finite breakpoints -/
namespace Collatz.FlatCycles.RotationCount
open RotationArc
noncomputable section

def phaseBin (q : ℕ) (x : ℝ) : ℕ := ⌊(q : ℝ)*Int.fract x⌋₊

theorem phaseBin_lt {q : ℕ} (hq : 0 < q) (x : ℝ) : phaseBin q x < q := by
  apply (Nat.floor_lt (by positivity)).mpr
  have hqR : (0 : ℝ) < q := by positivity
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hqR

/-- Exact discretization of a translated rational rotation; coprimality is unnecessary. -/
theorem rational_phaseBin (p : ℕ) {q : ℕ} (hq : 0 < q) (x : ℝ) (j : ℕ) :
    phaseBin q (x+j*((p : ℝ)/q)) = (phaseBin q x+j*p)%q := by
  have h₁ := grid_bin (p : ℤ) hq x j
  have h₀ := grid_bin (p : ℤ) hq x 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at h₀
  simp only [Int.cast_natCast] at h₁ h₀
  have hb (y : ℝ) : (phaseBin q y : ℤ) = ⌊(q : ℝ)*Int.fract y⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  rw [← hb] at h₁ h₀
  have hd : (q : ℤ) ∣ ((phaseBin q x+j*p : ℕ) : ℤ)-phaseBin q (x+j*((p : ℝ)/q)) := by
    refine ⟨⌊x+j*((p : ℝ)/q)⌋-⌊x⌋, ?_⟩
    push_cast
    nlinarith only [h₁, h₀]
  have hm := Int.modEq_iff_dvd.mpr hd
  change (phaseBin q (x+j*((p : ℝ)/q)) : ℤ) % (q : ℤ) =
    ((phaseBin q x+j*p : ℕ) : ℤ) % (q : ℤ) at hm
  have hmN : phaseBin q (x+j*((p : ℝ)/q))%q = (phaseBin q x+j*p)%q := by exact_mod_cast hm
  rwa [Nat.mod_eq_of_lt (phaseBin_lt hq _)] at hmN

/-- Real phases are covered by the same exact residue checker used for cycle prefixes. -/
theorem visits_le_allowed (p : ℕ) {q M S : ℕ} (hq : 0 < q) {s : ℝ}
    (hS : (q : ℝ)*s ≤ S) (x : ℝ) :
    leftArcVisitCount ((p : ℝ)/q) s x M ≤
      (PhaseEncoding.allowed p q M S (phaseBin q x)).card := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjM, hjs⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨hjM, ?_⟩
  rw [← rational_phaseBin p hq x j]
  apply (Nat.floor_lt (by positivity)).mpr
  exact (mul_lt_mul_of_pos_left hjs (Nat.cast_pos.mpr hq)).trans_le hS

/-- Checking the finitely many breakpoints controls every residue phase. -/
theorem allowed_bound_of_breaks {p q M S N : ℕ} (hq : 0 < q) (hM : 0 < M) (hS : S ≤ q)
    (hN : ∀ r ∈ PhaseEncoding.breaks p q M S, (PhaseEncoding.allowed p q M S r).card ≤ N)
    {r : ℕ} (hr : r < q) : (PhaseEncoding.allowed p q M S r).card ≤ N := by
  have hk : PhaseEncoding.key p q M S r ∈ PhaseEncoding.keys p q M S :=
    Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩
  have hb := PhaseEncoding.keys_subset_breakKeys hq hM hS hk
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hb
  have hecard := congrArg (fun k : ℕ × Finset ℕ => k.2.card) he
  change (PhaseEncoding.allowed p q M S a).card = (PhaseEncoding.allowed p q M S r).card at hecard
  rw [← hecard]
  exact hN a ha

/-- A finite breakpoint occupation certificate, transported from a rational lower slope. -/
theorem maxVisits_of_enclosure {p q M S N : ℕ} (hq : 0 < q) (hM : 0 < M) (hS : S ≤ q)
    {a s u e : ℝ} (ha : (p : ℝ)/q ≤ a)
    (hae : a-(p : ℝ)/q ≤ e) (hs : s ≤ u)
    (hwidth : (q : ℝ)*(u+M*e) ≤ S)
    (hN : ∀ r ∈ PhaseEncoding.breaks p q M S, (PhaseEncoding.allowed p q M S r).card ≤ N) :
    maxVisits a M s ≤ N := by
  apply (max_le_iff _ _ _ _).mpr
  intro x
  have hδ : 0 ≤ a-(p : ℝ)/q := sub_nonneg.mpr ha
  have hab : a = (p : ℝ)/q+(a-(p : ℝ)/q) := by ring
  have ht := transported_visits (s := s) (J := M) (m := M) hδ hab le_rfl x
  have hw : (q : ℝ)*(s+(M : ℝ)*(a-(p : ℝ)/q)) ≤ S := by
    have hh := mul_le_mul_of_nonneg_left hae (Nat.cast_nonneg (α := ℝ) M)
    have hh' := mul_le_mul_of_nonneg_left (add_le_add hs hh) (Nat.cast_nonneg (α := ℝ) q)
    exact hh'.trans hwidth
  exact ht.trans ((visits_le_allowed p hq hw _).trans
    (allowed_bound_of_breaks hq hM hS hN (phaseBin_lt hq _)))

/-- Residue support counts for the actual rational cycle slope are real rotation counts. -/
theorem allowed_eq_visits {K R M S r : ℕ} (hR : 0 < R) :
    (PhaseEncoding.allowed K R M S r).card =
      leftArcVisitCount ((K : ℝ)/R) ((S : ℝ)/R) ((r : ℝ)/R) M := by
  unfold PhaseEncoding.allowed leftArcVisitCount
  congr 1
  ext j
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [show (r : ℝ)/R+(j : ℝ)*((K : ℝ)/R) = ((r+j*K : ℕ) : ℝ)/R by push_cast; ring,
    Int.fract_div_natCast_eq_div_natCast_mod, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hR)]
  exact_mod_cast Iff.rfl

end
end Collatz.FlatCycles.RotationCount
