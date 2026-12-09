import Mathlib
import DleenCollatz.FlatCycles.RotationArc

/-! # Paper 20: uniform maximum counts and moving the rotation slope -/

namespace Collatz.FlatCycles.RotationCount

open RotationArc

noncomputable section

/-- The largest number of visits to a half-open arc, maximizing over all phases. -/
def maxVisits (a : ℝ) (m : ℕ) (s : ℝ) : ℕ :=
  sSup (Set.range fun x => leftArcVisitCount a s x m)

theorem visit_le_length (a s x : ℝ) (m : ℕ) : leftArcVisitCount a s x m ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private theorem visits_bddAbove (a s : ℝ) (m : ℕ) :
    BddAbove (Set.range fun x => leftArcVisitCount a s x m) :=
  ⟨m, by rintro _ ⟨x, rfl⟩; exact visit_le_length a s x m⟩

theorem visit_le_max (a s x : ℝ) (m : ℕ) : leftArcVisitCount a s x m ≤ maxVisits a m s :=
  le_csSup (visits_bddAbove a s m) ⟨x, rfl⟩

theorem max_le_iff (a s : ℝ) (m N : ℕ) :
    maxVisits a m s ≤ N ↔ ∀ x, leftArcVisitCount a s x m ≤ N := by
  constructor
  · intro h x
    exact (visit_le_max a s x m).trans h
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    exact h x

theorem max_mono_width (a : ℝ) (m : ℕ) {s t : ℝ} (hst : s ≤ t) :
    maxVisits a m s ≤ maxVisits a m t := by
  apply (max_le_iff _ _ _ _).mpr
  intro x
  apply le_trans (b := leftArcVisitCount a t x m) ?_ (visit_le_max _ _ _ _)
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
    ((Finset.mem_filter.mp hi).2).trans_le hst⟩

private theorem fract_add_nonneg_le (x t : ℝ) (ht : 0 ≤ t) :
    Int.fract (x+t) ≤ Int.fract x+t := by
  have hf : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht
  have hfr : Int.fract t ≤ t := by
    simp only [Int.fract]
    have hh : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast hf
    exact sub_le_self _ hh
  have hh := Int.fract_add_le x t
  linarith

/-- A direct injection of visited positions after changing the slope. -/
theorem transported_visits {a b δ s : ℝ} {J m : ℕ}
    (hδ : 0 ≤ δ) (hab : a = b+δ) (hJ : J ≤ m) (x : ℝ) :
    leftArcVisitCount a s x J ≤ leftArcVisitCount b (s+m*δ) (x+m*δ) m := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjJ, hjphase⟩ := Finset.mem_filter.mp hj
  have hjm : j < m := (Finset.mem_range.mp hjJ).trans_le hJ
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, ?_⟩
  have hjR : (j : ℝ) ≤ m := by exact_mod_cast hjm.le
  have hshift : 0 ≤ ((m : ℝ)-j)*δ := mul_nonneg (sub_nonneg.mpr hjR) hδ
  have hbound := fract_add_nonneg_le (x+j*a) (((m : ℝ)-j)*δ) hshift
  have he : x+j*a+((m : ℝ)-j)*δ = x+m*δ+j*b := by rw [hab]; ring
  rw [he] at hbound
  have ht : ((m : ℝ)-j)*δ ≤ m*δ := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  linarith

/-- Lemma `lem:grid`, first inequality, uniformly over the initial phase. -/
theorem moving_slope {a b Δ d : ℝ} {R J m : ℕ}
    (hR : 0 < R) (hΔ : 0 ≤ Δ) (hΔd : Δ ≤ d)
    (hab : a = b+Δ/R) (hJ : J ≤ m) (s : ℝ) :
    maxVisits a J s ≤ maxVisits b m (s+m*d/R) := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  apply (max_le_iff _ _ _ _).mpr
  intro x
  have ht := transported_visits (s := s) (div_nonneg hΔ hRp.le) hab hJ x
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hw : s+m*(Δ/R) ≤ s+m*d/R := by
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΔd hRp.le) hm
    simpa only [mul_div_assoc, add_comm] using add_le_add_left hh s
  exact ht.trans ((visit_le_max _ _ _ _).trans (max_mono_width b m hw))

end
end Collatz.FlatCycles.RotationCount
