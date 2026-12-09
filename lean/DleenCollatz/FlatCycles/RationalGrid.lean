import DleenCollatz.FlatCycles.RotationCount

/-! # Reduced rational grids and the uniform visit bound in Lemma `lem:grid` -/

namespace Collatz.FlatCycles.RotationCount
open RotationArc
open scoped BigOperators
noncomputable section

theorem grid_bin (p : ℤ) {q : ℕ} (hq : 0 < q) (x : ℝ) (j : ℕ) :
    ⌊(q : ℝ)*Int.fract (x+j*((p : ℝ)/q))⌋ =
      ⌊(q : ℝ)*x⌋+(j : ℤ)*p-(q : ℤ)*⌊x+j*((p : ℝ)/q)⌋ := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have he : (q : ℝ)*Int.fract (x+j*((p : ℝ)/q)) =
      (q : ℝ)*x+((j : ℤ)*p : ℤ)-((q : ℤ)*⌊x+j*((p : ℝ)/q)⌋ : ℤ) := by
    push_cast
    unfold Int.fract
    field_simp
  rw [he, Int.floor_sub_intCast, Int.floor_add_intCast]

/-- Distinct points of a reduced `q`-grid occupy distinct bins of width `1/q`,
including for a translated grid and at bin endpoints. -/
theorem grid_bins_injective (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime (q : ℤ) p) (x : ℝ) :
    Set.InjOn (fun j : ℕ => ⌊(q : ℝ)*Int.fract (x+j*((p : ℝ)/q))⌋₊)
      (↑(Finset.range q) : Set ℕ) := by
  intro a ha b hb hab
  have ha' : a < q := Finset.mem_range.mp ha
  have hb' : b < q := Finset.mem_range.mp hb
  have he := congrArg (fun n : ℕ => (n : ℤ)) hab
  rw [Int.natCast_floor_eq_floor (by positivity), Int.natCast_floor_eq_floor (by positivity),
    grid_bin p hq, grid_bin p hq] at he
  have hd : (q : ℤ) ∣ ((b : ℤ)-a)*p := by
    refine ⟨⌊x+b*((p : ℝ)/q)⌋-⌊x+a*((p : ℝ)/q)⌋, ?_⟩
    nlinarith
  have hm := Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_right hd)
  change (a : ℤ) % (q : ℤ) = (b : ℤ) % (q : ℤ) at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha'),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb')] at hm
  exact_mod_cast hm

/-- A translated reduced grid has at most `⌈sq⌉` visits to `[0,s)`. -/
theorem rational_grid (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime (q : ℤ) p) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    leftArcVisitCount ((p : ℝ)/q) s x q ≤ ⌈s*q⌉₊ := by
  let f := fun j : ℕ => ⌊(q : ℝ)*Int.fract (x+j*((p : ℝ)/q))⌋₊
  apply le_trans (b := (Finset.range ⌈s*q⌉₊).card) ?_ (by simp)
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    obtain ⟨_, hjs⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_range.mpr
    apply Nat.floor_lt_ceil_of_lt_of_pos
    · nlinarith [show (0 : ℝ) < q by positivity]
    · positivity
  · exact (grid_bins_injective p hq hcop x).mono (Finset.filter_subset _ _)

private theorem fract_add_bound (x t : ℝ) (ht : 0 ≤ t) :
    Int.fract (x+t) ≤ Int.fract x+t := by
  have hfr : Int.fract t ≤ t := by
    rw [Int.fract]
    exact sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr ht)
  linarith [Int.fract_add_le x t]

/-- One full block of a near-rational rotation. The slope error spans less than
one grid spacing; its sign is absorbed into the initial phase. -/
theorem near_rational_block (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime (q : ℤ) p) {b s : ℝ} (hs : 0 < s)
    (herr : |b-(p : ℝ)/q| < 1/(q : ℝ)^2) (x : ℝ) :
    leftArcVisitCount b s x q ≤ ⌈s*q⌉₊+1 := by
  let δ := |b-(p : ℝ)/q|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hqR : (0 : ℝ) < q := by positivity
  have hwide : (s+q*δ)*q ≤ s*q+1 := by
    have hh := (lt_div_iff₀ (sq_pos_of_pos hqR)).mp herr
    dsimp [δ]
    nlinarith
  have hceil : ⌈(s+q*δ)*q⌉₊ ≤ ⌈s*q⌉₊+1 := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith [Nat.le_ceil (s*(q : ℝ))]
  by_cases hsign : (p : ℝ)/q ≤ b
  · have he : b = (p : ℝ)/q+δ := by dsimp [δ]; rw [abs_of_nonneg (sub_nonneg.mpr hsign)]; ring
    exact (transported_visits hδ he le_rfl x).trans
      ((rational_grid p hq hcop (by positivity) _).trans hceil)
  · have hsign' : b ≤ (p : ℝ)/q := le_of_not_ge hsign
    have he : (p : ℝ)/q = b+δ := by dsimp [δ]; rw [abs_of_nonpos (sub_nonpos.mpr hsign')]; ring
    have hvisit : leftArcVisitCount b s x q ≤
        leftArcVisitCount ((p : ℝ)/q) (s+q*δ) x q := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjrange, hjphase⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hjrange, ?_⟩
      have hjq : (j : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.mp hjrange).le
      have hh := fract_add_bound (x+j*b) (j*δ) (by positivity)
      rw [show x+j*b+j*δ = x+j*((p : ℝ)/q) by rw [he]; ring] at hh
      nlinarith
    exact hvisit.trans ((rational_grid p hq hcop (by positivity) _).trans hceil)

/-- Splitting a forward rotation segment preserves the starting phase of its tail. -/
theorem visits_add (b s x : ℝ) (n m : ℕ) :
    leftArcVisitCount b s x (n+m) =
      leftArcVisitCount b s x n+leftArcVisitCount b s (x+n*b) m := by
  simp only [leftArcVisitCount, Finset.card_filter, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_add]
  congr 3; ring

theorem visits_mono_length (b s x : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    leftArcVisitCount b s x n ≤ leftArcVisitCount b s x m := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hnm))

/-- A uniform bound for one block implies the ceiling-times-block bound for any length. -/
theorem visits_le_blocks {b s : ℝ} {q B : ℕ} (hq : 0 < q)
    (hblock : ∀ x, leftArcVisitCount b s x q ≤ B) (m : ℕ) (x : ℝ) :
    leftArcVisitCount b s x m ≤ ⌈(m : ℝ)/q⌉₊*B := by
  have hqR : (0 : ℝ) < q := by positivity
  have hpad : m ≤ ⌈(m : ℝ)/q⌉₊*q := by
    have hh := (div_le_iff₀ hqR).mp (Nat.le_ceil ((m : ℝ)/q))
    exact_mod_cast hh
  have hall (k : ℕ) : ∀ y, leftArcVisitCount b s y (k*q) ≤ k*B := by
    induction k with
    | zero => intro y; simp [leftArcVisitCount]
    | succ k ih =>
      intro y
      rw [Nat.succ_mul, visits_add]
      have h₁ := ih y
      have h₂ := hblock (y+(k*q : ℕ)*b)
      nlinarith
  exact (visits_mono_length b s x hpad).trans (hall _ x)

/-- Lemma `lem:grid`, the reduced-rational `q`-grid visit bound.
The coprimality condition is the integer Bezout formulation of `(p,q)=1`.
The statement also allows widths at least one. -/
theorem reduced_rational_grid (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime (q : ℤ) p) {b s : ℝ} (hs : 0 < s)
    (herr : |b-(p : ℝ)/q| < 1/(q : ℝ)^2) (m : ℕ) :
    maxVisits b m s ≤ ⌈(m : ℝ)/q⌉₊*(⌈s*q⌉₊+1) := by
  apply (max_le_iff _ _ _ _).mpr
  exact visits_le_blocks hq (near_rational_block p hq hcop hs herr) m

end
end Collatz.FlatCycles.RotationCount
