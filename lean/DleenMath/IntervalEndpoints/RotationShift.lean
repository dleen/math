import DleenMath.IntervalEndpoints.Balanced
import Mathlib.Algebra.Order.Floor.Div

/-!
# A shift of a mechanical rotation word

The separation argument takes two unimodular approximants with errors
of opposite signs. The count is uniform in the intercept and includes
phases at the half-open cuts.
-/

namespace DleenMath.IntervalEndpoints

/-- Best-approximation separation from two consecutive unimodular
approximants. The numerators may be signed. -/
theorem rotation_lattice_separation (theta : ℝ) (q Q : ℕ) (p P : ℤ)
    (hq : 0 < q) (hQ : 0 < Q)
    (hdet : (q : ℤ) * P - Q * p = 1 ∨ (q : ℤ) * P - Q * p = -1)
    (hop : ((q : ℝ) * theta - p) * ((Q : ℝ) * theta - P) < 0)
    (h : ℕ) (hh : 0 < h) (hhQ : h < Q) (z : ℤ) :
    |(q : ℝ) * theta - p| ≤ |(h : ℝ) * theta - z| := by
  let u := (q : ℝ) * theta - p
  let v := (Q : ℝ) * theta - P
  let det := (q : ℤ) * P - Q * p
  let a := det * (h * P - Q * z)
  let b := det * (q * z - h * p)
  have hd2 : det * det = 1 := by
    change det = 1 ∨ det = -1 at hdet
    rcases hdet with hd | hd <;> norm_num [hd]
  have ht : a * (q : ℤ) + b * (Q : ℤ) = h := by
    calc
      _ = (h : ℤ) * (det * det) := by dsimp [a, b, det]; ring
      _ = h := by rw [hd2, mul_one]
  have hz : a * p + b * P = z := by
    calc
      _ = z * (det * det) := by dsimp [a, b, det]; ring
      _ = z := by rw [hd2, mul_one]
  have herr : (h : ℝ) * theta - z = (a : ℝ) * u + (b : ℝ) * v := by
    have htr : (a : ℝ) * q + (b : ℝ) * Q = h := by exact_mod_cast ht
    have hzr : (a : ℝ) * p + (b : ℝ) * P = z := by exact_mod_cast hz
    dsimp [u, v]
    linear_combination -htr * theta + hzr
  have han : a ≠ 0 := by
    intro ha
    have hb : 0 < b := by
      by_contra! hb
      nlinarith only [ht, ha, hb, show (Q : ℤ) ≥ 0 by positivity, show (h : ℤ) > 0 by exact_mod_cast hh]
    have hhQr : (h : ℤ) < Q := by exact_mod_cast hhQ
    nlinarith only [ht, ha, show (b : ℤ) ≥ 1 by omega, hhQr, show (Q : ℤ) ≥ 0 by positivity]
  have hab : a * b ≤ 0 := by
    rcases lt_or_gt_of_ne han with ha | ha
    · have hb : 0 < b := by
        by_contra! hb
        have hna := mul_nonpos_of_nonpos_of_nonneg ha.le (show 0 ≤ (q : ℤ) by positivity)
        have hnb := mul_nonpos_of_nonpos_of_nonneg hb (show 0 ≤ (Q : ℤ) by positivity)
        omega
      exact mul_nonpos_of_nonpos_of_nonneg ha.le hb.le
    · have hb : b ≤ 0 := by
        by_contra! hb
        have hna := mul_nonneg ha.le (show 0 ≤ (q : ℤ) by positivity)
        have hnb := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ b by omega)
          (show 0 ≤ (Q : ℤ) by positivity)
        have hhQr : (h : ℤ) < Q := by exact_mod_cast hhQ
        omega
      exact mul_nonpos_of_nonneg_of_nonpos ha.le hb
  have habr : (a : ℝ) * b ≤ 0 := by exact_mod_cast hab
  have hpos : 0 ≤ ((a : ℝ) * u) * ((b : ℝ) * v) := by
    convert mul_nonneg_of_nonpos_of_nonpos habr (show u * v ≤ 0 from hop.le) using 1; ring
  have haabs : (1 : ℝ) ≤ |(a : ℝ)| := by
    exact_mod_cast Int.le_abs_of_dvd han (one_dvd a)
  change |u| ≤ _
  rw [herr]
  calc
    |u| ≤ |(a : ℝ) * u| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right haabs (abs_nonneg u)
    _ ≤ _ := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), sq_abs, sq_abs]
      nlinarith only [hpos, sq_nonneg ((b : ℝ) * v)]

private theorem floor_shift_hit_diameter (x y e : ℝ)
    (hx : ⌊x + e⌋ ≠ ⌊x⌋) (hy : ⌊y + e⌋ ≠ ⌊y⌋) :
    |Int.fract y - Int.fract x| < |e| := by
  have hhit (z : ℝ) (hz : ⌊z + e⌋ ≠ ⌊z⌋) : ⌊Int.fract z + e⌋ ≠ 0 := by
    intro hf
    apply hz
    have h : z + e = (Int.fract z + e) + (⌊z⌋ : ℝ) := by rw [Int.fract]; ring
    rw [h, Int.floor_add_intCast, hf, zero_add]
  have hx' := hhit x hx
  have hy' := hhit y hy
  have hxe := Int.fract_nonneg x
  have hye := Int.fract_nonneg y
  have hxu := Int.fract_lt_one x
  have hyu := Int.fract_lt_one y
  rcases le_or_gt 0 e with hp | hp
  · have hxl : 1 ≤ Int.fract x + e := by
      by_contra! hl
      exact hx' (Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith))
    have hyl : 1 ≤ Int.fract y + e := by
      by_contra! hl
      exact hy' (Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith))
    rw [abs_of_nonneg hp]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hxl : Int.fract x + e < 0 := by
      by_contra! hl
      exact hx' (Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith))
    have hyl : Int.fract y + e < 0 := by
      by_contra! hl
      exact hy' (Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith))
    rw [abs_of_neg hp]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem separated_range_card (T Q : ℕ) (hQ : 0 < Q) (S : Finset ℕ)
    (hsub : S ⊆ Finset.range T) (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → Q ≤ j - i) :
    S.card ≤ T ⌈/⌉ Q := by
  have hT : T ≤ Q * (T ⌈/⌉ Q) := (ceilDiv_le_iff_le_mul hQ).mp le_rfl
  rw [← Finset.card_range (T ⌈/⌉ Q)]
  apply Finset.card_le_card_of_injOn (fun n => n / Q)
  · intro n hn
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ).mpr
      ((Finset.mem_range.mp (hsub hn)).trans_le (by simpa [Nat.mul_comm] using hT)))
  · intro i hi j hj heq
    have him := Nat.mod_lt i hQ
    have hjm := Nat.mod_lt j hQ
    have hie := Nat.mod_add_div i Q
    have hje := Nat.mod_add_div j Q
    change i / Q = j / Q at heq
    rw [heq] at hie
    rcases lt_trichotomy i j with hij | he | hji
    · have := hsep i hi j hj hij
      omega
    · exact he
    · have := hsep j hj i hi hji
      omega

/-- A shift by an approximant has at most two cut hits per interval
of length equal to the separating denominator. -/
theorem lower_mechanical_shift_discrepancies (theta rho : ℝ) (q Q : ℕ) (p : ℤ)
    (hQ : 0 < Q)
    (hsep : ∀ h : ℕ, 0 < h → h < Q → ∀ z : ℤ,
      |(q : ℝ) * theta - p| ≤ |(h : ℝ) * theta - z|)
    (a T : ℕ) :
    ((Finset.range T).filter (fun k =>
      lowerMechanical theta rho (a + k) ≠ lowerMechanical theta rho (a + k + q))).card ≤
      2 * (T ⌈/⌉ Q) := by
  classical
  let e := (q : ℝ) * theta - p
  let x := fun n : ℕ => (n : ℝ) * theta + rho
  let S := fun off : ℕ => (Finset.range T).filter (fun k =>
    ⌊x (a + k + off) + e⌋ ≠ ⌊x (a + k + off)⌋)
  have hcard (off : ℕ) : (S off).card ≤ T ⌈/⌉ Q := by
    apply separated_range_card T Q hQ _ (Finset.filter_subset _ _)
    intro i hi j hj hij
    by_contra! hh
    have hc := floor_shift_hit_diameter (x (a + i + off)) (x (a + j + off)) e
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hz : Int.fract (x (a + j + off)) - Int.fract (x (a + i + off)) =
        ((j - i : ℕ) : ℝ) * theta - (⌊x (a + j + off)⌋ - ⌊x (a + i + off)⌋ : ℤ) := by
      simp only [Int.fract, x, Nat.cast_add, Nat.cast_sub hij.le, Int.cast_sub]
      ring
    rw [hz] at hc
    exact (not_lt_of_ge (hsep (j - i) (by omega) hh _)) hc
  have hfloor (n : ℕ) : ⌊x (n + q)⌋ = ⌊x n + e⌋ + p := by
    have h : x (n + q) = (x n + e) + (p : ℝ) := by simp only [x, e, Nat.cast_add]; ring
    rw [h, Int.floor_add_intCast]
  have hsub : (Finset.range T).filter (fun k =>
      lowerMechanical theta rho (a + k) ≠ lowerMechanical theta rho (a + k + q)) ⊆ S 0 ∪ S 1 := by
    intro k hk
    obtain ⟨hkT, hk⟩ := Finset.mem_filter.mp hk
    by_contra hn
    have h0 : ⌊x (a + k) + e⌋ = ⌊x (a + k)⌋ := by
      by_contra heq
      exact hn (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hkT, by simpa using heq⟩)))
    have h1 : ⌊x (a + k + 1) + e⌋ = ⌊x (a + k + 1)⌋ := by
      by_contra heq
      exact hn (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hkT, heq⟩)))
    apply hk
    simp only [lowerMechanical, ← Nat.cast_add_one]
    change ⌊x (a + k + 1)⌋ - ⌊x (a + k)⌋ = ⌊x (a + k + q + 1)⌋ - ⌊x (a + k + q)⌋
    rw [show a + k + q + 1 = a + k + 1 + q by omega, hfloor, hfloor, h0, h1]
    ring
  calc
    _ ≤ (S 0 ∪ S 1).card := Finset.card_le_card hsub
    _ ≤ (S 0).card + (S 1).card := Finset.card_union_le _ _
    _ ≤ 2 * (T ⌈/⌉ Q) := by
      have h₀ := hcard 0
      have h₁ := hcard 1
      omega

/-- The manuscript's lower-word bound in terms of the consecutive
approximant data used by its proof. -/
theorem lower_mechanical_shift_unimodular (theta rho : ℝ) (q Q : ℕ) (p P : ℤ)
    (hq : 0 < q) (hQ : 0 < Q)
    (hdet : (q : ℤ) * P - Q * p = 1 ∨ (q : ℤ) * P - Q * p = -1)
    (hop : ((q : ℝ) * theta - p) * ((Q : ℝ) * theta - P) < 0)
    (a T : ℕ) :
    ((Finset.range T).filter (fun k =>
      lowerMechanical theta rho (a + k) ≠ lowerMechanical theta rho (a + k + q))).card ≤
      2 * (T ⌈/⌉ Q) :=
  lower_mechanical_shift_discrepancies theta rho q Q p hQ
    (rotation_lattice_separation theta q Q p P hq hQ hdet hop) a T

/-- If the separating denominator is large at scale `A`, there is at most
one phase crossing on the first `4A+1` floor comparisons. One side of
that crossing gives the manuscript's 71/100 witness. -/
theorem lower_mechanical_early_repeat_of_large_denominator (theta rho : ℝ)
    (q Q A : ℕ) (p P : ℤ) (hq : 0 < q) (hA : 4 * q ≤ A) (hQ : 4 * A + 1 ≤ Q)
    (hdet : (q : ℤ) * P - Q * p = 1 ∨ (q : ℤ) * P - Q * p = -1)
    (hop : ((q : ℝ) * theta - p) * ((Q : ℝ) * theta - P) < 0) :
    ∃ m i j : ℕ, A ≤ m ∧ m ≤ 80 * A ∧ i < j ∧ 100 * j ≤ 71 * m ∧ j + m ≤ 160 * A ∧
      ∀ k < m, lowerMechanical theta rho (i + k) = lowerMechanical theta rho (j + k) := by
  let e := (q : ℝ) * theta - p
  let x := fun n : ℕ => (n : ℝ) * theta + rho
  let hit := fun n => ⌊x n + e⌋ ≠ ⌊x n⌋
  have hsep (i j : ℕ) (hij : i < j) (hj : j ≤ 4 * A) (hi : hit i) (h : hit j) : False := by
    have hz : Int.fract (x j) - Int.fract (x i) =
        ((j - i : ℕ) : ℝ) * theta - (⌊x j⌋ - ⌊x i⌋ : ℤ) := by
      simp only [Int.fract, x, Nat.cast_sub hij.le, Int.cast_sub]
      ring
    have hd := floor_shift_hit_diameter (x i) (x j) e hi h
    rw [hz] at hd
    exact (not_lt_of_ge (rotation_lattice_separation theta q Q p P hq (by omega) hdet
      hop (j - i) (by omega) (by omega) _)) hd
  have hfloor (n : ℕ) : ⌊x (n + q)⌋ = ⌊x n + e⌋ + p := by
    have h : x (n + q) = (x n + e) + (p : ℝ) := by simp only [x, e, Nat.cast_add]; ring
    rw [h, Int.floor_add_intCast]
  have hmatch (n : ℕ) (hn : ¬ hit n) (hs : ¬ hit (n + 1)) :
      lowerMechanical theta rho n = lowerMechanical theta rho (n + q) := by
    have he₀ : ⌊x n + e⌋ = ⌊x n⌋ := not_not.mp hn
    have he₁ : ⌊x (n + 1) + e⌋ = ⌊x (n + 1)⌋ := not_not.mp hs
    simp only [lowerMechanical, ← Nat.cast_add_one]
    change ⌊x (n + 1)⌋ - ⌊x n⌋ = ⌊x (n + q + 1)⌋ - ⌊x (n + q)⌋
    rw [show n + q + 1 = n + 1 + q by omega, hfloor, hfloor, he₀, he₁]
    ring
  by_cases hfirst : ∃ u ≤ A, hit u
  · obtain ⟨u, hu, huhit⟩ := hfirst
    refine ⟨3 * A - 1, A + 1, A + 1 + q, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro k hk
    rw [show A + 1 + q + k = A + 1 + k + q by omega]
    exact hmatch _ (fun h => hsep u _ (by omega) (by omega) huhit h)
      (fun h => hsep u _ (by omega) (by omega) huhit h)
  · push Not at hfirst
    refine ⟨A, 0, q, le_rfl, by omega, hq, by omega, by omega, fun k hk => ?_⟩
    rw [Nat.zero_add, Nat.add_comm q k]
    exact hmatch k (hfirst k (by omega)) (hfirst (k + 1) (by omega))

/-- Upper mechanical coding with its closed-cut convention. -/
noncomputable def upperMechanical (theta rho : ℝ) (n : ℕ) : ℤ :=
  ⌈((n : ℝ) + 1) * theta + rho⌉ - ⌈(n : ℝ) * theta + rho⌉

/-- The same count for upper words, by reflection of the phase. -/
theorem upper_mechanical_shift_unimodular (theta rho : ℝ) (q Q : ℕ) (p P : ℤ)
    (hq : 0 < q) (hQ : 0 < Q)
    (hdet : (q : ℤ) * P - Q * p = 1 ∨ (q : ℤ) * P - Q * p = -1)
    (hop : ((q : ℝ) * theta - p) * ((Q : ℝ) * theta - P) < 0)
    (a T : ℕ) :
    ((Finset.range T).filter (fun k =>
      upperMechanical theta rho (a + k) ≠ upperMechanical theta rho (a + k + q))).card ≤
      2 * (T ⌈/⌉ Q) := by
  have hd : (q : ℤ) * -P - Q * -p = 1 ∨ (q : ℤ) * -P - Q * -p = -1 := by
    rcases hdet with h | h
    · right; linarith only [h]
    · left; linarith only [h]
  have hs : ((q : ℝ) * -theta - (-p : ℤ)) * ((Q : ℝ) * -theta - (-P : ℤ)) < 0 := by
    push_cast
    convert hop using 1
    ring
  have hu (n : ℕ) : upperMechanical theta rho n = -lowerMechanical (-theta) (-rho) n := by
    unfold upperMechanical lowerMechanical
    rw [show ((n : ℝ) + 1) * -theta + -rho = -(((n : ℝ) + 1) * theta + rho) by ring,
      show (n : ℝ) * -theta + -rho = -((n : ℝ) * theta + rho) by ring]
    rw [Int.floor_neg, Int.floor_neg]
    ring
  simpa only [hu, ne_eq, neg_inj] using
    lower_mechanical_shift_unimodular (-theta) (-rho) q Q (-p) (-P) hq hQ hd hs a T

end DleenMath.IntervalEndpoints
