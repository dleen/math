import DleenMath.IntervalEndpoints.Balanced
import DleenMath.IntervalEndpoints.GapHeights

/-!
# Mechanical tile encodings at multiplier five

The repeat length is measured in mechanical letters and the divisibility
length in calendar digits. The only combinatorial premise of the resulting
height bound is the 71/100 repeat at the requested scale.
-/

namespace DleenMath.IntervalEndpoints

/-- Length of the first `n` tiles in a binary coding. -/
def tilePrefixLength (w : ℕ → Bool) (ℓ : Bool → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, ℓ (w k)

theorem tilePrefixLength_succ (w : ℕ → Bool) (ℓ : Bool → ℕ) (n : ℕ) :
    tilePrefixLength w ℓ (n + 1) = tilePrefixLength w ℓ n + ℓ (w n) := by
  simp [tilePrefixLength, Finset.sum_range_succ]

private theorem tilePrefixLength_strictMono (w : ℕ → Bool) (ℓ : Bool → ℕ)
    (hℓ : ∀ b, 0 < ℓ b) : StrictMono (tilePrefixLength w ℓ) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [tilePrefixLength_succ]
    exact Nat.lt_add_of_pos_right (hℓ _)

/-- The digits in each complete tile of the prefix agree with its dictionary entry. -/
def HasBinaryTilePrefix (digits : ℕ → ℤ) (w : ℕ → Bool) (B : Bool → List Bool)
    (t : ℕ) : Prop :=
  ∀ n < t, ∀ k : Fin (B (w n)).length,
    digits (tilePrefixLength w (fun b => (B b).length) n + k.val) =
      if (B (w n)).get k then 1 else 0

/-- An equal length-`m` factor in the tile labels gives equal calendar
digits, all the way through the last tile of the factor. -/
theorem equal_tiles_equal_digits (digits : ℕ → ℤ) (w : ℕ → Bool)
    (B : Bool → List Bool) (t i j m : ℕ) (hi : i + m ≤ t) (hj : j + m ≤ t)
    (hp : HasBinaryTilePrefix digits w B t)
    (hm : ∀ k < m, w (i + k) = w (j + k)) :
    let N := tilePrefixLength w (fun b => (B b).length)
    N (j + m) - N j = N (i + m) - N i ∧
    ∀ k < N (i + m) - N i, digits (N j + k) = digits (N i + k) := by
  let N := tilePrefixLength w (fun b => (B b).length)
  have hstep (n : ℕ) : N (n + 1) = N n + (B (w n)).length :=
    tilePrefixLength_succ _ _ _
  have hmono : Monotone N := monotone_nat_of_le_succ fun n => by rw [hstep]; omega
  change N (j + m) - N j = N (i + m) - N i ∧
    ∀ k < N (i + m) - N i, digits (N j + k) = digits (N i + k)
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hprev⟩ := ih (by omega) (by omega) (fun k hk => hm k (by omega))
    have he := hm m (by omega)
    have hsi : N (i + (m + 1)) = N (i + m) + (B (w (i + m))).length := by
      rw [← Nat.add_assoc, hstep]
    have hsj : N (j + (m + 1)) = N (j + m) + (B (w (i + m))).length := by
      rw [← Nat.add_assoc, hstep, ← he]
    have hmi : N i ≤ N (i + m) := hmono (by omega)
    have hmj : N j ≤ N (j + m) := hmono (by omega)
    refine ⟨by omega, fun k hk => ?_⟩
    by_cases h : k < N (i + m) - N i
    · exact hprev k h
    · let u := k - (N (i + m) - N i)
      have hu : u < (B (w (i + m))).length := by dsimp [u]; omega
      have hxi : N i + k = N (i + m) + u := by dsimp [u]; omega
      have hxj : N j + k = N (j + m) + u := by dsimp [u]; omega
      rw [hxi, hxj]
      have hget (b b' : Bool) (hbb : b = b') (u : ℕ)
          (hu : u < (B b).length) (hu' : u < (B b').length) :
          (B b).get ⟨u, hu⟩ = (B b').get ⟨u, hu'⟩ := by subst b'; rfl
      rw [hp (i + m) (by omega) ⟨u, hu⟩,
        hp (j + m) (by omega) ⟨u, by simpa only [← he] using hu⟩,
        hget _ _ he u]

/-- The mechanical letter count telescopes to a difference of floors. -/
theorem mechanical_ones_telescopes (w : ℕ → Bool) (theta rho : ℝ)
    (hw : ∀ n, binaryLetter w n = lowerMechanical theta rho n) (i m : ℕ) :
    ones w i m = ⌊((i + m : ℕ) : ℝ) * theta + rho⌋ - ⌊(i : ℝ) * theta + rho⌋ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ones_succ, ih, hw, lowerMechanical, ← Nat.add_assoc, Nat.cast_add_one]
    ring

/-- Mechanical balance, measured against the original slope. -/
theorem mechanical_ones_discrepancy (w : ℕ → Bool) (theta rho : ℝ)
    (hw : ∀ n, binaryLetter w n = lowerMechanical theta rho n) (i m : ℕ) :
    |(ones w i m : ℝ) - theta * m| < 1 := by
  rw [mechanical_ones_telescopes w theta rho hw, Int.cast_sub]
  have h₁ := Int.floor_le ((i : ℝ) * theta + rho)
  have h₂ := Int.lt_floor_add_one ((i : ℝ) * theta + rho)
  have h₃ := Int.floor_le (((i + m : ℕ) : ℝ) * theta + rho)
  have h₄ := Int.lt_floor_add_one (((i + m : ℕ) : ℝ) * theta + rho)
  push_cast at *
  exact abs_lt.mpr ⟨by nlinarith only [h₁,h₄], by nlinarith only [h₂,h₃]⟩

theorem tilePrefixLength_sub_eq (w : ℕ → Bool) (ℓ : Bool → ℕ) (i m : ℕ) :
    (tilePrefixLength w ℓ (i + m) : ℝ) - tilePrefixLength w ℓ i =
      (ℓ false : ℝ) * m + ((ℓ true : ℝ) - ℓ false) * (ones w i m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, tilePrefixLength_succ, ones_succ, Int.cast_add, Nat.cast_add,
      Nat.cast_add_one]
    rcases h : w (i + m) with _ | _ <;>
      simp only [h, binaryLetter, Bool.false_eq_true, ite_false, ite_true,
        Int.cast_zero, Int.cast_one]
    all_goals linarith only [ih]

/-- Tile lengths differ from their mean-length model by at most the
difference of the two dictionary lengths. -/
theorem tilePrefixLength_discrepancy (w : ℕ → Bool) (ℓ : Bool → ℕ) (theta : ℝ)
    (hw : ∀ i m, |(ones w i m : ℝ) - theta * m| ≤ 1) (i m : ℕ) :
    |(tilePrefixLength w ℓ (i + m) : ℝ) - tilePrefixLength w ℓ i -
      ((1 - theta) * ℓ false + theta * ℓ true) * m| ≤ |(ℓ true : ℝ) - ℓ false| := by
  rw [tilePrefixLength_sub_eq]
  rw [show (ℓ false : ℝ) * m + ((ℓ true : ℝ) - ℓ false) * (ones w i m : ℝ) -
      ((1 - theta) * ℓ false + theta * ℓ true) * m =
      ((ℓ true : ℝ) - ℓ false) * ((ones w i m : ℝ) - theta * m) by ring, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (hw i m) (abs_nonneg ((ℓ true : ℝ) - ℓ false))

/-- A repeat among mechanical letters supplies the calendar witness of
`sturmian_height_of_early_repeat`, for arbitrary nonempty binary tiles. -/
theorem sturmian_tiles_height_at_repeat (z : ℤ) (hz : z ≠ 0)
    (w : ℕ → Bool) (B : Bool → List Bool) (theta : ℝ) (hB : ∀ b, 0 < (B b).length)
    (hw : ∀ i m, |(ones w i m : ℝ) - theta * m| ≤ 1)
    (t i j m : ℕ) (hij : i < j) (hjm : j + m ≤ t)
    (hj : (j : ℝ) ≤ (71 / 100 : ℝ) * m)
    (hm : ∀ k < m, w (i + k) = w (j + k))
    (hp : HasBinaryTilePrefix (carry 5 2 (ceilingOrbit 5 2 z)) w B t)
    (hθ0 : 0 ≤ theta) (hθ1 : theta ≤ 1) :
    let mu := (1 - theta) * (B false).length + theta * (B true).length
    let delta := |((B true).length : ℝ) - (B false).length|
    (Real.log 2 - (71 / 100 : ℝ) * Real.log (5 / 2 : ℝ)) * mu * m -
      (Real.log 2 + Real.log (5 / 2 : ℝ)) * delta <
        Real.log (|(z : ℝ)| + 1 / 3) := by
  let ℓ := fun b => (B b).length
  let N := tilePrefixLength w ℓ
  let mu := (1 - theta) * (ℓ false : ℝ) + theta * ℓ true
  let delta := |(ℓ true : ℝ) - ℓ false|
  have hmu : 0 ≤ mu := by dsimp [mu]; positivity
  have hstr := tilePrefixLength_strictMono w ℓ hB
  have hdiff : ((N (i + m) - N i : ℕ) : ℝ) = (N (i + m) : ℝ) - N i :=
    Nat.cast_sub (hstr.monotone (by omega))
  have hL : mu * m - delta ≤ ((N (i + m) - N i : ℕ) : ℝ) := by
    rw [hdiff]
    have h := (abs_le.mp (tilePrefixLength_discrepancy w ℓ theta hw i m)).1
    change -delta ≤ (N (i + m) : ℝ) - N i - mu * m at h
    linarith
  have hJ : (N j : ℝ) ≤ (71 / 100 : ℝ) * mu * m + delta := by
    have h := (abs_le.mp (tilePrefixLength_discrepancy w ℓ theta hw 0 j)).2
    simp only [Nat.zero_add, tilePrefixLength, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, sub_zero] at h
    change (N j : ℝ) - mu * j ≤ delta at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hj hmu]
  exact sturmian_height_of_early_repeat z hz mu delta m (N i) (N j) _ (hstr hij)
    hL hJ (equal_tiles_equal_digits _ w B t i j m (by omega) hjm hp hm).2

/-- A repeat bound on irrational lower mechanical words transfers to
every finite balanced prefix, with no change of lengths or indices. -/
theorem balanced_early_repeat_of_irrational_scale (w : ℕ → Bool) (A : ℕ)
    (hw : BalancedPrefix w (160 * A))
    (hscale : ∀ theta rho : ℝ, Irrational theta → 0 < theta → theta < 1 →
      ∃ m i j : ℕ, A ≤ m ∧ m ≤ 80 * A ∧ i < j ∧ 100 * j ≤ 71 * m ∧
        ∀ k < m, lowerMechanical theta rho (i + k) = lowerMechanical theta rho (j + k)) :
    ∃ m i j : ℕ, A ≤ m ∧ m ≤ 80 * A ∧ i < j ∧ 100 * j ≤ 71 * m ∧ j + m ≤ 160 * A ∧
      ∀ k < m, w (i + k) = w (j + k) := by
  obtain ⟨theta, rho, hirr, ht0, ht1, _, _, hrepr⟩ :=
    balanced_mechanical_representation w (160 * A) hw
  obtain ⟨m, i, j, hAm, hmA, hij, hj, hmatch⟩ := hscale theta rho hirr ht0 ht1
  have hbound : j + m ≤ 160 * A := by omega
  refine ⟨m, i, j, hAm, hmA, hij, hj, hbound, fun k hk => ?_⟩
  have he := hmatch k hk
  rw [← hrepr (i + k) (by omega), ← hrepr (j + k) (by omega)] at he
  unfold binaryLetter at he
  cases hi : w (i + k) <;> cases hj : w (j + k) <;> simp_all

/-- The linear logarithmic height bound at scale `A`, once the manuscript's
combinatorial repeat is available for that scale. -/
theorem sturmian_tiles_height_at_scale (z : ℤ) (hz : z ≠ 0)
    (w : ℕ → Bool) (B : Bool → List Bool) (theta : ℝ) (hB : ∀ b, 0 < (B b).length)
    (hθ0 : 0 ≤ theta) (hθ1 : theta ≤ 1)
    (hdisc : ∀ i m, |(ones w i m : ℝ) - theta * m| ≤ 1)
    (A : ℕ) (hp : HasBinaryTilePrefix (carry 5 2 (ceilingOrbit 5 2 z)) w B (160 * A))
    (hrepeat : ∃ m i j : ℕ, A ≤ m ∧ m ≤ 80 * A ∧ i < j ∧ 100 * j ≤ 71 * m ∧
      ∀ k < m, w (i + k) = w (j + k)) :
    let mu := (1 - theta) * (B false).length + theta * (B true).length
    let delta := |((B true).length : ℝ) - (B false).length|
    (Real.log 2 - (71 / 100 : ℝ) * Real.log (5 / 2 : ℝ)) * mu * A -
      (Real.log 2 + Real.log (5 / 2 : ℝ)) * delta <
        Real.log (|(z : ℝ)| + 1 / 3) := by
  obtain ⟨m, i, j, hAm, hmA, hij, hj, hm⟩ := hrepeat
  have hjR : (j : ℝ) ≤ (71 / 100 : ℝ) * m := by
    have h : (100 : ℝ) * j ≤ 71 * m := by exact_mod_cast hj
    linarith
  have hh := sturmian_tiles_height_at_repeat z hz w B theta hB hdisc (160 * A)
    i j m hij (by omega) hjR hm hp hθ0 hθ1
  have hAmR : (A : ℝ) ≤ m := by exact_mod_cast hAm
  have hmul : 0 ≤ (Real.log 2 - (71 / 100 : ℝ) * Real.log (5 / 2 : ℝ)) *
      ((1 - theta) * (B false).length + theta * (B true).length) :=
    mul_nonneg sturmian_height_gain_positive.le (by positivity)
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hAmR hmul) _).trans_lt hh

/-- If the slope has an integer numerator at denominator `q`, every
lower mechanical word repeats after `q) letters, even on a cut. -/
theorem lower_mechanical_exact_period (theta rho : ℝ) (q : ℕ) (p : ℤ)
    (hrat : (q : ℝ) * theta = p) :
    Function.Periodic (lowerMechanical theta rho) q := by
  intro n
  have h (k : ℕ) : ((k + q : ℕ) : ℝ) * theta + rho =
      ((k : ℝ) * theta + rho) + (p : ℝ) := by
    push_cast
    rw [add_mul, hrat]
    ring
  simp only [lowerMechanical, ← Nat.cast_add_one]
  rw [show n + q + 1 = n + 1 + q by omega, h (n + 1), h n,
    Int.floor_add_intCast, Int.floor_add_intCast]
  ring

/-- For rational slopes the scaled early-repeat witness holds
unconditionally at every scale at least twice the denominator. -/
theorem lower_mechanical_rational_early_repeat (theta rho : ℝ) (q A : ℕ) (p : ℤ)
    (hq : 0 < q) (hrat : (q : ℝ) * theta = p) (hA : 2 * q ≤ A) :
    ∃ m i j : ℕ, A ≤ m ∧ m ≤ 80 * A ∧ i < j ∧ 100 * j ≤ 71 * m ∧ j + m ≤ 160 * A ∧
      ∀ k < m, lowerMechanical theta rho (i + k) = lowerMechanical theta rho (j + k) := by
  refine ⟨A, 0, q, le_rfl, by omega, hq, by omega, by omega, fun k _ => ?_⟩
  simpa [Nat.add_comm] using (lower_mechanical_exact_period theta rho q p hrat k).symm

/-- No nonzero integer realizes an infinite periodic sequence of nonempty
binary tiles. The fixed second start supplies arbitrarily long calendar
repeats, independently of the two tile lengths. -/
theorem five_periodic_tiles_integer_excluded (z : ℤ) (hz : z ≠ 0)
    (w : ℕ → Bool) (B : Bool → List Bool) (hB : ∀ b, 0 < (B b).length)
    (q : ℕ) (hq : 0 < q) (hper : Function.Periodic w q)
    (hword : ∀ t, HasBinaryTilePrefix (carry 5 2 (ceilingOrbit 5 2 z)) w B t) : False := by
  let N := tilePrefixLength w (fun b => (B b).length)
  have h0 : N 0 = 0 := by simp [N, tilePrefixLength]
  have hstr : StrictMono N := tilePrefixLength_strictMono w _ hB
  have hlen (n : ℕ) : n ≤ N n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hstr (Nat.lt_succ_self n)))
  apply early_repetitions_exclude_integer z hz 1 (N q) (by norm_num)
  intro m
  have hmatch (k : ℕ) (_hk : k < m) : w (0 + k) = w (q + k) := by
    simpa only [Nat.zero_add, Nat.add_comm q k] using (hper k).symm
  have hdigits := equal_tiles_equal_digits _ w B (q + m) 0 q m (by omega) le_rfl
    (hword (q + m)) hmatch
  refine ⟨m, le_rfl, N 0, N q, N m, hstr hq, ?_, ?_, ?_⟩
  · have hr : (m : ℝ) ≤ N m := by exact_mod_cast hlen m
    linarith only [hr, show (0 : ℝ) ≤ N q by positivity]
  · have hm : (0 : ℝ) ≤ m := by positivity
    linarith only [hm]
  · intro k hk
    have hk' : k < N (0 + m) - N 0 := by simpa only [Nat.zero_add, h0, Nat.sub_zero] using hk
    exact hdigits.2 k hk'

/-- Infinite-tail exclusion at every rational lower mechanical slope,
including constant words. Reindexing the calendar at the first tile
applies this to any proposed tail. -/
theorem five_rational_mechanical_tiles_integer_excluded (z : ℤ) (hz : z ≠ 0)
    (w : ℕ → Bool) (B : Bool → List Bool) (hB : ∀ b, 0 < (B b).length)
    (theta rho : ℝ) (q : ℕ) (hq : 0 < q) (p : ℤ) (hrat : (q : ℝ) * theta = p)
    (hw : ∀ n, binaryLetter w n = lowerMechanical theta rho n)
    (hword : ∀ t, HasBinaryTilePrefix (carry 5 2 (ceilingOrbit 5 2 z)) w B t) : False := by
  refine five_periodic_tiles_integer_excluded z hz w B hB q hq ?_ hword
  intro n
  have h := lower_mechanical_exact_period theta rho q p hrat n
  rw [← hw, ← hw] at h
  unfold binaryLetter at h
  cases h₁ : w (n + q) <;> cases h₂ : w n <;> simp_all

end DleenMath.IntervalEndpoints
