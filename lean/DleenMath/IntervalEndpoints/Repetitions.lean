import DleenMath.IntervalEndpoints.Canonical
import DleenMath.IntervalEndpoints.Moving

/-!
# Elementary repetition bounds for Paper 18

This file proves the repeated-factor inequality, the zero-disagreement case
of the canonical threshold, and the six-tile theorem in base 4/3.
-/
namespace DleenMath.IntervalEndpoints
open Filter
open scoped Topology

/-- Repeated factors force a large positive state difference.
This is the first assertion of `prop:four-thirds-balanced`, in every positive
rational base, with the upper bound from the canonical growth estimate. -/
theorem canonical_repeated_factor_bound (P q z : ℤ) (hq : 2 ≤ q) (hP : q < P)
    (hcop : IsCoprime P q) (hz : 0 < z) (i j m : ℕ) (hij : i < j)
    (hmatch : ∀ k < m, carry P q (ceilingOrbit P q z) (j + k) =
      carry P q (ceilingOrbit P q z) (i + k)) :
    (q : ℝ) ^ m ≤ ((ceilingOrbit P q z j - ceilingOrbit P q z i : ℤ) : ℝ) ∧
    ((ceilingOrbit P q z j - ceilingOrbit P q z i : ℤ) : ℝ) <
      ((z : ℝ) + (q - 1 : ℝ) / (P - q)) * (P / q : ℝ) ^ j := by
  have hqp : 0 < q := by omega
  have hmono := ceilingOrbit_strictMono P q z hqp hP hz
  have hdiff : 0 < ceilingOrbit P q z j - ceilingOrbit P q z i := sub_pos.mpr (hmono hij)
  have hdvd := equal_factor_dvd P q hcop (ceilingOrbit P q z) i j m hmatch
  have hlo := Int.le_abs_of_dvd (ne_of_gt hdiff) hdvd
  rw [abs_of_pos hdiff] at hlo
  constructor
  · exact_mod_cast hlo
  · have hg := (ceilingOrbit_growth P q z hqp hP hz j).2
    have hqi : (1 : ℝ) ≤ q := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
    have hpq : (0 : ℝ) < (P : ℝ) - q := by exact_mod_cast sub_pos.mpr hP
    have hB : 0 ≤ (q - 1 : ℝ) / (P - q) := div_nonneg (by linarith) hpq.le
    have hi : 0 < ceilingOrbit P q z i := lt_of_lt_of_le hz (by
      simpa using hmono.monotone (show 0 ≤ i by omega))
    have hir : (0 : ℝ) < ceilingOrbit P q z i := by exact_mod_cast hi
    push_cast
    linarith

/-- The `E=0` case of `thm:canonical-shift-errors`, without an approximation
hypothesis: the no-error threshold is exactly `log(P/q)/log q`. -/
theorem canonical_zero_disagreements (P q z : ℤ) (hq : 2 ≤ q) (hP : q < P)
    (hcop : IsCoprime P q) (hz : 0 < z) (w : ℝ)
    (hw : Real.log (P / q : ℝ) / Real.log q < w) :
    {r : ℕ | 1 ≤ r ∧ mismatches (carry P q (ceilingOrbit P q z)) 0 r ⌊w * r⌋₊ = 0}.Finite := by
  classical
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show (1 : ℤ) < q by omega)
  have hqp : (0 : ℝ) < q := by linarith
  have hpqr : (q : ℝ) < P := by exact_mod_cast hP
  have hbase : (1 : ℝ) < P / q := (one_lt_div hqp).mpr hpqr
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hqr
  have hlb : 0 < Real.log (P / q : ℝ) := Real.log_pos hbase
  have hwp : 0 < w := lt_trans (div_pos hlb hlq) hw
  let C : ℝ := (z : ℝ) + (q - 1 : ℝ) / (P - q)
  have hC : 0 < C := by
    have hzr : (0 : ℝ) < z := by exact_mod_cast hz
    have hb : 0 ≤ (q - 1 : ℝ) / (P - q) := div_nonneg (by linarith) (by linarith)
    dsimp [C]
    linarith
  let delta : ℝ := w * Real.log q - Real.log (P / q : ℝ)
  have hdelta : 0 < delta := by
    have := (div_lt_iff₀ hlq).mp hw
    dsimp [delta]
    linarith
  let R := (Real.log C + Real.log q) / delta
  apply (Set.finite_Iic ⌈R⌉₊).subset
  intro r hr
  obtain ⟨hr1, hrzero⟩ := hr
  let m := ⌊w * r⌋₊
  have hmatch : ∀ k < m, carry P q (ceilingOrbit P q z) (r + k) =
      carry P q (ceilingOrbit P q z) (0 + k) := by
    intro k hk
    by_contra hn
    have he : ((Finset.range m).filter fun k =>
        carry P q (ceilingOrbit P q z) (r + k) ≠ carry P q (ceilingOrbit P q z) (0 + k)) = ∅ :=
      Finset.card_eq_zero.mp hrzero
    have hmem : k ∈ (Finset.range m).filter (fun k =>
        carry P q (ceilingOrbit P q z) (r + k) ≠ carry P q (ceilingOrbit P q z) (0 + k)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hn⟩
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem
  have hb := canonical_repeated_factor_bound P q z hq hP hcop hz 0 r m (by omega) hmatch
  have hpow : (q : ℝ) ^ m < C * (P / q : ℝ) ^ r := lt_of_le_of_lt hb.1 hb.2
  have hlog := Real.log_le_log (pow_pos hqp m) hpow.le
  rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (pow_pos (by linarith : (0 : ℝ) < P / q) r)),
    Real.log_pow, Real.log_pow] at hlog
  have hfloor : w * (r : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hf := mul_lt_mul_of_pos_right hfloor hlq
  have hrR : (r : ℝ) ≤ R := by
    apply (le_div_iff₀ hdelta).mpr
    dsimp [delta]
    nlinarith
  exact_mod_cast hrR.trans (Nat.le_ceil R)

/-- Power differences are monotone when the two bases are ordered and at
least one. Used for the explicit six-tile numerical contradiction. -/
theorem monotone_power_difference {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) :
    Monotone (fun n : ℕ => a ^ n - b ^ n) := by
  have ha : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  apply monotone_nat_of_le_succ
  intro n
  have hpow := pow_le_pow_left₀ hb0 hab n
  have h1 := mul_nonneg (pow_nonneg ha n) (sub_nonneg.mpr hab)
  have h2 := mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hb)
  simp only [pow_succ]
  nlinarith

/-- The rational numerical obstruction in `thm:four-thirds-six-tiles`. -/
theorem six_tile_numerical_obstruction (L : ℕ) (hL : 3 ≤ L) :
    Real.exp (L : ℝ) + 2 < (729 / 256 : ℝ) ^ L := by
  have hm := monotone_power_difference (a := (729 / 256 : ℝ)) (b := (11 / 4 : ℝ))
    (by norm_num) (by norm_num) hL
  have hthree : (2 : ℝ) < (729 / 256 : ℝ) ^ 3 - (11 / 4 : ℝ) ^ 3 := by norm_num
  have he : Real.exp 1 ≤ (11 / 4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have heL : Real.exp (L : ℝ) ≤ (11 / 4 : ℝ) ^ L := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he L
  linarith

/-- `thm:four-thirds-six-tiles`, with the dictionary expressed by its two
length-`L` words and the six labels. The dictionary may have just one word
because no distinctness assumption is made. -/
theorem four_thirds_six_tiles (z : ℤ) (L : ℕ) (hL : 3 ≤ L) (hz : 0 < z)
    (hheight : (z : ℝ) ≤ Real.exp L) (A B : ℕ → ℤ) (label : ℕ → Bool) :
    ¬ (∀ i < 6, ∀ k < L,
      carry 4 3 (ceilingOrbit 4 3 z) (i * L + k) = if label i then B k else A k) := by
  classical
  intro htiles
  let pair (i : ℕ) : Bool × Bool := (label i, label (i + 1))
  have hcard : (Finset.univ : Finset (Bool × Bool)).card < (Finset.range 5).card := by decide
  obtain ⟨i, hi, j, hj, hne, hp⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := pair) (fun _ _ => Finset.mem_univ _)
  have hi5 := Finset.mem_range.mp hi
  have hj5 := Finset.mem_range.mp hj
  have hex : ∃ i j, i < j ∧ j ≤ 4 ∧ pair i = pair j := by
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact ⟨i, j, hij, by omega, hp⟩
    · exact ⟨j, i, hij, by omega, hp.symm⟩
  obtain ⟨i, j, hij, hj4, hp⟩ := hex
  have hfirst : label i = label j := congrArg Prod.fst hp
  have hsecond : label (i + 1) = label (j + 1) := congrArg Prod.snd hp
  have hmatch : ∀ k < 2 * L,
      carry 4 3 (ceilingOrbit 4 3 z) (j * L + k) =
      carry 4 3 (ceilingOrbit 4 3 z) (i * L + k) := by
    intro k hk
    by_cases hkL : k < L
    · rw [htiles j (by omega) k hkL, htiles i (by omega) k hkL, hfirst]
    · have hsub : k - L < L := by omega
      have hind (v : ℕ) : v * L + k = (v + 1) * L + (k - L) := by rw [Nat.add_mul]; omega
      rw [hind j, hind i, htiles (j + 1) (by omega) (k - L) hsub,
        htiles (i + 1) (by omega) (k - L) hsub, hsecond]
  have hcop : IsCoprime (4 : ℤ) 3 := ⟨1, -1, by norm_num⟩
  have hrep := canonical_repeated_factor_bound 4 3 z (by norm_num) (by norm_num) hcop hz
    (i * L) (j * L) (2 * L) (Nat.mul_lt_mul_of_pos_right hij (by omega)) hmatch
  norm_num at hrep
  have hsmall : (3 : ℝ) ^ (2 * L) <
      (Real.exp (L : ℝ) + 2) * (4 / 3 : ℝ) ^ (4 * L) := by
    calc
      _ < ((z : ℝ) + 2) * (4 / 3 : ℝ) ^ (j * L) := lt_of_le_of_lt hrep.1 hrep.2
      _ ≤ _ := mul_le_mul (by linarith)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) (Nat.mul_le_mul_right L hj4))
        (by positivity) (by positivity)
  have heq : (3 : ℝ) ^ (2 * L) = (729 / 256 : ℝ) ^ L * (4 / 3 : ℝ) ^ (4 * L) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  rw [heq] at hsmall
  have hrat := (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < (4 / 3 : ℝ) ^ (4 * L))).mp hsmall
  exact (six_tile_numerical_obstruction L hL).not_gt hrat

end DleenMath.IntervalEndpoints
