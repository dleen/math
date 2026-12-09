import DleenMath.IntervalEndpoints.Canonical

/-!
# Realizing prescribed finite histories

The residue bijection used in `thm:sparse-horizon`, `thm:sparse-local`, and
`thm:sft-horizon` is proved for all coprime rational bases. It gives actual
integer ceiling starts for every finite digit word, and hence for every finite
list of positive gaps. This is a finite construction; it asserts no existence
of an infinite sparse integer orbit.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- Separating the first digit from the rest of a word. -/
theorem wordCode_head (P q : ℤ) (c : ℕ → ℤ) (m : ℕ) :
    wordCode P q c (m + 1) = P ^ m * c 0 + q * wordCode P q (fun j => c (j + 1)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordCode_succ, ih, wordCode_succ, pow_succ]
    ring

/-- Restarting a canonical orbit after one step. -/
theorem ceilingOrbit_restart (P q z : ℤ) (n : ℕ) :
    ceilingOrbit P q (ceilingStep P q z) n = ceilingOrbit P q z (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ceilingOrbit_succ, ih]

/-- A canonical digit is characterized by the recurrence and its alphabet. -/
theorem ceilingDigit_of_equation (P q z y e : ℤ) (hq : 0 < q)
    (he0 : 0 ≤ e) (heq : e < q) (h : q * y = P * z + e) :
    ceilingDigit P q z = e ∧ ceilingStep P q z = y := by
  have hz : -P * z = e + q * (-y) := by nlinarith
  have hd : ceilingDigit P q z = e := by
    dsimp [ceilingDigit]
    rw [hz]
    simpa using Int.emod_eq_of_lt he0 heq
  refine ⟨hd, ?_⟩
  have hh := ceilingStep_equation P q z
  rw [hd] at hh
  nlinarith

/-- Final divisibility suffices for every intermediate state to be integral,
and for the digits to be the canonical carries. This is the converse direction
of the residue argument in `thm:sft-horizon`. -/
theorem realizes_of_congruence (P q : ℤ) (hq : 0 < q) (hcop : IsCoprime P q)
    (m : ℕ) (c : ℕ → ℤ) (z : ℤ)
    (hc : ∀ j < m, 0 ≤ c j ∧ c j < q)
    (hd : q ^ m ∣ P ^ m * z + wordCode P q c m) :
    ∀ j < m, ceilingDigit P q (ceilingOrbit P q z j) = c j := by
  induction m generalizing c z with
  | zero => intro j hj; omega
  | succ m ih =>
    have hh := wordCode_head P q c m
    have hqdiv : q ∣ P ^ (m + 1) * z + wordCode P q c (m + 1) :=
      dvd_trans (dvd_pow_self q (by omega : m + 1 ≠ 0)) hd
    have hqmul : q ∣ P ^ m * (P * z + c 0) := by
      have hsub := dvd_sub hqdiv (dvd_mul_right q (wordCode P q (fun j => c (j + 1)) m))
      convert hsub using 1; rw [hh, pow_succ]; ring
    have hfirst : q ∣ P * z + c 0 := (hcop.pow_left (m := m)).symm.dvd_of_dvd_mul_left hqmul
    obtain ⟨y, hy⟩ := hfirst
    have hcy := ceilingDigit_of_equation P q z y (c 0) hq (hc 0 (by omega)).1
      (hc 0 (by omega)).2 hy.symm
    have htail : q ^ m ∣ P ^ m * y + wordCode P q (fun j => c (j + 1)) m := by
      apply (mul_dvd_mul_iff_left (ne_of_gt hq)).mp
      convert hd using 1
      · rw [pow_succ]; ring
      · rw [hh, pow_succ]
        nlinarith [congrArg (fun v : ℤ => P ^ m * v) hy]
    intro j hj
    cases j with
    | zero => simpa using hcy.1
    | succ j =>
      have h := ih (fun j => c (j + 1)) y (fun j hj => hc (j + 1) (by omega)) htail j (by omega)
      rw [← hcy.2, ceilingOrbit_restart] at h
      exact h

/-- Every finite digit word has a realizing starting residue. -/
theorem exists_prescribed_residue (P q : ℤ) (hq : 0 < q) (hcop : IsCoprime P q)
    (m : ℕ) (c : ℕ → ℤ) (hc : ∀ j < m, 0 ≤ c j ∧ c j < q) :
    ∃ z : ℤ, 0 ≤ z ∧ z < q ^ m ∧
      ∀ j < m, ceilingDigit P q (ceilingOrbit P q z j) = c j := by
  obtain ⟨a, b, hab⟩ := (hcop.pow (m := m) (n := m))
  let C := wordCode P q c m
  let z0 := -a * C
  let z := z0 % q ^ m
  have hmod : 0 < q ^ m := pow_pos hq m
  have hd0 : q ^ m ∣ P ^ m * z0 + C := by
    refine ⟨b * C, ?_⟩
    dsimp [z0]
    nlinarith [congrArg (fun v : ℤ => C * v) hab]
  have hdif : q ^ m ∣ z - z0 := by
    refine ⟨-(z0 / q ^ m), ?_⟩
    have he := Int.emod_add_mul_ediv z0 (q ^ m)
    dsimp [z]
    nlinarith
  have hd : q ^ m ∣ P ^ m * z + C := by
    have he := dvd_add (dvd_mul_of_dvd_right hdif (P ^ m)) hd0
    convert he using 1; ring
  refine ⟨z, Int.emod_nonneg _ (ne_of_gt hmod), Int.emod_lt_of_pos _ hmod, ?_⟩
  exact realizes_of_congruence P q hq hcop m c z hc hd

/-- Necessity of the starting-residue congruence. -/
theorem realizing_congruence (P q : ℤ) (m : ℕ) (c : ℕ → ℤ) (z : ℤ)
    (hz : ∀ j < m, ceilingDigit P q (ceilingOrbit P q z j) = c j) :
    q ^ m ∣ P ^ m * z + wordCode P q c m := by
  refine ⟨ceilingOrbit P q z m, ?_⟩
  have hh := finite_iteration P q (ceilingOrbit P q z) c 0 m (fun j hj => by
    simpa only [zero_add, hz j hj] using ceilingOrbit_equation P q z j)
  simpa using hh.symm

/-- Two realizing starts have the same residue. -/
theorem prescribed_residue_unique (P q : ℤ) (hcop : IsCoprime P q)
    (m : ℕ) (c : ℕ → ℤ) (z z' : ℤ)
    (hz : ∀ j < m, ceilingDigit P q (ceilingOrbit P q z j) = c j)
    (hz' : ∀ j < m, ceilingDigit P q (ceilingOrbit P q z' j) = c j) :
    q ^ m ∣ z' - z := by
  have hd := dvd_sub (realizing_congruence P q m c z' hz')
    (realizing_congruence P q m c z hz)
  have hm : q ^ m ∣ P ^ m * (z' - z) := by convert hd using 1; ring
  exact hcop.pow.symm.dvd_of_dvd_mul_left hm

/-- The residue bijection, with uniqueness inside the fundamental interval. -/
theorem exists_unique_prescribed_residue (P q : ℤ) (hq : 0 < q) (hcop : IsCoprime P q)
    (m : ℕ) (c : ℕ → ℤ) (hc : ∀ j < m, 0 ≤ c j ∧ c j < q) :
    ∃! z : ℤ, 0 ≤ z ∧ z < q ^ m ∧
      ∀ j < m, ceilingDigit P q (ceilingOrbit P q z j) = c j := by
  obtain ⟨z, hz0, hzm, hz⟩ := exists_prescribed_residue P q hq hcop m c hc
  refine ⟨z, ⟨hz0, hzm, hz⟩, ?_⟩
  rintro y ⟨hy0, hym, hy⟩
  have hd := prescribed_residue_unique P q hcop m c z y hz hy
  have hm := Int.modEq_iff_dvd.mpr hd
  change z % q ^ m = y % q ^ m at hm
  rw [Int.emod_eq_of_lt hz0 hzm, Int.emod_eq_of_lt hy0 hym] at hm
  exact hm.symm

/-- A positive realizing start with an explicit elementary height bound.
This includes the all-zero word. -/
theorem exists_positive_prescribed_start (P q : ℤ) (hq : 0 < q) (hcop : IsCoprime P q)
    (m : ℕ) (c : ℕ → ℤ) (hc : ∀ j < m, 0 ≤ c j ∧ c j < q) :
    ∃ z : ℤ, 0 < z ∧ z < 2 * q ^ m ∧
      ∀ j < m, ceilingDigit P q (ceilingOrbit P q z j) = c j := by
  obtain ⟨z, hz0, hzm, hz⟩ := exists_prescribed_residue P q hq hcop m c hc
  have hd := realizing_congruence P q m c z hz
  have hd' : q ^ m ∣ P ^ m * (z + q ^ m) + wordCode P q c m := by
    have hh := dvd_add hd (dvd_mul_left (q ^ m) (P ^ m))
    convert hh using 1; ring
  refine ⟨z + q ^ m, by nlinarith [pow_pos hq m], by omega, ?_⟩
  exact realizes_of_congruence P q hq hcop m c (z + q ^ m) hc hd'

/-- Calendar positions associated with prescribed gaps. -/
def gapTime (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => gapTime g j + g j

/-- Positive gaps give strictly increasing prescribed odd times. -/
theorem gapTime_strictMono (g : ℕ → ℕ) (hg : ∀ j, 0 < g j) : StrictMono (gapTime g) := by
  apply strictMono_nat_of_lt_succ
  intro j
  dsimp [gapTime]
  exact Nat.lt_add_of_pos_right (hg j)

/-- Every finite positive gap pattern has an actual positive integer start.
The parity support is exactly the prescribed partial sums, through the final
prescribed odd time; no intervening odd terms are left unspecified. -/
theorem exists_prescribed_gaps (P : ℤ) (hcop : IsCoprime P 2) (hodd : P % 2 = 1)
    (g : ℕ → ℕ) (t : ℕ) :
    ∃ z : ℤ, 0 < z ∧ z < 2 ^ (gapTime g t + 2) ∧
      ∀ n < gapTime g t + 1,
        ceilingOrbit P 2 z n % 2 =
          if n ∈ (Finset.range (t + 1)).image (gapTime g) then 1 else 0 := by
  classical
  let c : ℕ → ℤ := fun n =>
    if n ∈ (Finset.range (t + 1)).image (gapTime g) then 1 else 0
  have hc (n : ℕ) : 0 ≤ c n ∧ c n < 2 := by dsimp [c]; split_ifs <;> omega
  obtain ⟨z, hz0, hzm, hz⟩ := exists_positive_prescribed_start P 2 (by norm_num) hcop
    (gapTime g t + 1) c (fun n _ => hc n)
  refine ⟨z, hz0, ?_, fun n hn => ?_⟩
  · convert hzm using 1
    rw [show gapTime g t + 2 = (gapTime g t + 1) + 1 by omega, pow_succ]
    ring
  · rw [← ceilingDigit_two P _ hodd]
    exact hz n hn

end DleenMath.IntervalEndpoints
