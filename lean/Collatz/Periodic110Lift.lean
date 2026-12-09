import Collatz.S3PeriodicTail

namespace Collatz

/-!
# Algebraic layer for the periodic-`110` moving anchor

This module contains only exact kernel-checkable identities.  In particular,
the finite certificate range and Laurent's estimate from the associated
research attempt are deliberately not represented here.
-/

/-! ## Repeated blocks and appended zeroes -/

/-- `m` repeated `110` blocks send the moving anchor `8^m b - 5` to
`9^m b - 5`.  The positivity hypothesis makes every intermediate
`8 n - 5` representation a genuine natural-number state. -/
theorem shortcutStep_repeated110
    (m b : ℕ) (hb : 0 < b) :
    (shortcutStep^[3 * m]) (8 ^ m * b - 5) = 9 ^ m * b - 5 := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
      have harg : 8 ^ (m + 1) * b - 5 = 8 * (8 ^ m * b) - 5 := by
        rw [pow_succ]
        simp [Nat.mul_left_comm, Nat.mul_comm]
      rw [show 3 * (m + 1) = 3 * m + 3 by omega]
      rw [Function.iterate_add_apply]
      rw [harg, shortcutStep_three_s3 (8 ^ m * b) (by positivity)]
      have hih := ih (9 * b) (by omega)
      have harg' : 9 * (8 ^ m * b) - 5 = 8 ^ m * (9 * b) - 5 := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [harg', hih]
      rw [pow_succ]
      simp [Nat.mul_assoc, Nat.mul_comm]

/-- A power-of-two block of even shortcut steps is exact division. -/
theorem shortcutStep_iterate_pow_two_mul
    (e k : ℕ) :
    (shortcutStep^[e]) (2 ^ e * k) = k := by
  induction e generalizing k with
  | zero => simp
  | succ e ih =>
      have hin : 2 ^ (e + 1) * k = 2 * (2 ^ e * k) := by
        rw [pow_succ]
        ring
      rw [hin, Function.iterate_add_apply]
      have heven : Even (2 * (2 ^ e * k)) := by
        exact ⟨2 ^ e * k, by ring⟩
      simp only [Function.iterate_one]
      rw [shortcutStep_of_even heven]
      have hhalf : 2 * (2 ^ e * k) / 2 = 2 ^ e * k := by
        rw [Nat.mul_comm 2 (2 ^ e * k)]
        exact Nat.mul_div_left (2 ^ e * k) (n := 2) (by decide)
      rw [hhalf]
      exact ih k

/-- Exact endpoint formula for `(110)^m` followed by `e` zeroes.  The
divisibility hypothesis is the sole requirement needed for the appended-zero
phase. -/
theorem shortcutStep_repeated110_append_zeroes
    (m e b Q : ℕ) (hb : 0 < b) (hQ : Q = 2 ^ e)
    (hdiv : Q ∣ 9 ^ m * b - 5) :
    (shortcutStep^[3 * m + e]) (8 ^ m * b - 5) =
      (9 ^ m * b - 5) / Q := by
  have hblocks := shortcutStep_repeated110 m b hb
  obtain ⟨k, hk⟩ := hdiv
  have hkQ : 9 ^ m * b - 5 = 2 ^ e * k := by
    rw [← hQ]
    exact hk
  rw [show 3 * m + e = e + 3 * m by omega, Function.iterate_add_apply]
  rw [hblocks, hkQ, shortcutStep_iterate_pow_two_mul]
  rw [hQ]
  rw [Nat.mul_comm (2 ^ e) k]
  exact (Nat.mul_div_left k (n := 2 ^ e) (by positivity)).symm

/-! ## Exact margin and certificate bookkeeping -/

/-- The moving-anchor quantities used by the arithmetic certificate. -/
def movingAnchorA (m b : ℕ) : ℕ := 8 ^ m * b - 5

def movingAnchorEndpoint (m e b : ℕ) : ℕ := (9 ^ m * b - 5) / 2 ^ e

def movingAnchorQ (e : ℕ) : ℕ := 2 ^ e

def movingAnchorD (m e : ℕ) : ℕ := 2 ^ (3 * m + e) - 9 ^ m

def movingAnchorG (b Q D : ℕ) : ℤ :=
  ((b : ℤ) * D - 5 * (Q - 1)) / Q

/-- The denominator quantity is the expected `Q B - P` expression. -/
theorem movingAnchorD_eq_Q_mul_sub (m e : ℕ) :
    movingAnchorD m e = movingAnchorQ e * 8 ^ m - 9 ^ m := by
  unfold movingAnchorD movingAnchorQ
  rw [show 2 ^ (3 * m + e) = 2 ^ e * 8 ^ m by
    rw [show 3 * m + e = e + 3 * m by omega, pow_add]
    calc
      2 ^ e * 2 ^ (3 * m) = 2 ^ e * (2 ^ 3) ^ m := by rw [pow_mul]
      _ = 2 ^ e * 8 ^ m := by norm_num]

/-- The moving residue makes the cofactor divisible by `Q`.  The hypotheses
`hN5` and `hPow` guard the two natural-number subtractions. -/
theorem movingAnchor_cofactor_divisibility
    (m e b : ℕ) (hN5 : 5 ≤ 9 ^ m * b)
    (hPow : 9 ^ m ≤ movingAnchorQ e * 8 ^ m)
    (hdiv : movingAnchorQ e ∣ 9 ^ m * b - 5) :
    movingAnchorQ e ∣ b * movingAnchorD m e + 5 := by
  obtain ⟨k, hk⟩ := hdiv
  have hQpos : 0 < movingAnchorQ e := by
    unfold movingAnchorQ
    positivity
  have hD := movingAnchorD_eq_Q_mul_sub m e
  rw [hD]
  have hprod : 9 ^ m * b ≤ movingAnchorQ e * 8 ^ m * b := by
    exact Nat.mul_le_mul_right b hPow
  have hk' : 9 ^ m * b = movingAnchorQ e * k + 5 := by omega
  have hqle : movingAnchorQ e * k ≤ movingAnchorQ e * (b * 8 ^ m) := by
    have hplus : movingAnchorQ e * k + 5 ≤ movingAnchorQ e * 8 ^ m * b := by
      omega
    have hright : movingAnchorQ e * k ≤ movingAnchorQ e * 8 ^ m * b := by omega
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hright
  have hle : k ≤ b * 8 ^ m := Nat.le_of_mul_le_mul_left hqle hQpos
  refine ⟨b * 8 ^ m - k, ?_⟩
  have hplus : movingAnchorQ e * k + 5 ≤ movingAnchorQ e * 8 ^ m * b := by
    omega
  have hplus' : movingAnchorQ e * k + 5 ≤
      movingAnchorQ e * (b * 8 ^ m) := by
    calc
      movingAnchorQ e * k + 5 ≤ movingAnchorQ e * 8 ^ m * b := hplus
      _ = movingAnchorQ e * (b * 8 ^ m) := by ring
  have hleft : b * (movingAnchorQ e * 8 ^ m) =
      movingAnchorQ e * (b * 8 ^ m) := by ring
  have hpb : b * 9 ^ m = 9 ^ m * b := by ring
  rw [Nat.mul_sub_left_distrib, hleft, hpb, hk', Nat.mul_sub_left_distrib]
  omega

/-- The integrality identity is exactly the definition of the integer margin:
`b D + 5 = (g + 5) Q`. -/
theorem movingAnchor_margin_integrality
    (b Q D : ℕ) (hQ : 0 < Q)
    (hdiv : Q ∣ b * D + 5) :
    (b : ℤ) * D + 5 = (movingAnchorG b Q D + 5) * Q := by
  have hQz : (Q : ℤ) ≠ 0 := by omega
  have hquot : ((b * D + 5 : ℕ) / Q : ℕ) * Q = b * D + 5 := by
    exact Nat.div_mul_cancel hdiv
  have hquotz : (((b * D + 5 : ℕ) / Q : ℕ) : ℤ) * Q =
      (b : ℤ) * D + 5 := by
    exact_mod_cast hquot
  unfold movingAnchorG
  have hnum : (b : ℤ) * D - 5 * (Q - 1) =
      (Q : ℤ) * ((((b * D + 5 : ℕ) / Q : ℕ) : ℤ) - 5) := by
    nlinarith [hquotz]
  have hnum' : (b : ℤ) * D - 5 * (Q - 1) =
      ((((b * D + 5 : ℕ) / Q : ℕ) : ℤ) - 5) * (Q : ℤ) := by
    nlinarith [hnum]
  rw [Int.ediv_eq_of_eq_mul_left hQz hnum']
  nlinarith [hquotz]

/-- Abstract exact-cofactor certificate: once `D` exceeds `4 Q`, the
integral identity forces the margin `g` to be nonnegative. -/
theorem margin_nonnegative_of_certificate
    (Q b D g : ℤ)
    (hQ : 0 < Q) (hb : 1 ≤ b) (hD : 4 * Q < D)
    (hidentity : b * D + 5 = (g + 5) * Q) :
    0 ≤ g := by
  have hDnonneg : 0 ≤ D := by nlinarith [hQ, hD]
  have hbD : D ≤ b * D := by
    have h := mul_le_mul_of_nonneg_right hb hDnonneg
    simpa using h
  by_contra hg
  have hglt : g < 0 := lt_of_not_ge hg
  have hg5 : g + 5 ≤ 4 := by omega
  have hprod := mul_le_mul_of_nonneg_right hg5 hQ.le
  have hlower : 4 * Q < b * D + 5 := by nlinarith [hD, hbD]
  have hupper : b * D + 5 ≤ 4 * Q := by nlinarith [hidentity, hprod]
  omega

/-- The formal cofactor is the actual natural-orbit margin.  The endpoint
equality is derived internally from the exact repeated-block and appended-zero
identities. -/
theorem movingAnchorG_eq_actual_margin
    (m e b Q D : ℕ) (hb : 0 < b) (hA5 : 5 ≤ 8 ^ m * b)
    (hN5 : 5 ≤ 9 ^ m * b) (hQ : Q = 2 ^ e)
    (hD : D = Q * 8 ^ m - 9 ^ m)
    (hPow : 9 ^ m ≤ Q * 8 ^ m)
    (hdiv : Q ∣ 9 ^ m * b - 5) :
    movingAnchorG b Q D =
      (movingAnchorA m b : ℤ) -
        (shortcutStep^[3 * m + e]) (movingAnchorA m b) := by
  have horbit : (shortcutStep^[3 * m + e]) (movingAnchorA m b) =
      movingAnchorEndpoint m e b := by
    unfold movingAnchorA movingAnchorEndpoint
    rw [← hQ]
    exact shortcutStep_repeated110_append_zeroes m e b Q hb hQ hdiv
  rw [horbit]
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hQz : (Q : ℤ) ≠ 0 := by omega
  have hquot : (movingAnchorEndpoint m e b) * Q = 9 ^ m * b - 5 := by
    unfold movingAnchorEndpoint
    rw [← hQ]
    exact Nat.div_mul_cancel hdiv
  have hquotz : (movingAnchorEndpoint m e b : ℤ) * Q =
      ((9 ^ m * b - 5 : ℕ) : ℤ) := by
    exact_mod_cast hquot
  have hNz : ((9 ^ m * b - 5 : ℕ) : ℤ) =
      (9 ^ m * b : ℤ) - 5 := by
    rw [Nat.cast_sub hN5]
    norm_num
  have hAz : (movingAnchorA m b : ℤ) = (8 ^ m * b : ℤ) - 5 := by
    unfold movingAnchorA
    rw [Nat.cast_sub hA5]
    norm_num
  have hDz : (D : ℤ) = (Q : ℤ) * 8 ^ m - 9 ^ m := by
    rw [hD]
    rw [Nat.cast_sub hPow]
    norm_num
  have hmul : ((movingAnchorA m b : ℤ) - (movingAnchorEndpoint m e b : ℤ)) * Q =
      (b : ℤ) * D - 5 * (Q - 1) := by
    nlinarith [hAz, hDz, hquotz, hNz]
  have hmul' : (b : ℤ) * D - 5 * (Q - 1) =
      ((movingAnchorA m b : ℤ) - (movingAnchorEndpoint m e b : ℤ)) * Q :=
    hmul.symm
  unfold movingAnchorG
  rw [Int.ediv_eq_of_eq_mul_left hQz hmul']

/-- The residue, denominator normalization, and orbit bridge compose to give
the exact signed margin identity used by the certificate. -/
theorem movingAnchor_actual_margin_integrality
    (m e b : ℕ) (hb : 0 < b) (hA5 : 5 ≤ 8 ^ m * b)
    (hN5 : 5 ≤ 9 ^ m * b)
    (hPow : 9 ^ m ≤ movingAnchorQ e * 8 ^ m)
    (hdiv : movingAnchorQ e ∣ 9 ^ m * b - 5) :
    (b : ℤ) * movingAnchorD m e + 5 =
      ((movingAnchorA m b : ℤ) -
        (shortcutStep^[3 * m + e]) (movingAnchorA m b) + 5) *
          movingAnchorQ e := by
  have hBD := movingAnchor_cofactor_divisibility m e b hN5 hPow hdiv
  have hInt := movingAnchor_margin_integrality b (movingAnchorQ e)
    (movingAnchorD m e) (by unfold movingAnchorQ; positivity) hBD
  have hG := movingAnchorG_eq_actual_margin m e b (movingAnchorQ e)
    (movingAnchorD m e) hb hA5 hN5 rfl
    (movingAnchorD_eq_Q_mul_sub m e) hPow hdiv
  rw [hG] at hInt
  exact hInt

end Collatz
