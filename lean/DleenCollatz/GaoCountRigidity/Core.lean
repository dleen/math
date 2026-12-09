import Collatz.Basic
import Collatz.Terras.Parity.Residue

/-!
# Local count rigidity and finite-path identities for Gao's count question

The ordinary map is `Collatz.step`. All products below exclude the supplied
endpoint. `FirstHit n h` records an actual first visit to one at ordinary time
`h`; it does not assume termination for any other starting value.

The arithmetic capped-prefix proposition is `local_cap_rigidity`, and the
analytic product reduction is `product_bound_of_unit_mass`. This core module
also supplies the tangent-patched potential, its finite binary occupation
bound, the phase comparisons, the same-path reciprocal identity, and the
dyadic charging clock. The later Gao modules prove the actual residual
estimate and close the first-hit mass budget. Import `Collatz.GaoCountRigidity`
for the two unconditional main theorems.
-/

open scoped BigOperators

namespace Collatz.GaoCountRigidity

/-- Odd-input count on a supplied ordinary segment. -/
def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => (if Even n then 0 else 1) + oddCount (Collatz.step n) h

/-- Halving count on a supplied ordinary segment. -/
def halvingCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => (if Even n then 1 else 0) + halvingCount (Collatz.step n) h

/-- Endpoint-excluded ordinary correction product. -/
noncomputable def correctionProduct (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => (if Even n then 1 else 1 + 1 / (3 * (n : ℝ))) *
      correctionProduct (Collatz.step n) h

/-- A finite ordinary first-hit witness, including positivity of its start. -/
def FirstHit (n h : ℕ) : Prop :=
  0 < n ∧ Collatz.step^[h] n = 1 ∧ ∀ j < h, Collatz.step^[j] n ≠ 1

theorem ordinary_clock (n h : ℕ) : oddCount n h + halvingCount n h = h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
      simp only [oddCount, halvingCount]
      split_ifs <;> have := ih (Collatz.step n) <;> omega

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  by_cases he : Even n
  · simp only [Collatz.step, ite_eq_left he]
    rw [Nat.even_iff] at he
    omega
  · simp [Collatz.step, he]

theorem iterate_pos {n : ℕ} (hn : 0 < n) (j : ℕ) :
    0 < Collatz.step^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact step_pos ih

theorem correctionProduct_one_le (n h : ℕ) : 1 ≤ correctionProduct n h := by
  induction h generalizing n with
  | zero => exact le_rfl
  | succ h ih =>
      simp only [correctionProduct]
      apply one_le_mul_of_one_le_of_one_le _ (ih _)
      split_ifs
      · exact le_rfl
      · exact le_add_of_nonneg_right (by positivity)

theorem correctionProduct_pos (n h : ℕ) : 0 < correctionProduct n h :=
  lt_of_lt_of_le zero_lt_one (correctionProduct_one_le n h)

/-- The ordinary finite-segment telescope, including segments passing through one. -/
theorem telescope (n h : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ halvingCount n h * (Collatz.step^[h] n : ℝ) =
      (3 : ℝ) ^ oddCount n h * n * correctionProduct n h := by
  induction h generalizing n with
  | zero => simp [halvingCount, oddCount, correctionProduct]
  | succ h ih =>
      have ht := ih (Collatz.step n) (step_pos hn)
      rw [Function.iterate_succ_apply]
      by_cases he : Even n
      · have hd : 2 * (n / 2) = n := by
          rw [Nat.even_iff] at he
          omega
        have hdR : (2 : ℝ) * (Collatz.step n : ℝ) = n := by
          simpa [Collatz.step, he] using (show (2 : ℝ) * (n / 2 : ℕ) = n by
            exact_mod_cast hd)
        simp only [halvingCount, oddCount, correctionProduct, ite_eq_left he,
          zero_add, pow_add, pow_one, one_mul]
        calc
          _ = 2 * (2 ^ halvingCount (Collatz.step n) h *
              (Collatz.step^[h] (Collatz.step n) : ℝ)) := by ring
          _ = 2 * (3 ^ oddCount (Collatz.step n) h *
              (Collatz.step n : ℝ) * correctionProduct (Collatz.step n) h) := by rw [ht]
          _ = _ := by rw [← hdR]; ring
      · have hnR : (n : ℝ) ≠ 0 := by positivity
        have hs : (Collatz.step n : ℝ) = 3 * n + 1 := by
          simp [Collatz.step, he]
        simp only [halvingCount, oddCount, correctionProduct, ite_eq_right he,
          zero_add, pow_add, pow_one]
        rw [hs] at ht
        field_simp
        nlinarith [ht]

theorem endpoint_telescope {n h : ℕ} (hn : 0 < n)
    (hend : Collatz.step^[h] n = 1) :
    (2 : ℝ) ^ halvingCount n h =
      (3 : ℝ) ^ oddCount n h * n * correctionProduct n h := by
  simpa [hend] using telescope n h hn

/-- Equal ordinary clocks are expressed using the base six. -/
theorem endpoint_six_telescope {n h : ℕ} (hn : 0 < n)
    (hend : Collatz.step^[h] n = 1) :
    (2 : ℝ) ^ h = (6 : ℝ) ^ oddCount n h * n * correctionProduct n h := by
  have ht := endpoint_telescope hn hend
  have hc := ordinary_clock n h
  calc
    (2 : ℝ) ^ h = 2 ^ oddCount n h * 2 ^ halvingCount n h := by
      rw [← pow_add, hc]
    _ = 2 ^ oddCount n h * (3 ^ oddCount n h * n * correctionProduct n h) := by
      rw [ht]
    _ = _ := by rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring

/-- A first hit forbids any earlier collision, including a collision with the endpoint. -/
theorem FirstHit.injective {n h : ℕ} (hf : FirstHit n h) :
    Set.InjOn (fun j => Collatz.step^[j] n) (Set.Iic h) := by
  have no_collision : ∀ i j, i < j → j ≤ h →
      Collatz.step^[i] n ≠ Collatz.step^[j] n := by
    intro i j hij hj heq
    have hh := congrArg (Collatz.step^[h - j]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hh
    have he : h - j + j = h := by omega
    rw [he, hf.2.1] at hh
    exact hf.2.2 _ (by omega) hh
  intro i hi j hj heq
  rcases lt_trichotomy i j with hh | hh | hh
  · exact False.elim (no_collision i j hh hj heq)
  · exact hh
  · exact False.elim (no_collision j i hh hi heq.symm)

/-- The empty product and both counts at one have the paper's convention. -/
theorem firstHit_one : FirstHit 1 0 := by simp [FirstHit]

theorem FirstHit.unique {n h k : ℕ} (hh : FirstHit n h) (hk : FirstHit n k) :
    h = k := by
  rcases lt_trichotomy h k with hl | he | hl
  · exact False.elim (hk.2.2 h hl hh.2.1)
  · exact he
  · exact False.elim (hh.2.2 k hl hk.2.1)

/-- The scalar bound in the uniform-product theorem, proved by a finite
exponential-series remainder estimate. -/
theorem correction_constant_lt_six : (10 / 9 : ℝ) * Real.exp (5 / 3) < 6 := by
  have he := Real.exp_bound' (x := (5 / 6 : ℝ)) (by norm_num) (by norm_num)
    (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hepos := Real.exp_pos (5 / 6 : ℝ)
  have heq : Real.exp (5 / 3 : ℝ) = Real.exp (5 / 6) * Real.exp (5 / 6) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [heq]
  nlinarith

/-- A supplied shortcut segment ending at one. The two indices are its
shortcut length and its odd-input count. Earlier visits to one are allowed. -/
inductive ShortcutSegment : ℕ → ℕ → ℕ → Prop
  | terminal : ShortcutSegment 1 0 0
  | even {n y H K : ℕ} (he : Even n) (hy : 2 * y = n)
      (tail : ShortcutSegment y H K) : ShortcutSegment n (H + 1) K
  | odd {n y H K : ℕ} (ho : ¬ Even n) (hy : 2 * y = 3 * n + 1)
      (tail : ShortcutSegment y H K) : ShortcutSegment n (H + 1) (K + 1)

theorem ShortcutSegment.pos {n H K : ℕ} (s : ShortcutSegment n H K) : 0 < n := by
  induction s with
  | terminal => omega
  | even _ hy _ ih => omega
  | @odd n y H K ho _ _ _ =>
      have : n ≠ 0 := by intro he; subst he; exact ho (by decide)
      omega

theorem ShortcutSegment.odd_le {n H K : ℕ} (s : ShortcutSegment n H K) : K ≤ H := by
  induction s <;> omega

private theorem two_pow_succ_lt_three_pow {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k + 1) < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ (3 : ℕ), pow_succ (2 : ℕ) (k + 1)]
      omega

/-- The paper's integer-deficit lemma. Its equality also proves that the
nonnegative deficit can never be zero. -/
theorem ShortcutSegment.deficit {n H K : ℕ} (s : ShortcutSegment n H K)
    (hcap : 2 ^ H ≤ 3 ^ K * (n + 1)) :
    ∃ r ≤ K, 3 ^ K * (n + 1) = 2 ^ H + 2 ^ r := by
  induction s with
  | terminal => exact ⟨0, le_rfl, by norm_num⟩
  | @odd n y H K ho hy tail ih =>
      have hy' := congrArg (fun t : ℕ => 3 ^ K * t) hy
      have hc : 2 ^ H ≤ 3 ^ K * (y + 1) := by
        rw [pow_succ, pow_succ] at hcap
        nlinarith [hy']
      obtain ⟨r, hr, he⟩ := ih hc
      refine ⟨r + 1, by omega, ?_⟩
      rw [pow_succ, pow_succ, pow_succ]
      nlinarith [he, hy']
  | @even n y H K he hy tail ih =>
      have hy' := congrArg (fun t : ℕ => 3 ^ K * t) hy
      have hc : 2 ^ H ≤ 3 ^ K * (y + 1) := by
        rw [pow_succ] at hcap
        nlinarith [Nat.zero_le (3 ^ K)]
      obtain ⟨r, hr, hd⟩ := ih hc
      have heq : 3 ^ K * (n + 1) + 3 ^ K = 2 ^ (H + 1) + 2 ^ (r + 1) := by
        rw [pow_succ, pow_succ]
        nlinarith [hd, hy']
      have hb : 3 ^ K ≤ 2 ^ (K + 1) := by
        have hp : 2 ^ (r + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hK : K ≤ 1 := by
        by_contra h
        have := two_pow_succ_lt_three_pow (k := K) (by omega)
        omega
      interval_cases K
      · have : r = 0 := by omega
        subst r
        exact ⟨0, le_rfl, by norm_num at heq ⊢; omega⟩
      · have hr1 : r = 1 := by
          by_contra hh
          have : r = 0 := by omega
          subst r
          norm_num at heq hcap
          omega
        subst r
        exact ⟨0, by omega, by norm_num at heq ⊢; omega⟩

/-- Compression of an actual ordinary segment preserves both counts exactly. -/
theorem compress {n h : ℕ} (hn : 0 < n) (hend : Collatz.step^[h] n = 1) :
    ShortcutSegment n (halvingCount n h) (oddCount n h) := by
  induction h using Nat.strong_induction_on generalizing n with
  | ind h ih =>
      cases h with
      | zero =>
          simp only [Function.iterate_zero, id_eq] at hend
          subst n
          exact .terminal
      | succ h =>
          rw [Function.iterate_succ_apply] at hend
          by_cases he : Even n
          · have hy : 2 * Collatz.step n = n := by
              rw [Collatz.step, ite_eq_left he]
              rw [Nat.even_iff] at he
              omega
            have hs := ih h (by omega) (step_pos hn) hend
            simpa [halvingCount, oddCount, he, Nat.add_comm] using
              ShortcutSegment.even he hy hs
          · have he' : Even (Collatz.step n) := by
              rw [Collatz.step, ite_eq_right he, Nat.even_iff]
              rw [Nat.even_iff] at he
              omega
            cases h with
            | zero =>
                simp [Collatz.step, he] at hend
                omega
            | succ h =>
                rw [Function.iterate_succ_apply] at hend
                have hy : 2 * Collatz.step (Collatz.step n) = 3 * n + 1 := by
                  rw [Collatz.step, ite_eq_left he', Collatz.step, ite_eq_right he]
                  rw [Nat.even_iff] at he'
                  simp only [Collatz.step, ite_eq_right he] at he'
                  omega
                have hs := ih h (by omega) (step_pos (step_pos hn)) hend
                simpa [halvingCount, oddCount, he, he', Nat.add_comm] using
                  ShortcutSegment.odd he hy hs

/-- Reciprocal mass of odd inputs coprime to three, excluding the endpoint. -/
noncomputable def unitReciprocalMass (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => (if ¬ Even n ∧ ¬ 3 ∣ n then 1 / (n : ℝ) else 0) +
      unitReciprocalMass (Collatz.step n) h

theorem unitReciprocalMass_nonneg (n h : ℕ) : 0 ≤ unitReciprocalMass n h := by
  induction h generalizing n with
  | zero => exact le_rfl
  | succ h ih =>
      simp only [unitReciprocalMass]
      exact add_nonneg (by split_ifs <;> positivity) (ih _)

/-- After a ternary unit is reached, the ordinary trajectory remains a unit. -/
theorem step_not_dvd_three {n : ℕ} (hu : ¬ 3 ∣ n) : ¬ 3 ∣ Collatz.step n := by
  by_cases he : Even n
  · have htwo : 2 * Collatz.step n = n := by
      simp only [Collatz.step, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    intro hd
    exact hu (htwo ▸ dvd_mul_of_dvd_right hd 2)
  · intro hd
    obtain ⟨t, ht⟩ := hd
    simp only [Collatz.step, ite_eq_right he] at ht
    omega

/-- At a ternary-unit start the product is dominated by the exponential of
one third of its actual finite odd reciprocal mass. -/
theorem unit_product_le_exp {n : ℕ} (hn : 0 < n) (hu : ¬ 3 ∣ n) (h : ℕ) :
    correctionProduct n h ≤ Real.exp (unitReciprocalMass n h / 3) := by
  induction h generalizing n with
  | zero => simp [correctionProduct, unitReciprocalMass]
  | succ h ih =>
      have ht := ih (step_pos hn) (step_not_dvd_three hu)
      by_cases he : Even n
      · simpa [correctionProduct, unitReciprocalMass, he] using ht
      · simp only [correctionProduct, unitReciprocalMass, ite_eq_right he,
          ite_eq_left (show ¬Even n ∧ ¬3 ∣ n from ⟨he, hu⟩)]
        have hlin : 1 + 1 / (3 * (n : ℝ)) ≤ Real.exp (1 / (3 * (n : ℝ))) := by
          linarith [Real.add_one_le_exp (1 / (3 * (n : ℝ)))]
        calc
          _ ≤ Real.exp (1 / (3 * (n : ℝ))) *
              Real.exp (unitReciprocalMass (Collatz.step n) h / 3) :=
            mul_le_mul hlin ht (le_of_lt (correctionProduct_pos _ _))
              (le_of_lt (Real.exp_pos _))
          _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The possible initial odd multiple of three costs at most `10/9`.
This finite-segment estimate does not assume first hitting. -/
theorem product_le_unit_mass {n : ℕ} (hn : 0 < n) (h : ℕ) :
    correctionProduct n h ≤ (10 / 9 : ℝ) * Real.exp (unitReciprocalMass n h / 3) := by
  induction h generalizing n with
  | zero => norm_num [correctionProduct, unitReciprocalMass]
  | succ h ih =>
      by_cases hu : 3 ∣ n
      · by_cases he : Even n
        · simpa [correctionProduct, unitReciprocalMass, he] using ih (step_pos hn)
        · have ht : ¬ 3 ∣ Collatz.step n := by
            intro hd
            obtain ⟨t, ht⟩ := hd
            simp only [Collatz.step, ite_eq_right he] at ht
            omega
          have hh := unit_product_le_exp (step_pos hn) ht h
          have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn hu
          have hc : 1 + 1 / (3 * (n : ℝ)) ≤ (10 / 9 : ℝ) := by
            have hd : 1 / (3 * (n : ℝ)) ≤ (1 / 9 : ℝ) :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          simp only [correctionProduct, unitReciprocalMass, ite_eq_right he,
            hu, not_true_eq_false, and_false, ite_false, zero_add]
          exact mul_le_mul hc hh (le_of_lt (correctionProduct_pos _ _)) (by norm_num)
      · exact (unit_product_le_exp hn hu (h + 1)).trans
          (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num))

/-- The precise remaining analytic input is a bound on the actual unit mass. -/
theorem product_bound_of_unit_mass {n h : ℕ} (hn : 0 < n)
    (hmass : unitReciprocalMass n h < 5) :
    1 ≤ correctionProduct n h ∧
      correctionProduct n h < (10 / 9 : ℝ) * Real.exp (5 / 3) ∧
      (10 / 9 : ℝ) * Real.exp (5 / 3) < 6 := by
  refine ⟨correctionProduct_one_le n h, ?_, correction_constant_lt_six⟩
  exact (product_le_unit_mass hn h).trans_lt
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num))

private theorem shadow_count (M L : ℕ) (hM : M < 2 ^ (L + 1)) :
    ∀ j, 3 ^ (j - 1) ≤ M → ∀ ℓ ≤ L, ∀ n b q O,
      0 < b → b ≤ M → b < 2 ^ (ℓ + 1) →
      (j - 1) * (L + 1) + ℓ + 1 ≤ q →
      3 ^ j * n = b + 2 ^ q → ShortcutSegment n (q + 1) O → j ≤ O := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ihj =>
      intro h3 ℓ
      induction ℓ using Nat.strong_induction_on with
      | ind ℓ ihℓ =>
          intro hℓ n b q O hb hbM hbℓ hq heq hs
          have hqpos : 0 < q := by omega
          have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega]
            rw [pow_succ, Nat.mul_comm]
          have hpar : Even b ↔ Even n := by
            have hm := congrArg (fun t : ℕ => t % 2) heq
            rw [hpow] at hm
            norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at hm
            rw [Nat.even_iff, Nat.even_iff]
            omega
          cases hs with
          | @even n y H K hn hy tail =>
              have heb : Even b := hpar.mpr hn
              have hb2 : 2 * (b / 2) = b := by
                rw [Nat.even_iff] at heb
                omega
              have hℓpos : 0 < ℓ := by
                by_contra hh
                have : ℓ = 0 := by omega
                subst ℓ
                norm_num at hbℓ
                omega
              have hpℓ : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ, Nat.mul_comm]
              have hchild : 3 ^ (j + 1) * y = b / 2 + 2 ^ (q - 1) := by
                have hy' := congrArg (fun t : ℕ => 3 ^ (j + 1) * t) hy
                rw [hpow] at heq
                nlinarith
              have ht : ShortcutSegment y ((q - 1) + 1) O := by
                simpa [Nat.sub_add_cancel hqpos] using tail
              exact ihℓ (ℓ - 1) (by omega) (by omega) y (b / 2) (q - 1) O
                (by omega) (by omega)
                (by rw [Nat.sub_add_cancel hℓpos]; rw [hpℓ] at hbℓ; omega)
                (by simp only [Nat.add_sub_cancel] at hq ⊢; omega) hchild ht
          | @odd n y H K hn hy tail =>
              have hob : ¬ Even b := by simpa [hpar] using hn
              have he3 : Even (b + 3 ^ j) := by
                rw [Nat.even_iff] at hob ⊢
                have hp3 : 3 ^ j % 2 = 1 := by norm_num [Nat.pow_mod]
                omega
              have hb2 : 2 * ((b + 3 ^ j) / 2) = b + 3 ^ j := by
                rw [Nat.even_iff] at he3
                omega
              have hchild : 3 ^ j * y = (b + 3 ^ j) / 2 + 2 ^ (q - 1) := by
                have hy' := congrArg (fun t : ℕ => 3 ^ j * t) hy
                rw [pow_succ, hpow] at heq
                nlinarith
              cases j with
              | zero => omega
              | succ j =>
                  have h3' : 3 ^ (j + 1 - 1) ≤ M := by
                    have hh : 3 ^ j ≤ 3 ^ (j + 1) :=
                      Nat.pow_le_pow_right (by decide) (by omega)
                    simp only [Nat.add_sub_cancel] at h3 ⊢
                    omega
                  have hb'M : (b + 3 ^ (j + 1)) / 2 ≤ M := by
                    simp only [Nat.add_sub_cancel] at h3
                    omega
                  have ht : ShortcutSegment y ((q - 1) + 1) K := by
                    simpa [Nat.sub_add_cancel hqpos] using tail
                  have hb'pos : 0 < (b + 3 ^ (j + 1)) / 2 := by
                    apply Nat.div_pos _ (by decide)
                    have hp : 0 < 3 ^ (j + 1) := by positivity
                    omega
                  have hh := ihj h3' L le_rfl y ((b + 3 ^ (j + 1)) / 2) (q - 1) K
                    hb'pos hb'M (by omega) (by
                      simp only [Nat.add_sub_cancel] at hq ⊢
                      rw [show (j + 1) * (L + 1) = j * (L + 1) + L + 1 by ring] at hq
                      omega) hchild ht
                  omega

/-- The elementary polynomial-versus-exponential clearing-time bound. -/
theorem clearing_time_bound (j : ℕ) : 2 * j ^ 2 + 1 ≤ 3 ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more j ih0 ih1 =>
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ (3 : ℕ)]
      calc
        _ ≤ 3 * (2 * (j + 1) ^ 2 + 1) := by nlinarith only [Nat.zero_le (j * j)]
        _ ≤ 3 * 3 ^ (j + 1) := Nat.mul_le_mul_left 3 ih1
        _ = _ := by ring

/-- LTE supplies the lower bound on the exponent in the integer cofactor. -/
theorem cofactor_exponent_lower {K q a : ℕ} (hK : 0 < K)
    (heq : 3 ^ K * a = 2 ^ q + 1) : 3 ^ (K - 1) ≤ q := by
  have hdivK : 3 ^ K ∣ 2 ^ q + 1 := ⟨a, heq.symm⟩
  have hdiv : 3 ∣ 2 ^ q + 1 := by
    apply dvd_trans _ hdivK
    exact ⟨3 ^ (K - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hqodd : Odd q := by
    rcases Nat.even_or_odd q with hh | hh
    · obtain ⟨t, ht⟩ := hh
      have he : q = 2 * t := by omega
      have hm := Nat.mod_eq_zero_of_dvd hdiv
      norm_num [he, pow_mul, Nat.add_mod, Nat.pow_mod] at hm
    · exact hh
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hval : multiplicity 3 (2 ^ q + 1) = 1 + multiplicity 3 q := by
    have hh := Nat.multiplicity_pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide : Odd 3) (by decide) (by decide) hqodd
    simpa only [one_pow, show 2 + 1 = (3 : ℕ) by rfl, Nat.Prime.multiplicity_self] using hh
  have hKv : K ≤ multiplicity 3 (2 ^ q + 1) :=
    (FiniteMultiplicity.pow_dvd_iff_le_multiplicity
      (Nat.finiteMultiplicity_iff.mpr ⟨by decide, by positivity⟩)).mp hdivK
  have hsmall : K - 1 ≤ multiplicity 3 q := by omega
  exact (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hsmall).trans
    (Nat.le_of_dvd hqodd.pos (pow_multiplicity_dvd 3 q))

/-- An integer congruent to `3⁻ᴷ` through the clearing horizon must use at
least `K` odd shortcut branches. The rational comparison is implemented with
integer numerators, so there is no parity convention on arbitrary rationals. -/
theorem cofactor_odd_count {K q a O : ℕ} (hK : 0 < K)
    (heq : 3 ^ K * a = 2 ^ q + 1) (s : ShortcutSegment a (q + 1) O) : K ≤ O := by
  have hq := (clearing_time_bound (K - 1)).trans (cofactor_exponent_lower hK heq)
  cases K with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          exact shadow_count 1 0 (by norm_num) 1 (by norm_num) 0 le_rfl a 1 q O
            (by norm_num) le_rfl (by norm_num) (by norm_num at hq ⊢; omega)
            (by simpa only [Nat.add_comm] using heq) s
      | succ k =>
          have hM : 3 ^ (k + 1) < 2 ^ ((2 * k + 1) + 1) := by
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
            norm_num
            exact Nat.pow_lt_pow_left (by decide) (by omega)
          apply shadow_count (3 ^ (k + 1)) (2 * k + 1) hM (k + 1 + 1)
            (by simp) 0 (by omega) a 1 q O (by norm_num)
            (Nat.one_le_pow _ _ (by decide)) (by norm_num) _
            (by simpa only [Nat.add_comm] using heq) s
          simp only [Nat.add_sub_cancel] at hq ⊢
          nlinarith only [hq]

private theorem capped_exponents {n K₀ K₁ : ℕ} {P₀ P₁ : ℝ}
    (hn : 0 < n) (hp₀ : 1 ≤ P₀) (hp₁ : 1 ≤ P₁)
    (hc₀ : P₀ ≤ 6) (hc₁ : P₁ ≤ 6)
    (heq : (6 : ℝ) ^ K₀ * (n * P₀) = 6 ^ K₁ * ((n + 1) * P₁)) :
    K₁ ≤ K₀ ∧ K₀ ≤ K₁ + 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (n : ℝ) * P₀ ≤ 6 * n := by nlinarith
  have hb : (n : ℝ) + 1 ≤ (n + 1) * P₁ := by nlinarith
  have ha' : (n : ℝ) ≤ n * P₀ := by nlinarith
  have hb' : ((n : ℝ) + 1) * P₁ ≤ 6 * (n + 1) := by nlinarith
  constructor
  · by_contra hh
    have hk : K₀ + 1 ≤ K₁ := by omega
    have hp : (6 : ℝ) * 6 ^ K₀ ≤ 6 ^ K₁ := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) hk
      simpa [pow_succ, mul_comm] using this
    have hlt : (6 : ℝ) ^ K₀ * (n * P₀) < 6 ^ K₁ * ((n + 1) * P₁) := by
      calc
        _ ≤ (6 : ℝ) ^ K₀ * (6 * (n : ℝ)) := mul_le_mul_of_nonneg_left ha (by positivity)
        _ < (6 * (6 : ℝ) ^ K₀) * ((n : ℝ) + 1) := by
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) K₀]
        _ ≤ _ := mul_le_mul hp hb (by positivity) (by positivity)
    exact (ne_of_lt hlt) heq
  · by_contra hh
    have hk : K₁ + 2 ≤ K₀ := by omega
    have hp : (36 : ℝ) * 6 ^ K₁ ≤ 6 ^ K₀ := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) hk
      norm_num [pow_add, mul_comm] at this ⊢
      exact this
    have hlt : (6 : ℝ) ^ K₁ * ((n + 1) * P₁) < 6 ^ K₀ * (n * P₀) := by
      calc
        _ ≤ (6 : ℝ) ^ K₁ * (6 * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ < (36 * (6 : ℝ) ^ K₁) * (n : ℝ) := by
          have hh := mul_lt_mul_of_pos_left (show 6 * ((n : ℝ) + 1) < 36 * n by linarith)
            (show (0 : ℝ) < 6 ^ K₁ by positivity)
          nlinarith only [hh]
        _ ≤ _ := mul_le_mul hp ha' (by positivity) (by positivity)
    exact (ne_of_lt hlt) heq.symm

theorem ShortcutSegment.strip_halvings {a H K : ℕ} (r : ℕ)
    (s : ShortcutSegment (2 ^ r * a) H K) :
    ∃ H', H = r + H' ∧ ShortcutSegment a H' K := by
  induction r generalizing H with
  | zero => exact ⟨H, by omega, by simpa using s⟩
  | succ r ih =>
      have hstart : Even (2 ^ (r + 1) * a) := by
        refine ⟨2 ^ r * a, ?_⟩
        rw [pow_succ]
        ring
      generalize he : 2 ^ (r + 1) * a = n at s hstart
      cases s with
      | terminal => simp at hstart
      | @even n y H K hn hy tail =>
          have hy' : y = 2 ^ r * a := by rw [pow_succ] at he; nlinarith
          subst y
          obtain ⟨H', hH', hs⟩ := ih tail
          exact ⟨H', by omega, hs⟩
      | odd hn _ _ => exact False.elim (hn hstart)

/-- The local capped-prefix proposition, with no first-hit assumption. -/
theorem local_cap_rigidity {n h : ℕ} (hn : 0 < n)
    (h₀ : Collatz.step^[h] n = 1) (h₁ : Collatz.step^[h] (n + 1) = 1)
    (hc₀ : correctionProduct n h ≤ 6) (hc₁ : correctionProduct (n + 1) h ≤ 6) :
    oddCount n h = oddCount (n + 1) h ∧
      halvingCount n h = halvingCount (n + 1) h := by
  let K₀ := oddCount n h
  let K₁ := oddCount (n + 1) h
  let H₀ := halvingCount n h
  let H₁ := halvingCount (n + 1) h
  let P₀ := correctionProduct n h
  let P₁ := correctionProduct (n + 1) h
  have hn₁ : 0 < n + 1 := by omega
  have hp₀ : 1 ≤ P₀ := correctionProduct_one_le n h
  have hp₁ : 1 ≤ P₁ := correctionProduct_one_le (n + 1) h
  have hclock₀ : K₀ + H₀ = h := ordinary_clock n h
  have hclock₁ : K₁ + H₁ = h := ordinary_clock (n + 1) h
  have hsix₀ := endpoint_six_telescope hn h₀
  have hsix₁ := endpoint_six_telescope hn₁ h₁
  have heq : (6 : ℝ) ^ K₀ * (n * P₀) = 6 ^ K₁ * ((n + 1) * P₁) := by
    change 6 ^ oddCount n h * ((n : ℝ) * correctionProduct n h) = _
    push_cast at hsix₁ ⊢
    nlinarith only [hsix₀, hsix₁]
  obtain ⟨hlo, hhi⟩ := capped_exponents hn hp₀ hp₁ hc₀ hc₁ heq
  have hK : K₀ = K₁ := by
    by_contra hh
    have hdiff : K₀ = K₁ + 1 := by omega
    have hH : H₁ = H₀ + 1 := by omega
    have hKpos : 0 < K₀ := by omega
    have hreduce : 6 * ((n : ℝ) * P₀) = (n + 1) * P₁ := by
      rw [hdiff, pow_succ] at heq
      apply mul_left_cancel₀ (show (6 : ℝ) ^ K₁ ≠ 0 by positivity)
      nlinarith only [heq]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hprod : (n : ℝ) * P₀ ≤ n + 1 := by
      change P₁ ≤ 6 at hc₁
      nlinarith
    have htel : (2 : ℝ) ^ H₀ = 3 ^ K₀ * n * P₀ := endpoint_telescope hn h₀
    have hcap : 2 ^ H₀ ≤ 3 ^ K₀ * (n + 1) := by
      have hh := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 3 ^ K₀ by positivity)
      have : (2 : ℝ) ^ H₀ ≤ 3 ^ K₀ * ((n : ℝ) + 1) := by nlinarith only [htel, hh]
      exact_mod_cast this
    obtain ⟨r, hr, hd⟩ := (compress hn h₀).deficit hcap
    change r ≤ K₀ at hr
    change 3 ^ K₀ * (n + 1) = 2 ^ H₀ + 2 ^ r at hd
    have hthree : 3 ^ K₀ ≤ 2 ^ H₀ := by
      have hnp : (1 : ℝ) ≤ n * P₀ := by nlinarith
      have hh := mul_le_mul_of_nonneg_left hnp (show (0 : ℝ) ≤ 3 ^ K₀ by positivity)
      have : (3 : ℝ) ^ K₀ ≤ 2 ^ H₀ := by nlinarith only [htel, hh]
      exact_mod_cast this
    have hrH : r < H₀ := by
      by_contra hh
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show H₀ ≤ K₀ by omega)
      have hlt : 2 ^ K₀ < 3 ^ K₀ := Nat.pow_lt_pow_left (by decide) (by omega)
      omega
    have hdvd : 2 ^ r ∣ n + 1 := by
      have hpow : 2 ^ r ∣ 3 ^ K₀ * (n + 1) := by
        rw [hd]
        exact dvd_add (pow_dvd_pow 2 hrH.le) dvd_rfl
      exact (((by decide : Nat.Coprime 2 3).pow_left r).pow_right K₀).dvd_mul_left.mp hpow
    obtain ⟨a, ha⟩ := hdvd
    have hco : 3 ^ K₀ * a = 2 ^ (H₀ - r) + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ r by positivity)
      calc
        2 ^ r * (3 ^ K₀ * a) = 3 ^ K₀ * (n + 1) := by rw [ha]; ring
        _ = 2 ^ H₀ + 2 ^ r := hd
        _ = _ := by rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hrH.le]
    have hs : ShortcutSegment (2 ^ r * a) H₁ K₁ := by
      simpa only [← ha] using compress hn₁ h₁
    obtain ⟨H', hH', ht⟩ := hs.strip_halvings r
    have hlen : H' = (H₀ - r) + 1 := by omega
    rw [hlen] at ht
    have hh := cofactor_odd_count hKpos hco ht
    omega
  exact ⟨hK, by change H₀ = H₁; omega⟩

theorem firstHit_of_reaches {n : ℕ} (hn : 0 < n)
    (hr : ∃ h, Collatz.step^[h] n = 1) : ∃ h, FirstHit n h := by
  refine ⟨Nat.find hr, hn, Nat.find_spec hr, ?_⟩
  intro j hj
  exact Nat.find_min hr hj

/-- The ordinary first-hit height, with infinity for a nonterminating start. -/
noncomputable def height (n : ℕ) : WithTop ℕ := by
  classical
  exact if hf : ∃ h, FirstHit n h then (Classical.choose hf : ℕ) else ⊤

/-- Odd-input count at the finite first-hit height, and zero at infinite height. -/
noncomputable def K (n : ℕ) : ℕ := by
  classical
  exact if hf : ∃ h, FirstHit n h then oddCount n (Classical.choose hf) else 0

/-- Halving count at the finite first-hit height, and zero at infinite height. -/
noncomputable def H (n : ℕ) : ℕ := by
  classical
  exact if hf : ∃ h, FirstHit n h then halvingCount n (Classical.choose hf) else 0

/-- Endpoint-excluded correction at the finite first-hit height, with value one
at infinite height. The latter convention is never used for a product bound. -/
noncomputable def P (n : ℕ) : ℝ := by
  classical
  exact if hf : ∃ h, FirstHit n h then correctionProduct n (Classical.choose hf) else 1

theorem FirstHit.height_eq {n h : ℕ} (hf : FirstHit n h) : height n = (h : ℕ) := by
  classical
  have hh : ∃ k, FirstHit n k := ⟨h, hf⟩
  have he := (Classical.choose_spec hh).unique hf
  simp only [height, dite_eq_left hh, he]

theorem FirstHit.K_eq {n h : ℕ} (hf : FirstHit n h) : K n = oddCount n h := by
  classical
  have hh : ∃ k, FirstHit n k := ⟨h, hf⟩
  have he := (Classical.choose_spec hh).unique hf
  simp only [K, dite_eq_left hh, he]

theorem FirstHit.H_eq {n h : ℕ} (hf : FirstHit n h) : H n = halvingCount n h := by
  classical
  have hh : ∃ k, FirstHit n k := ⟨h, hf⟩
  have he := (Classical.choose_spec hh).unique hf
  simp only [H, dite_eq_left hh, he]

theorem FirstHit.P_eq {n h : ℕ} (hf : FirstHit n h) : P n = correctionProduct n h := by
  classical
  have hh : ∃ k, FirstHit n k := ⟨h, hf⟩
  have he := (Classical.choose_spec hh).unique hf
  simp only [P, dite_eq_left hh, he]

theorem height_eq_coe_iff {n h : ℕ} : height n = (h : WithTop ℕ) ↔ FirstHit n h := by
  classical
  constructor
  · intro he
    unfold height at he
    split_ifs at he with hh
    · have he' : Classical.choose hh = h := WithTop.coe_inj.mp he
      simpa only [← he'] using Classical.choose_spec hh
    · exact False.elim (WithTop.top_ne_coe he)
  · exact FirstHit.height_eq

theorem finite_height_iff {n : ℕ} : height n ≠ ⊤ ↔ ∃ h, FirstHit n h := by
  classical
  simp only [height]
  split_ifs with hh <;> simp_all

theorem firstHit_clock {n h : ℕ} (hf : FirstHit n h) : K n + H n = h := by
  rw [hf.K_eq, hf.H_eq]
  exact ordinary_clock n h

theorem values_at_one : height 1 = (0 : ℕ) ∧ K 1 = 0 ∧ H 1 = 0 ∧ P 1 = 1 := by
  exact ⟨firstHit_one.height_eq, firstHit_one.K_eq, firstHit_one.H_eq, firstHit_one.P_eq⟩

/-- The paper's pointwise count conclusion under its explicitly local product
caps. Finiteness is stated independently of either cap. -/
theorem local_cap_rigidity_height {n : ℕ} (hn : 0 < n)
    (heq : height n = height (n + 1)) (hfinite : height n ≠ ⊤)
    (hc₀ : P n ≤ 6) (hc₁ : P (n + 1) ≤ 6) :
    K n = K (n + 1) ∧ H n = H (n + 1) := by
  obtain ⟨h, hh⟩ := finite_height_iff.mp hfinite
  have hh₁ : FirstHit (n + 1) h := height_eq_coe_iff.mp (heq.symm.trans hh.height_eq)
  rw [hh.P_eq] at hc₀
  rw [hh₁.P_eq] at hc₁
  rw [hh.K_eq, hh₁.K_eq, hh.H_eq, hh₁.H_eq]
  exact local_cap_rigidity hn hh.2.1 hh₁.2.1 hc₀ hc₁

private noncomputable def potentialGap (x : ℝ) : ℝ :=
  Real.log x + (1 / 2 : ℝ) * x⁻¹ - x / 2

private noncomputable def potentialGapDeriv (x : ℝ) : ℝ :=
  x⁻¹ - (1 / 2 : ℝ) * (x ^ 2)⁻¹ - 1 / 2

private theorem potentialGap_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt potentialGap (potentialGapDeriv x) x := by
  convert ((Real.hasDerivAt_log hx).add ((hasDerivAt_inv hx).const_mul (1 / 2 : ℝ))).sub
    ((hasDerivAt_id x).div_const 2) using 1
  · ext y
    simp only [potentialGap, Pi.add_apply, Pi.sub_apply, id_eq]
  · unfold potentialGapDeriv
    ring

private theorem potentialGapDeriv_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt potentialGapDeriv ((1 - x) / x ^ 3) x := by
  convert ((hasDerivAt_inv hx).sub
    (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).const_mul (1 / 2 : ℝ))).sub_const
      (1 / 2 : ℝ) using 1
  · ext y
    simp only [potentialGapDeriv, Pi.sub_apply, Pi.inv_apply]
  · field_simp
    ring

private theorem potentialGap_antitone : AntitoneOn potentialGap (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (potentialGap_hasDerivAt (ne_of_gt hx)).continuousAt.continuousWithinAt)
    (fun x hx => (potentialGap_hasDerivAt (ne_of_gt (show 0 < x by simpa using hx))).differentiableAt.differentiableWithinAt)
  intro x hx
  have hxpos : 0 < x := by simpa using hx
  rw [(potentialGap_hasDerivAt hxpos.ne').deriv]
  have heq : potentialGapDeriv x = -(x - 1) ^ 2 / (2 * x ^ 2) := by
    unfold potentialGapDeriv
    field_simp
    ring
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private theorem potentialGap_concave : ConcaveOn ℝ (Set.Ici 1) potentialGap := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := potentialGapDeriv)
    (f'' := fun x => (1 - x) / x ^ 3) (convex_Ici 1)
  · intro x hx
    exact (potentialGap_hasDerivAt (by have := hx; simp only [Set.mem_Ici] at this; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    have hxpos : 0 < x := by rw [interior_Ici, Set.mem_Ioi] at hx; linarith
    exact (potentialGap_hasDerivAt hxpos.ne').hasDerivWithinAt
  · intro x hx
    have hxpos : 0 < x := by rw [interior_Ici, Set.mem_Ioi] at hx; linarith
    exact (potentialGapDeriv_hasDerivAt hxpos.ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The normalized tangent-patched potential in the paper. -/
noncomputable def occupationPotential (x : ℝ) : ℝ :=
  if x ≤ 1 then x / 2 else Real.log x + (1 / 2 : ℝ) * x⁻¹

theorem occupationPotential_concave : ConcaveOn ℝ Set.univ occupationPotential := by
  have hzero : ConcaveOn ℝ (Set.Iic (1 : ℝ)) (fun _ : ℝ => (0 : ℝ)) :=
    concaveOn_const 0 (convex_Iic 1)
  have hgap : AntitoneOn potentialGap (Set.Ici 1) :=
    potentialGap_antitone.mono (by intro x hx; have := hx; simp only [Set.mem_Ici, Set.mem_Ioi] at *; linarith)
  have hp := concaveOn_univ_piecewise_Iic_of_monotoneOn_Iic_antitoneOn_Ici
    hzero potentialGap_concave (fun _ _ _ _ _ => le_rfl) hgap
    (by norm_num [potentialGap])
  have heq : ∀ x, occupationPotential x =
      (Set.Iic (1 : ℝ)).piecewise (fun _ => (0 : ℝ)) potentialGap x + x / 2 := by
    intro x
    by_cases hx : x ≤ 1 <;> simp [occupationPotential, Set.piecewise, hx, potentialGap]
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hh := hp.2 hx hy ha hb hab
  simp only [heq, smul_eq_mul] at hh ⊢
  nlinarith only [hh]

theorem occupationPotential_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ occupationPotential x := by
  unfold occupationPotential
  split_ifs with h
  · positivity
  · exact add_nonneg (Real.log_nonneg (by linarith)) (by positivity)

theorem occupationPotential_le_log {x : ℝ} (hx : 0 < x) :
    occupationPotential x ≤ Real.log x + (1 / 2 : ℝ) * x⁻¹ := by
  unfold occupationPotential
  split_ifs with h
  · have hh := potentialGap_antitone hx (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) h
    norm_num [potentialGap] at hh
    linarith
  · exact le_rfl

/-- Half the negative logarithmic drift of the formal binary multiplier. -/
noncomputable def occupationDrift : ℝ := Real.log (4 / 3) / 2

theorem occupationDrift_bounds : (148 / 1029 : ℝ) < occupationDrift ∧
    0 < occupationDrift ∧ 6 * occupationDrift < 1 := by
  have hexp : Real.exp (296 / 1029 : ℝ) < 4 / 3 := by
    have hh := Real.exp_bound' (x := (296 / 1029 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    linarith
  have hlo := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4 / 3)).mpr hexp
  have hhi := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    (by norm_num : (4 / 3 : ℝ) ≠ 1)
  dsimp [occupationDrift]
  constructor
  · linarith
  · constructor <;> linarith

/-- The unpatched potential has an exact drift identity. -/
private theorem unpatched_drift {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    (Real.log (t / c) + (1 / 2 : ℝ) * (t / c)⁻¹) -
      ((Real.log ((t / 2) / c) + (1 / 2 : ℝ) * ((t / 2) / c)⁻¹) +
       (Real.log ((3 * t / 2) / c) + (1 / 2 : ℝ) * ((3 * t / 2) / c)⁻¹)) / 2 =
      occupationDrift - c / (6 * t) := by
  have hlog : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    norm_num
  rw [Real.log_div ht.ne' hc.ne',
    Real.log_div (div_ne_zero ht.ne' (by norm_num)) hc.ne',
    Real.log_div (div_ne_zero (mul_ne_zero (by norm_num) ht.ne') (by norm_num)) hc.ne',
    Real.log_div ht.ne' (by norm_num),
    Real.log_div (mul_ne_zero (by norm_num) ht.ne') (by norm_num),
    Real.log_mul (by norm_num) ht.ne']
  unfold occupationDrift
  rw [hlog]
  field_simp
  ring

/-- The actual scalar potential used to sum finite binary-word residuals. -/
noncomputable def residualPotential (t : ℝ) : ℝ :=
  occupationPotential (t / (6 * occupationDrift))

theorem residualPotential_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ residualPotential t :=
  occupationPotential_nonneg (div_pos ht (by have := occupationDrift_bounds.2.1; positivity))

theorem residualPotential_drift {t : ℝ} (ht : 0 < t) :
    occupationDrift * max (1 - t⁻¹) 0 ≤ residualPotential t -
      (residualPotential (t / 2) + residualPotential (3 * t / 2)) / 2 := by
  have hd := occupationDrift_bounds.2.1
  have hc : 0 < 6 * occupationDrift := by positivity
  have hsmall := occupationDrift_bounds.2.2
  by_cases hbig : 1 ≤ t
  · have hnorm : 1 < t / (6 * occupationDrift) := (one_lt_div hc).mpr (by linarith)
    have hl := occupationPotential_le_log (div_pos (show 0 < t / 2 by positivity) hc)
    have hr := occupationPotential_le_log (div_pos (show 0 < 3 * t / 2 by positivity) hc)
    have he := unpatched_drift ht hc
    have hparent : residualPotential t = Real.log (t / (6 * occupationDrift)) +
        (1 / 2 : ℝ) * (t / (6 * occupationDrift))⁻¹ := by
      simp only [residualPotential, occupationPotential, ite_eq_right (not_le.mpr hnorm)]
    have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbig
    rw [max_eq_left (by linarith : 0 ≤ 1 - t⁻¹), hparent]
    unfold residualPotential
    have halg : (6 * occupationDrift) / (6 * t) = occupationDrift * t⁻¹ := by ring
    rw [halg] at he
    linarith
  · have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr (by linarith)
    rw [max_eq_right (by linarith : 1 - t⁻¹ ≤ 0), mul_zero]
    have hh := occupationPotential_concave.2
      (Set.mem_univ ((t / 2) / (6 * occupationDrift)))
      (Set.mem_univ ((3 * t / 2) / (6 * occupationDrift)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hh
    have he : (1 / 2 : ℝ) * (t / 2 / (6 * occupationDrift)) +
        (1 / 2 : ℝ) * (3 * t / 2 / (6 * occupationDrift)) = t / (6 * occupationDrift) := by ring
    rw [he] at hh
    unfold residualPotential
    linarith

/-- Exact finite formal binary-word occupation; no probability assertion about
the parities of a Collatz trajectory is part of this definition. -/
noncomputable def binaryOccupation : ℕ → ℝ → ℝ
  | 0, _ => 0
  | N + 1, t => max (1 - t⁻¹) 0 +
      (binaryOccupation N (t / 2) + binaryOccupation N (3 * t / 2)) / 2

theorem binaryOccupation_nonneg (N : ℕ) (t : ℝ) : 0 ≤ binaryOccupation N t := by
  induction N generalizing t with
  | zero => exact le_rfl
  | succ N ih =>
      exact add_nonneg (le_max_right _ _)
        (div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num))

/-- Finite telescoping of the potential drift bounds every word horizon. -/
theorem binaryOccupation_bound (N : ℕ) {t : ℝ} (ht : 0 < t) :
    occupationDrift * binaryOccupation N t ≤ residualPotential t := by
  induction N generalizing t with
  | zero => simpa only [binaryOccupation, mul_zero] using residualPotential_nonneg ht
  | succ N ih =>
      have hl := ih (show 0 < t / 2 by positivity)
      have hr := ih (show 0 < 3 * t / 2 by positivity)
      have hd := residualPotential_drift ht
      simp only [binaryOccupation]
      nlinarith only [hl, hr, hd]

private theorem log_lt_of_taylor {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hpoly : a < (∑ i ∈ Finset.range 8, (b / 2) ^ i / (i.factorial : ℝ)) ^ 2) :
    Real.log a < b := by
  apply (Real.log_lt_iff_lt_exp ha).mpr
  have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ b / 2 by positivity) 8
  have hs0 : 0 ≤ ∑ i ∈ Finset.range 8, (b / 2) ^ i / (i.factorial : ℝ) := by positivity
  have hh := pow_le_pow_left₀ hs0 hs 2
  have heq : Real.exp (b / 2) ^ 2 = Real.exp b := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at hh
  exact hpoly.trans_le hh

private theorem scalar_log_bounds :
    Real.log (7 : ℝ) < 39 / 20 ∧ Real.log (30 / 7 : ℝ) < 92 / 63 ∧
      Real.log (7 / 3 : ℝ) < 107 / 126 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply log_lt_of_taylor (by norm_num) (by norm_num) <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The paper's common-phase weighted potential bound, including its affine tax. -/
theorem weighted_residual_bound :
    ((19 / 90 : ℝ) * residualPotential 6 +
      (7 / 48 : ℝ) * residualPotential (48 / 13) +
      (28 / 195 : ℝ) * residualPotential 2) / (2 * occupationDrift) + 1 / 30 < 20 / 7 := by
  have hd := occupationDrift_bounds.2.1
  have hdlo := occupationDrift_bounds.1
  have hdhi := occupationDrift_bounds.2.2
  have hlog₀ : Real.log (6 / (6 * occupationDrift)) < 39 / 20 := by
    apply lt_trans _ scalar_log_bounds.1
    apply Real.log_lt_log (by positivity)
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hlog₁ : Real.log ((48 / 13) / (6 * occupationDrift)) < 92 / 63 := by
    apply lt_trans _ scalar_log_bounds.2.1
    apply Real.log_lt_log (by positivity)
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hlog₂ : Real.log (2 / (6 * occupationDrift)) < 107 / 126 := by
    apply lt_trans _ scalar_log_bounds.2.2
    apply Real.log_lt_log (by positivity)
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hlogs : (19 / 90 : ℝ) * Real.log (6 / (6 * occupationDrift)) +
      (7 / 48 : ℝ) * Real.log ((48 / 13) / (6 * occupationDrift)) +
      (28 / 195 : ℝ) * Real.log (2 / (6 * occupationDrift)) < 56 / 75 := by
    linarith
  have hnorm₀ : ¬ (6 / (6 * occupationDrift) ≤ 1) := by
    apply not_le.mpr
    apply (one_lt_div (by positivity)).mpr
    linarith
  have hnorm₁ : ¬ ((48 / 13 : ℝ) / (6 * occupationDrift) ≤ 1) := by
    apply not_le.mpr
    apply (one_lt_div (by positivity)).mpr
    linarith
  have hnorm₂ : ¬ (2 / (6 * occupationDrift) ≤ 1) := by
    apply not_le.mpr
    apply (one_lt_div (by positivity)).mpr
    linarith
  simp only [residualPotential, occupationPotential, ite_eq_right hnorm₀,
    ite_eq_right hnorm₁, ite_eq_right hnorm₂]
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < 2 * occupationDrift)).mp
  have heq :
      (((19 / 90 : ℝ) * (Real.log (6 / (6 * occupationDrift)) + 1 / 2 * (6 / (6 * occupationDrift))⁻¹) +
      (7 / 48 : ℝ) * (Real.log ((48 / 13) / (6 * occupationDrift)) + 1 / 2 * ((48 / 13) / (6 * occupationDrift))⁻¹) +
      (28 / 195 : ℝ) * (Real.log (2 / (6 * occupationDrift)) + 1 / 2 * (2 / (6 * occupationDrift))⁻¹)) /
        (2 * occupationDrift) + 1 / 30) * (2 * occupationDrift) =
      (19 / 90 : ℝ) * Real.log (6 / (6 * occupationDrift)) +
      (7 / 48 : ℝ) * Real.log ((48 / 13) / (6 * occupationDrift)) +
      (28 / 195 : ℝ) * Real.log (2 / (6 * occupationDrift)) +
        (2 * occupationDrift) * ((3 / 2 : ℝ) * ((19 / 90) / 6 + (7 / 48) / (48 / 13) + (28 / 195) / 2) + 1 / 30) := by
    field_simp
    ring
  rw [heq]
  norm_num at *
  nlinarith only [hlogs, hdlo]

/-- Paying the affine intercept enlarges only the nonnegative residual. -/
theorem soft_error (t ε : ℝ) (hε : 0 ≤ ε) :
    max (1 - t / (1 + ε)) 0 ≤ max (1 - t) 0 + ε := by
  have hd : 0 < 1 + ε := by linarith
  have heq : t / (1 + ε) * (1 + ε) = t := div_mul_cancel₀ t hd.ne'
  apply max_le
  · have h₀ := le_max_left (1 - t) (0 : ℝ)
    have h₁ := le_max_right (1 - t) (0 : ℝ)
    have h₂ := mul_nonneg hε h₁
    nlinarith only [heq, h₀, h₁, h₂, sq_nonneg ε, hd]
  · exact add_nonneg (le_max_right _ _) hε

/-- Six joint unit-phase/image-parity possibilities, before word averaging. -/
theorem phase_domination (r : Fin 3) (p : Fin 2) {f₁ fₒ fₑ : ℝ}
    (h₀ : 0 ≤ fₑ) (h₁ : fₑ ≤ fₒ) (h₂ : fₒ ≤ f₁) :
    (∑ q ∈ Finset.Ico 9 18,
      if q % 3 = r.val then 0 else
        (if q < 12 then f₁ else if q % 2 = p.val then fₒ else fₑ) / (q : ℝ)) ≤
      (19 / 90 : ℝ) * f₁ + (7 / 48 : ℝ) * fₒ + (28 / 195 : ℝ) * fₑ := by
  fin_cases r <;> fin_cases p <;>
    norm_num [Finset.sum_Ico_eq_add_neg, Finset.sum_range_succ] <;> linarith

/-- The finite affine-tax scalar is strictly below the paper's allowance. -/
theorem affine_tax_scalar :
    (1 / 2 : ℝ) * (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2) < 1 / 30 := by
  norm_num [Finset.sum_Ico_eq_add_neg, Finset.sum_range_succ]

/-- Static odd-unit head, using only the list of eligible distinct integers. -/
theorem odd_unit_head_scalar :
    (1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 : ℝ) < 4 / 7 := by norm_num

/-- Closing the paper's finite budget needs no supremum over trajectories. -/
theorem finite_reciprocal_budget {S head W B : ℝ}
    (hhead : head < 4 / 7) (hB : B < 20 / 7)
    (hW : W ≤ (4 / 3 : ℝ) * S - head + 281 / 1800)
    (hcharge : S ≤ head + W / 4 + B) : S < 5 := by
  linarith

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < Terras.accelerated n := by
  by_cases he : Even n
  · have hh := Terras.two_mul_accelerated_eq_of_even he
    omega
  · have hh := Terras.two_mul_accelerated_eq_of_not_even he
    omega

theorem shortcut_iterate_pos {n : ℕ} (hn : 0 < n) (j : ℕ) :
    0 < Terras.accelerated^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih

/-- A finite sum over actual shortcut branch inputs, excluding the endpoint. -/
noncomputable def shortcutSum (f : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | τ + 1 => f n + shortcutSum f (Terras.accelerated n) τ

theorem shortcutSum_eq_sum (f : ℕ → ℝ) (n τ : ℕ) :
    shortcutSum f n τ = ∑ j ∈ Finset.range τ, f (Terras.accelerated^[j] n) := by
  induction τ generalizing n with
  | zero => simp [shortcutSum]
  | succ τ ih =>
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, shortcutSum, ih]
      ring

/-- Odd reciprocal mass on a supplied shortcut segment. -/
noncomputable def shortcutOddMass (n τ : ℕ) : ℝ :=
  shortcutSum (fun u => if Even u then 0 else (u : ℝ)⁻¹) n τ

/-- The finite affine-reciprocal error in the same-path mass identity. -/
noncomputable def shortcutAffineMass (n τ : ℕ) : ℝ :=
  shortcutSum (fun u => if Even u then 0 else ((u : ℝ) * (3 * u + 1))⁻¹) n τ

private theorem reciprocal_step_identity {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ = (4 / 3 : ℝ) * (if Even n then 0 else (n : ℝ)⁻¹) +
      ((Terras.accelerated n : ℝ)⁻¹ - (n : ℝ)⁻¹) +
      (2 / 3 : ℝ) * (if Even n then 0 else ((n : ℝ) * (3 * n + 1))⁻¹) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hyR : (Terras.accelerated n : ℝ) ≠ 0 := by exact_mod_cast (shortcut_pos hn).ne'
  by_cases he : Even n
  · have hh : (2 : ℝ) * (Terras.accelerated n : ℝ) = n := by
      exact_mod_cast Terras.two_mul_accelerated_eq_of_even he
    simp only [ite_eq_left he, mul_zero, zero_add, add_zero]
    field_simp
    linarith
  · have hh : (2 : ℝ) * (Terras.accelerated n : ℝ) = 3 * n + 1 := by
      exact_mod_cast Terras.two_mul_accelerated_eq_of_not_even he
    simp only [ite_eq_right he]
    field_simp
    nlinarith only [hh, congrArg (fun t : ℝ => (n : ℝ) * t) hh]

/-- Exact reciprocal accounting on one finite actual trajectory. -/
theorem shortcut_reciprocal_identity {n : ℕ} (hn : 0 < n) (τ : ℕ) :
    shortcutSum (fun u => (u : ℝ)⁻¹) n τ = (4 / 3 : ℝ) * shortcutOddMass n τ +
      ((Terras.accelerated^[τ] n : ℝ)⁻¹ - (n : ℝ)⁻¹) +
      (2 / 3 : ℝ) * shortcutAffineMass n τ := by
  induction τ generalizing n with
  | zero => simp [shortcutSum, shortcutOddMass, shortcutAffineMass]
  | succ τ ih =>
      have hh := reciprocal_step_identity hn
      have ht := ih (shortcut_pos hn)
      simp only [shortcutOddMass, shortcutAffineMass, shortcutSum,
        Function.iterate_succ_apply] at ht ⊢
      linarith

/-- Integer dyadic size index for the actual-image clock. -/
noncomputable def dyadicSize (u : ℕ) : ℤ := Int.log 2 ((u : ℝ) / 9)

theorem dyadicSize_lower {u : ℕ} (hu : 0 < u) :
    (2 : ℝ) ^ dyadicSize u ≤ (u : ℝ) / 9 :=
  Int.zpow_log_le_self (by decide) (by positivity)

theorem dyadicSize_upper (u : ℕ) :
    (u : ℝ) / 9 < (2 : ℝ) ^ (dyadicSize u + 1) :=
  Int.lt_zpow_succ_log_self (by decide) _

private theorem dyadicSize_half {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≤ 2 * v) : dyadicSize u ≤ dyadicSize v + 1 := by
  have huR := dyadicSize_lower hu
  have hR : (u : ℝ) ≤ 2 * v := by exact_mod_cast huv
  have he : (2 : ℝ) ^ (dyadicSize u - 1) = (2 : ℝ) ^ dyadicSize u / 2 := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  have hh : (2 : ℝ) ^ (dyadicSize u - 1) ≤ (v : ℝ) / 9 := by rw [he]; linarith
  have hlog := (Int.zpow_le_iff_le_log (by decide : 1 < 2)
    (by positivity : (0 : ℝ) < (v : ℝ) / 9)).mp hh
  change dyadicSize u - 1 ≤ dyadicSize v at hlog
  omega

/-- The nondecreasing clock charges actual image times of the same path. -/
noncomputable def dyadicClock (n i : ℕ) : ℤ :=
  (i : ℤ) + dyadicSize (Terras.accelerated^[i] n)

theorem dyadicClock_monotone {n : ℕ} (hn : 0 < n) : Monotone (dyadicClock n) := by
  apply monotone_nat_of_le_succ
  intro i
  have hi := shortcut_iterate_pos hn i
  have ht : Terras.accelerated^[i] n ≤ 2 * Terras.accelerated (Terras.accelerated^[i] n) := by
    by_cases he : Even (Terras.accelerated^[i] n)
    · exact (Terras.two_mul_accelerated_eq_of_even he).ge
    · have hh := Terras.two_mul_accelerated_eq_of_not_even he
      omega
  have hh := dyadicSize_half hi (shortcut_pos hi) ht
  simp only [dyadicClock, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
  omega

theorem dyadicClock_before_endpoint {n τ : ℕ} (hend : Terras.accelerated^[τ] n = 1) :
    dyadicClock n τ < τ := by
  have hh : dyadicSize 1 < 0 := by
    apply (Int.lt_zpow_iff_log_lt (R := ℝ) (by decide : 1 < 2)
      (by norm_num : (0 : ℝ) < 1 / 9)).mp
    norm_num
  simp only [dyadicClock, hend]
  omega

theorem dyadicSize_high {u : ℕ} (hu : 18 ≤ u) : 1 ≤ dyadicSize u := by
  have huR : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  apply (Int.zpow_le_iff_le_log (R := ℝ) (by decide : 1 < 2)
    (div_pos huR (by norm_num))).mp
  norm_num
  have huR : (18 : ℝ) ≤ u := by exact_mod_cast hu
  linarith

/-- The two shell bands advance the image clock by at least one or two. -/
theorem dyadicSize_odd_advance {u : ℕ} (hu : 18 ≤ u) (ho : ¬ Even u) :
    dyadicSize u +
      (if (u : ℝ) < 12 * (2 : ℝ) ^ dyadicSize u then 0 else 1) ≤
        dyadicSize (Terras.accelerated u) := by
  have hpos : 0 < u := by omega
  have hypos := shortcut_pos hpos
  have hl := dyadicSize_lower hpos
  have hh : (2 : ℝ) * (Terras.accelerated u : ℝ) = 3 * u + 1 := by
    exact_mod_cast Terras.two_mul_accelerated_eq_of_not_even ho
  split_ifs with hlo
  · simp only [add_zero]
    apply (Int.zpow_le_iff_le_log (R := ℝ) (by decide : 1 < 2)
      (by positivity : (0 : ℝ) < (Terras.accelerated u : ℝ) / 9)).mp
    linarith
  · apply (Int.zpow_le_iff_le_log (R := ℝ) (by decide : 1 < 2)
      (by positivity : (0 : ℝ) < (Terras.accelerated u : ℝ) / 9)).mp
    rw [zpow_add₀ (by norm_num), zpow_one]
    linarith

/-- Every nonempty charged clock interval lies strictly before the endpoint. -/
theorem charged_interval_bounds {n τ i : ℕ} (hn : 0 < n)
    (hend : Terras.accelerated^[τ] n = 1) (hi : i < τ)
    (hu : 18 ≤ Terras.accelerated^[i] n) (ho : ¬ Even (Terras.accelerated^[i] n)) :
    0 ≤ dyadicClock n i ∧
      dyadicClock n i +
        (if (Terras.accelerated^[i] n : ℝ) < 12 * (2 : ℝ) ^ dyadicSize (Terras.accelerated^[i] n)
          then 1 else 2) < τ := by
  have hsize := dyadicSize_high hu
  have hadd := dyadicSize_odd_advance hu ho
  have hmono := dyadicClock_monotone hn (show i + 1 ≤ τ by omega)
  have hlast := dyadicClock_before_endpoint hend
  unfold dyadicClock at hlast
  simp only [dyadicClock, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one] at hmono
  unfold dyadicClock
  split_ifs at hadd ⊢ <;> omega

end Collatz.GaoCountRigidity
