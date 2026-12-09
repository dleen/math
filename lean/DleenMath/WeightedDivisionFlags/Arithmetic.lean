import Mathlib

/-! Elementary arithmetic used in the record-mask and cube-neutral arguments.
All orbit statements here are about sequences satisfying the literal odd-step
equation, so they do not assume Collatz termination or escape. -/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

/-- A positive-clock Syracuse path, with its exact affine joins. -/
structure OddPath where
  state : ℕ → ℕ
  clock : ℕ → ℕ
  clock_pos : ∀ i, 1 ≤ clock i
  join : ∀ i, 2 ^ clock i * state (i + 1) = 3 * state i + 1

namespace OddPath

theorem shifted_step (p : OddPath) (i : ℕ) :
    2 * (p.state (i + 1) + 1) ≤ 3 * (p.state i + 1) := by
  have htwo : 2 ≤ 2 ^ p.clock i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (p.clock_pos i)
  have h := Nat.mul_le_mul_right (p.state (i + 1)) htwo
  rw [p.join] at h
  omega

theorem three_step_growth (p : OddPath) (i : ℕ) :
    8 * (p.state (i + 3) + 1) ≤ 27 * (p.state i + 1) := by
  have h₀ := p.shifted_step i
  have h₁ := p.shifted_step (i + 1)
  have h₂ := p.shifted_step (i + 2)
  norm_num only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂
  omega

def FirstExit (p : OddPath) (Y t : ℕ) : Prop :=
  Y < p.state t ∧ ∀ i < t, p.state i ≤ Y

theorem firstExit_threshold_lt (p : OddPath) {t u Y Z : ℕ}
    (htu : t < u) (ht : p.FirstExit Y t) (hu : p.FirstExit Z u) : Y < Z :=
  ht.1.trans_le (hu.2 t htu)

/-- Three arrows cannot cross a fourfold threshold from `Y ≥ 4`. -/
theorem no_three_fourfold (p : OddPath) {i Y Z : ℕ}
    (hY : 4 ≤ Y) (hYZ : 4 * Y ≤ Z)
    (hfirst : p.FirstExit Y (i + 1)) : ¬ p.FirstExit Z (i + 3) := by
  intro hlast
  have hg := p.three_step_growth i
  have hlow := hfirst.2 i (by omega)
  have hhigh := hlast.1
  omega

/-- Paper 17, Theorem `thm:labelled`(3): actual record masks have no `111`. -/
theorem no_three_dyadic_records (p : OddPath) {i j k l : ℕ}
    (hj : 2 ≤ j) (h₁ : p.FirstExit (2 ^ j) (i + 1))
    (h₂ : p.FirstExit (2 ^ k) (i + 2)) (h₃ : p.FirstExit (2 ^ l) (i + 3)) : False := by
  have hjk : j < k := by
    have h := p.firstExit_threshold_lt (by omega) h₁ h₂
    by_contra! he
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) he)) h
  have hkl : k < l := by
    have h := p.firstExit_threshold_lt (by omega) h₂ h₃
    by_contra! he
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) he)) h
  apply p.no_three_fourfold (Y := 2 ^ j) (Z := 2 ^ l) ?_ ?_ h₁ h₃
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  · calc
      4 * 2 ^ j = 2 ^ (j + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)

/-- Exact solution on any clock-one run. -/
theorem clock_one_closed_form (p : OddPath) (a N : ℕ)
    (hclock : ∀ i < N, p.clock (a + i) = 1) :
    2 ^ N * (p.state (a + N) + 1) = 3 ^ N * (p.state a + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun i hi => hclock i (by omega))
    have hjoin := p.join (a + N)
    rw [hclock N (by omega)] at hjoin
    simp only [pow_one] at hjoin
    have hshift : 2 * (p.state (a + (N + 1)) + 1) = 3 * (p.state (a + N) + 1) := by
      simp only [← Nat.add_assoc]
      omega
    calc
      _ = 2 ^ N * (2 * (p.state (a + (N + 1)) + 1)) := by rw [pow_succ]; ring
      _ = 2 ^ N * (3 * (p.state (a + N) + 1)) := by rw [hshift]
      _ = 3 * (2 ^ N * (p.state (a + N) + 1)) := by ring
      _ = _ := by rw [hprev, pow_succ]; ring

end OddPath

/-- The two-step mod-three recurrence in the native boundary proof. -/
theorem boundary_recurrence_zero {A : Type*} [Zero A] (w : ℕ → A) (N : ℕ)
    (h₀ : w 0 = 0) (h₁ : w 1 = 0) (hrec : ∀ i < N, w (i + 2) = w i) :
    ∀ j < N + 2, w j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | j
    · exact h₀
    rcases j with _ | j
    · exact h₁
    · exact (hrec j (by omega)).trans (ih j (by omega) (by omega))

/-- A zero boundary difference and separated support force both owners to vanish. -/
theorem separated_boundary_owners {A : Type*} [AddGroup A] {a b : A}
    (heq : a - b = 0) (hsep : a = 0 ∨ b = 0) : a = 0 ∧ b = 0 := by
  have h : a = b := sub_eq_zero.mp heq
  rcases hsep with ha | hb
  · exact ⟨ha, h ▸ ha⟩
  · exact ⟨h.trans hb, hb⟩

/-- Four-step carries for the three admitted initial clock pairs. -/
theorem short_carries (d e : ℕ) (hrow : (d, e) ∈ ({(2, 2), (2, 4), (4, 2)} : Finset (ℕ × ℕ))) :
    (3 + d = 5 ∨ 3 + d = 7) ∧
    (9 + 3 * d + d * e = 19 ∨ 9 + 3 * d + d * e = 23 ∨ 9 + 3 * d + d * e = 29) ∧
    (27 + 9 * d + 5 * d * e = 65 ∨ 27 + 9 * d + 5 * d * e = 85 ∨
      27 + 9 * d + 5 * d * e = 103) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrow
  rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- The carries in the paper have no prime divisors outside the fixed panel. -/
theorem carry_prime_panel (q c : ℕ) (hq : q.Prime)
    (hc : c ∈ ({1, 5, 7, 19, 23, 29, 65, 85, 103} : Finset ℕ)) (hqc : q ∣ c) :
    q ∈ ({2, 3, 5, 7, 13, 17, 19, 23, 29, 103} : Finset ℕ) := by
  have hp (p : ℕ) (hprime : p.Prime) (h : q ∣ p) : q = p :=
    ((Nat.dvd_prime hprime).mp h).resolve_left hq.ne_one
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hq.not_dvd_one hqc)
  · simp [hp 5 (by decide) hqc]
  · simp [hp 7 (by decide) hqc]
  · simp [hp 19 (by decide) hqc]
  · simp [hp 23 (by decide) hqc]
  · simp [hp 29 (by decide) hqc]
  · change q ∣ 5 * 13 at hqc
    rcases hq.dvd_mul.mp hqc with h | h
    · simp [hp 5 (by decide) h]
    · simp [hp 13 (by decide) h]
  · change q ∣ 5 * 17 at hqc
    rcases hq.dvd_mul.mp hqc with h | h
    · simp [hp 5 (by decide) h]
    · simp [hp 17 (by decide) h]
  · simp [hp 103 (by decide) hqc]

/-- No prime can divide two states linked by an affine join with unit carry. -/
theorem affine_state_separation {q a b u v c : ℤ}
    (hjoin : u * b = v * a + c) (hcarry : ¬ q ∣ c) (ha : q ∣ a) : ¬ q ∣ b := by
  intro hb
  apply hcarry
  have h := dvd_sub (dvd_mul_of_dvd_right hb u) (dvd_mul_of_dvd_right ha v)
  convert h using 1; omega

/-- Additive comparison-point transfer, before the arithmetic unramified envelope. -/
theorem comparison_point_preimage {A : Type*} [AddCommGroup A] (n : ℕ) (X P Q R : A)
    (hQ : X - P = (3 ^ n) • Q) (hR : (3 ^ n) • R = P) :
    (3 ^ n) • (Q + R) = X := by
  rw [nsmul_add, hR, ← hQ, sub_add_cancel]

/-- Omitting a paid multiple translates the entire geometric division fibre. -/
theorem division_fibre_translation {A : Type*} [AddCommGroup A] (m : ℕ) (X Q R : A) :
    m • R = X + m • Q ↔ m • (R - Q) = X := by
  rw [nsmul_sub]
  exact sub_eq_iff_eq_add.symm

end DleenMath.WeightedDivisionFlags
