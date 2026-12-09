import Collatz.ShortcutPairBinary

/-! Finite binary stopping identities and discounted comparison. All inequalities
are derived from the explicit two-branch average. -/

namespace Collatz.ShortcutPair.Binary

open Filter
open scoped Topology

variable {S : Type*}

noncomputable section

@[simp] theorem avg_const (step : S → Bool → S) (c : ℝ) (s : S) :
    avg step (fun _ => c) s = c := by simp [avg]

theorem avg_add (step : S → Bool → S) (f g : S → ℝ) (s : S) :
    avg step (fun t => f t + g t) s = avg step f s + avg step g s := by
  simp only [avg]
  ring

theorem avg_mul (step : S → Bool → S) (c : ℝ) (f : S → ℝ) (s : S) :
    avg step (fun t => c * f t) s = c * avg step f s := by
  simp only [avg]
  ring

theorem expect_sub (step : S → Bool → S) (f g : S → ℝ) (n : ℕ) (s : S) :
    expect step n (fun t => f t - g t) s = expect step n f s - expect step n g s := by
  simpa only [sub_eq_add_neg, neg_one_mul] using
    (expect_add step f (fun t => (-1 : ℝ) * g t) n s).trans
      (congrArg (fun a => expect step n f s + a) (expect_smul step (-1) g n s))

theorem expect_succ_end (step : S → Bool → S) (n : ℕ) (f : S → ℝ) (s : S) :
    expect step (n + 1) f s = expect step n (avg step f) s := by
  exact expect_add_time step n 1 f s

/-- A particular labelled path in a generic binary transition system. -/
def path (step : S → Bool → S) : S → List Bool → S
  | s, [] => s
  | s, b :: w => path step (step s b) w

/-- Each word contributes its full dyadic weight to a nonnegative finite average. -/
theorem path_le_expect (step : S → Bool → S) {f : S → ℝ}
    (hf : ∀ s, 0 ≤ f s) (w : List Bool) (s : S) :
    f (path step s w) ≤ (2 : ℝ)^w.length * expect step w.length f s := by
  induction w generalizing s with
  | nil => simp [path]
  | cons b w ih =>
    have h := ih (step s b)
    have h0 := expect_nonneg step hf w.length (step s false)
    have h1 := expect_nonneg step hf w.length (step s true)
    simp only [path, List.length_cons, expect_succ, avg, pow_succ]
    have hp : 0 ≤ (2 : ℝ)^w.length := by positivity
    cases b <;> nlinarith [mul_nonneg hp h0, mul_nonneg hp h1]

/-- Jensen's square inequality, proved directly at each finite binary average. -/
theorem expect_square (step : S → Bool → S) (f : S → ℝ) (n : ℕ) (s : S) :
    (expect step n f s)^2 ≤ expect step n (fun t => (f t)^2) s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    have h0 := ih (step s false)
    have h1 := ih (step s true)
    simp only [expect_succ, avg]
    nlinarith [sq_nonneg (expect step n f (step s false) - expect step n f (step s true))]

theorem expect_le_sqrt_square (step : S → Bool → S) (f : S → ℝ) (n : ℕ) (s : S) :
    expect step n f s ≤ Real.sqrt (expect step n (fun t => (f t)^2) s) := by
  calc
    expect step n f s ≤ |expect step n f s| := le_abs_self _
    _ = Real.sqrt ((expect step n f s)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (expect_square step f n s)

theorem expect_drift_constant (step : S → Bool → S) {f : S → ℝ} {a : ℝ}
    (h : ∀ s, avg step f s ≤ f s + a) (n : ℕ) (s : S) :
    expect step n f s ≤ f s + n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expect_succ_end]
    have hm := expect_mono step h n s
    rw [expect_add, expect_const] at hm
    push_cast
    linarith

theorem expect_drift_affine (step : S → Bool → S) {f : S → ℝ} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ s, avg step f s ≤ a * f s + (1-a)*c) (n : ℕ) (s : S) :
    expect step n f s ≤ a^n * f s + c := by
  induction n with
  | zero => simp only [expect_zero, pow_zero, one_mul]; linarith
  | succ n ih =>
    rw [expect_succ_end]
    have hm := expect_mono step h n s
    rw [expect_add, expect_smul, expect_const] at hm
    have hi := mul_le_mul_of_nonneg_left ih ha
    rw [pow_succ]
    nlinarith

/-- Iterating an undiscounted one-step subsolution uses no stopping theorem. -/
theorem subsolution_iterate (step : S → Bool → S) {u : S → ℝ} {δ : ℝ}
    (h : ∀ s, u s ≤ δ + avg step u s) (n : ℕ) (s : S) :
    u s ≤ n * δ + expect step n u s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hm := avg_mono step ih s
    rw [avg_add, avg_const] at hm
    have hu := h s
    simp only [expect_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- Survival through the first `n` transitions, including the state at time `n`. -/
def survival (step : S → Bool → S) (stop : S → Prop) [DecidablePred stop] :
    ℕ → S → ℝ
  | 0, s => if stop s then 0 else 1
  | n + 1, s => if stop s then 0 else avg step (survival step stop n) s

theorem survival_nonneg_le_one (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] (n : ℕ) (s : S) :
    0 ≤ survival step stop n s ∧ survival step stop n s ≤ 1 := by
  induction n generalizing s with
  | zero => by_cases hs : stop s <;> simp [survival, hs]
  | succ n ih =>
    by_cases hs : stop s
    · simp [survival, hs]
    · simp only [survival, hs, ite_false, avg]
      constructor <;> linarith [(ih (step s false)).1, (ih (step s false)).2,
        (ih (step s true)).1, (ih (step s true)).2]

theorem survival_succ_le (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] (n : ℕ) (s : S) :
    survival step stop (n + 1) s ≤ survival step stop n s := by
  induction n generalizing s with
  | zero =>
    by_cases hs : stop s
    · simp [survival, hs]
    · simpa only [survival, hs, ite_false] using
        (survival_nonneg_le_one step stop 1 s).2
  | succ n ih =>
    by_cases hs : stop s
    · simp [survival, hs]
    · simpa only [survival, hs, ite_false] using avg_mono step ih s

theorem survival_antitone (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] (s : S) : Antitone (fun n => survival step stop n s) :=
  antitone_nat_of_succ_le (fun n => survival_succ_le step stop n s)

theorem discountCost_stop (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] (β : ℝ) (reward : S → ℝ) (n : ℕ) {s : S} (hs : stop s) :
    discountCost step stop β reward n s = 0 := by
  cases n <;> simp [discountCost, hs]

theorem discountCost_subsolution (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (n : ℕ) (s : S) (hs : ¬ stop s) :
    discountCost step stop β (fun _ => 1 - β) n s ≤
      1 - β + β * avg step (discountCost step stop β (fun _ => 1 - β) n) s := by
  simpa only [discountCost, hs, ite_false] using discountCost_mono step stop hβ0 hβ1 n s

/-- A bounded subsolution lies below a nonnegative supersolution with the same
boundary comparison. The decaying remainder is proved at every finite horizon. -/
theorem discounted_comparison (step : S → Bool → S) (stop : S → Prop)
    {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u F : S → ℝ}
    (hu : ∀ s, u s ≤ 1) (hF : ∀ s, 0 ≤ F s)
    (hboundary : ∀ s, stop s → u s ≤ F s)
    (hsub : ∀ s, ¬ stop s → u s ≤ δ + β * avg step u s)
    (hsuper : ∀ s, ¬ stop s → δ + β * avg step F s ≤ F s) :
    ∀ s, u s ≤ F s := by
  have hfinite : ∀ n : ℕ, ∀ s, u s ≤ F s + β^n := by
    intro n
    induction n with
    | zero => intro s; simp only [pow_zero]; linarith [hu s, hF s]
    | succ n ih =>
      intro s
      by_cases hs : stop s
      · exact (hboundary s hs).trans (le_add_of_nonneg_right (pow_nonneg hβ0 _))
      · have havg := avg_mono step ih s
        rw [avg_add, avg_const] at havg
        have hm := mul_le_mul_of_nonneg_left havg hβ0
        have h1 := hsub s hs
        have h2 := hsuper s hs
        rw [pow_succ]
        nlinarith
  intro s
  have ht : Tendsto (fun n : ℕ => F s + β^n) atTop (𝓝 (F s)) := by
    simpa using tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall (fun n => hfinite n s))

end
end Collatz.ShortcutPair.Binary
