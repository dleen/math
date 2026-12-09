import Mathlib

namespace Collatz.ShortcutPair.Binary
variable {S : Type*}

noncomputable def avg (step : S → Bool → S) (f : S → ℝ) (s : S) : ℝ :=
  (f (step s false) + f (step s true)) / 2

noncomputable def expect (step : S → Bool → S) : ℕ → (S → ℝ) → S → ℝ
  | 0, f => f
  | Nat.succ n, f => avg step (expect step n f)

@[simp] theorem expect_zero (step : S → Bool → S) (f : S → ℝ) : expect step 0 f = f := rfl
@[simp] theorem expect_succ (step : S → Bool → S) (n : ℕ) (f : S → ℝ) :
    expect step n.succ f = avg step (expect step n f) := rfl

theorem avg_nonneg (step : S → Bool → S) {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (s : S) :
    0 ≤ avg step f s := by
  dsimp [avg]; linarith [hf (step s false), hf (step s true)]

theorem expect_nonneg (step : S → Bool → S) {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) :
    ∀ n s, 0 ≤ expect step n f s
  | 0, s => hf s
  | Nat.succ n, s => avg_nonneg step (fun t => expect_nonneg step hf n t) s

theorem avg_mono (step : S → Bool → S) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (s : S) :
    avg step f s ≤ avg step g s := by
  dsimp [avg]; linarith [h (step s false), h (step s true)]

theorem expect_mono (step : S → Bool → S) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) :
    ∀ n s, expect step n f s ≤ expect step n g s
  | 0, s => h s
  | Nat.succ n, s => avg_mono step (fun t => expect_mono step h n t) s

theorem expect_const (step : S → Bool → S) (c : ℝ) (n : ℕ) (s : S) :
    expect step n (fun _ => c) s = c := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [expect_succ, avg]
      rw [ih (step s false), ih (step s true)]
      ring

theorem expect_add (step : S → Bool → S) (f g : S → ℝ) : ∀ n s,
    expect step n (fun t => f t + g t) s = expect step n f s + expect step n g s
  | 0, s => rfl
  | Nat.succ n, s => by
      simp only [expect_succ, avg]
      rw [expect_add step f g n (step s false), expect_add step f g n (step s true)]
      ring

theorem expect_smul (step : S → Bool → S) (c : ℝ) (f : S → ℝ) : ∀ n s,
    expect step n (fun t => c * f t) s = c * expect step n f s
  | 0, s => rfl
  | Nat.succ n, s => by
      simp only [expect_succ, avg]
      rw [expect_smul step c f n (step s false), expect_smul step c f n (step s true)]
      ring

theorem expect_add_time (step : S → Bool → S) (n m : ℕ) (f : S → ℝ) (s : S) :
    expect step (n + m) f s = expect step n (expect step m f) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [show n.succ + m = (n + m).succ by omega, expect_succ, expect_succ]
      dsimp [avg]
      rw [ih (step s false), ih (step s true)]

noncomputable def killed (step : S → Bool → S) (stop : S → Prop) [DecidablePred stop]
    (f : S → ℝ) (s : S) : ℝ := if stop s then 0 else avg step f s

noncomputable def cost (step : S → Bool → S) (stop : S → Prop) [DecidablePred stop]
    (reward : S → ℝ) : ℕ → S → ℝ
  | 0, _s => 0
  | Nat.succ n, s => if stop s then 0 else reward s + avg step (cost step stop reward n) s

theorem cost_nonneg (step : S → Bool → S) (stop : S → Prop) [DecidablePred stop]
    {reward : S → ℝ} (hr : ∀ s, 0 ≤ reward s) : ∀ n s, 0 ≤ cost step stop reward n s
  | 0, s => le_rfl
  | Nat.succ n, s => by
      by_cases hs : stop s
      · simp [cost, hs]
      · simp [cost, hs, avg]
        linarith [hr s, cost_nonneg step stop hr n (step s false),
          cost_nonneg step stop hr n (step s true)]

theorem cost_le_of_super (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] {reward F : S → ℝ} (hF : ∀ s, 0 ≤ F s)
    (hr : ∀ s, 0 ≤ reward s)
    (hdrift : ∀ s, ¬ stop s → reward s + avg step F s ≤ F s) :
    ∀ n s, cost step stop reward n s ≤ F s
  | 0, s => hF s
  | Nat.succ n, s => by
      by_cases hs : stop s
      · simp [cost, hs, hF]
      · simp only [cost, hs, ↓reduceIte]
        calc
          reward s + avg step (cost step stop reward n) s ≤ reward s + avg step F s :=
            by simpa [add_comm] using
              (add_le_add_left (avg_mono step (fun t => cost_le_of_super step stop hF hr hdrift n t) s) (reward s))
          _ ≤ F s := hdrift s hs

noncomputable def stoppedStep (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] (s : S) (b : Bool) : S := if stop s then s else step s b

noncomputable def terminal (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] : ℕ → (S → ℝ) → S → ℝ
  | 0, F => F
  | Nat.succ n, F => fun s => if stop s then F s else
      avg step (terminal step stop n F) s

theorem cost_terminal_le (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] {reward F : S → ℝ} (_hF : ∀ s, 0 ≤ F s)
    (_hr : ∀ s, 0 ≤ reward s)
    (hdrift : ∀ s, ¬ stop s → reward s + avg step F s ≤ F s) :
    ∀ n s, cost step stop reward n s + terminal step stop n F s ≤ F s := by
  intro n
  induction n with
  | zero => intro s; simp [cost, terminal]
  | succ n ih =>
      intro s
      by_cases hs : stop s
      · simp [cost, terminal, hs]
      · simp only [cost, terminal, hs, ↓reduceIte]
        have hi := ih (step s false)
        have hj := ih (step s true)
        dsimp [avg, stoppedStep] at hi hj ⊢
        have havg : avg step (fun t => cost step stop reward n t + terminal step stop n F t) s ≤
            avg step F s := by
          dsimp [avg]
          linarith
        have hd := hdrift s hs
        dsimp [avg] at havg hd
        linarith

noncomputable def discountCost (step : S → Bool → S) (stop : S → Prop) [DecidablePred stop]
    (β : ℝ) (reward : S → ℝ) : ℕ → S → ℝ
  | 0, _s => 0
  | Nat.succ n, s => if stop s then 0 else reward s + β * avg step (discountCost step stop β reward n) s

theorem discountCost_nonneg_le_one (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ n s, 0 ≤ discountCost step stop β (fun _ => 1 - β) n s ∧
      discountCost step stop β (fun _ => 1 - β) n s ≤ 1
  | 0, s => by simp [discountCost]
  | Nat.succ n, s => by
      by_cases hs : stop s
      · simp [discountCost, hs]
      · simp only [discountCost, hs, ↓reduceIte]
        simp only [avg]
        have h0 := discountCost_nonneg_le_one step stop hβ0 hβ1 n (step s false)
        have h1 := discountCost_nonneg_le_one step stop hβ0 hβ1 n (step s true)
        constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]

theorem discountCost_mono (step : S → Bool → S) (stop : S → Prop)
    [DecidablePred stop] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ n s, discountCost step stop β (fun _ => 1 - β) n s ≤
      discountCost step stop β (fun _ => 1 - β) (n + 1) s
  | 0, s => by
      exact (discountCost_nonneg_le_one step stop hβ0 hβ1 1 s).1
  | Nat.succ n, s => by
      by_cases hs : stop s
      · simp [discountCost, hs]
      · simp only [discountCost, hs, ↓reduceIte]
        have h := discountCost_mono step stop hβ0 hβ1 n
        have hm := mul_le_mul_of_nonneg_left (avg_mono step h s) hβ0
        exact add_le_add_right hm (1 - β)

end Collatz.ShortcutPair.Binary
