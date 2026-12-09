import DleenCollatz.PrescribedContinuations.DigitFamilies

/-! # Finite alternating schedules with recovery

A request freezes one schedule only while the other has reached the target.
Between requests both schedules recover greedily. The construction and its
prefix bounds are unconditional for every sequence of requests. This file
makes no assertion about the arithmetic size of integer sources.
-/
namespace Collatz.PrescribedContinuations

/-- `some false` requests zeros in class zero, `some true` in class one. -/
def alternatingCounts (target : ℕ → ℕ) (request : ℕ → Option Bool) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | s+1 =>
    let f := alternatingCounts target request s
    (if request s = some false ∧ f.2 = target s then f.1
      else min (target (s+1)) (f.1+1),
     if request s = some true ∧ f.1 = target s then f.2
      else min (target (s+1)) (f.2+1))

def alternatingFree (target : ℕ → ℕ) (request : ℕ → Option Bool)
    (b : Bool) (s : ℕ) : Prop :=
  if b then (alternatingCounts target request s).2 <
      (alternatingCounts target request (s+1)).2
  else (alternatingCounts target request s).1 <
      (alternatingCounts target request (s+1)).1

/-- A one-step invariant: at least one class attains the target at every
length, even during arbitrary requests and recovery periods. -/
theorem alternatingCounts_invariant (target : ℕ → ℕ) (request : ℕ → Option Bool)
    (hzero : target 0 = 0) (hmono : Monotone target)
    (hstep : ∀ s, target (s+1) ≤ target s+1) (s : ℕ) :
    (alternatingCounts target request s).1 ≤ target s ∧
    (alternatingCounts target request s).2 ≤ target s ∧
    ((alternatingCounts target request s).1 = target s ∨
     (alternatingCounts target request s).2 = target s) := by
  induction s with
  | zero => simp [alternatingCounts,hzero]
  | succ s ih =>
    have hm := hmono (Nat.le_succ s)
    have hs := hstep s
    simp only [Nat.succ_eq_add_one] at *
    simp only [alternatingCounts]
    split_ifs with h₀ h₁ h₁
    · have hh := h₀.1.symm.trans h₁.1
      cases hh
    all_goals omega

theorem alternating_freeCount (target : ℕ → ℕ) (request : ℕ → Option Bool)
    (hmono : Monotone target) (b : Bool) (s : ℕ) :
    freeCount (alternatingFree target request b) s =
      if b then (alternatingCounts target request s).2
      else (alternatingCounts target request s).1 := by
  classical
  have hle (s : ℕ) : (alternatingCounts target request s).1 ≤ target s ∧
      (alternatingCounts target request s).2 ≤ target s := by
    induction s with
    | zero => simp [alternatingCounts]
    | succ s ih =>
      have hm := hmono (Nat.le_succ s)
      simp only [Nat.succ_eq_add_one] at *
      simp only [alternatingCounts]
      split_ifs <;> omega
  induction s with
  | zero => cases b <;> simp [freeCount,alternatingCounts]
  | succ s ih =>
    rw [freeCount_succ,ih]
    have hm := hmono (Nat.le_succ s)
    have hl := hle s
    simp only [Nat.succ_eq_add_one] at *
    cases b
    all_goals
      simp only [alternatingFree,Bool.false_eq_true,ite_false,ite_true]
      simp only [alternatingCounts]
      split_ifs <;> omega

/-- The requested zero constraint is honored throughout any interval on
which the opposite schedule has already recovered. -/
theorem alternating_requested_zero (target : ℕ → ℕ) (request : ℕ → Option Bool)
    (b : Bool) (s : ℕ) (hr : request s = some b)
    (hc : (if b then (alternatingCounts target request s).1
      else (alternatingCounts target request s).2) = target s) :
    ¬ alternatingFree target request b s := by
  cases b <;> simp_all [alternatingFree,alternatingCounts]

/-- The finite counting conclusion of the two-schedule construction, with
no hypotheses about the free counts left to the caller. -/
theorem alternating_schedule_prefix_bounds (target : ℕ → ℕ)
    (request : ℕ → Option Bool) (hzero : target 0 = 0) (hmono : Monotone target)
    (hstep : ∀ s, target (s+1) ≤ target s+1) (s : ℕ) :
    2^(target s) ≤ (digitPrefixes (alternatingFree target request false) s ∪
      digitPrefixes (alternatingFree target request true) s).card ∧
    (digitPrefixes (alternatingFree target request false) s ∪
      digitPrefixes (alternatingFree target request true) s).card ≤ 2^(1+target s) := by
  have h := alternatingCounts_invariant target request hzero hmono hstep s
  apply two_schedule_prefix_bounds
  · simpa [alternating_freeCount target request hmono] using h.1
  · simpa [alternating_freeCount target request hmono] using h.2.1
  · simpa [alternating_freeCount target request hmono] using h.2.2

/-- In particular, the manuscript's factor-two enclosure holds at every
finite horizon for every real density `0 ≤ p < 1`. -/
theorem alternating_floor_prefix_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (request : ℕ → Option Bool) (s : ℕ) :
    2^⌊p*s⌋₊ ≤ (digitPrefixes (alternatingFree (fun n => ⌊p*n⌋₊) request false) s ∪
      digitPrefixes (alternatingFree (fun n => ⌊p*n⌋₊) request true) s).card ∧
    (digitPrefixes (alternatingFree (fun n => ⌊p*n⌋₊) request false) s ∪
      digitPrefixes (alternatingFree (fun n => ⌊p*n⌋₊) request true) s).card ≤ 2^(1+⌊p*s⌋₊) := by
  apply alternating_schedule_prefix_bounds (fun n => ⌊p*n⌋₊) request ?_ ?_ ?_ s
  · simp
  · intro a b hab
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hp)
  · intro n
    rw [← Nat.floor_add_one (mul_nonneg hp (Nat.cast_nonneg n))]
    apply Nat.floor_mono
    push_cast
    nlinarith

theorem alternating_family_closed (target : ℕ → ℕ) (request : ℕ → Option Bool) :
    IsClosed (digitFamily (alternatingFree target request false) ∪
      digitFamily (alternatingFree target request true)) :=
  (digitFamily_closed _).union (digitFamily_closed _)

/-- Exact recovery during a request-free gap. This is a finite condition
that can be checked before imposing the next alternating zero interval. -/
theorem alternating_recovery (target : ℕ → ℕ) (request : ℕ → Option Bool)
    (hzero : target 0 = 0) (hmono : Monotone target)
    (hstep : ∀ s, target (s+1) ≤ target s+1) (a h : ℕ)
    (hnone : ∀ i < h, request (a+i) = none) :
    (alternatingCounts target request (a+h)).1 =
      min (target (a+h)) ((alternatingCounts target request a).1+h) ∧
    (alternatingCounts target request (a+h)).2 =
      min (target (a+h)) ((alternatingCounts target request a).2+h) := by
  induction h with
  | zero =>
    have hi := alternatingCounts_invariant target request hzero hmono hstep a
    simp only [Nat.add_zero]
    constructor <;> omega
  | succ h ih =>
    have hi := ih (fun i hi => hnone i (by omega))
    have hr := hnone h (by omega)
    have hs := hstep (a+h)
    have hm := hmono (Nat.le_succ (a+h))
    simp only [Nat.succ_eq_add_one,Nat.add_assoc] at *
    rw [show a+(h+1) = (a+h)+1 by omega,alternatingCounts]
    simp only [hr,reduceCtorEq,false_and,ite_false,Nat.add_assoc]
    rw [hi.1,hi.2]
    constructor <;> omega

/-- A sufficient finite budget for both schedules to have recovered. -/
theorem alternating_recovered (target : ℕ → ℕ) (request : ℕ → Option Bool)
    (hzero : target 0 = 0) (hmono : Monotone target)
    (hstep : ∀ s, target (s+1) ≤ target s+1) (a h : ℕ)
    (hnone : ∀ i < h, request (a+i) = none)
    (h₀ : target (a+h) ≤ (alternatingCounts target request a).1+h)
    (h₁ : target (a+h) ≤ (alternatingCounts target request a).2+h) :
    (alternatingCounts target request (a+h)).1 = target (a+h) ∧
    (alternatingCounts target request (a+h)).2 = target (a+h) := by
  have hh := alternating_recovery target request hzero hmono hstep a h hnone
  exact ⟨hh.1.trans (min_eq_left h₀),hh.2.trans (min_eq_left h₁)⟩

/-- Once the opposite schedule is recovered, an entire requested zero
interval is honored, independently of the values of the free digits. -/
theorem alternating_zero_interval (target : ℕ → ℕ) (request : ℕ → Option Bool)
    (hstep : ∀ s, target (s+1) ≤ target s+1) (b : Bool) (a h : ℕ)
    (hrequest : ∀ i < h, request (a+i) = some b)
    (hstart : (if b then (alternatingCounts target request a).1
      else (alternatingCounts target request a).2) = target a)
    {x : ℕ → Bool} (hx : x ∈ digitFamily (alternatingFree target request b)) :
    ∀ i < h, x (a+i) = false := by
  have heq : ∀ i ≤ h, (if b then (alternatingCounts target request (a+i)).1
      else (alternatingCounts target request (a+i)).2) = target (a+i) := by
    intro i hi
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
      have hp := ih (by omega)
      have hr := hrequest i (by omega)
      have hs := hstep (a+i)
      rw [show a+(i+1) = (a+i)+1 by omega]
      cases b <;> simp_all [alternatingCounts]
  intro i hi
  apply hx
  exact alternating_requested_zero target request b (a+i) (hrequest i hi)
    (heq i (by omega))

end Collatz.PrescribedContinuations
