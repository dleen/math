import Mathlib.Tactic

/-!
# Recovering weights from tests on a few binary labels

A quantitative dual version of interpolation on distinct binary words.
A test fixes up to k coordinates. The bound is independent of the
length of a word. It also gives exact recovery when all test sums vanish.
-/

namespace MarkedLabels

variable {X I : Type*}

def part (w : X → I → Bool) (s : Finset X) (i : I) (b : Bool) : Finset X :=
  s.filter fun x => w x i = b

def Tests (w : X → I → Bool) (a : X → ℝ) (M : ℝ) : ℕ → Finset X → Prop
  | 0, s => |∑ x ∈ s, a x| ≤ M
  | k+1, s => |∑ x ∈ s, a x| ≤ M ∧ ∀ i b, Tests w a M k (part w s i b)

def loss : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + 2^(k+2) * loss k

theorem split (w : X → I → Bool) (s : Finset X) (i : I) (b c : Bool) (hne : b ≠ c) :
    (part w s i b).card + (part w s i c).card = s.card := by
  have hn (x : X) : w x i ≠ b ↔ w x i = c := by
    cases b <;> cases c <;> cases w x i <;> simp_all
  simpa only [part, hn] using
    (Finset.card_filter_add_card_filter_not (s := s) (fun x => w x i = b))

theorem recover (w : X → I → Bool) (a : X → ℝ) (M : ℝ) (hm : 0 ≤ M)
    (k : ℕ) (s : Finset X) (small : s.card < 2^(k+1)) (inj : Set.InjOn w ↑s)
    (ht : Tests w a M k s) (x : X) (hx : x ∈ s) : |a x| ≤ (loss k : ℝ) * M := by
  classical
  induction k generalizing s x with
  | zero =>
    have one : s = {x} := by
      have hs := Finset.card_pos.mpr ⟨x,hx⟩
      have : s.card = 1 := by norm_num at small; omega
      obtain ⟨y,hy⟩ := Finset.card_eq_one.mp this
      rw [hy] at hx
      simpa [Finset.mem_singleton.mp hx] using hy
    simpa [Tests, one, loss] using ht
  | succ k ih =>
    rw [Tests] at ht
    have minor (i : I) (y : X) (hy : y ∈ s)
        (h : (part w s i (w y i)).card < 2^(k+1)) : |a y| ≤ (loss k : ℝ) * M := by
      apply ih _ h _ (ht.2 i (w y i)) y
      · simp [part, hy]
      · apply inj.mono
        exact fun z hz => (Finset.mem_filter.mp hz).1
    by_cases h : ∃ i, (part w s i (w x i)).card < 2^(k+1)
    · obtain ⟨i, hi⟩ := h
      refine (minor i x hx hi).trans (mul_le_mul_of_nonneg_right ?_ hm)
      exact_mod_cast (show loss k ≤ loss (k+1) by
        rw [loss]
        exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_add_left ..))
    have other (y : X) (hy : y ∈ s.erase x) : |a y| ≤ (loss k : ℝ) * M := by
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hy
      have neq : w x ≠ w y := fun he => ne (inj mem hx he.symm)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp neq
      have large := not_lt.mp (fun hp => h ⟨i, hp⟩)
      have eq := split w s i (w x i) (w y i) hi
      apply minor i y mem
      rw [show k+1+1 = (k+1)+1 by rfl, pow_succ] at small
      omega
    have he : a x = (∑ y ∈ s, a y) - ∑ y ∈ s.erase x, a y := by
      have := s.sum_erase_add a hx
      linarith
    rw [he]
    refine (abs_sub _ _).trans (le_trans (add_le_add ht.1
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_card_nsmul _ _ _ other))) ?_)
    have sz : ((s.erase x).card : ℝ) ≤ (2:ℝ)^(k+2) := by
      exact_mod_cast (Finset.card_erase_le.trans small.le)
    rw [nsmul_eq_mul, loss]
    push_cast
    linarith [mul_le_mul_of_nonneg_right sz (show 0 ≤ (loss k : ℝ) * M by positivity)]

theorem vanishing (w : X → I → Bool) (a : X → ℝ) (k : ℕ) (s : Finset X)
    (small : s.card < 2^(k+1)) (inj : Set.InjOn w ↑s)
    (ht : Tests w a 0 k s) (x : X) (hx : x ∈ s) : a x = 0 := by
  simpa using recover w a 0 le_rfl k s small inj ht x hx

end MarkedLabels
