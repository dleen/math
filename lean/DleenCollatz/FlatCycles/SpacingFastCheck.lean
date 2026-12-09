import DleenCollatz.FlatCycles.SpacingTail
import DleenCollatz.FlatCycles.UnimodularGap

/-! # Natural-number certificates for the middle spacing-seven range

Each continued-fraction step advances two integer intervals for opposite signed
errors. The intervals use a common scale. Numerators and determinants occur only
in the soundness proof. Small period groups share a count; larger periods use one
uniform octave estimate.
-/

namespace Collatz.FlatCycles.SpacingMiddle

open Spacing

set_option maxHeartbeats 1000000

/-- The arithmetic data consumed by the actual-cycle spacing proof. -/
def Witness (R K : ℕ) : Prop :=
  ∃ n M : ℕ, 4*R*2^K ≤ 3*2^n*(2^K-3^R) ∧ (n+1)*R ≤ M*K ∧
    M*min (fGc 7 M) (fGc (6*(K-R)/R+1) ((M-1)*(K-R)/R+2)) < R

/-- Adjacent denominators and intervals for their opposite signed errors. -/
structure Link where
  q : ℕ
  next : ℕ
  lo : ℕ
  hi : ℕ
  nextLo : ℕ
  nextHi : ℕ

def Link.advance (s : Link) : Link :=
  let a := s.lo / s.nextHi
  ⟨s.next, a*s.next+s.q, s.nextLo, s.nextHi, s.lo-a*s.nextHi, s.hi-a*s.nextLo⟩

/-- Force a natural result before the continuation retains it. This keeps
the kernel's reduced state bounded by the current link. -/
private def withNat (n : ℕ) (check : ℕ → Bool) : Bool :=
  match n with
  | 0 => check 0
  | m+1 => check (m+1)

private theorem withNat_eq (n : ℕ) (check : ℕ → Bool) : withNat n check = check n := by
  cases n <;> rfl

def Link.checkAdvance (s : Link) (check : Link → Bool) : Bool :=
  match s with
  | ⟨q, next, lo, hi, nextLo, nextHi⟩ =>
    let a := lo/nextHi
    withNat (a*next+q) fun q' =>
      withNat (lo-a*nextHi) fun lo' =>
        withNat (hi-a*nextLo) fun hi' =>
          check ⟨next, q', nextLo, nextHi, lo', hi'⟩

theorem Link.checkAdvance_eq (s : Link) (check : Link → Bool) :
    s.checkAdvance check = check s.advance := by
  cases s
  simp only [Link.checkAdvance, withNat_eq, Link.advance]

def Link.Good (s : Link) : Prop :=
  0 < s.q ∧ s.q < s.next ∧ 0 < s.nextLo ∧ s.nextHi ≤ s.lo ∧ s.q+s.next ≤ 16384*s.q

instance (s : Link) : Decidable s.Good := by
  unfold Link.Good
  infer_instance

/-- The proof tracks the numerators. Negating them and the slope on each step
keeps the determinant and the error orientation fixed. -/
structure Link.Encloses (s : Link) (S β : ℝ) (p p' : ℤ) : Prop where
  det : p*(s.next : ℤ)-p'*(s.q : ℤ) = 1
  lower : (s.lo : ℝ) ≤ S*((p : ℝ)-s.q*β)
  upper : S*((p : ℝ)-s.q*β) ≤ s.hi
  nextLower : (s.nextLo : ℝ) ≤ S*(s.next*β-(p' : ℝ))
  nextUpper : S*(s.next*β-(p' : ℝ)) ≤ s.nextHi

theorem Link.encloses_advance {s : Link} {S β : ℝ} {p p' : ℤ}
    (h : s.Encloses S β p p') :
    s.advance.Encloses S (-β) (-p') (-(p+(s.lo/s.nextHi : ℕ)*p')) := by
  let a := s.lo/s.nextHi
  have ha : a*s.nextHi ≤ s.lo := by simpa [a, Nat.mul_comm] using Nat.div_mul_le_self s.lo s.nextHi
  have h₁ := mul_le_mul_of_nonneg_left h.nextUpper (Nat.cast_nonneg (α := ℝ) a)
  have h₂ := mul_le_mul_of_nonneg_left h.nextLower (Nat.cast_nonneg (α := ℝ) a)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (-p') * ((a*s.next+s.q : ℕ) : ℤ) -
        (-(p+(a : ℤ)*p')) * (s.next : ℤ) = 1
    push_cast
    linear_combination h.det
  · change (s.nextLo : ℝ) ≤ S*(((-p' : ℤ) : ℝ)-s.next*(-β))
    push_cast
    linear_combination h.nextLower
  · change S*(((-p' : ℤ) : ℝ)-s.next*(-β)) ≤ s.nextHi
    push_cast
    linear_combination h.nextUpper
  · change ((s.lo-a*s.nextHi : ℕ) : ℝ) ≤
        S*(((a*s.next+s.q : ℕ) : ℝ)*(-β)-((-(p+(a : ℤ)*p') : ℤ) : ℝ))
    rw [Nat.cast_sub ha]
    push_cast
    linear_combination h.lower + h₁
  · change S*(((a*s.next+s.q : ℕ) : ℝ)*(-β)-((-(p+(a : ℤ)*p') : ℤ) : ℝ)) ≤
        ((s.hi-a*s.nextLo : ℕ) : ℝ)
    have hsub : (s.hi : ℝ) ≤ (s.hi-a*s.nextLo : ℕ)+a*s.nextLo := by
      exact_mod_cast (show s.hi ≤ (s.hi-a*s.nextLo)+a*s.nextLo by omega)
    push_cast
    linear_combination h.upper + h₂ + hsub

theorem Link.gap {s : Link} {S β : ℝ} {p p' : ℤ} (hS : 0 < S)
    (h : s.Encloses S β p p') (hg : s.Good)
    {R : ℕ} (hR : s.q ≤ R) (hR' : R < s.next) (K : ℤ) :
    1/((s.q+s.next : ℕ) : ℝ) ≤ |(K : ℝ)-R*β| := by
  have hpos : (0 : ℝ) < s.nextLo := by exact_mod_cast hg.2.2.1
  have horder : (s.nextHi : ℝ) ≤ s.lo := by exact_mod_cast hg.2.2.2.1
  have hsign' : 0 < (s.next : ℝ)*β-p' := pos_of_mul_pos_right
    (hpos.trans_le h.nextLower) hS.le
  have hle : (s.next : ℝ)*β-p' ≤ (p : ℝ)-s.q*β :=
    le_of_mul_le_mul_left (h.nextUpper.trans (horder.trans h.lower)) hS
  have hdet : (p : ℝ)*s.next-(p' : ℝ)*s.q = 1 := by exact_mod_cast h.det
  have hden : 0 < ((s.q+s.next : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < s.q+s.next from Nat.add_pos_left hg.1 _)
  have hmin : 1/((s.q+s.next : ℕ) : ℝ) ≤ (p : ℝ)-s.q*β := by
    apply (div_le_iff₀ hden).mpr
    push_cast
    nlinarith only [hdet, mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) s.q)]
  exact hmin.trans (UnimodularGap.lower_gap h.det (by exact_mod_cast hg.1)
    (by exact_mod_cast hg.1.trans_le hR) (by exact_mod_cast hR') (hsign'.trans_le hle) hsign')

/-- The paper's rational window bound, and the compressed length using the
strict slope bound 317/200 available throughout the middle range. -/
def window (n : ℕ) : ℕ := tailWindow n

def ranks (M : ℕ) : ℕ := (M-1)*117/200+2

/-- Sufficient data for a group starting at `start`. -/
def groupBudget (start n : ℕ) : Bool :=
  let M := window n
  decide (M*fGc 4 (ranks M) < start)

def groupPrefix (start cap : ℕ) : ℕ := Nat.log2 ((4*start*cap-1)/3)+1

def groupLast (last cap n : ℕ) : ℕ := min last (3*2^n/(4*cap))

/-- The small-range checker advances to the first period outside each group.
Fuel is only a termination bound. Running out before the end is a failure. -/
def checkGroups (last cap : ℕ) : ℕ → ℕ → Bool
  | 0, start => decide (last < start)
  | fuel+1, start =>
    if last < start then true else
      let n := groupPrefix start cap
      let stop := groupLast last cap n
      decide (start ≤ stop) && groupBudget start n &&
        checkGroups last cap fuel (stop+1)

theorem checkGroups_sound {last cap : ℕ} (hcap : 0 < cap) (fuel : ℕ) :
    ∀ {start}, checkGroups last cap fuel start = true →
      ∀ {R}, start ≤ R → R ≤ last →
        ∃ n, 4*R*cap ≤ 3*2^n ∧ groupBudget R n = true := by
  induction fuel with
  | zero =>
    intro start h R hlo hhi
    have := of_decide_eq_true h
    omega
  | succ fuel ih =>
    intro start h R hlo hhi
    let n := groupPrefix start cap
    let stop := groupLast last cap n
    have hle : ¬last < start := by omega
    have hc : (decide (start ≤ stop) = true ∧ groupBudget start n = true) ∧
        checkGroups last cap fuel (stop+1) = true := by
      simpa only [checkGroups, hle, ite_false, Bool.and_eq_true] using h
    by_cases hs : R ≤ stop
    · refine ⟨n, ?_, ?_⟩
      · have hh : R ≤ 3*2^n/(4*cap) := hs.trans (min_le_right _ _)
        have hm := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*cap)).mp hh
        convert hm using 1
        ring
      · exact decide_eq_true ((of_decide_eq_true hc.1.2).trans_le hlo)
    · exact ih hc.2 (by omega) hhi

end Collatz.FlatCycles.SpacingMiddle
