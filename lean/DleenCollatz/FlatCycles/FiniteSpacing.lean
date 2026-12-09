import DleenCollatz.FlatCycles.SpacingTail

/-!
# Paper 20: finite near-level spacing certificates

A 128-bit outward-rounded mantissa encloses `3^r / 2^k`. The invariant is proved
with integer arithmetic; no logarithm digits, floating arithmetic, or giant
integer exponent evaluations are trusted by the certificate checker.
-/

namespace Collatz.FlatCycles.FiniteSpacing

open scoped BigOperators

/-- Fixed precision used by the finite certificate, independent of the target period. -/
def scale : ℕ := 2^128

structure Mantissa where
  clock : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def initial : Mantissa := ⟨1, scale/2, scale/2⟩

def shift (s : Mantissa) : ℕ := if 3*s.lo < 2*scale then 1 else 2

def step (s : Mantissa) : Mantissa :=
  ⟨s.clock+shift s, 3*s.lo/2^(shift s), (3*s.hi+2^(shift s)-1)/2^(shift s)⟩

def Normal (s : Mantissa) : Prop :=
  0 < s.clock ∧ scale/2 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi < scale

instance (s : Mantissa) : Decidable (Normal s) := by unfold Normal; infer_instance

/-- Cleared integer enclosure; the two endpoints are rounded outwards. -/
def Encloses (r : ℕ) (s : Mantissa) : Prop :=
  Normal s ∧ s.lo*2^s.clock ≤ scale*3^r ∧ scale*3^r ≤ s.hi*2^s.clock

theorem scale_pos : 0 < scale := by decide

instance (r : ℕ) (s : Mantissa) : Decidable (Encloses r s) := by unfold Encloses; infer_instance

theorem initial_encloses : Encloses 0 initial := by decide +kernel

/-- One rounded mantissa step preserves the enclosure at the next odd period. -/
theorem step_encloses {r : ℕ} {s : Mantissa} (h : Encloses r s) (hn : Normal (step s)) :
    Encloses (r+1) (step s) := by
  have hd : 0 < 2^(shift s) := by positivity
  have hlo := Nat.div_mul_le_self (3*s.lo) (2^(shift s))
  have hhi : 3*s.hi ≤ ((3*s.hi+2^(shift s)-1)/2^(shift s))*2^(shift s) := by
    have hh := Nat.div_add_mod (3*s.hi+2^(shift s)-1) (2^(shift s))
    have hr := Nat.mod_lt (3*s.hi+2^(shift s)-1) hd
    have hs : (3*s.hi+2^(shift s)-1)+1 = 3*s.hi+2^(shift s) := by omega
    nlinarith only [hh, hr, hs]
  refine ⟨hn, ?_, ?_⟩
  · calc
      _ = ((3*s.lo/2^(shift s))*2^(shift s))*2^s.clock := by dsimp [step]; rw [pow_add]; ring
      _ ≤ (3*s.lo)*2^s.clock := Nat.mul_le_mul_right _ hlo
      _ = 3*(s.lo*2^s.clock) := by ring
      _ ≤ 3*(scale*3^r) := Nat.mul_le_mul_left _ h.2.1
      _ = _ := by rw [pow_succ]; ring
  · calc
      _ = 3*(scale*3^r) := by rw [pow_succ]; ring
      _ ≤ 3*(s.hi*2^s.clock) := Nat.mul_le_mul_left _ h.2.2
      _ = (3*s.hi)*2^s.clock := by ring
      _ ≤ (((3*s.hi+2^(shift s)-1)/2^(shift s))*2^(shift s))*2^s.clock := Nat.mul_le_mul_right _ hhi
      _ = _ := by dsimp [step]; rw [pow_add]; ring

def prefixLength (r : ℕ) (s : Mantissa) : ℕ :=
  Nat.log2 (4*r*scale/(3*(scale-s.hi)))+1

def window (r : ℕ) (s : Mantissa) : ℕ := ((prefixLength r s+1)*r+s.clock-1)/s.clock

def BudgetOK (r : ℕ) (s : Mantissa) : Prop :=
  3*2^(prefixLength r s)*(scale-s.hi) ≥ 4*r*scale ∧
  (prefixLength r s+1)*r ≤ window r s*s.clock ∧
  window r s*min (Spacing.fGc 7 (window r s))
    (Spacing.fGc (6*(s.clock-r)/r+1) ((window r s-1)*(s.clock-r)/r+2)) < r

instance (r : ℕ) (s : Mantissa) : Decidable (BudgetOK r s) := by unfold BudgetOK; infer_instance

def check (r : ℕ) (s : Mantissa) : Bool := decide (Normal s ∧ (r < 307 ∨ BudgetOK r s))

def scan : ℕ → Mantissa → ℕ → Bool
  | _, _, 0 => true
  | r, s, n+1 => check (r+1) (step s) && scan (r+1) (step s) n

/-- A near-level cycle must use the clock determined by the outward mantissa. -/
theorem clock_eq {r : ℕ} [NeZero r] (C : OddCycle r) {s : Mantissa} (h : Encloses r s)
    (hnear : 2^C.period < 2*3^r) : C.period = s.clock := by
  have hp : 0 < 2^s.clock := by positivity
  have hs := scale_pos
  have hlow : scale ≤ 2*s.lo := by have hh := h.1.2.1; norm_num [scale] at hh ⊢; omega
  have ht : 3^r < 2^s.clock := by
    have hh := Nat.mul_lt_mul_of_pos_right h.1.2.2.2 hp
    exact Nat.lt_of_mul_lt_mul_left (h.2.2.trans_lt hh)
  have ht2 : 2^s.clock ≤ 2*3^r := by
    have hh := Nat.mul_le_mul_right (2^s.clock) hlow
    have hu := Nat.mul_le_mul_left 2 h.2.1
    have hc : scale*2^s.clock ≤ scale*(2*3^r) := by nlinarith only [hh, hu]
    exact Nat.le_of_mul_le_mul_left hc hs
  have hgap := C.three_pow_lt_two_pow
  apply le_antisymm
  · by_contra hn
    have hle : s.clock+1 ≤ C.period := by omega
    have hpw := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle
    rw [pow_succ] at hpw
    omega
  · by_contra hn
    have hle : C.period+1 ≤ s.clock := by omega
    have hpw := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle
    rw [pow_succ] at hpw
    omega

/-- Every accepted finite certificate excludes the corresponding actual near-level cycle. -/
theorem excludes_one {r : ℕ} [NeZero r] (C : OddCycle r) {s : Mantissa}
    (hE : Encloses r s) (hB : BudgetOK r s) (hr : 307 ≤ r)
    {i : ZMod r} {d : ZMod r → ℕ} (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < r, C.clock i j+d j = j*C.period/r)
    (hsep : Spacing.CyclicSeparated 7 d) (hnear : 2^C.period < 2*3^r) : False := by
  have hk := clock_eq C hE hnear
  have hfinite : C.HeightOneProfile i := by
    refine ⟨d, h0, hd, ?_⟩
    intro j hj
    simpa only [C.clock_full] using hp j hj
  obtain ⟨P, hP⟩ := C.floorProfile_of_heightOne hfinite
  have hD : 0 < 2^C.period-3^r := Nat.sub_pos_of_lt C.three_pow_lt_two_pow
  have hgap := Nat.sub_add_cancel C.three_pow_lt_two_pow.le
  have hscalegap : 0 < scale-s.hi := Nat.sub_pos_of_lt hE.1.2.2.2
  have hscaleid := Nat.sub_add_cancel hE.1.2.2.2.le
  have hcoef : (scale-s.hi)*2^C.period ≤ scale*(2^C.period-3^r) := by
    have hmant := hE.2.2
    rw [← hk] at hmant
    have he1 := congrArg (fun z : ℕ => z*2^C.period) hscaleid
    have he2 := congrArg (fun z : ℕ => scale*z) hgap
    nlinarith only [hmant, he1, he2]
  have hstates (a : ZMod r) : C.state a < 2^(prefixLength r s) := by
    have hs := P.state_size hP a
    have hscaled := Nat.mul_lt_mul_of_pos_left hs scale_pos
    have hmant := Nat.mul_le_mul_left (3*C.state a) hcoef
    have hcancel : (3*(scale-s.hi)*C.state a)*2^C.period < (4*r*scale)*2^C.period := by
      nlinarith only [hscaled, hmant]
    have hh : 3*(scale-s.hi)*C.state a < 4*r*scale := Nat.lt_of_mul_lt_mul_right hcancel
    have hBsize := hB.1
    have hc : (3*(scale-s.hi))*C.state a < (3*(scale-s.hi))*2^(prefixLength r s) := by
      nlinarith only [hh, hBsize]
    exact Nat.lt_of_mul_lt_mul_left hc
  have hspan : C.maxState-C.minState < 2^(prefixLength r s) :=
    (Nat.sub_le _ _).trans_lt (hstates C.maxIndex)
  have hM : (prefixLength r s+1)*r ≤ window r s*C.period := by simpa only [hk] using hB.2.1
  have hcount := C.cyclic_double_step_bound (n := prefixLength r s) (M := window r s)
    (by decide : 2 ≤ 7) (by omega) h0 hd hp hsep hM
    (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hspan
  have hbad := hB.2.2
  simp only [Spacing.fGc_eq, hk] at hcount hbad
  norm_num only at hcount hbad
  omega

/-- The checker is sound simultaneously for every target period in its interval. -/
theorem scan_excludes {r n : ℕ} {s : Mantissa} (hE : Encloses r s)
    (hscan : scan r s n = true) :
    ∀ R : ℕ, ∀ (_ : NeZero R), r < R → R ≤ r+n → 307 ≤ R →
    ∀ C : OddCycle R, ∀ i : ZMod R, ∀ d : ZMod R → ℕ,
      d 0 = 0 → (∀ j, d j ≤ 1) →
      (∀ j < R, C.clock i j+d j = j*C.period/R) → Spacing.CyclicSeparated 7 d →
      2^C.period < 2*3^R → False := by
  induction n generalizing r s with
  | zero => intro R _ h1 h2; omega
  | succ n ih =>
    have hh : check (r+1) (step s) = true ∧ scan (r+1) (step s) n = true := by
      simpa only [scan, Bool.and_eq_true] using hscan
    have hnext := of_decide_eq_true hh.1
    change Normal (step s) ∧ (r+1 < 307 ∨ BudgetOK (r+1) (step s)) at hnext
    have hE' := step_encloses hE hnext.1
    intro R hR hLo hHi h307 C i d h0 hd hp hsep hnear
    by_cases he : R = r+1
    · subst R
      have hb : BudgetOK (r+1) (step s) := hnext.2.resolve_left (by omega)
      exact excludes_one C hE' hb h307 h0 hd hp hsep hnear
    · exact ih hE' hh.2 R hR (by omega) (by omega) h307 C i d h0 hd hp hsep hnear

end Collatz.FlatCycles.FiniteSpacing
