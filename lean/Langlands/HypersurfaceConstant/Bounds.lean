import Langlands.HypersurfaceConstant.Weil
import Langlands.HypersurfaceConstant.SweepData
import Langlands.HypersurfaceConstant.Hodge
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Paper 32, Theorems A–C. The explicit formulas, the Gaussian comparison of the
archimedean functionals, and the quadrature enclosures are exposed independently.
The uniform interval coverage and comparison of rational endpoints are checked here. -/

namespace Langlands.HypersurfaceConstant

open Finset
open scoped BigOperators

noncomputable section

def ratio (n d : ℕ) : ℝ := (n : ℝ) * ((d : ℝ) - 2) / d

@[irreducible] def J (w : Window) (i : ℝ) : ℝ :=
  Real.log (2 * Real.pi * w.length) + Real.eulerMascheroniConstant +
    ∫ x in (0 : ℝ)..1,
      (autocorrelation w.shape x * Real.exp (-i * w.length * x / 2) *
        (w.length * x) / Real.sinh (w.length * x) - 1) / x

@[irreducible] def primeCost (w : Window) (pk : ℕ × ℕ) : ℝ :=
  2 * window w (Real.log (pk.1 ^ (pk.2 + 1) : ℕ)) *
    Real.log pk.1 / Real.sqrt (pk.1 ^ (pk.2 + 1) : ℕ)

/-- Prime powers through 244, covering all windows in the sweep since exp(5.5) < 245.
The second coordinate is the exponent minus one. -/
@[irreducible] def primeIndices : Finset (ℕ × ℕ) :=
  ([(2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (3,0),
    (3,1), (3,2), (3,3), (3,4), (5,0), (5,1), (5,2), (7,0),
    (7,1), (11,0), (11,1), (13,0), (13,1), (17,0), (19,0), (23,0),
    (29,0), (31,0), (37,0), (41,0), (43,0), (47,0), (53,0), (59,0),
    (61,0), (67,0), (71,0), (73,0), (79,0), (83,0), (89,0), (97,0),
    (101,0), (103,0), (107,0), (109,0), (113,0), (127,0), (131,0), (137,0),
    (139,0), (149,0), (151,0), (157,0), (163,0), (167,0), (173,0), (179,0),
    (181,0), (191,0), (193,0), (197,0), (199,0), (211,0), (223,0), (227,0),
    (229,0), (233,0), (239,0), (241,0)] : List (ℕ × ℕ)).toFinset

def activePrimes (w : Window) : Finset (ℕ × ℕ) :=
  primeIndices.filter fun p => 0 < primeCost w p

theorem mem_activePrimes {w : Window} {p : ℕ × ℕ} :
    p ∈ activePrimes w ↔ p ∈ primeIndices ∧ 0 < primeCost w p :=
  mem_filter

attribute [irreducible] activePrimes

def charge (w : Window) : ℝ := ∑ p ∈ activePrimes w, primeCost w p

def largeCharge (w : Window) : ℝ :=
  ∑ p ∈ activePrimes w with 4 ≤ p.1 ^ (p.2 + 1), primeCost w p

def centralBound (v : ℝ) : ℝ := Real.sqrt (2 / (Real.pi * v))

@[irreducible] def theta (w : Window) (even omitZero : Bool) (v : ℝ) : ℝ :=
  let f := fun i : ℤ => if (i % 2 == (if even then 0 else 1)) &&
      (!omitZero || i != 0) then Real.exp (-(i : ℝ) ^ 2 / (2 * v)) else 0
  (∑' i : ℤ, f i * J w |(i : ℝ)|) / ∑' i : ℤ, f i

@[irreducible] def standardLower (w : Window) (even : Bool) (lo hi : ℝ) : ℝ :=
  if even then
    (1 - centralBound lo) * theta w true true hi -
      Real.pi * gaussianError lo / 4 - 1 / 10 ^ 12
  else theta w false true hi - gaussianError lo / 2

@[irreducible] def tensorLower (lo hi : ℝ) : ℝ :=
  theta tensorWindow true false (2 * hi) - Real.pi * gaussianError lo / 2 - 1 / 10 ^ 15

def admissibleMaximum (even : Bool) (i : ℕ) : Prop :=
  if even then i = 0 ∨ (22 ≤ i ∧ i % 2 = 0)
  else 11 ≤ i ∧ i ≠ 13 ∧ i % 2 = 1

@[irreducible] def poleUpper (even : Bool) (lo hi : ℝ) : ℝ := by
  classical
  let s := ∑ i ∈ (range 201).filter (admissibleMaximum even),
    Real.exp (-(i : ℝ) ^ 2 / hi)
  exact 2 / (Real.pi * lo) * (s + hi / 398 * Real.exp (-(199 : ℝ) ^ 2 / hi)) *
    (1 + 1 / 10 ^ 99) + gaussianError lo

@[irreducible] def poleFactor : ℝ := 4 * tensorWindow.length *
  ∫ x in (0 : ℝ)..1, autocorrelation tensorWindow.shape x

@[irreducible] def jointDenominator (w : Window) : ℝ :=
  ∑ p ∈ activePrimes w, primeCost w p ^ 2 / primeCost tensorWindow p

inductive SweepKind
  | standard | tensor | geometry
  deriving DecidableEq

inductive Schedule
  | oddLog | evenLog | oddPurity | oddPurityEnd | oddTensor | oddTensorEnd
  | evenTensor | evenTensorEnd | evenGeometry | evenGeometryEnd | oddGeometry
  deriving DecidableEq

def Schedule.data : Schedule → Sweep
  | .oddLog => Langlands.HypersurfaceConstant.oddLog
  | .evenLog => Langlands.HypersurfaceConstant.evenLog
  | .oddPurity => Langlands.HypersurfaceConstant.oddPurity
  | .oddPurityEnd => Langlands.HypersurfaceConstant.oddPurityEnd
  | .oddTensor => Langlands.HypersurfaceConstant.oddTensor
  | .oddTensorEnd => Langlands.HypersurfaceConstant.oddTensorEnd
  | .evenTensor => Langlands.HypersurfaceConstant.evenTensor
  | .evenTensorEnd => Langlands.HypersurfaceConstant.evenTensorEnd
  | .evenGeometry => Langlands.HypersurfaceConstant.evenGeometry
  | .evenGeometryEnd => Langlands.HypersurfaceConstant.evenGeometryEnd
  | .oddGeometry => Langlands.HypersurfaceConstant.oddGeometry

def Schedule.window : Schedule → Window
  | .oddLog | .evenLog => logTwoWindow
  | .oddPurity | .oddPurityEnd => reshaped
  | .oddTensor => ⟨115 / 100, 7 / 100⟩
  | .oddTensorEnd => ⟨120 / 100, 8 / 100⟩
  | .evenTensor | .evenTensorEnd => ⟨125 / 100, 7 / 100⟩
  | .evenGeometry => ⟨152 / 100, -4 / 100⟩
  | .evenGeometryEnd => ⟨155 / 100, -4 / 100⟩
  | .oddGeometry => ⟨170 / 100, -4 / 100⟩

def Schedule.even : Schedule → Bool
  | .evenLog | .evenTensor | .evenTensorEnd | .evenGeometry | .evenGeometryEnd => true
  | _ => false

def Schedule.kind : Schedule → SweepKind
  | .oddTensor | .oddTensorEnd | .evenTensor | .evenTensorEnd => .tensor
  | .evenGeometry | .evenGeometryEnd | .oddGeometry => .geometry
  | _ => .standard

def scale : ℤ := 10 ^ 10

def endpoint (v : ℤ) : ℝ := (v : ℝ) / 10 ^ 10

def sweepRowPasses (s : Sweep) (r : SweepRow) : Bool :=
  if s.denominatorHi = 0 then decide ((s.margin : ℤ) <
    r.standardLo - r.removedHi - s.chargeHi)
  else decide (0 < r.standardLo - (r.removedHi : ℤ) ∧
    (s.poleFactorHi : ℤ) * r.poleHi * s.denominatorHi <
      scale * ((r.tensorLo - (s.margin : ℤ)) * s.denominatorHi +
        (r.standardLo - r.removedHi) ^ 2))

def sweepCovers : List SweepRow → ℕ → ℕ → Bool
  | [], left, right => left == right
  | r :: rs, left, right =>
    r.left == left && decide (r.left ≤ r.right) && sweepCovers rs r.right right

set_option maxRecDepth 4096 in
theorem sweeps_checked (k : Schedule) :
    let s := k.data
    0 < s.margin ∧ (0 < s.denominatorHi ↔ k.kind = .tensor) ∧
      sweepCovers s.rows s.first s.last = true ∧ s.rows.all (sweepRowPasses s) = true := by
  cases k <;> decide +kernel

private theorem sweep_has_row (l : List SweepRow) (a b : ℕ) (R : ℝ)
    (hc : sweepCovers l a b = true) (ha : a ≤ R) (hb : R ≤ b) :
    (∃ r ∈ l, (r.left : ℝ) ≤ R ∧ R ≤ r.right) ∨ l = [] := by
  induction l generalizing a with
  | nil => exact Or.inr rfl
  | cons r rs ih =>
    simp only [sweepCovers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, _⟩, hc⟩ := hc
    apply Or.inl
    by_cases h : R ≤ (r.right : ℝ)
    · exact ⟨r, List.mem_cons_self, ha, h⟩
    · rcases ih _ hc (le_of_not_ge h) with ⟨q, hq, hqa, hqb⟩ | hnil
      · exact ⟨q, List.mem_cons_of_mem _ hq, hqa, hqb⟩
      · subst rs
        simp [sweepCovers] at hc
        linarith [show (r.right : ℝ) = b by exact_mod_cast hc]

theorem sweep_row_exists (k : Schedule) {R : ℝ}
    (ha : (k.data.first : ℝ) ≤ R) (hb : R ≤ k.data.last) :
    ∃ r ∈ k.data.rows, (r.left : ℝ) ≤ R ∧ R ≤ r.right := by
  rcases sweep_has_row _ _ _ R (sweeps_checked k).2.2.1 ha hb with h | h
  · exact h
  · cases k <;> contradiction

private theorem standard_row_margin {s : Sweep} {r : SweepRow} (hd : s.denominatorHi = 0)
    (h : sweepRowPasses s r = true) :
    endpoint s.margin < endpoint r.standardLo - endpoint r.removedHi - endpoint s.chargeHi := by
  simp [sweepRowPasses, hd] at h
  have h' : (s.margin : ℝ) < (r.standardLo : ℝ) - r.removedHi - s.chargeHi := by exact_mod_cast h
  unfold endpoint
  push_cast
  linarith

private theorem tensor_row_margin {s : Sweep} {r : SweepRow} (hd : 0 < s.denominatorHi)
    (h : sweepRowPasses s r = true) :
    0 < endpoint r.standardLo - endpoint r.removedHi ∧ endpoint s.margin <
      endpoint r.tensorLo + (endpoint r.standardLo - endpoint r.removedHi) ^ 2 /
        endpoint s.denominatorHi - endpoint s.poleFactorHi * endpoint r.poleHi := by
  simp [sweepRowPasses, hd.ne'] at h
  constructor
  · have h' : (r.removedHi : ℝ) < (r.standardLo : ℝ) := by
      exact_mod_cast (show (r.removedHi : ℤ) < r.standardLo by omega)
    unfold endpoint
    push_cast
    linarith
  · have h' : (s.poleFactorHi : ℝ) * r.poleHi * s.denominatorHi <
        (10 : ℝ)^10 * (((r.tensorLo : ℝ) - s.margin) * s.denominatorHi +
          ((r.standardLo : ℝ) - r.removedHi)^2) := by
      exact_mod_cast (show (s.poleFactorHi : ℤ) * r.poleHi * s.denominatorHi <
          (10 : ℤ)^10 * ((r.tensorLo - (s.margin : ℤ)) * s.denominatorHi +
            (r.standardLo - r.removedHi)^2) from h.2)
    have hpos : 0 < (s.denominatorHi : ℝ) := by exact_mod_cast hd
    have hden : 0 < endpoint s.denominatorHi := by
      unfold endpoint
      push_cast
      positivity
    have heq : endpoint s.margin - endpoint r.tensorLo +
        endpoint s.poleFactorHi * endpoint r.poleHi <
        (endpoint r.standardLo - endpoint r.removedHi)^2 / endpoint s.denominatorHi := by
      apply (lt_div_iff₀ hden).2
      unfold endpoint
      push_cast
      linear_combination h' / (10000000000 : ℝ)^3
    linarith

/-- Analytic enclosures for the quantities evaluated in `lower.py`. -/
structure SweepEnclosures : Prop where
  standard : ∀ (k : Schedule) (r : SweepRow), r ∈ k.data.rows →
    endpoint r.standardLo ≤ standardLower k.window k.even ((r.left : ℝ) / 3) ((r.right : ℝ) / 3)
  removed : ∀ (k : Schedule) (r : SweepRow), r ∈ k.data.rows → k.kind ≠ .standard →
    (if k.even then centralBound ((r.left : ℝ) / 3) * charge k.window else 0) ≤ endpoint r.removedHi
  pureCost : ∀ k : Schedule, k.kind = .standard → charge k.window ≤ endpoint k.data.chargeHi
  geometricCost : ∀ k : Schedule, k.kind = .geometry →
    largeCharge k.window + 1 / 10 ^ 20 ≤ endpoint k.data.chargeHi
  tensor : ∀ (k : Schedule) (r : SweepRow), r ∈ k.data.rows → k.kind = .tensor →
    endpoint r.tensorLo ≤ tensorLower ((r.left : ℝ) / 3) ((r.right : ℝ) / 3)
  pole : ∀ (k : Schedule) (r : SweepRow), r ∈ k.data.rows → k.kind = .tensor →
    poleUpper k.even ((r.left : ℝ) / 3) ((r.right : ℝ) / 3) ≤ endpoint r.poleHi
  denominator : ∀ k : Schedule, k.kind = .tensor →
    jointDenominator k.window ≤ endpoint k.data.denominatorHi
  factor : ∀ k : Schedule, k.kind = .tensor → poleFactor ≤ endpoint k.data.poleFactorHi

def hodgeMultiplicity (n d : ℕ) (i : ℤ) : ℤ :=
  if i % 2 = (n : ℤ) % 2 ∧ |i| ≤ (n : ℤ) - 2 then
    extendedCoeff (jacobian n (d - 1)) (hodgeIndex n d i)
  else 0

@[irreducible] def hodgeArchimedean (n d : ℕ) (w : Window) : ℝ :=
  ∑ j ∈ (range (2 * n + 1)).filter (· ≠ n),
    let i : ℤ := (j : ℤ) - n
    (hodgeMultiplicity n d i : ℝ) / primitiveRank n d * J w |(i : ℝ)|

def linearPrimes (w : Window) (z : ℕ × ℕ → ℂ) : ℝ :=
  ∑ p ∈ activePrimes w, primeCost w p * (z p).re

@[irreducible] def quadraticPrimes (w : Window) (z : ℕ × ℕ → ℂ) : ℝ :=
  ∑ p ∈ activePrimes w, primeCost w p * ‖z p‖ ^ 2

def onRow (n d : ℕ) (k : Schedule) (r : SweepRow) : Prop :=
  k.even = (n % 2 == 0) ∧ r ∈ k.data.rows ∧
    (r.left : ℝ) ≤ ratio n d ∧ ratio n d ≤ r.right

/-- The standard explicit formula after trivial-factor removal, purity, and
the parity-sensitive scalar comparison of the Gaussian and Hodge laws. -/
structure StandardFormula (n d : ℕ) where
  traces : ℕ × ℕ → ℂ
  removed : ℝ
  purity : ∀ p, ‖traces p‖ ≤ 1
  noOddRemoval : n % 2 = 1 → removed = 0
  explicitFormula : ∀ k : Schedule,
    hodgeArchimedean n d k.window + linearPrimes k.window traces -
      removed * charge k.window ≤ 0
  gaussian : ∀ k r, onRow n d k r →
    standardLower k.window k.even ((r.left : ℝ) / 3) ((r.right : ℝ) / 3) ≤ hodgeArchimedean n d k.window
  central : ∀ k r, onRow n d k r → k.even = true → removed ≤ centralBound ((r.left : ℝ) / 3)

theorem charge_nonnegative (w : Window) : 0 ≤ charge w :=
  sum_nonneg fun _ hp => (mem_activePrimes.mp hp).2.le

theorem purity_prime_lower {w : Window} {z : ℕ × ℕ → ℂ} (h : ∀ p, ‖z p‖ ≤ 1) :
    -charge w ≤ linearPrimes w z := by
  unfold charge linearPrimes
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  rw [← mul_neg_one]
  apply mul_le_mul_of_nonneg_left _ (mem_activePrimes.mp hp).2.le
  linarith [(neg_le_abs (z p).re).trans ((Complex.abs_re_le_norm _).trans (h p))]

private theorem removal_le {n d k r} (f : StandardFormula n d) (h : onRow n d k r) :
    f.removed * charge k.window ≤
      if k.even then centralBound ((r.left : ℝ) / 3) * charge k.window else 0 := by
  split
  case isTrue he =>
    exact mul_le_mul_of_nonneg_right (f.central k r h he) (charge_nonnegative _)
  case isFalse he =>
    have ho : n % 2 = 1 := by
      have hk := h.1
      by_contra hn
      have hn' : n % 2 = 0 := by omega
      simp [hn'] at hk
      exact he hk
    rw [f.noOddRemoval ho, zero_mul]

private theorem standard_exclusion {n d k r} (f : StandardFormula n d) (c : SweepEnclosures)
    (h : onRow n d k r) (hk : k.kind = .standard) (ho : n % 2 = 1) : False := by
  have H := sweeps_checked k
  have hr := List.all_eq_true.mp H.2.2.2 r h.2.1
  have hd : k.data.denominatorHi = 0 := by
    by_contra hn
    have := H.2.1.mp (Nat.pos_of_ne_zero hn)
    cases hk.symm.trans this
  have hm := standard_row_margin hd hr
  have hn : 0 ≤ endpoint k.data.margin := by unfold endpoint; positivity
  have hh := (c.standard k r h.2.1).trans (f.gaussian k r h)
  have hcost := c.pureCost k hk
  have hprime := purity_prime_lower f.purity (w := k.window)
  have hformula := f.explicitFormula k
  rw [f.noOddRemoval ho, zero_mul, sub_zero] at hformula
  have hrem : 0 ≤ endpoint r.removedHi := by unfold endpoint; positivity
  linarith

@[irreducible] def PrimeOverlap (w : Window) : Prop :=
  activePrimes w ⊆ activePrimes tensorWindow

@[irreducible] def TensorInequality (arch poles : ℝ) (traces : ℕ × ℕ → ℂ) : Prop :=
  arch + quadraticPrimes tensorWindow traces - poleFactor * poles ≤ 0

/-- The Rankin–Selberg formula and its archimedean comparison. The algebraic
bound on the repeated-constituent pole coefficient is in `Weil.lean`. -/
structure TensorFormula (n d : ℕ) (f : StandardFormula n d) where
  archimedean : ℝ
  normalizedPole : ℝ
  pole_nonnegative : 0 ≤ normalizedPole
  archLower : ∀ k r, onRow n d k r → k.kind = .tensor →
    tensorLower ((r.left : ℝ) / 3) ((r.right : ℝ) / 3) ≤ archimedean
  poleUpperBound : ∀ k r, onRow n d k r → k.kind = .tensor →
    normalizedPole ≤ poleUpper k.even ((r.left : ℝ) / 3) ((r.right : ℝ) / 3)
  factor_nonnegative : 0 ≤ poleFactor
  primesSupported : ∀ k : Schedule, k.kind = .tensor → PrimeOverlap k.window
  denominator_pos : ∀ k : Schedule, k.kind = .tensor → 0 < jointDenominator k.window
  explicitFormula : TensorInequality archimedean normalizedPole f.traces

set_option maxHeartbeats 30000 in
private theorem tensor_exclusion {n d k r} (f : StandardFormula n d) (t : TensorFormula n d f)
    (c : SweepEnclosures) (h : onRow n d k r) (hk : k.kind = .tensor) : False := by
  have H := sweeps_checked k
  have hr := List.all_eq_true.mp H.2.2.2 r h.2.1
  obtain ⟨hD, hm⟩ := tensor_row_margin (H.2.1.mpr hk) hr
  have hm0 : 0 ≤ endpoint k.data.margin := by unfold endpoint; positivity
  let D := endpoint r.standardLo - endpoint r.removedHi
  have hArch := (c.standard k r h.2.1).trans (f.gaussian k r h)
  have hrem := (removal_le f h).trans (c.removed k r h.2.1 (by simp [hk]))
  have hw := f.explicitFormula k
  have hDtrace : D ≤ -linearPrimes k.window f.traces := by dsimp [D]; linarith
  have hs := t.primesSupported k hk
  unfold PrimeOverlap at hs
  have hcostpos (p : ℕ × ℕ) (hp : p ∈ activePrimes k.window) :
      0 < primeCost tensorWindow p := (mem_activePrimes.mp (hs hp)).2
  have hpositive := t.denominator_pos k hk
  have hprime : D ≤ -(∑ i ∈ activePrimes k.window,
      primeCost k.window i * (f.traces i).re) := hDtrace
  have hsum := weighted_prime_square (activePrimes k.window) (primeCost k.window)
    (primeCost tensorWindow) f.traces hcostpos
    D hD.le hprime (by simpa only [jointDenominator] using hpositive)
  have hsum' : D ^ 2 / jointDenominator k.window ≤ quadraticPrimes tensorWindow f.traces := by
    rw [jointDenominator, quadraticPrimes]
    exact hsum.trans (sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
      mul_nonneg (mem_activePrimes.mp hi).2.le (sq_nonneg _))
  have hden := c.denominator k hk
  have hdiv : D ^ 2 / endpoint k.data.denominatorHi ≤ D ^ 2 / jointDenominator k.window :=
    div_le_div_of_nonneg_left (sq_nonneg _) (t.denominator_pos k hk) hden
  have harch := (c.tensor k r h.2.1 hk).trans (t.archLower k r h hk)
  have hpole := (t.poleUpperBound k r h hk).trans (c.pole k r h.2.1 hk)
  have hprod : poleFactor * t.normalizedPole ≤ endpoint k.data.poleFactorHi * endpoint r.poleHi :=
    mul_le_mul (c.factor k hk) hpole t.pole_nonnegative
      (t.factor_nonnegative.trans (c.factor k hk))
  have hformula := t.explicitFormula
  unfold TensorInequality at hformula
  have hsq := hdiv.trans hsum'
  change endpoint k.data.margin < endpoint r.tensorLo +
    D ^ 2 / endpoint k.data.denominatorHi - endpoint k.data.poleFactorHi * endpoint r.poleHi at hm
  linarith

/-- The trace-formula comparison against the ambient projective space. -/
theorem point_count_trace_bound {points ambient cap trace : ℝ} (hn : 0 ≤ points)
    (ha : ambient ≤ cap) (heq : trace = points - ambient) (hu : trace ≤ cap) :
    |trace| ≤ cap := by
  rw [abs_le]
  constructor <;> linarith

/-- The exponential bound used at both small primes on all geometric sweeps. -/
theorem small_prime_exponential_bound (n : ℕ) (hn : 555 ≤ n) :
    36 * (Real.sqrt 3 / 2) ^ n < (1 : ℝ) / 10 ^ 20 := by
  have hs : Real.sqrt 3 / 2 ≤ (7 : ℝ) / 8 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hnon : 0 ≤ Real.sqrt 3 / 2 := by positivity
  calc
    _ ≤ 36 * ((7 : ℝ) / 8) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hs _) (by norm_num)
    _ ≤ 36 * ((7 : ℝ) / 8) ^ (440 : ℕ) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 440 ≤ n by omega)) (by norm_num)
    _ < _ := by
      have h : ((7 : ℝ) / 8) ^ (20 : ℕ) ≤ 1 / 10 := by norm_num
      rw [show (440 : ℕ) = 20 * 22 by decide, pow_mul]
      have hp := pow_le_pow_left₀ (show 0 ≤ ((7 : ℝ) / 8) ^ (20 : ℕ) by positivity) h 22
      calc
        _ ≤ 36 * (1 / 10 : ℝ) ^ (22 : ℕ) := mul_le_mul_of_nonneg_left hp (by norm_num)
        _ < _ := by norm_num

/-- Finite-prime consequence of the geometric point counts, before removing
the primitive trivial factors. -/
structure GeometricFormula (n d : ℕ) (f : StandardFormula n d) : Prop where
  smallPrimeTrace : ∀ p ∈ primeIndices, p.1 ^ (p.2 + 1) < 4 →
    |(f.traces p).re| ≤ 6 * (Real.sqrt 3 / 2) ^ n
  smallPrimeCost : ∀ k : Schedule, k.kind = .geometry →
    (∑ p ∈ activePrimes k.window with ¬ 4 ≤ p.1 ^ (p.2 + 1), primeCost k.window p) ≤ 6
  evenBaseline : n % 2 = 0 → 555 ≤ ratio n d

private theorem geometric_prime_lower {n d : ℕ} {k : Schedule} (f : StandardFormula n d)
    (g : GeometricFormula n d f) (hk : k.kind = .geometry) (hn : 555 ≤ n) :
    -(largeCharge k.window + 1 / 10 ^ 20) ≤ linearPrimes k.window f.traces := by
  let s := activePrimes k.window
  let big := fun p : ℕ × ℕ => 4 ≤ p.1 ^ (p.2 + 1)
  let B := 6 * (Real.sqrt 3 / 2) ^ n
  have hx : ∀ p ∈ s, -(if big p then 1 else B) ≤ (f.traces p).re := by
    intro p hp
    split
    · linarith [(neg_le_abs (f.traces p).re).trans
        ((Complex.abs_re_le_norm _).trans (f.purity p))]
    · linarith [(neg_le_abs (f.traces p).re).trans
        (g.smallPrimeTrace p (mem_activePrimes.mp hp).1 (by simpa [big] using ‹¬ big p›))]
  have hall : ∑ p ∈ s, -(primeCost k.window p * (if big p then 1 else B)) ≤
      linearPrimes k.window f.traces := by
    apply sum_le_sum
    intro p hp
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (hx p hp) (mem_activePrimes.mp hp).2.le
  rw [sum_neg_distrib] at hall
  rw [← sum_filter_add_sum_filter_not s big] at hall
  have hbig : ∑ p ∈ s with big p, primeCost k.window p * (if big p then 1 else B) =
      largeCharge k.window := by
    apply sum_congr rfl
    intro p hp
    rw [ite_eq_left (mem_filter.mp hp).2, mul_one]
  have hsmall : ∑ p ∈ s with ¬big p, primeCost k.window p * (if big p then 1 else B) =
      (∑ p ∈ s with ¬big p, primeCost k.window p) * B := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [ite_eq_right (mem_filter.mp hp).2]
  rw [hbig, hsmall] at hall
  have hprod := mul_le_mul_of_nonneg_right (g.smallPrimeCost k hk) (show 0 ≤ B by positivity)
  have hnum := small_prime_exponential_bound n hn
  dsimp [B] at hprod
  linarith

private theorem geometry_exclusion {n d k r} (f : StandardFormula n d) (g : GeometricFormula n d f)
    (c : SweepEnclosures) (h : onRow n d k r) (hk : k.kind = .geometry) (hn : 555 ≤ n) : False := by
  have H := sweeps_checked k
  have hd : k.data.denominatorHi = 0 := by
    by_contra hn
    have := H.2.1.mp (Nat.pos_of_ne_zero hn)
    cases hk.symm.trans this
  have hm := standard_row_margin hd (List.all_eq_true.mp H.2.2.2 r h.2.1)
  have hn' : 0 ≤ endpoint k.data.margin := by unfold endpoint; positivity
  have hArch := (c.standard k r h.2.1).trans (f.gaussian k r h)
  have hrem := (removal_le f h).trans (c.removed k r h.2.1 (by simp [hk]))
  have hw := f.explicitFormula k
  have hp := geometric_prime_lower f g hk hn
  have hc := c.geometricCost k hk
  linarith

theorem ratio_le_dimension {n d : ℕ} (hd : 3 ≤ d) : ratio n d ≤ n := by
  have hd' : (0 : ℝ) < d := by positivity
  unfold ratio
  apply (div_le_iff₀ hd').2
  nlinarith [show 0 ≤ (n : ℝ) by positivity]

private theorem on_row_of_interval {n d : ℕ} (k : Schedule)
    (hp : k.even = (n % 2 == 0)) (hl : (k.data.first : ℝ) ≤ ratio n d)
    (hu : ratio n d ≤ k.data.last) : ∃ r, onRow n d k r := by
  obtain ⟨r, hr, h₁, h₂⟩ := sweep_row_exists k hl hu
  exact ⟨r, hp, hr, h₁, h₂⟩

/-- The Chenevier sign theorem supplies the odd baseline 661.168 in the paper.
Only the weaker 661 is needed by the sweeps. -/
theorem theorem_A {n d : ℕ} (f : StandardFormula n d) (c : SweepEnclosures)
    (odd : n % 2 = 1) (baseline : 661 ≤ ratio n d) : 772 < ratio n d := by
  by_contra! h
  by_cases h770 : ratio n d ≤ 770
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .oddPurity
      (by simp [Schedule.even, odd]) baseline h770
    exact standard_exclusion f c hr rfl odd
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .oddPurityEnd
      (by simp [Schedule.even, odd]) (le_of_not_ge h770) h
    exact standard_exclusion f c hr rfl odd

theorem theorem_B_odd {n d : ℕ} (f : StandardFormula n d) (t : TensorFormula n d f)
    (c : SweepEnclosures) (odd : n % 2 = 1) (baseline : 661 ≤ ratio n d) : 859 < ratio n d := by
  by_contra! h
  have h772 := theorem_A f c odd baseline
  by_cases h855 : ratio n d ≤ 855
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .oddTensor
      (by simp [Schedule.even, odd]) (show (770 : ℝ) ≤ ratio n d by linarith) h855
    exact tensor_exclusion f t c hr rfl
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .oddTensorEnd
      (by simp [Schedule.even, odd]) (le_of_not_ge h855) h
    exact tensor_exclusion f t c hr rfl

theorem theorem_B_even {n d : ℕ} (f : StandardFormula n d) (t : TensorFormula n d f)
    (c : SweepEnclosures) (even : n % 2 = 0) (baseline : 555 ≤ ratio n d) : 751 < ratio n d := by
  by_contra! h
  by_cases h750 : ratio n d ≤ 750
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .evenTensor
      (by simp [Schedule.even, even]) baseline h750
    exact tensor_exclusion f t c hr rfl
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .evenTensorEnd
      (by simp [Schedule.even, even]) (le_of_not_ge h750) h
    exact tensor_exclusion f t c hr rfl

theorem theorem_C_odd {n d : ℕ} (hd : 3 ≤ d) (f : StandardFormula n d)
    (g : GeometricFormula n d f) (c : SweepEnclosures) (odd : n % 2 = 1)
    (baseline : 661 ≤ ratio n d) : 1100 < ratio n d := by
  by_contra! h
  have hn : 555 ≤ n := by exact_mod_cast (show (555 : ℝ) ≤ n by linarith [ratio_le_dimension hd (n := n)])
  obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .oddGeometry
    (by simp [Schedule.even, odd]) baseline h
  exact geometry_exclusion f g c hr rfl hn

theorem theorem_C_even {n d : ℕ} (hd : 3 ≤ d) (f : StandardFormula n d)
    (g : GeometricFormula n d f) (c : SweepEnclosures) (even : n % 2 = 0) : 907 < ratio n d := by
  by_contra! h
  have baseline := g.evenBaseline even
  have hn : 555 ≤ n := by exact_mod_cast (baseline.trans (ratio_le_dimension hd))
  by_cases h900 : ratio n d ≤ 900
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .evenGeometry
      (by simp [Schedule.even, even]) baseline h900
    exact geometry_exclusion f g c hr rfl hn
  · obtain ⟨r, hr⟩ := on_row_of_interval (n := n) (d := d) .evenGeometryEnd
      (by simp [Schedule.even, even]) (le_of_not_ge h900) h
    exact geometry_exclusion f g c hr rfl hn

end

end Langlands.HypersurfaceConstant
