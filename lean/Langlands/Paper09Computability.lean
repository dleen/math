import Langlands.Paper09Completion
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Paper 09 Section 5: Computability of the Supercritical Cartier Basin Distance (`thm:compute-distance`)

Formalizes Theorem `thm:compute-distance` of Paper 09 (`09-dirichlet-cartier-basin-distance`):
For any computable real `η > 1`, the following are equivalent:
1. `IsComputableReal (Real.sqrt (cartierDistSq η))` (`D_η` is computable),
2. `IsComputableReal (cartierDistSq η)` (`D_η^2` is computable),
3. `IsComputableReal (dirichletMass η basin)` (`M_η(B)` is computable),
4. `ComputablePred (fun n : ℕ => n ∈ basin)` (`B` is decidable).

Consequently, computability of `D_η` at one computable supercritical parameter `η > 1`
implies computability at every computable supercritical parameter.
-/

namespace Langlands.Paper09Computability

open Filter Set Classical
open Langlands.CartierBasinDistance Langlands.DirichletCartierRange Langlands.Paper09Completion
open scoped BigOperators Topology

/-! ## Section 1: Computable Reals & Primitive-Recursive Arithmetic Helpers -/

/-- A real number `x` is computable if a total computable algorithm produces rational
approximants `p(k) / q(k)` with `|p(k) / q(k) - x| ≤ 2^(-k)` on input `k`.
(Here `p(k) = (a(k) : ℤ) - (b(k) : ℤ)` represented by a pair of `ℕ` functions, which is
equivalent to `ℤ`-valued numerators; for nonnegative reals we also prove equivalence with
nonnegative rational approximants `p(k) / q(k)`.) -/
def IsComputableReal (x : ℝ) : Prop :=
  ∃ (a b q : ℕ → ℕ), Computable a ∧ Computable b ∧ Computable q ∧ (∀ k, 0 < q k) ∧
    ∀ k : ℕ, |((a k : ℝ) - (b k : ℝ)) / (q k : ℝ) - x| ≤ (2 : ℝ)⁻¹ ^ k

/-- Nonnegative rational approximator form (equivalent to `IsComputableReal x` whenever `0 ≤ x`). -/
def IsComputableNonnegReal (x : ℝ) : Prop :=
  ∃ (p q : ℕ → ℕ), Computable p ∧ Computable q ∧ (∀ k, 0 < q k) ∧
    ∀ k : ℕ, |(p k : ℝ) / (q k : ℝ) - x| ≤ (2 : ℝ)⁻¹ ^ k

/-- Uniformly computable family of nonnegative reals indexed by `ℕ`. -/
def IsUniformlyComputableNonneg (f : ℕ → ℝ) : Prop :=
  ∃ (p q : ℕ → ℕ → ℕ), Computable₂ p ∧ Computable₂ q ∧ (∀ n k, 0 < q n k) ∧
    ∀ n k : ℕ, |(p n k : ℝ) / (q n k : ℝ) - f n| ≤ (2 : ℝ)⁻¹ ^ k

/-- `IsComputableReal x ↔ IsComputableNonnegReal x` for `x ≥ 0`. -/
theorem isComputableReal_iff_nonneg {x : ℝ} (hx : 0 ≤ x) :
    IsComputableReal x ↔ IsComputableNonnegReal x := by
  constructor
  · rintro ⟨a, b, q, ha, hb, hq, hqpos, happrox⟩
    refine ⟨fun k => a k - b k, q,
      (Primrec.nat_sub.to_comp.comp ha hb), hq, hqpos, fun k => ?_⟩
    by_cases hle : b k ≤ a k
    · have hsub : ((a k - b k : ℕ) : ℝ) = (a k : ℝ) - (b k : ℝ) := Nat.cast_sub hle
      rw [hsub]; exact happrox k
    · have h0 : a k - b k = 0 := Nat.sub_eq_zero_of_le (by omega)
      dsimp only; rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hx]
      have hneg : ((a k : ℝ) - (b k : ℝ)) / (q k : ℝ) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
        have : (a k : ℝ) ≤ (b k : ℝ) := by exact_mod_cast (show a k ≤ b k by omega)
        linarith
      have h1 := happrox k
      rw [abs_le] at h1
      linarith
  · rintro ⟨p, q, hp, hq, hqpos, happrox⟩
    refine ⟨p, fun _ => 0, q, hp, Computable.const 0, hq, hqpos, fun k => ?_⟩
    simpa using happrox k

/-! ### Basic `Primrec` and `Computable` combinators on `ℕ` -/

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Primrec (fun p : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * p.1) p.2) :=
    Primrec.nat_rec' Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  refine h.of_eq fun p => ?_
  induction p.2 with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

private lemma primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) n) :=
    Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.factorial_succ, ih]

private lemma computable_sum_range {α : Type*} [Primcodable α] {g : α → ℕ → ℕ}
    (hg : Computable₂ g) :
    Computable₂ (fun (a : α) (N : ℕ) => ∑ i ∈ Finset.range N, g a i) := by
  have hstep : Computable₂ (fun (p : α × ℕ) (ih : ℕ × ℕ) => ih.2 + g p.1 ih.1) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have h : Computable (fun p : α × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + g p.1 i) p.2) :=
    Computable.nat_rec Computable.snd (Computable.const 0) hstep
  refine h.of_eq fun p => ?_
  induction p.2 with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

private lemma computable_pow2 : Computable (fun k : ℕ => 2 ^ k) :=
  (primrec_pow.comp (Primrec.const 2) Primrec.id).to_comp

private lemma computablePred_nat_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a ≤ g a) := by
  refine Computable.computablePred ?_
  have h : Primrec (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    Primrec.nat_le.decide
  exact h.to_comp.comp (hf.pair hg)

private lemma computablePred_nat_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a < g a) :=
  computablePred_nat_le (Primrec.succ.to_comp.comp hf) hg

private lemma computablePred_nat_eq {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a = g a) := by
  refine Computable.computablePred ?_
  have h : Primrec (fun p : ℕ × ℕ => decide (p.1 = p.2)) := Primrec.eq.decide
  exact h.to_comp.comp (hf.pair hg)

private lemma computablePred_or {α : Type*} [Primcodable α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun a => P a ∨ Q a) := by
  refine Computable.computablePred ?_
  have hor : Computable (fun p : Bool × Bool => p.1 || p.2) :=
    (Primrec.or.comp Primrec.fst Primrec.snd).to_comp
  exact (hor.comp (hP.decide.pair hQ.decide)).of_eq fun a => by simp

/-- Dyadic-denominator normal form for `IsComputableNonnegReal`. -/
private lemma isComputableNonnegReal_dyadic {x : ℝ} (hx : IsComputableNonnegReal x) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ k : ℕ, |(f k : ℝ) / (2 : ℝ) ^ k - x| ≤ (2 : ℝ)⁻¹ ^ k := by
  rcases hx with ⟨p, q, hp, hq, hqpos, happrox⟩
  -- `f k := (p (k + 1) * 2 ^ (k + 1) + q (k + 1)) / (2 * q (k + 1))`
  -- Note `|(f k) / 2^k - p(k+1)/q(k+1)| ≤ 1 / 2^(k+1)`!
  let f : ℕ → ℕ := fun k => (p (k + 1) * 2 ^ (k + 1) + q (k + 1)) / (2 * q (k + 1))
  have hf : Computable f := by
    have hp1 : Computable (fun k => p (k + 1)) := hp.comp Primrec.succ.to_comp
    have hq1 : Computable (fun k => q (k + 1)) := hq.comp Primrec.succ.to_comp
    have h2k1 : Computable (fun k => 2 ^ (k + 1)) := computable_pow2.comp Primrec.succ.to_comp
    exact Primrec.nat_div.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hp1 h2k1) hq1)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hq1)
  refine ⟨f, hf, fun k => ?_⟩
  have hqk : (0 : ℝ) < (q (k + 1) : ℝ) := Nat.cast_pos.mpr (hqpos (k + 1))
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- Nearest-integer rounding error: `|(a + b) / (2 * b) - a / (2 * b)| ≤ 1 / 2`.
  -- With `a = p(k+1) * 2^(k+1)`, `b = q(k+1)`:
  -- `f k * (2 * q(k+1)) ≤ p(k+1) * 2^(k+1) + q(k+1)` and `p(k+1) * 2^(k+1) + q(k+1) < (f k + 1) * (2 * q(k+1))`.
  have hle1 : f k * (2 * q (k + 1)) ≤ p (k + 1) * 2 ^ (k + 1) + q (k + 1) :=
    Nat.div_mul_le_self _ _
  have hlt2 : p (k + 1) * 2 ^ (k + 1) + q (k + 1) < (f k + 1) * (2 * q (k + 1)) := by
    have h := Nat.lt_mul_div_succ (p (k + 1) * 2 ^ (k + 1) + q (k + 1)) (by have := hqpos (k + 1); omega : 0 < 2 * q (k + 1))
    dsimp only [f]; rw [mul_comm _ (2 * q (k + 1))]; exact h
  have hle1R : (f k : ℝ) * (2 * (q (k + 1) : ℝ)) ≤ (p (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) + (q (k + 1) : ℝ) := by
    exact_mod_cast hle1
  have hlt2R : (p (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) + (q (k + 1) : ℝ) < ((f k : ℝ) + 1) * (2 * (q (k + 1) : ℝ)) := by
    exact_mod_cast hlt2
  have hround : |(f k : ℝ) / (2 : ℝ) ^ k - (p (k + 1) : ℝ) / (q (k + 1) : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
    rw [abs_le, inv_pow, pow_succ]
    constructor
    · -- Clear `2^(k+1) * q(k+1)`:
      have h1 : (p (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) - (q (k + 1) : ℝ) ≤ (f k : ℝ) * (2 * (q (k + 1) : ℝ)) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (q (k + 1) : ℝ) by positivity)
      have hl : ((p (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) - (q (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (q (k + 1) : ℝ)) =
          (p (k + 1) : ℝ) / (q (k + 1) : ℝ) - ((2 : ℝ) ^ k * 2)⁻¹ := by
        rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
      have hr : (f k : ℝ) * (2 * (q (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (q (k + 1) : ℝ)) =
          (f k : ℝ) / (2 : ℝ) ^ k := by
        rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
      rw [hl, hr] at h2
      linarith
    · have h2 := div_le_div_of_nonneg_right hle1R (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (q (k + 1) : ℝ) by positivity)
      have hl : (f k : ℝ) * (2 * (q (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (q (k + 1) : ℝ)) =
          (f k : ℝ) / (2 : ℝ) ^ k := by
        rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
      have hr : ((p (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) + (q (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (q (k + 1) : ℝ)) =
          (p (k + 1) : ℝ) / (q (k + 1) : ℝ) + ((2 : ℝ) ^ k * 2)⁻¹ := by
        rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
      rw [hl, hr] at h2
      linarith
  have htri : |(f k : ℝ) / (2 : ℝ) ^ k - x| ≤
      |(f k : ℝ) / (2 : ℝ) ^ k - (p (k + 1) : ℝ) / (q (k + 1) : ℝ)| +
      |(p (k + 1) : ℝ) / (q (k + 1) : ℝ) - x| := by
    simpa using abs_sub_le ((f k : ℝ) / (2 : ℝ) ^ k) ((p (k + 1) : ℝ) / (q (k + 1) : ℝ)) x
  have hsum : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by
    rw [pow_succ]; ring
  linarith [happrox (k + 1)]

/-! ## Section 2: Closure under Reciprocal, Square, Square Root, `exp`, `log`, and `rpow` -/

/-- Reciprocal preserves computability for positive reals. -/
theorem isComputableNonnegReal_inv {x : ℝ} (hx : 0 < x)
    (hc : IsComputableNonnegReal x) : IsComputableNonnegReal x⁻¹ := by
  rcases hc with ⟨p, q, hp, hq, hqpos, happrox⟩
  -- Pick a fixed natural `M ≥ 1` with `1 / M ≤ x / 2` (so `x ≥ 2 / M`).
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / x)
  have hMpos : 1 ≤ M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0] at this; simp at this)
  have hx_ge : 2 / (M : ℝ) ≤ x := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < M)]
    have := (div_lt_iff₀ hx).mp hM
    linarith
  -- Pick fixed `s` with `2^s ≥ M^2` (and `2^s ≥ 2 * M`), so `2^(-k - s) ≤ 2^(-k) / M^2` and `≤ 1 / M`.
  let s : ℕ := 2 * M + 2
  have h2s_ge : (M : ℝ) ^ 2 ≤ (2 : ℝ) ^ s := by
    have h1 : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
    have h2 : M ^ 2 ≤ 2 ^ (2 * M) := by
      calc M ^ 2 ≤ (2 ^ M) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ (2 * M) := by rw [← pow_mul, mul_comm]
    have h3 : 2 ^ (2 * M) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast h2.trans h3
  have h2s_geM : (M : ℝ) ≤ (2 : ℝ) ^ s := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
    nlinarith
  -- For `k' = k + s`, `p k' / q k' ≥ x - 2^(-s) ≥ 2/M - 1/M = 1/M > 0`, so `p k' > 0`!
  refine ⟨fun k => q (k + s), fun k => p (k + s),
    hq.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const s)),
    hp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const s)),
    fun k => ?_, fun k => ?_⟩
  · have h1 := happrox (k + s)
    rw [abs_le] at h1
    have hpow : (2 : ℝ)⁻¹ ^ (k + s) ≤ 1 / (M : ℝ) := by
      rw [inv_pow, one_div]
      refine inv_anti₀ (by positivity) (h2s_geM.trans ?_)
      exact_mod_cast Nat.pow_le_pow_right (by decide) (show s ≤ k + s by omega)
    have h1M_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    have h2M : 2 / (M : ℝ) = 1 / (M : ℝ) + 1 / (M : ℝ) := by ring
    have hpos : (0 : ℝ) < (p (k + s) : ℝ) / (q (k + s) : ℝ) := by linarith
    have hnum : (0 : ℝ) < (p (k + s) : ℝ) :=
      (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (hqpos (k + s)))).mp hpos
    exact_mod_cast hnum
  · have h1 := happrox (k + s)
    have hqk : (0 : ℝ) < (q (k + s) : ℝ) := Nat.cast_pos.mpr (hqpos (k + s))
    have hpowM : (2 : ℝ)⁻¹ ^ (k + s) ≤ 1 / (M : ℝ) := by
      rw [inv_pow, one_div]
      refine inv_anti₀ (by positivity) (h2s_geM.trans ?_)
      exact_mod_cast Nat.pow_le_pow_right (by decide) (show s ≤ k + s by omega)
    have h2M : 2 / (M : ℝ) = 1 / (M : ℝ) + 1 / (M : ℝ) := by ring
    have hr_ge : 1 / (M : ℝ) ≤ (p (k + s) : ℝ) / (q (k + s) : ℝ) := by
      linarith [(abs_le.mp h1).1]
    have hr_pos : 0 < (p (k + s) : ℝ) / (q (k + s) : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    have hpk : (0 : ℝ) < (p (k + s) : ℝ) := (div_pos_iff_of_pos_right hqk).mp hr_pos
    have hdiff : (q (k + s) : ℝ) / (p (k + s) : ℝ) - x⁻¹ =
        (x - (p (k + s) : ℝ) / (q (k + s) : ℝ)) / (((p (k + s) : ℝ) / (q (k + s) : ℝ)) * x) := by
      field_simp [hpk.ne', hqk.ne', hx.ne']
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hr_pos hx)]
    have hden : 1 / (M : ℝ) ^ 2 ≤ ((p (k + s) : ℝ) / (q (k + s) : ℝ)) * x := by
      have h1M : 1 / (M : ℝ) ≤ x := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity, h2M]
      calc 1 / (M : ℝ) ^ 2 = (1 / (M : ℝ)) * (1 / (M : ℝ)) := by ring
        _ ≤ ((p (k + s) : ℝ) / (q (k + s) : ℝ)) * x :=
            mul_le_mul hr_ge h1M (by positivity) hr_pos.le
    calc |(p (k + s) : ℝ) / (q (k + s) : ℝ) - x| / (((p (k + s) : ℝ) / (q (k + s) : ℝ)) * x)
        ≤ (2 : ℝ)⁻¹ ^ (k + s) / (1 / (M : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) h1 (by positivity) hden
      _ = (2 : ℝ)⁻¹ ^ k * ((M : ℝ) ^ 2 / (2 : ℝ) ^ s) := by
          rw [pow_add, inv_pow (2 : ℝ) s, div_div_eq_mul_div, div_one, div_eq_mul_inv]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ k * 1 := by
          gcongr
          exact (div_le_one (by positivity)).mpr h2s_ge
      _ = (2 : ℝ)⁻¹ ^ k := mul_one _

/-- For `x > 0`, `IsComputableNonnegReal x ↔ IsComputableNonnegReal x⁻¹`. -/
theorem isComputableNonnegReal_inv_iff {x : ℝ} (hx : 0 < x) :
    IsComputableNonnegReal x ↔ IsComputableNonnegReal x⁻¹ :=
  ⟨isComputableNonnegReal_inv hx, fun h => by simpa using isComputableNonnegReal_inv (inv_pos.mpr hx) h⟩

/-- Squaring preserves computability for nonnegative reals. -/
theorem isComputableNonnegReal_sq {x : ℝ} (hx : 0 ≤ x)
    (hc : IsComputableNonnegReal x) : IsComputableNonnegReal (x ^ 2) := by
  rcases hc with ⟨p, q, hp, hq, hqpos, happrox⟩
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * x + 1)
  have hB1 : 1 ≤ B := by
    have : (0 : ℝ) < (B : ℝ) := lt_trans (by linarith) hB
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0] at this; simp at this)
  let s : ℕ := B + 1
  have h2s : (B : ℝ) ≤ (2 : ℝ) ^ s := by
    have : B ≤ 2 ^ B := (Nat.lt_two_pow_self (n := B)).le
    have h2 : 2 ^ B ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this.trans h2
  refine ⟨fun k => p (k + s) ^ 2, fun k => q (k + s) ^ 2,
    primrec_pow.to_comp.comp (hp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const s))) (Computable.const 2),
    primrec_pow.to_comp.comp (hq.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const s))) (Computable.const 2),
    fun k => pow_pos (hqpos (k + s)) 2, fun k => ?_⟩
  have h1 := happrox (k + s)
  have hpow1 : (2 : ℝ)⁻¹ ^ (k + s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr_le : (p (k + s) : ℝ) / (q (k + s) : ℝ) + x ≤ (B : ℝ) := by
    linarith [(abs_le.mp h1).2]
  have hnn : 0 ≤ (p (k + s) : ℝ) / (q (k + s) : ℝ) + x := by positivity
  have hdiff : ((p (k + s) ^ 2 : ℕ) : ℝ) / ((q (k + s) ^ 2 : ℕ) : ℝ) - x ^ 2 =
      ((p (k + s) : ℝ) / (q (k + s) : ℝ) - x) * ((p (k + s) : ℝ) / (q (k + s) : ℝ) + x) := by
    push_cast; rw [← div_pow]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hnn]
  calc |(p (k + s) : ℝ) / (q (k + s) : ℝ) - x| * ((p (k + s) : ℝ) / (q (k + s) : ℝ) + x)
      ≤ (2 : ℝ)⁻¹ ^ (k + s) * (B : ℝ) := mul_le_mul h1 hr_le hnn (by positivity)
    _ = (2 : ℝ)⁻¹ ^ k * ((B : ℝ) / (2 : ℝ) ^ s) := by
        rw [pow_add, inv_pow (2 : ℝ) s, div_eq_mul_inv]; ring
    _ ≤ (2 : ℝ)⁻¹ ^ k * 1 := by
        gcongr; exact (div_le_one (by positivity)).mpr h2s
    _ = (2 : ℝ)⁻¹ ^ k := mul_one _

/-- Square root preserves computability for positive reals (and `0` is trivially computable). -/
theorem isComputableNonnegReal_sqrt {y : ℝ} (hy : 0 < y)
    (hc : IsComputableNonnegReal y) : IsComputableNonnegReal (Real.sqrt y) := by
  -- Use `isComputableNonnegReal_dyadic` on `y`, then integer `Nat.sqrt` on `f (2 * k + s) * ...`!
  -- Even simpler: `Nat.sqrt` of `(f (2 * (k + 1)))` scaled! Wait: if `|r - y| ≤ ε` and `y ≥ δ > 0`,
  -- then `|√r - √y| = |r - y| / (√r + √y) ≤ ε / √y`.
  -- Choose `s` with `2^s ≥ 1 / √y + 1` (i.e., `2^(2*s) ≥ 1/y + 1`).
  -- Approximate `√y` by `Nat.sqrt (f (2 * (k + s)) * 2^(2 * ...))` — even simpler:
  -- Using `Computable.find`: find least `m : ℕ` with `(m / 2^(k + 1))^2 ≥ y_lo(k)`!
  -- Wait: `Nat.sqrt` is `Primrec` (`Nat.sqrt n = Nat.find (fun m => n < (m+1)^2)`)!
  obtain ⟨f, hf, happrox⟩ := isComputableNonnegReal_dyadic hc
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / Real.sqrt y)
  have hMpos : 1 ≤ M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0] at this; simp at this)
  let s : ℕ := M + 2
  have h2s : (M : ℝ) ≤ (2 : ℝ) ^ s := by
    have : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
    have h2 : 2 ^ M ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this.trans h2
  -- For `k`, set `K := k + s + 1`. Approximate `y` at precision `2 * K`: `f (2 * K) / 2^(2 * K)`.
  -- Take `g k := Nat.sqrt (f (2 * (k + s + 1)))`. Then `g k / 2^(k + s + 1)` satisfies:
  -- `|(g k / 2^K) - √(f(2K)/2^(2K))| ≤ 1 / 2^K`, and `|√(f(2K)/2^(2K)) - √y| ≤ 2^(-2K) / √y ≤ 2^(-K-1)`!
  have hnat_sqrt : Computable Nat.sqrt := by
    have hP : ComputablePred (fun p : ℕ × ℕ => p.1 < (p.2 + 1) ^ 2) :=
      computablePred_nat_lt Computable.fst
        (primrec_pow.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd) (Computable.const 2))
    have hex : ∀ n : ℕ, ∃ m : ℕ, n < (m + 1) ^ 2 := fun n => ⟨n, by nlinarith⟩
    refine (Computable.find hP hex).of_eq fun n => ?_
    symm
    have h1 : n < (Nat.find (hex n) + 1) ^ 2 := Nat.find_spec (hex n)
    have h2 : Nat.find (hex n) ^ 2 ≤ n := by
      cases h0 : Nat.find (hex n) with
      | zero => simp
      | succ m =>
        have := Nat.find_min (hex n) (show m < Nat.find (hex n) by omega)
        omega
    exact Nat.sqrt_eq' n |>.symm ▸ (Nat.eq_sqrt.mpr ⟨by simpa [sq] using h2, by simpa [sq] using h1⟩).symm
  let K : ℕ → ℕ := fun k => k + s + 1
  let g : ℕ → ℕ := fun k => Nat.sqrt (f (2 * K k))
  have hK : Computable K :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const s)) (Computable.const 1)
  have hg : Computable g :=
    hnat_sqrt.comp (hf.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hK))
  refine ⟨g, fun k => 2 ^ K k, hg, computable_pow2.comp hK, fun k => by positivity, fun k => ?_⟩
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K k := by positivity
  have hsq_le : (g k : ℝ) ^ 2 ≤ (f (2 * K k) : ℝ) := by
    have : g k * g k ≤ f (2 * K k) := Nat.sqrt_le (f (2 * K k))
    have hcast : (g k : ℝ) * (g k : ℝ) ≤ (f (2 * K k) : ℝ) := by exact_mod_cast this
    nlinarith
  have hsq_lt : (f (2 * K k) : ℝ) < ((g k : ℝ) + 1) ^ 2 := by
    have : f (2 * K k) < (g k + 1) * (g k + 1) := Nat.lt_succ_sqrt (f (2 * K k))
    have hcast : (f (2 * K k) : ℝ) < ((g k : ℝ) + 1) * ((g k : ℝ) + 1) := by exact_mod_cast this
    nlinarith
  -- Let `r = f (2 * K k) / 2 ^ (2 * K k)`. Then `g k / 2^K ≤ √r < (g k + 1) / 2^K`.
  set r : ℝ := (f (2 * K k) : ℝ) / (2 : ℝ) ^ (2 * K k)
  have hr_nn : 0 ≤ r := by positivity
  have hsqrt_ge : (g k : ℝ) / (2 : ℝ) ^ K k ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by positivity) hr_nn, div_pow, ← pow_mul, mul_comm (K k) 2]
    exact div_le_div_of_nonneg_right hsq_le (by positivity)
  have hsqrt_lt : Real.sqrt r < ((g k : ℝ) + 1) / (2 : ℝ) ^ K k := by
    rw [Real.sqrt_lt' (by positivity), div_pow, ← pow_mul, mul_comm (K k) 2]
    exact div_lt_div_of_pos_right hsq_lt (by positivity)
  have h1 : |(g k : ℝ) / (2 : ℝ) ^ K k - Real.sqrt r| ≤ (2 : ℝ)⁻¹ ^ K k := by
    rw [abs_le, inv_pow]
    have hdiff : ((g k : ℝ) + 1) / (2 : ℝ) ^ K k - (g k : ℝ) / (2 : ℝ) ^ K k = ((2 : ℝ) ^ K k)⁻¹ := by
      rw [← sub_div, add_sub_cancel_left, one_div]
    constructor <;> linarith
  have h2 : |Real.sqrt r - Real.sqrt y| ≤ (2 : ℝ)⁻¹ ^ (2 * K k) / Real.sqrt y := by
    have hden_pos : 0 < Real.sqrt r + Real.sqrt y := by positivity
    have hdiff : Real.sqrt r - Real.sqrt y = (r - y) / (Real.sqrt r + Real.sqrt y) := by
      rw [eq_div_iff hden_pos.ne', mul_comm (Real.sqrt r - Real.sqrt y), ← sq_sub_sq,
        Real.sq_sqrt hr_nn, Real.sq_sqrt hy.le]
    rw [hdiff, abs_div, abs_of_pos hden_pos]
    have hry := happrox (2 * K k)
    exact div_le_div₀ (by positivity) hry (Real.sqrt_pos.mpr hy) (by linarith [Real.sqrt_nonneg r])
  have h2' : (2 : ℝ)⁻¹ ^ (2 * K k) / Real.sqrt y ≤ (2 : ℝ)⁻¹ ^ K k := by
    have hinv_sqrt : 1 / Real.sqrt y ≤ (2 : ℝ) ^ s := hM.le.trans h2s
    have h2K_ge : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ K k := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (show s ≤ K k by dsimp [K]; omega)
    calc (2 : ℝ)⁻¹ ^ (2 * K k) / Real.sqrt y
        = (2 : ℝ)⁻¹ ^ K k * ((1 / Real.sqrt y) / (2 : ℝ) ^ K k) := by
          rw [two_mul, pow_add, inv_pow (2 : ℝ) (K k)]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ K k * 1 := by
          gcongr; exact (div_le_one h2K).mpr (hinv_sqrt.trans h2K_ge)
      _ = (2 : ℝ)⁻¹ ^ K k := mul_one _
  have htri : |(g k : ℝ) / (2 : ℝ) ^ K k - Real.sqrt y| ≤
      |(g k : ℝ) / (2 : ℝ) ^ K k - Real.sqrt r| + |Real.sqrt r - Real.sqrt y| := by
    simpa using abs_sub_le ((g k : ℝ) / (2 : ℝ) ^ K k) (Real.sqrt r) (Real.sqrt y)
  have hK_pow : (2 : ℝ)⁻¹ ^ K k + (2 : ℝ)⁻¹ ^ K k ≤ (2 : ℝ)⁻¹ ^ k := by
    have hKge : k + 1 ≤ K k := by dsimp [K]; omega
    have hle : (2 : ℝ)⁻¹ ^ K k ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hKge
    have hsum : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by
      rw [pow_succ]; ring
    linarith
  show |(g k : ℝ) / ((2 ^ (K k) : ℕ) : ℝ) - Real.sqrt y| ≤ (2 : ℝ)⁻¹ ^ k
  push_cast
  linarith

/-- For `y > 0`, `IsComputableNonnegReal (Real.sqrt y) ↔ IsComputableNonnegReal y`. -/
theorem isComputableNonnegReal_sqrt_iff {y : ℝ} (hy : 0 < y) :
    IsComputableNonnegReal (Real.sqrt y) ↔ IsComputableNonnegReal y :=
  ⟨fun h => by simpa [Real.sq_sqrt hy.le] using isComputableNonnegReal_sq (Real.sqrt_nonneg y) h,
   isComputableNonnegReal_sqrt hy⟩

/-! ### Uniform computability of `exp`, `log`, and `(dirWeight η n)⁻¹` -/

/-- Numerator of the truncated Taylor sum `∑_{j=0}^N (a / b)^j / j!` over common denominator `b^N * N!`. -/
private def expTaylorNum (a b N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (N + 1), a ^ j * b ^ (N - j) * (N.factorial / j.factorial)

/-- Common denominator `b^N * N!` of `expTaylorNum`. -/
private def expTaylorDen (b N : ℕ) : ℕ := b ^ N * N.factorial

private lemma expTaylor_val (a b N : ℕ) (hb : 0 < b) :
    (expTaylorNum a b N : ℝ) / (expTaylorDen b N : ℝ) =
      ∑ j ∈ Finset.range (N + 1), ((a : ℝ) / (b : ℝ)) ^ j / (j.factorial : ℝ) := by
  unfold expTaylorNum expTaylorDen
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by simp only [Finset.mem_range] at hj; omega
  have hdvd : j.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hjN
  have hfac : ((N.factorial / j.factorial : ℕ) : ℝ) = (N.factorial : ℝ) / (j.factorial : ℝ) := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hpow : (b : ℝ) ^ N = (b : ℝ) ^ j * (b : ℝ) ^ (N - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjN]
  push_cast [hfac]
  rw [div_pow, hpow]
  field_simp [hb_ne, hfac_ne, hj_ne]

private lemma exp_tail_bound_nat {C k : ℕ} (hC : 1 ≤ C) :
    let N := 4 * C + k + 2
    (C : ℝ) ^ N / (N.factorial : ℝ) * 2 ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  intro N
  have hstep : ∀ t : ℕ, (C : ℝ) ^ (2 * C + t) / ((2 * C + t).factorial : ℝ) ≤
      (C : ℝ) ^ (2 * C) / ((2 * C).factorial : ℝ) * (2 : ℝ)⁻¹ ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2 * C + (t + 1) = (2 * C + t) + 1 by omega, pow_succ, Nat.factorial_succ,
        Nat.cast_mul, mul_comm (((2 * C + t + 1 : ℕ) : ℝ)), mul_div_mul_comm, pow_succ]
      have hfac : (C : ℝ) / (((2 * C + t + 1 : ℕ) : ℝ)) ≤ (2 : ℝ)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : (2 * (C : ℝ)) ≤ ((2 * C + t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * C ≤ 2 * C + t + 1 by omega)
        linarith
      calc (C : ℝ) ^ (2 * C + t) / ((2 * C + t).factorial : ℝ) * ((C : ℝ) / ((2 * C + t + 1 : ℕ) : ℝ))
          ≤ ((C : ℝ) ^ (2 * C) / ((2 * C).factorial : ℝ) * (2 : ℝ)⁻¹ ^ t) * (2 : ℝ)⁻¹ :=
            mul_le_mul ih hfac (by positivity) (by positivity)
        _ = (C : ℝ) ^ (2 * C) / ((2 * C).factorial : ℝ) * ((2 : ℝ)⁻¹ ^ t * (2 : ℝ)⁻¹) := by ring
  -- Bound `C^(2*C) / (2*C)! ≤ Real.exp C ≤ 4^C = 2^(2*C)`.
  have hbase : (C : ℝ) ^ (2 * C) / ((2 * C).factorial : ℝ) ≤ (2 : ℝ) ^ (2 * C) := by
    have h1 : (C : ℝ) ^ (2 * C) / ((2 * C).factorial : ℝ) ≤
        ∑ j ∈ Finset.range (2 * C + 1), (C : ℝ) ^ j / (j.factorial : ℝ) :=
      Finset.single_le_sum (f := fun j => (C : ℝ) ^ j / (j.factorial : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
    have h2 : ∑ j ∈ Finset.range (2 * C + 1), (C : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (C : ℝ) :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg C) (2 * C + 1)
    have h3 : Real.exp (C : ℝ) ≤ (4 : ℝ) ^ C := by
      rw [← Real.exp_one_rpow (C : ℝ), Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) C
    have h4 : (4 : ℝ) ^ C = (2 : ℝ) ^ (2 * C) := by
      rw [pow_mul]; norm_num
    linarith
  have hN : N = 2 * C + (2 * C + k + 2) := by dsimp [N]; omega
  rw [hN]
  calc (C : ℝ) ^ (2 * C + (2 * C + k + 2)) / ((2 * C + (2 * C + k + 2)).factorial : ℝ) * 2
      ≤ ((C : ℝ) ^ (2 * C) / ((2 * C).factorial : ℝ) * (2 : ℝ)⁻¹ ^ (2 * C + k + 2)) * 2 :=
        mul_le_mul_of_nonneg_right (hstep (2 * C + k + 2)) (by norm_num)
    _ ≤ ((2 : ℝ) ^ (2 * C) * (2 : ℝ)⁻¹ ^ (2 * C + k + 2)) * 2 := by
        gcongr
    _ = (2 : ℝ)⁻¹ ^ (k + 1) := by
        have h2Cne : (2 : ℝ) ^ (2 * C) ≠ 0 := by positivity
        rw [show 2 * C + k + 2 = 2 * C + (k + 1) + 1 by omega, pow_add, pow_add, pow_one,
          inv_pow (2 : ℝ) (2 * C)]
        calc (2 : ℝ) ^ (2 * C) * (((2 : ℝ) ^ (2 * C))⁻¹ * (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ)⁻¹) * 2
            = ((2 : ℝ) ^ (2 * C) * ((2 : ℝ) ^ (2 * C))⁻¹) * (2 : ℝ)⁻¹ ^ (k + 1) * ((2 : ℝ)⁻¹ * 2) := by ring
          _ = 1 * (2 : ℝ)⁻¹ ^ (k + 1) * 1 := by rw [mul_inv_cancel₀ h2Cne, inv_mul_cancel₀ (by norm_num)]
          _ = (2 : ℝ)⁻¹ ^ (k + 1) := by ring

private lemma expTaylor_bounds (a b k : ℕ) (hb : 0 < b) :
    let N := 4 * (a / b + 1) + k + 2
    (expTaylorNum a b N : ℝ) / (expTaylorDen b N : ℝ) ≤ Real.exp ((a : ℝ) / (b : ℝ)) ∧
    Real.exp ((a : ℝ) / (b : ℝ)) - (expTaylorNum a b N : ℝ) / (expTaylorDen b N : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  intro N
  rw [expTaylor_val a b N hb]
  refine ⟨Real.sum_le_exp_of_nonneg (by positivity) (N + 1), ?_⟩
  set C : ℕ := a / b + 1 with hC_def
  have hC1 : 1 ≤ C := Nat.succ_pos _
  have hx_le : (a : ℝ) / (b : ℝ) ≤ (C : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
    have hlt : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
    have hcast : (a : ℝ) < (b : ℝ) * (C : ℝ) := by exact_mod_cast hlt
    linarith
  have hcond : ‖(((a : ℝ) / (b : ℝ) : ℝ) : ℂ)‖ / ((N + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * (C : ℝ) ≤ ((N + 1).succ : ℝ) := by exact_mod_cast (show 2 * C ≤ (N + 1).succ by dsimp [N]; omega)
    linarith
  have hbd := Complex.exp_bound' (x := (((a : ℝ) / (b : ℝ) : ℝ) : ℂ)) (n := N + 1) hcond
  have hreal : ‖Complex.exp (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) -
      ∑ m ∈ Finset.range (N + 1), (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) ^ m / (m.factorial : ℂ)‖ =
      |Real.exp ((a : ℝ) / (b : ℝ)) - ∑ m ∈ Finset.range (N + 1), ((a : ℝ) / (b : ℝ)) ^ m / (m.factorial : ℝ)| := by
    rw [← Complex.ofReal_exp]
    have hsumC : ∑ m ∈ Finset.range (N + 1), (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
        ((∑ m ∈ Finset.range (N + 1), ((a : ℝ) / (b : ℝ)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsumC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hbd
  have hnn : 0 ≤ Real.exp ((a : ℝ) / (b : ℝ)) - ∑ m ∈ Finset.range (N + 1), ((a : ℝ) / (b : ℝ)) ^ m / (m.factorial : ℝ) :=
    sub_nonneg.mpr (Real.sum_le_exp_of_nonneg (by positivity) (N + 1))
  rw [abs_of_nonneg hnn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ))] at hbd
  have hN1 : ((a : ℝ) / (b : ℝ)) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ (C : ℝ) ^ N / (N.factorial : ℝ) := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm (((N + 1 : ℕ) : ℝ)), mul_div_mul_comm]
    have h1 : ((a : ℝ) / (b : ℝ)) ^ N ≤ (C : ℝ) ^ N := pow_le_pow_left₀ (by positivity) hx_le N
    have h2 : ((a : ℝ) / (b : ℝ)) / ((N + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (C : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show C ≤ N + 1 by dsimp [N]; omega)
      linarith
    calc ((a : ℝ) / (b : ℝ)) ^ N / (N.factorial : ℝ) * (((a : ℝ) / (b : ℝ)) / ((N + 1 : ℕ) : ℝ))
        ≤ ((C : ℝ) ^ N / (N.factorial : ℝ)) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) h2 (by positivity) (by positivity)
      _ = (C : ℝ) ^ N / (N.factorial : ℝ) := mul_one _
  calc Real.exp ((a : ℝ) / (b : ℝ)) - ∑ m ∈ Finset.range (N + 1), ((a : ℝ) / (b : ℝ)) ^ m / (m.factorial : ℝ)
      ≤ ((a : ℝ) / (b : ℝ)) ^ (N + 1) / ((N + 1).factorial : ℝ) * 2 := hbd
    _ ≤ (C : ℝ) ^ N / (N.factorial : ℝ) * 2 := mul_le_mul_of_nonneg_right hN1 (by norm_num)
    _ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := exp_tail_bound_nat hC1

private lemma primrec_expTaylorNum :
    Primrec (fun t : (ℕ × ℕ) × ℕ => expTaylorNum t.1.1 t.1.2 t.2) := by
  -- Use `Nat.rec` on `N + 1` via `computable_sum_range`? Even easier: `Primrec.nat_rec'`!
  have hterm : Primrec₂ (fun (t : (ℕ × ℕ) × ℕ) (j : ℕ) =>
      t.1.1 ^ j * t.1.2 ^ (t.2 - j) * (t.2.factorial / j.factorial)) := by
    have h1 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 ^ p.2) :=
      primrec_pow.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have h2 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2 ^ (p.1.2 - p.2)) :=
      primrec_pow.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have h3 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2.factorial / p.2.factorial) :=
      Primrec.nat_div.comp (primrec_factorial.comp (Primrec.snd.comp Primrec.fst))
        (primrec_factorial.comp Primrec.snd)
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3
  have hsum : Primrec (fun t : (ℕ × ℕ) × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + t.1.1 ^ j * t.1.2 ^ (t.2 - j) * (t.2.factorial / j.factorial)) (t.2 + 1)) :=
    Primrec.nat_rec' (Primrec.succ.comp Primrec.snd) (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (hterm.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine hsum.of_eq fun t => ?_
  unfold expTaylorNum
  have : ∀ M : ℕ, Nat.rec 0 (fun j acc => acc + t.1.1 ^ j * t.1.2 ^ (t.2 - j) * (t.2.factorial / j.factorial)) M =
      ∑ j ∈ Finset.range M, t.1.1 ^ j * t.1.2 ^ (t.2 - j) * (t.2.factorial / j.factorial) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih => simp [Finset.sum_range_succ, ih]
  exact this (t.2 + 1)

private lemma primrec_expTaylorDen : Primrec₂ expTaylorDen :=
  Primrec.nat_mul.comp (primrec_pow.comp Primrec.fst Primrec.snd) (primrec_factorial.comp Primrec.snd)

private def expTaylorOrder (a b k : ℕ) : ℕ := 4 * (a / b + 1) + k + 2

private lemma primrec_expTaylorOrder :
    Primrec (fun t : (ℕ × ℕ) × ℕ => expTaylorOrder t.1.1 t.1.2 t.2) := by
  unfold expTaylorOrder
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.succ.comp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))))
      Primrec.snd)
    (Primrec.const 2)

private lemma primrec_expTaylorNum_order :
    Primrec (fun t : (ℕ × ℕ) × ℕ => expTaylorNum t.1.1 t.1.2 (expTaylorOrder t.1.1 t.1.2 t.2)) :=
  (primrec_expTaylorNum.comp (Primrec.fst.pair primrec_expTaylorOrder)).of_eq fun _ => rfl

private lemma computable_expTaylorNum_order {α : Type*} [Primcodable α]
    {fa fb fk : α → ℕ} (ha : Computable fa) (hb : Computable fb) (hk : Computable fk) :
    Computable (fun x => expTaylorNum (fa x) (fb x) (expTaylorOrder (fa x) (fb x) (fk x))) :=
  (primrec_expTaylorNum_order.to_comp.comp ((ha.pair hb).pair hk)).of_eq fun _ => rfl

private lemma computable_expTaylorDen_order {α : Type*} [Primcodable α]
    {fa fb fk : α → ℕ} (ha : Computable fa) (hb : Computable fb) (hk : Computable fk) :
    Computable (fun x => expTaylorDen (fb x) (expTaylorOrder (fa x) (fb x) (fk x))) :=
  (primrec_expTaylorDen.comp (Primrec.snd.comp Primrec.fst) primrec_expTaylorOrder).to_comp.comp ((ha.pair hb).pair hk)

/-- Uniform computability of `i ↦ Real.log (f i)` for any uniformly computable family `f i ≥ 1`. -/
private theorem uniform_computable_log {f : ℕ → ℝ} (hf1 : ∀ i, 1 ≤ f i)
    (hfc : IsUniformlyComputableNonneg f) :
    IsUniformlyComputableNonneg (fun i => Real.log (f i)) := by
  rcases hfc with ⟨p, q, hp, hq, hqpos, happrox⟩
  -- For `(i, k)`: find least `m : ℕ` such that `expTaylor(m, 2^(k+2), N(m, k)) ≥ p i (k+3) / q i (k+3)`,
  -- where `N(m, k) := 4 * (m / 2^(k+2) + 1) + (k + 3) + 2`.
  -- Return `m / 2^(k+2)`.
  let N : ℕ → ℕ → ℕ := fun m k => expTaylorOrder m (2 ^ (k + 2)) (k + 3)
  let P : (ℕ × ℕ) → ℕ → Prop := fun ik m =>
    p ik.1 (ik.2 + 3) * expTaylorDen (2 ^ (ik.2 + 2)) (expTaylorOrder m (2 ^ (ik.2 + 2)) (ik.2 + 3)) ≤
      q ik.1 (ik.2 + 3) * expTaylorNum m (2 ^ (ik.2 + 2)) (expTaylorOrder m (2 ^ (ik.2 + 2)) (ik.2 + 3))
  have hP_comp : ComputablePred (fun t : (ℕ × ℕ) × ℕ => P t.1 t.2) := by
    have hk3 : Computable (fun t : (ℕ × ℕ) × ℕ => t.1.2 + 3) :=
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 3)
    have hp' : Computable (fun t : (ℕ × ℕ) × ℕ => p t.1.1 (t.1.2 + 3)) :=
      hp.comp (Computable.fst.comp Computable.fst) hk3
    have hq' : Computable (fun t : (ℕ × ℕ) × ℕ => q t.1.1 (t.1.2 + 3)) :=
      hq.comp (Computable.fst.comp Computable.fst) hk3
    have h2k2 : Computable (fun t : (ℕ × ℕ) × ℕ => 2 ^ (t.1.2 + 2)) :=
      computable_pow2.comp (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 2))
    have hden := computable_expTaylorDen_order Computable.snd h2k2 hk3
    have hnum := computable_expTaylorNum_order Computable.snd h2k2 hk3
    exact computablePred_nat_le (Primrec.nat_mul.to_comp.comp hp' hden)
      (Primrec.nat_mul.to_comp.comp hq' hnum)
  have hP_ex : ∀ ik : ℕ × ℕ, ∃ m : ℕ, P ik m := by
    intro ⟨i, k⟩
    -- Since `expTaylor ≥ 1 + m / 2^(k+2)` (first two terms of Taylor sum), pick `m = p i (k+3) * 2^(k+2)`.
    refine ⟨p i (k + 3) * 2 ^ (k + 2), ?_⟩
    set m := p i (k + 3) * 2 ^ (k + 2)
    have h2pos : 0 < 2 ^ (k + 2) := by positivity
    have hden_pos : (0 : ℝ) < (expTaylorDen (2 ^ (k + 2)) (N m k) : ℝ) := by
      unfold expTaylorDen; positivity
    have hq_pos : (0 : ℝ) < (q i (k + 3) : ℝ) := Nat.cast_pos.mpr (hqpos i (k + 3))
    have hval := expTaylor_val m (2 ^ (k + 2)) (N m k) h2pos
    have hge1 : ((m : ℝ) / (2 ^ (k + 2) : ℝ)) ≤
        ∑ j ∈ Finset.range (N m k + 1), ((m : ℝ) / (2 ^ (k + 2) : ℝ)) ^ j / (j.factorial : ℝ) := by
      have h1 : ((m : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 1 / ((1 : ℕ).factorial : ℝ) ≤
          ∑ j ∈ Finset.range (N m k + 1), ((m : ℝ) / (2 ^ (k + 2) : ℝ)) ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (f := fun j => ((m : ℝ) / (2 ^ (k + 2) : ℝ)) ^ j / (j.factorial : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (by dsimp [N, expTaylorOrder]; omega))
      simpa using h1
    have hm_val : (m : ℝ) / (2 ^ (k + 2) : ℝ) = (p i (k + 3) : ℝ) := by
      dsimp [m]; push_cast; field_simp [show (2 : ℝ) ^ (k + 2) ≠ 0 by positivity]
    have hleR : (p i (k + 3) : ℝ) / (q i (k + 3) : ℝ) ≤
        (expTaylorNum m (2 ^ (k + 2)) (N m k) : ℝ) / (expTaylorDen (2 ^ (k + 2)) (N m k) : ℝ) := by
      push_cast at hval; rw [hval]
      have hq1 : (1 : ℝ) ≤ (q i (k + 3) : ℝ) := by exact_mod_cast hqpos i (k + 3)
      have hdiv : (p i (k + 3) : ℝ) / (q i (k + 3) : ℝ) ≤ (p i (k + 3) : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hq1
      linarith
    have hmulR : (p i (k + 3) : ℝ) * (expTaylorDen (2 ^ (k + 2)) (N m k) : ℝ) ≤
        (q i (k + 3) : ℝ) * (expTaylorNum m (2 ^ (k + 2)) (N m k) : ℝ) := by
      have h := (div_le_div_iff₀ hq_pos hden_pos).mp hleR
      linarith
    exact_mod_cast hmulR
  let mFun : ℕ → ℕ → ℕ := fun i k => Nat.find (hP_ex (i, k))
  have hm_comp : Computable₂ mFun := Computable.find hP_comp hP_ex
  refine ⟨mFun, fun _ k => 2 ^ (k + 2), hm_comp,
    computable_pow2.comp (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)),
    fun _ _ => by positivity, fun i k => ?_⟩
  set m := mFun i k
  have h2pos : 0 < 2 ^ (k + 2) := by positivity
  have h2R : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have hq_pos : (0 : ℝ) < (q i (k + 3) : ℝ) := Nat.cast_pos.mpr (hqpos i (k + 3))
  have hden_pos : (0 : ℝ) < (expTaylorDen (2 ^ (k + 2)) (N m k) : ℝ) := by
    unfold expTaylorDen; positivity
  set r : ℝ := (p i (k + 3) : ℝ) / (q i (k + 3) : ℝ)
  have hr_approx := happrox i (k + 3)
  have hspec : P (i, k) m := Nat.find_spec (hP_ex (i, k))
  have hspecR : r ≤ (expTaylorNum m (2 ^ (k + 2)) (N m k) : ℝ) / (expTaylorDen (2 ^ (k + 2)) (N m k) : ℝ) := by
    dsimp [r]
    rw [div_le_div_iff₀ hq_pos hden_pos]
    have hcast : (p i (k + 3) : ℝ) * (expTaylorDen (2 ^ (k + 2)) (N m k) : ℝ) ≤
        (q i (k + 3) : ℝ) * (expTaylorNum m (2 ^ (k + 2)) (N m k) : ℝ) := by exact_mod_cast hspec
    linarith
  have hbd_m := expTaylor_bounds m (2 ^ (k + 2)) (k + 3) h2pos
  have hexp_ge : r ≤ Real.exp ((m : ℝ) / (2 : ℝ) ^ (k + 2)) := by
    have h1 := hbd_m.1
    push_cast at h1
    exact hspecR.trans h1
  -- Lower bound on `m / 2^(k+2) - log (f i)`:
  -- `Real.exp (m / 2^(k+2)) ≥ r ≥ f i - 2^(-k-3)`. Since `f i ≥ 1`, `r ≥ 1 - 1/8 = 7/8 > 0`,
  -- and `log(f i) - log(r) = log(f i / r) ≤ (f i - r) / r ≤ 2^(-k-3) / (7/8) < 2^(-k)`.
  have hr_ge_half : (1 / 2 : ℝ) ≤ r := by
    have h1 := (abs_le.mp hr_approx).1
    have h2 : (2 : ℝ)⁻¹ ^ (k + 3) ≤ (1 / 2 : ℝ) := by
      have : (2 : ℝ)⁻¹ ^ (k + 3) ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
    linarith [hf1 i]
  have hlower : Real.log (f i) - (m : ℝ) / (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ k := by
    have hlog_le : Real.log r ≤ (m : ℝ) / (2 : ℝ) ^ (k + 2) := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      exact hexp_ge
    have hlog_diff : Real.log (f i) - Real.log r ≤ (f i - r) / r := by
      rw [← Real.log_div (by linarith [hf1 i] : f i ≠ 0) (by linarith : r ≠ 0)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < f i by linarith [hf1 i]) (show 0 < r by linarith))
      have h2 : f i / r - 1 = (f i - r) / r := by field_simp [show r ≠ 0 by linarith]
      linarith
    have hfr : (f i - r) / r ≤ (2 : ℝ)⁻¹ ^ (k + 3) * 2 := by
      have h1 : f i - r ≤ (2 : ℝ)⁻¹ ^ (k + 3) := by linarith [(abs_le.mp hr_approx).1]
      calc (f i - r) / r ≤ (2 : ℝ)⁻¹ ^ (k + 3) / (1 / 2) :=
            div_le_div₀ (by positivity) h1 (by norm_num) hr_ge_half
        _ = (2 : ℝ)⁻¹ ^ (k + 3) * 2 := by ring
    have hpow : (2 : ℝ)⁻¹ ^ (k + 3) * 2 ≤ (2 : ℝ)⁻¹ ^ k := by
      rw [show k + 3 = k + 1 + 2 by omega, pow_add, pow_add]; norm_num
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
    linarith
  -- Upper bound on `m / 2^(k+2) - log (f i)`:
  have hupper : (m : ℝ) / (2 : ℝ) ^ (k + 2) - Real.log (f i) ≤ (2 : ℝ)⁻¹ ^ k := by
    cases hm0 : m with
    | zero =>
      simp only [Nat.cast_zero, zero_div, zero_sub]
      have : 0 ≤ Real.log (f i) := Real.log_nonneg (hf1 i)
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
    | succ m' =>
      have hnot : ¬ P (i, k) m' := Nat.find_min (hP_ex (i, k)) (show m' < m by omega)
      have hden'_pos : (0 : ℝ) < (expTaylorDen (2 ^ (k + 2)) (N m' k) : ℝ) := by
        unfold expTaylorDen; positivity
      have hltR : (expTaylorNum m' (2 ^ (k + 2)) (N m' k) : ℝ) / (expTaylorDen (2 ^ (k + 2)) (N m' k) : ℝ) < r := by
        dsimp [r]
        rw [div_lt_div_iff₀ hden'_pos hq_pos]
        have hnat : q i (k + 3) * expTaylorNum m' (2 ^ (k + 2)) (N m' k) <
            p i (k + 3) * expTaylorDen (2 ^ (k + 2)) (N m' k) := by
          dsimp [P, N] at hnot ⊢; omega
        have hcast : (q i (k + 3) : ℝ) * (expTaylorNum m' (2 ^ (k + 2)) (N m' k) : ℝ) <
            (p i (k + 3) : ℝ) * (expTaylorDen (2 ^ (k + 2)) (N m' k) : ℝ) := by exact_mod_cast hnat
        linarith
      have hbd' := expTaylor_bounds m' (2 ^ (k + 2)) (k + 3) h2pos
      have hexp_lt : Real.exp ((m' : ℝ) / (2 : ℝ) ^ (k + 2)) < f i + (2 : ℝ)⁻¹ ^ (k + 2) := by
        have h1 : Real.exp ((m' : ℝ) / (2 : ℝ) ^ (k + 2)) -
            (expTaylorNum m' (2 ^ (k + 2)) (N m' k) : ℝ) / (expTaylorDen (2 ^ (k + 2)) (N m' k) : ℝ) ≤
            (2 : ℝ)⁻¹ ^ (k + 3 + 1) := by
          have h1' := hbd'.2; push_cast at h1'; exact h1'
        have h2 := (abs_le.mp hr_approx).2
        have hsum : (2 : ℝ)⁻¹ ^ (k + 3) + (2 : ℝ)⁻¹ ^ (k + 3 + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
          rw [pow_succ _ (k + 3), pow_succ _ (k + 2)]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
        linarith
      have hlog_lt : (m' : ℝ) / (2 : ℝ) ^ (k + 2) < Real.log (f i + (2 : ℝ)⁻¹ ^ (k + 2)) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by linarith [hf1 i, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity])]
        exact hexp_lt
      have hlog_add : Real.log (f i + (2 : ℝ)⁻¹ ^ (k + 2)) - Real.log (f i) ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
        rw [← Real.log_div (by linarith [hf1 i, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity] : f i + (2 : ℝ)⁻¹ ^ (k + 2) ≠ 0) (by linarith [hf1 i] : f i ≠ 0)]
        have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < f i + (2 : ℝ)⁻¹ ^ (k + 2) by linarith [hf1 i, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) by positivity]) (show 0 < f i by linarith [hf1 i]))
        have h2 : (f i + (2 : ℝ)⁻¹ ^ (k + 2)) / f i - 1 = (2 : ℝ)⁻¹ ^ (k + 2) / f i := by
          field_simp [show f i ≠ 0 by linarith [hf1 i]]; ring
        have h3 : (2 : ℝ)⁻¹ ^ (k + 2) / f i ≤ (2 : ℝ)⁻¹ ^ (k + 2) :=
          div_le_self (by positivity) (hf1 i)
        linarith
      have hstep : ((m' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2) = (m' : ℝ) / (2 : ℝ) ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) := by
        push_cast; rw [add_div, inv_pow, one_div]
      have hsum2 : (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ k := by
        rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
        linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
      linarith
  dsimp only; push_cast; rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform computability of `i ↦ Real.exp (-(f i))` for any uniformly computable `f i ≥ 0`. -/
private theorem uniform_computable_exp_neg {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hfc : IsUniformlyComputableNonneg f) :
    IsUniformlyComputableNonneg (fun i => Real.exp (-(f i))) := by
  rcases hfc with ⟨p, q, hp, hq, hqpos, happrox⟩
  -- Since `|exp(-r) - exp(-x)| ≤ |r - x|` for `r, x ≥ 0` (derivative has `|exp'(-t)| ≤ 1` on `[0, ∞)`),
  -- and `exp(r) ≥ 1`, approximating `exp(r)` to `2^(-k-2)` and inverting gives error `≤ 2^(-k-2)`!
  -- Wait: `exp(-r) = (exp r)⁻¹`, and `0 ≤ exp r - T ≤ 2^(-k-2)` with `T ≥ 1` gives
  -- `0 ≤ T⁻¹ - exp(-r) = (exp r - T) / (T * exp r) ≤ 2^(-k-2)`!
  let N : ℕ → ℕ → ℕ := fun i k => expTaylorOrder (p i (k + 2)) (q i (k + 2)) (k + 1)
  have hp2 : Computable (fun t : ℕ × ℕ => p t.1 (t.2 + 2)) :=
    hp.comp Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))
  have hq2 : Computable (fun t : ℕ × ℕ => q t.1 (t.2 + 2)) :=
    hq.comp Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))
  have hk1 : Computable (fun t : ℕ × ℕ => t.2 + 1) := Primrec.succ.to_comp.comp Computable.snd
  refine ⟨fun i k => expTaylorDen (q i (k + 2)) (expTaylorOrder (p i (k + 2)) (q i (k + 2)) (k + 1)),
    fun i k => expTaylorNum (p i (k + 2)) (q i (k + 2)) (expTaylorOrder (p i (k + 2)) (q i (k + 2)) (k + 1)),
    computable_expTaylorDen_order hp2 hq2 hk1,
    computable_expTaylorNum_order hp2 hq2 hk1,
    fun i k => ?_, fun i k => ?_⟩
  · -- `expTaylorNum ≥ expTaylorDen > 0` because the `j = 0` term is `q^N * N! = expTaylorDen`.
    have h0 : expTaylorDen (q i (k + 2)) (N i k) ≤ expTaylorNum (p i (k + 2)) (q i (k + 2)) (N i k) := by
      have hterm0 : (p i (k + 2)) ^ 0 * (q i (k + 2)) ^ (N i k - 0) * ((N i k).factorial / Nat.factorial 0) ≤
          expTaylorNum (p i (k + 2)) (q i (k + 2)) (N i k) :=
        Finset.single_le_sum (f := fun j => p i (k + 2) ^ j * q i (k + 2) ^ (N i k - j) * ((N i k).factorial / j.factorial))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _))
      simpa [expTaylorDen] using hterm0
    have hden_pos : 0 < expTaylorDen (q i (k + 2)) (N i k) := by
      unfold expTaylorDen; exact mul_pos (pow_pos (hqpos i (k + 2)) _) (Nat.factorial_pos _)
    exact lt_of_lt_of_le hden_pos h0
  · set r : ℝ := (p i (k + 2) : ℝ) / (q i (k + 2) : ℝ)
    set T : ℝ := (expTaylorNum (p i (k + 2)) (q i (k + 2)) (N i k) : ℝ) /
      (expTaylorDen (q i (k + 2)) (N i k) : ℝ)
    have hT_ge1 : 1 ≤ T := by
      dsimp [T]
      rw [expTaylor_val _ _ _ (hqpos i (k + 2))]
      have h0 : ((p i (k + 2) : ℝ) / (q i (k + 2) : ℝ)) ^ 0 / ((0 : ℕ).factorial : ℝ) ≤
          ∑ j ∈ Finset.range (N i k + 1), ((p i (k + 2) : ℝ) / (q i (k + 2) : ℝ)) ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (f := fun j => ((p i (k + 2) : ℝ) / (q i (k + 2) : ℝ)) ^ j / (j.factorial : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos _))
      simpa using h0
    have hbd := expTaylor_bounds (p i (k + 2)) (q i (k + 2)) (k + 1) (hqpos i (k + 2))
    have hbd1 : T ≤ Real.exp r := hbd.1
    have hbd2 : Real.exp r - T ≤ (2 : ℝ)⁻¹ ^ (k + 2) := hbd.2
    have h1 : |T⁻¹ - Real.exp (-r)| ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
      rw [Real.exp_neg]
      have hexp_ge1 : 1 ≤ Real.exp r := Real.one_le_exp (by positivity)
      have hsub : T⁻¹ - (Real.exp r)⁻¹ = (Real.exp r - T) / (T * Real.exp r) := by
        field_simp [show T ≠ 0 by linarith, (Real.exp_pos r).ne']
      rw [hsub, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hbd1) (by positivity))]
      have hden1 : 1 ≤ T * Real.exp r := by nlinarith
      calc (Real.exp r - T) / (T * Real.exp r)
          ≤ Real.exp r - T := div_le_self (sub_nonneg.mpr hbd1) hden1
        _ ≤ (2 : ℝ)⁻¹ ^ (k + 2) := hbd2
    -- Mean value / Lipschitz `|exp(-r) - exp(-f i)| ≤ |r - f i|` since `r, f i ≥ 0`.
    have h2 : |Real.exp (-r) - Real.exp (-(f i))| ≤ |r - f i| := by
      have hlip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
        intro u v hu huv
        have h1 : Real.exp (-(v - u)) ≥ 1 - (v - u) := by linarith [Real.add_one_le_exp (-(v - u))]
        have h2 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
          rw [← Real.exp_add]; congr 1; ring
        have heu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h3 : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
          rw [h2]; ring
        rw [h3]
        calc Real.exp (-u) * (1 - Real.exp (-(v - u)))
            ≤ 1 * (v - u) := mul_le_mul heu (by linarith) (by linarith [Real.exp_le_one_iff.mpr (show -(v - u) ≤ 0 by linarith)]) zero_le_one
          _ = v - u := one_mul _
      rcases le_total r (f i) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
          abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hlip r (f i) (by positivity) hle]
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
          abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hlip (f i) r (hf0 i) hle]
    have hTinv : (expTaylorDen (q i (k + 2)) (N i k) : ℝ) /
        (expTaylorNum (p i (k + 2)) (q i (k + 2)) (N i k) : ℝ) = T⁻¹ := by
      dsimp [T]; rw [inv_div]
    rw [hTinv]
    have htri := abs_sub_le T⁻¹ (Real.exp (-r)) (Real.exp (-(f i)))
    have hsum : (2 : ℝ)⁻¹ ^ (k + 2) + (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ k := by
      rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
    linarith [happrox i (k + 2)]

/-- For any computable real `η > 1`, the reciprocal Dirichlet weights
`n ↦ (dirWeight η (n + 1))⁻¹` are uniformly computable. -/
theorem uniform_computable_dirWeight_inv {η : ℝ} (hη : 1 < η) (hηc : IsComputableReal η) :
    IsUniformlyComputableNonneg (fun n : ℕ => (dirWeight η (n + 1))⁻¹) := by
  have hηnn : IsComputableNonnegReal η := (isComputableReal_iff_nonneg (by linarith)).mp hηc
  -- Step 1: `n ↦ (n + 1 : ℝ)` is uniformly computable and `≥ 1`.
  have hnat : IsUniformlyComputableNonneg (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) :=
    ⟨fun n _ => n + 1, fun _ _ => 1,
      (Primrec.succ.comp Primrec.fst).to_comp, Computable.const 1, fun _ _ => Nat.one_pos,
      fun n k => by simp⟩
  -- Step 2: `n ↦ Real.log (n + 1)` is uniformly computable, hence `n ↦ 1 + Real.log (n + 1)` is too.
  have hlog1 := uniform_computable_log (fun n => by exact_mod_cast Nat.succ_pos n) hnat
  have h1log : IsUniformlyComputableNonneg (fun n : ℕ => 1 + Real.log ((n + 1 : ℕ) : ℝ)) := by
    rcases hlog1 with ⟨p, q, hp, hq, hqpos, happrox⟩
    refine ⟨fun n k => p n k + q n k, q,
      Primrec.nat_add.to_comp.comp hp hq, hq, hqpos, fun n k => ?_⟩
    have hqne : (q n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hqpos n k).ne'
    have heq : ((p n k + q n k : ℕ) : ℝ) / (q n k : ℝ) - (1 + Real.log ((n + 1 : ℕ) : ℝ)) =
        (p n k : ℝ) / (q n k : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      push_cast; rw [add_div, div_self hqne]; ring
    rw [heq]; exact happrox n k
  -- Step 3: `n ↦ Real.log (1 + Real.log (n + 1))` is uniformly computable.
  have hlog2 := uniform_computable_log
    (fun n => by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n)]) h1log
  -- Step 4: Multiply by computable `η`: `n ↦ η * Real.log (1 + Real.log (n + 1))` is uniformly computable.
  have hmul : IsUniformlyComputableNonneg (fun n : ℕ => η * Real.log (1 + Real.log ((n + 1 : ℕ) : ℝ))) := by
    rcases hηnn with ⟨pη, qη, hpη, hqη, hqηpos, hηapprox⟩
    rcases hlog2 with ⟨pl, ql, hpl, hql, hqlpos, hlapprox⟩
    -- Use explicit upper bounds `B_η` (constant) and `B_l(n) := n + 2` (since `log(1 + log(n+1)) ≤ n + 1`).
    obtain ⟨Bη, hBη⟩ := exists_nat_gt (η + 1)
    let shift : ℕ → ℕ := fun n => Bη + n + 4
    have hshift_comp : Computable shift :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.const Bη) Computable.id) (Computable.const 4)
    let idx : ℕ → ℕ → ℕ := fun n k => k + shift n
    have hidx_comp : Computable₂ idx :=
      Primrec.nat_add.to_comp.comp Computable.snd (hshift_comp.comp Computable.fst)
    refine ⟨fun n k => pη (idx n k) * pl n (idx n k),
      fun n k => qη (idx n k) * ql n (idx n k),
      Primrec.nat_mul.to_comp.comp (hpη.comp hidx_comp) (hpl.comp Computable.fst hidx_comp),
      Primrec.nat_mul.to_comp.comp (hqη.comp hidx_comp) (hql.comp Computable.fst hidx_comp),
      fun n k => mul_pos (hqηpos _) (hqlpos _ _), fun n k => ?_⟩
    set K := idx n k
    set rη : ℝ := (pη K : ℝ) / (qη K : ℝ)
    set rl : ℝ := (pl n K : ℝ) / (ql n K : ℝ)
    set L : ℝ := Real.log (1 + Real.log ((n + 1 : ℕ) : ℝ))
    have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n)])
    have hL_le : L ≤ (n + 1 : ℝ) := by
      have h1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (1 + Real.log ((n + 1 : ℕ) : ℝ)) ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n)])
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      dsimp [L]; linarith
    have hrη_le : rη ≤ (Bη : ℝ) := by
      have h1 := (abs_le.mp (hηapprox K)).2
      have h2 : (2 : ℝ)⁻¹ ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hsplit : ((pη K * pl n K : ℕ) : ℝ) / ((qη K * ql n K : ℕ) : ℝ) - η * L =
        rη * (rl - L) + (rη - η) * L := by
      push_cast; dsimp [rη, rl]; rw [mul_div_mul_comm]; ring
    rw [hsplit]
    have htri := (abs_add_le (rη * (rl - L)) ((rη - η) * L))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ rη), abs_of_nonneg hL_nn] at htri
    have hbound1 : rη * |rl - L| ≤ (Bη : ℝ) * (2 : ℝ)⁻¹ ^ K :=
      mul_le_mul hrη_le (hlapprox n K) (abs_nonneg _) (by positivity)
    have hbound2 : |rη - η| * L ≤ ((n + 1 : ℝ)) * (2 : ℝ)⁻¹ ^ K := by
      rw [mul_comm]
      exact mul_le_mul hL_le (hηapprox K) (abs_nonneg _) (by positivity)
    have h2shift : (Bη : ℝ) + (n + 1 : ℝ) ≤ (2 : ℝ) ^ shift n := by
      have : Bη + n + 1 ≤ 2 ^ (Bη + n + 1) := (Nat.lt_two_pow_self (n := Bη + n + 1)).le
      have h2 : 2 ^ (Bη + n + 1) ≤ 2 ^ shift n := Nat.pow_le_pow_right (by decide) (by dsimp [shift]; omega)
      have hcast : ((Bη + n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ shift n := by exact_mod_cast this.trans h2
      push_cast at hcast; linarith
    calc |rη * (rl - L) + (rη - η) * L|
        ≤ ((Bη : ℝ) + (n + 1 : ℝ)) * (2 : ℝ)⁻¹ ^ K := by linarith
      _ = (2 : ℝ)⁻¹ ^ k * (((Bη : ℝ) + (n + 1 : ℝ)) / (2 : ℝ) ^ shift n) := by
          dsimp [K, idx]; rw [pow_add, inv_pow (2 : ℝ) (shift n), div_eq_mul_inv]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ k * 1 := by
          gcongr; exact (div_le_one (by positivity)).mpr h2shift
      _ = (2 : ℝ)⁻¹ ^ k := mul_one _
  -- Step 5: `exp(-η * log(1 + log(n+1))) = (1 + log(n+1))^(-η)`, divide by `n + 1`.
  have hexp := uniform_computable_exp_neg
    (fun n => mul_nonneg (by linarith) (Real.log_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n)]))) hmul
  rcases hexp with ⟨pe, qe, hpe, hqe, hqepos, heapprox⟩
  refine ⟨pe, fun n k => (n + 1) * qe n k, hpe,
    Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp Computable.fst) hqe,
    fun n k => mul_pos (Nat.succ_pos n) (hqepos n k), fun n k => ?_⟩
  have hl : 0 < 1 + Real.log ((n + 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n))
  have heq_w : (dirWeight η (n + 1))⁻¹ = Real.exp (-(η * Real.log (1 + Real.log ((n + 1 : ℕ) : ℝ)))) / ((n + 1 : ℕ) : ℝ) := by
    unfold dirWeight
    rw [mul_inv, Real.rpow_def_of_pos hl, ← Real.exp_neg, mul_comm (Real.log _), div_eq_inv_mul]
  dsimp only
  rw [heq_w]
  have h1 : (pe n k : ℝ) / (((n + 1) * qe n k : ℕ) : ℝ) -
      Real.exp (-(η * Real.log (1 + Real.log ((n + 1 : ℕ) : ℝ)))) / ((n + 1 : ℕ) : ℝ) =
      ((pe n k : ℝ) / (qe n k : ℝ) - Real.exp (-(η * Real.log (1 + Real.log ((n + 1 : ℕ) : ℝ))))) / ((n + 1 : ℕ) : ℝ) := by
    have hqne : (qe n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hqepos n k).ne'
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hn1 ⊢
    field_simp [hqne, hn1]
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_pos n)).trans (heapprox n k)

/-! ## Section 3: Recursive Enumerability of `basin` and `thm:compute-distance` -/

private lemma primrec_collatz_step : Primrec Collatz.step := by
  have heven : PrimrecPred (fun n : ℕ => n % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  have h : Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1) :=
    Primrec.ite heven
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
  refine h.of_eq fun n => ?_
  unfold Collatz.step
  by_cases he : Even n
  · simp only [he, Nat.even_iff.mp he, ↓reduceIte]
  · simp only [he, show n % 2 ≠ 0 by intro h0; exact he (Nat.even_iff.mpr h0), ↓reduceIte]

private lemma primrec_collatz_iterate : Primrec₂ (fun n m : ℕ => Collatz.step^[m] n) :=
  Primrec.nat_iterate Primrec.snd Primrec.fst (primrec_collatz_step.comp Primrec.snd)

/-- Bounded reachability check `reachesOneWithin n t ↔ ∃ s ≤ t, Collatz.step^[s] n = 1`. -/
private def reachesOneWithin (n t : ℕ) : Bool :=
  (List.range (t + 1)).any (fun s => decide (Collatz.step^[s] n = 1))

private lemma reachesOneWithin_iff (n t : ℕ) :
    reachesOneWithin n t = true ↔ ∃ s ≤ t, Collatz.step^[s] n = 1 := by
  unfold reachesOneWithin
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, heq⟩; exact ⟨s, by omega, heq⟩
  · rintro ⟨s, hs, heq⟩; exact ⟨s, by omega, heq⟩

private lemma primrec_reachesOneWithin : Primrec₂ reachesOneWithin := by
  have h : Primrec (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => Bool) false (fun s acc => acc || decide (Collatz.step^[s] p.1 = 1)) (p.2 + 1)) :=
    Primrec.nat_rec' (Primrec.succ.comp Primrec.snd) (Primrec.const false)
      (Primrec.or.comp (Primrec.snd.comp Primrec.snd)
        ((Primrec.eq.comp (primrec_collatz_iterate.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd)) (Primrec.const 1)).decide)).to₂
  refine h.of_eq fun p => ?_
  have hl : ∀ M : ℕ, Nat.rec (motive := fun _ => Bool) false (fun s acc => acc || decide (Collatz.step^[s] p.1 = 1)) M =
      (List.range M).any (fun s => decide (Collatz.step^[s] p.1 = 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      simp [List.range_succ, ih]
  exact hl (p.2 + 1)

/-- The Collatz basin `basin = {n | ReachesOne n}` is computably enumerable (`REPred`). -/
theorem basin_rePred : REPred (fun n : ℕ => n ∈ basin) := by
  let g : ℕ → ℕ →. Bool := fun n s => Part.some (decide (Collatz.step^[s] n = 1))
  have hg : Partrec₂ g :=
    (Primrec.eq.comp primrec_collatz_iterate (Primrec.const 1)).decide.to_comp.partrec
  have hpart : Partrec (fun n : ℕ => Nat.rfind (g n)) := Partrec.rfind hg
  refine hpart.dom_re.of_eq fun n => ?_
  rw [Nat.rfind_dom]
  simp only [g, Part.mem_some_iff, Part.some_dom, implies_true, and_true]
  exact exists_congr fun s => by simp

private lemma summable_dirWeight_inv_nat {η : ℝ} (hη : 1 < η) :
    Summable (fun n : ℕ => (dirWeight η (n + 1))⁻¹) := by
  have hmono : AntitoneOn (fun x : ℝ => (x * (1 + Real.log x) ^ η)⁻¹) (Ici 1) := by
    intro a ha b hb hab
    have ha' : 1 ≤ a := ha
    apply inv_anti₀ (mul_pos (by linarith) (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ha')) _))
    apply mul_le_mul hab _ (Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ha')).le _) (by linarith)
    exact Real.rpow_le_rpow (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ha')).le
      (add_le_add_right (Real.log_le_log (by linarith) hab) _) (by linarith)
  refine summable_of_sum_range_le (c := 1 + (η - 1)⁻¹)
    (fun n => inv_nonneg.mpr (dirWeight_pos η (Nat.succ_pos n)).le) (fun M => ?_)
  cases M with
  | zero => simp; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : (dirWeight η 1)⁻¹ = 1 := by simp [dirWeight]
    rw [h0]
    have hmonoM : AntitoneOn (fun x : ℝ => (x * (1 + Real.log x) ^ η)⁻¹) (Icc (1 : ℝ) (1 + (M : ℝ))) :=
      hmono.mono Icc_subset_Ici_self
    have hi := hmonoM.sum_le_integral
    have hderiv : ∀ x ∈ uIcc (1 : ℝ) (1 + (M : ℝ)),
        HasDerivAt (fun t : ℝ => (1 + Real.log t) ^ (1 - η) / (1 - η))
          ((x * (1 + Real.log x) ^ η)⁻¹) x := by
      intro x hx
      rw [uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg M))] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hl : 0 < 1 + Real.log x := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hx.1)
      have hd := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hl.ne')).comp x
        ((Real.hasDerivAt_log hx0.ne').const_add 1)).div_const (1 - η)
      refine hd.congr_deriv ?_
      rw [show 1 - η - 1 = -η by ring, Real.rpow_neg hl.le]
      field_simp [hx0.ne', (Real.rpow_pos_of_pos hl η).ne', show 1 - η ≠ 0 by linarith]
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hmono.mono (by rw [uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg M))]; exact Icc_subset_Ici_self)).intervalIntegrable)
    rw [hint_eq] at hi
    simp only [Real.log_one, add_zero, Real.one_rpow] at hi
    have heq_sum : ∑ i ∈ Finset.range M, (dirWeight η (i + 1 + 1))⁻¹ =
        ∑ i ∈ Finset.range M, ((1 + ((i + 1 : ℕ) : ℝ)) * (1 + Real.log (1 + ((i + 1 : ℕ) : ℝ))) ^ η)⁻¹ := by
      apply Finset.sum_congr rfl; intro i _; unfold dirWeight; push_cast; ring_nf
    rw [heq_sum]
    have hp : 0 ≤ (1 + Real.log (1 + (M : ℝ))) ^ (1 - η) :=
      Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg M)))).le _
    have h1 : (1 + Real.log (1 + (M : ℝ))) ^ (1 - η) / (1 - η) - 1 / (1 - η) =
        (1 - (1 + Real.log (1 + (M : ℝ))) ^ (1 - η)) / (η - 1) := by
      field_simp [show 1 - η ≠ 0 by linarith, show η - 1 ≠ 0 by linarith]; ring
    rw [h1] at hi
    have hle_rhs : (1 - (1 + Real.log (1 + (M : ℝ))) ^ (1 - η)) / (η - 1) ≤ (η - 1)⁻¹ := by
      rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith

private lemma summable_indicator_dirWeight_nat {η : ℝ} (hη : 1 < η) (S : Set ℕ) :
    Summable (fun n : ℕ => if n + 1 ∈ S then (dirWeight η (n + 1))⁻¹ else 0) :=
  Summable.of_nonneg_of_le
    (fun n => by split_ifs <;> [exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos n))).le; exact le_rfl])
    (fun n => by split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos n))).le])
    (summable_dirWeight_inv_nat hη)

private lemma dirichletMass_basin_pos {η : ℝ} (hη : 1 < η) :
    0 < dirichletMass η basin := by
  have hsub : dirichletMass η basin = ∑' n : ℕ, (if n + 1 ∈ basin then (dirWeight η (n + 1))⁻¹ else 0) := by
    unfold dirichletMass; rw [← Equiv.pnatEquivNat.symm.tsum_eq]; rfl
  rw [hsub]
  have h1in : (0 : ℕ) + 1 ∈ basin := ⟨0, rfl⟩
  have hle := (summable_indicator_dirWeight_nat hη basin).le_tsum (0 : ℕ)
    (fun n _ => by split_ifs <;> [exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos n))).le; exact le_rfl])
  simp only [h1in, ↓reduceIte] at hle
  exact lt_of_lt_of_le (inv_pos.mpr (dirWeight_pos η Nat.one_pos)) hle

/-- Effective tail bound for `dirichletMass`: `∑_{n > N} (dirWeight η n)⁻¹ ≤ (1 + log N)^(1 - η) / (η - 1)`. -/
private lemma dirichletMass_tail_le {η : ℝ} (hη : 1 < η) (S : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    dirichletMass η S - ∑ n ∈ Finset.Icc 1 N, (if n ∈ S then (dirWeight η n)⁻¹ else 0) ≤
      (1 + Real.log (N : ℝ)) ^ (1 - η) / (η - 1) := by
  -- Express `dirichletMass η S` as `∑' n : ℕ, if n + 1 ∈ S then (dirWeight η (n + 1))⁻¹ else 0`.
  let f : ℕ → ℝ := fun n => if n + 1 ∈ S then (dirWeight η (n + 1))⁻¹ else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by
    dsimp [f]; split_ifs
    · exact inv_nonneg.mpr (dirWeight_pos η (Nat.succ_pos n)).le
    · exact le_rfl
  have hf_le : ∀ n, f n ≤ (dirWeight η (n + 1))⁻¹ := fun n => by
    dsimp [f]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (dirWeight_pos η (Nat.succ_pos n)).le
  have hsum_w : Summable (fun n : ℕ => (dirWeight η (n + 1))⁻¹) := summable_dirWeight_inv_nat hη
  have hsum_f : Summable f := Summable.of_nonneg_of_le hf_nn hf_le hsum_w
  have hmass : dirichletMass η S = ∑' n : ℕ, f n := by
    unfold dirichletMass
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    rfl
  have hfin : ∑ n ∈ Finset.Icc 1 N, (if n ∈ S then (dirWeight η n)⁻¹ else 0) =
      ∑ i ∈ Finset.range N, f i := by
    apply Finset.sum_bij (fun n _ => n - 1)
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp [f, show n - 1 + 1 = n by omega]
  have hsplit : ∑ i ∈ Finset.range N, f i + ∑' k : ℕ, f (k + N) = ∑' n : ℕ, f n :=
    hsum_f.sum_add_tsum_nat_add N
  have hsub_eq : dirichletMass η S - ∑ n ∈ Finset.Icc 1 N, (if n ∈ S then (dirWeight η n)⁻¹ else 0) =
      ∑' k : ℕ, f (k + N) := by linarith
  rw [hsub_eq]
  have hsum_fN : Summable (fun k : ℕ => f (k + N)) := hsum_f.comp_injective (add_left_injective N)
  have hsum_wN : Summable (fun k : ℕ => (dirWeight η (k + N + 1))⁻¹) :=
    hsum_w.comp_injective (add_left_injective N)
  have htail_le : ∑' k : ℕ, f (k + N) ≤ ∑' k : ℕ, (dirWeight η (k + N + 1))⁻¹ :=
    hsum_fN.tsum_le_tsum (fun k => hf_le (k + N)) hsum_wN
  refine htail_le.trans ?_
  have hmono : AntitoneOn (fun x : ℝ => (x * (1 + Real.log x) ^ η)⁻¹) (Ici 1) := by
    intro a ha b hb hab
    have ha' : 1 ≤ a := ha
    apply inv_anti₀ (mul_pos (by linarith) (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ha')) _))
    apply mul_le_mul hab _ (Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ha')).le _) (by linarith)
    exact Real.rpow_le_rpow (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ha')).le
      (add_le_add_right (Real.log_le_log (by linarith) hab) _) (by linarith)
  refine le_of_tendsto' hsum_wN.hasSum.tendsto_sum_nat (fun M => ?_)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNM : (N : ℝ) ≤ (N : ℝ) + (M : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg M)
  have hmonoNM : AntitoneOn (fun x : ℝ => (x * (1 + Real.log x) ^ η)⁻¹) (Icc (N : ℝ) ((N : ℝ) + (M : ℝ))) :=
    hmono.mono (fun x hx => hN1.trans hx.1)
  have hi := hmonoNM.sum_le_integral
  have hderiv : ∀ x ∈ uIcc (N : ℝ) ((N : ℝ) + (M : ℝ)),
      HasDerivAt (fun t : ℝ => (1 + Real.log t) ^ (1 - η) / (1 - η))
        ((x * (1 + Real.log x) ^ η)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hNM] at hx
    have hx1 : 1 ≤ x := hN1.trans hx.1
    have hx0 : 0 < x := by linarith
    have hl : 0 < 1 + Real.log x := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hx1)
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hl.ne')).comp x
      ((Real.hasDerivAt_log hx0.ne').const_add 1)).div_const (1 - η)
    refine hd.congr_deriv ?_
    rw [show 1 - η - 1 = -η by ring, Real.rpow_neg hl.le]
    field_simp [hx0.ne', (Real.rpow_pos_of_pos hl η).ne', show 1 - η ≠ 0 by linarith]
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hmono.mono (by rw [uIcc_of_le hNM]; intro x hx; exact hN1.trans hx.1)).intervalIntegrable)
  rw [hint_eq] at hi
  have hsum_eq : ∑ i ∈ Finset.range M, (dirWeight η (i + N + 1))⁻¹ =
      ∑ i ∈ Finset.range M, (((N : ℝ) + ((i + 1 : ℕ) : ℝ)) * (1 + Real.log ((N : ℝ) + ((i + 1 : ℕ) : ℝ))) ^ η)⁻¹ := by
    apply Finset.sum_congr rfl; intro i _; unfold dirWeight; push_cast; ring_nf
  change ∑ i ∈ Finset.range M, (dirWeight η (i + N + 1))⁻¹ ≤ _
  rw [hsum_eq]
  have hle_rhs : (1 + Real.log ((N : ℝ) + (M : ℝ))) ^ (1 - η) / (1 - η) -
      (1 + Real.log (N : ℝ)) ^ (1 - η) / (1 - η) ≤ (1 + Real.log (N : ℝ)) ^ (1 - η) / (η - 1) := by
    have hp : 0 ≤ (1 + Real.log ((N : ℝ) + (M : ℝ))) ^ (1 - η) :=
      Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (hN1.trans hNM))).le _
    have h1 : (1 + Real.log ((N : ℝ) + (M : ℝ))) ^ (1 - η) / (1 - η) -
        (1 + Real.log (N : ℝ)) ^ (1 - η) / (1 - η) =
        ((1 + Real.log (N : ℝ)) ^ (1 - η) - (1 + Real.log ((N : ℝ) + (M : ℝ))) ^ (1 - η)) / (η - 1) := by
      field_simp [show 1 - η ≠ 0 by linarith, show η - 1 ≠ 0 by linarith]; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact hi.trans hle_rhs

set_option maxHeartbeats 800000 in
/-- **Paper 09, Theorem `thm:compute-distance` (Core equivalence: `M_η(B)` computable ↔ `B` decidable):**
Fix a computable real `η > 1`. Then `dirichletMass η basin` is computable if and only if
`basin` is decidable (`ComputablePred (· ∈ basin)`). -/
theorem computable_dirichletMass_iff_decidable {η : ℝ} (hη : 1 < η) (hηc : IsComputableReal η) :
    IsComputableReal (dirichletMass η basin) ↔ ComputablePred (fun n : ℕ => n ∈ basin) := by
  have hmass_pos : 0 < dirichletMass η basin := dirichletMass_basin_pos hη
  rw [isComputableReal_iff_nonneg hmass_pos.le]
  -- Uniformly computable weights `a(n) = (dirWeight η (n + 1))⁻¹`, normalized to dyadic precision!
  obtain ⟨pa, qa, hpa, hqa, hqapos, ha_approx⟩ := uniform_computable_dirWeight_inv hη hηc
  -- Convert `pa / qa` to uniform dyadic approximator `da(n, k) / 2^k` within `2^(-k)`.
  let da : ℕ → ℕ → ℕ := fun n k => (pa n (k + 1) * 2 ^ (k + 1) + qa n (k + 1)) / (2 * qa n (k + 1))
  have hda_comp : Computable₂ da := by
    have hp1 : Computable (fun t : ℕ × ℕ => pa t.1 (t.2 + 1)) :=
      hpa.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd)
    have hq1 : Computable (fun t : ℕ × ℕ => qa t.1 (t.2 + 1)) :=
      hqa.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd)
    have h2k1 : Computable (fun t : ℕ × ℕ => 2 ^ (t.2 + 1)) :=
      computable_pow2.comp (Primrec.succ.to_comp.comp Computable.snd)
    exact Primrec.nat_div.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hp1 h2k1) hq1)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hq1)
  have hda_approx : ∀ n k : ℕ, |(da n k : ℝ) / (2 : ℝ) ^ k - (dirWeight η (n + 1))⁻¹| ≤ (2 : ℝ)⁻¹ ^ k := by
    intro n k
    have hqk : (0 : ℝ) < (qa n (k + 1) : ℝ) := Nat.cast_pos.mpr (hqapos n (k + 1))
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hle1 : da n k * (2 * qa n (k + 1)) ≤ pa n (k + 1) * 2 ^ (k + 1) + qa n (k + 1) :=
      Nat.div_mul_le_self _ _
    have hlt2 : pa n (k + 1) * 2 ^ (k + 1) + qa n (k + 1) < (da n k + 1) * (2 * qa n (k + 1)) := by
      have h := Nat.lt_mul_div_succ (pa n (k + 1) * 2 ^ (k + 1) + qa n (k + 1))
        (by have := hqapos n (k + 1); omega : 0 < 2 * qa n (k + 1))
      dsimp only [da]; rw [mul_comm _ (2 * qa n (k + 1))]; exact h
    have hle1R : (da n k : ℝ) * (2 * (qa n (k + 1) : ℝ)) ≤ (pa n (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) + (qa n (k + 1) : ℝ) := by
      exact_mod_cast hle1
    have hlt2R : (pa n (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) + (qa n (k + 1) : ℝ) < ((da n k : ℝ) + 1) * (2 * (qa n (k + 1) : ℝ)) := by
      exact_mod_cast hlt2
    have hround : |(da n k : ℝ) / (2 : ℝ) ^ k - (pa n (k + 1) : ℝ) / (qa n (k + 1) : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [abs_le, inv_pow, pow_succ]
      constructor
      · have h1 : (pa n (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) - (qa n (k + 1) : ℝ) ≤ (da n k : ℝ) * (2 * (qa n (k + 1) : ℝ)) := by linarith
        have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (qa n (k + 1) : ℝ) by positivity)
        have hl : ((pa n (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) - (qa n (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (qa n (k + 1) : ℝ)) =
            (pa n (k + 1) : ℝ) / (qa n (k + 1) : ℝ) - ((2 : ℝ) ^ k * 2)⁻¹ := by
          rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
        have hr : (da n k : ℝ) * (2 * (qa n (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (qa n (k + 1) : ℝ)) =
            (da n k : ℝ) / (2 : ℝ) ^ k := by
          rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
        rw [hl, hr] at h2; linarith
      · have h2 := div_le_div_of_nonneg_right hle1R (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (qa n (k + 1) : ℝ) by positivity)
        have hl : (da n k : ℝ) * (2 * (qa n (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (qa n (k + 1) : ℝ)) =
            (da n k : ℝ) / (2 : ℝ) ^ k := by
          rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
        have hr : ((pa n (k + 1) : ℝ) * (2 : ℝ) ^ (k + 1) + (qa n (k + 1) : ℝ)) / ((2 : ℝ) ^ (k + 1) * (qa n (k + 1) : ℝ)) =
            (pa n (k + 1) : ℝ) / (qa n (k + 1) : ℝ) + ((2 : ℝ) ^ k * 2)⁻¹ := by
          rw [pow_succ]; field_simp [h2k.ne', hqk.ne']
        rw [hl, hr] at h2; linarith
    have htri := abs_sub_le ((da n k : ℝ) / (2 : ℝ) ^ k) ((pa n (k + 1) : ℝ) / (qa n (k + 1) : ℝ)) ((dirWeight η (n + 1))⁻¹)
    have hsum : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by rw [pow_succ]; ring
    linarith [ha_approx n (k + 1)]
  constructor
  · -- `(→)` If `M_η(B)` is computable, then `B` is decidable.
    intro hMc
    obtain ⟨fM, hfM, hMapprox⟩ := isComputableNonnegReal_dyadic hMc
    -- Upper bound `u(t) = (fM t + 1) / 2^t ≥ M_η(B)`, and `u(t) → M_η(B)`.
    -- Lower bound `s(t) = (∑ i ∈ range t, if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0) / 2^(2 * t) ≤ M_η(B)`
    -- and `s(t) → M_η(B)`.
    let sNum : ℕ → ℕ := fun t =>
      ∑ i ∈ Finset.range t, if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0
    have hsNum_comp : Computable sNum := by
      have hterm : Computable₂ (fun t i : ℕ => if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0) := by
        have hc : Computable (fun p : ℕ × ℕ => reachesOneWithin (p.2 + 1) p.1) :=
          primrec_reachesOneWithin.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd) Computable.fst
        have hval : Computable (fun p : ℕ × ℕ => da p.2 (2 * p.1) - 1) :=
          Primrec.nat_sub.to_comp.comp
            (hda_comp.comp Computable.snd (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst)) (Computable.const 1)
        exact (Computable.cond hc hval (Computable.const 0)).of_eq fun p => by dsimp only; cases reachesOneWithin (p.2 + 1) p.1 <;> rfl
      exact (computable_sum_range hterm).comp Computable.id Computable.id
    -- `sNum t / 2^(2 * t) ≤ dirichletMass η basin` for all `t`, and `u(t) - s(t) → 0`.
    have hs_le_mass : ∀ t : ℕ, (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) ≤ dirichletMass η basin := by
      intro t
      have hterm_le : ∀ i ∈ Finset.range t,
          ((if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) ≤
            (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) := by
        intro i _
        by_cases hr : reachesOneWithin (i + 1) t = true
        · have hin : i + 1 ∈ basin := by
            obtain ⟨s, _, hs⟩ := (reachesOneWithin_iff (i + 1) t).mp hr
            exact ⟨s, hs⟩
          simp only [hr, ↓reduceIte, hin]
          by_cases h0 : da i (2 * t) = 0
          · simp only [h0, Nat.zero_sub, Nat.cast_zero, zero_div]
            exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos i))).le
          · have hsub : ((da i (2 * t) - 1 : ℕ) : ℝ) = (da i (2 * t) : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; rfl
            have h1 := (abs_le.mp (hda_approx i (2 * t))).2
            rw [inv_pow] at h1
            have hdiv : ((da i (2 * t) : ℝ) - 1) / (2 : ℝ) ^ (2 * t) =
                (da i (2 * t) : ℝ) / (2 : ℝ) ^ (2 * t) - ((2 : ℝ) ^ (2 * t))⁻¹ := by
              rw [sub_div, one_div]
            rw [hsub, hdiv]; linarith
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
          split_ifs
          · exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos i))).le
          · exact le_rfl
      have hsum_le : (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) ≤
          ∑ i ∈ Finset.range t, (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) := by
        unfold sNum; rw [Nat.cast_sum, Finset.sum_div]
        exact Finset.sum_le_sum hterm_le
      have hfin_le : ∑ i ∈ Finset.range t, (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) ≤
          dirichletMass η basin := by
        -- Same partial sum ≤ tsum.
        have htail := dirichletMass_tail_le hη basin (N := max t 1) (le_max_right t 1)
        by_cases ht0 : t = 0
        · simp [ht0, hmass_pos.le]
        · have hIcc : ∑ i ∈ Finset.range t, (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) =
              ∑ n ∈ Finset.Icc 1 t, (if n ∈ basin then (dirWeight η n)⁻¹ else 0) := by
            apply Finset.sum_bij (fun i _ => i + 1)
            · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
            · intro _ _ _ _ h; omega
            · intro n hn; simp only [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intros; rfl
          rw [hIcc]
          have hnn : 0 ≤ dirichletMass η basin - ∑ n ∈ Finset.Icc 1 t, (if n ∈ basin then (dirWeight η n)⁻¹ else 0) := by
            -- `dirichletMass η basin = ∑' n : ℕ+, ... ≥ ∑_{n ∈ Icc 1 t} ...`
            have hsub : dirichletMass η basin = ∑' n : ℕ, (if n + 1 ∈ basin then (dirWeight η (n + 1))⁻¹ else 0) := by
              unfold dirichletMass; rw [← Equiv.pnatEquivNat.symm.tsum_eq]; rfl
            rw [hsub, ← hIcc]
            have hsum := summable_indicator_dirWeight_nat hη basin
            exact sub_nonneg.mpr (hsum.sum_le_tsum (Finset.range t) (fun n _ => by split_ifs <;> [exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos n))).le; exact le_rfl]))
          linarith
      exact hsum_le.trans hfin_le
    -- And `u(t) - s(t) → 0`!
    have hgap_tendsto : ∀ ε > 0, ∃ t : ℕ,
        ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) < ε := by
      intro ε hε
      -- Choose `N ≥ 1` so tail `< ε / 4`, then choose `T₀ ≥ N` so every `i < N` with `i+1 ∈ basin` reaches `1` in `≤ T₀` steps,
      -- and choose `t ≥ T₀` large enough that `2^(-t+1) + (2 * t) / 2^(2*t) < ε / 2`.
      have hlog_top : Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) ^ (1 - η) / (η - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => 1 + Real.log (N : ℝ)) atTop atTop :=
          (tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
        have h2 := (tendsto_rpow_neg_atTop (show 0 < η - 1 by linarith)).comp h1
        have h3 := h2.div_const (η - 1)
        simpa [Function.comp_def, neg_sub] using h3
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog_top.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)))
      set N1 := max N 1
      have htailN : dirichletMass η basin - ∑ n ∈ Finset.Icc 1 N1, (if n ∈ basin then (dirWeight η n)⁻¹ else 0) < ε / 4 :=
        (dirichletMass_tail_le hη basin (le_max_right N 1)).trans_lt (hN N1 (le_max_left N 1))
      -- Bound reaching times for all `i ∈ range N1` with `i + 1 ∈ basin`.
      have hT_ex : ∃ T0 : ℕ, ∀ i ∈ Finset.range N1, i + 1 ∈ basin → reachesOneWithin (i + 1) T0 = true := by
        choose g hg using (fun (i : {i : ℕ // i + 1 ∈ basin}) => i.2)
        refine ⟨(Finset.range N1).sup (fun i => if h : i + 1 ∈ basin then g ⟨i, h⟩ else 0), fun i hi hin => ?_⟩
        rw [reachesOneWithin_iff]
        refine ⟨g ⟨i, hin⟩, ?_, hg ⟨i, hin⟩⟩
        have hle := Finset.le_sup (f := fun j => if h : j + 1 ∈ basin then g ⟨j, h⟩ else 0) hi
        simpa [hin] using hle
      obtain ⟨T0, hT0⟩ := hT_ex
      -- Pick `t ≥ max N1 T0` large enough that `2 / 2^t + (2 * N1) / 2^(2 * t) < ε / 2`.
      have hsmall : Tendsto (fun t : ℕ => 2 / (2 : ℝ) ^ t + (2 * (N1 : ℝ)) / (2 : ℝ) ^ (2 * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℕ => (2 : ℝ)⁻¹ ^ t) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : Tendsto (fun t : ℕ => (2 : ℝ)⁻¹ ^ (2 * t)) atTop (𝓝 0) :=
          h1.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
        have h3 := (h1.const_mul 2).add (h2.const_mul (2 * (N1 : ℝ)))
        simpa [div_eq_mul_inv, inv_pow, mul_comm] using h3
      obtain ⟨T1, hT1⟩ := eventually_atTop.mp (hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)))
      refine ⟨max (max N1 T0) T1, ?_⟩
      set t := max (max N1 T0) T1
      have ht_N1 : N1 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
      have ht_T0 : T0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
      have ht_T1 : T1 ≤ t := le_max_right _ _
      -- Upper bound `u(t) - dirichletMass η basin ≤ 2 / 2^t`.
      have hu_bound : ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - dirichletMass η basin ≤ 2 / (2 : ℝ) ^ t := by
        have h1 := (abs_le.mp (hMapprox t)).2
        rw [inv_pow] at h1
        push_cast; rw [add_div]
        linarith [show 1 / (2 : ℝ) ^ t + ((2 : ℝ) ^ t)⁻¹ = 2 / (2 : ℝ) ^ t by rw [one_div]; ring]
      -- Lower bound `s(t) ≥ ∑_{n ∈ Icc 1 N1} 1_B(n) w_n - 2 * N1 / 2^(2 * t)`.
      have hs_bound : ∑ n ∈ Finset.Icc 1 N1, (if n ∈ basin then (dirWeight η n)⁻¹ else 0) -
          (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) ≤ (2 * (N1 : ℝ)) / (2 : ℝ) ^ (2 * t) := by
        have hsub_sum : ∑ i ∈ Finset.range N1, (if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0) ≤ sNum t :=
          Finset.sum_le_sum_of_subset (Finset.range_mono ht_N1)
        have hIcc : ∑ n ∈ Finset.Icc 1 N1, (if n ∈ basin then (dirWeight η n)⁻¹ else 0) =
            ∑ i ∈ Finset.range N1, (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) := by
          apply Finset.sum_bij (fun n _ => n - 1)
          · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
          · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
          · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn; simp only [Finset.mem_Icc] at hn; rw [show n - 1 + 1 = n by omega]
        rw [hIcc]
        have hcast_le : ((∑ i ∈ Finset.range N1, if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) ≤
            (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hsub_sum) (by positivity)
        have hterm_diff : ∀ i ∈ Finset.range N1,
            (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) -
            ((if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) ≤
              2 / (2 : ℝ) ^ (2 * t) := by
          intro i hi
          by_cases hin : i + 1 ∈ basin
          · have hrT0 := hT0 i hi hin
            have hrt : reachesOneWithin (i + 1) t = true := by
              obtain ⟨s, hs, heq⟩ := (reachesOneWithin_iff (i + 1) T0).mp hrT0
              exact (reachesOneWithin_iff (i + 1) t).mpr ⟨s, hs.trans ht_T0, heq⟩
            simp only [hin, hrt, ↓reduceIte]
            have h1 := (abs_le.mp (hda_approx i (2 * t))).1
            rw [inv_pow] at h1
            have hsub1 : (da i (2 * t) : ℝ) - 1 ≤ ((da i (2 * t) - 1 : ℕ) : ℝ) := by
              by_cases h0 : da i (2 * t) = 0
              · simp [h0]
              · rw [Nat.cast_sub (by omega)]; push_cast; rfl
            have hdiv : ((da i (2 * t) : ℝ) - 1) / (2 : ℝ) ^ (2 * t) =
                (da i (2 * t) : ℝ) / (2 : ℝ) ^ (2 * t) - ((2 : ℝ) ^ (2 * t))⁻¹ := by
              rw [sub_div, one_div]
            have hdiv_le := div_le_div_of_nonneg_right hsub1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * t) by positivity)
            linarith [show ((2 : ℝ) ^ (2 * t))⁻¹ + ((2 : ℝ) ^ (2 * t))⁻¹ = 2 / (2 : ℝ) ^ (2 * t) by rw [div_eq_mul_inv]; ring]
          · simp only [hin, ↓reduceIte]
            have : (0 : ℝ) ≤ ((if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) := by positivity
            linarith [show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (2 * t) by positivity]
        have hsum_diff := Finset.sum_le_sum hterm_diff
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_div, ← Nat.cast_sum] at hsum_diff
        have hmul_eq : (N1 : ℝ) * (2 / (2 : ℝ) ^ (2 * t)) = (2 * (N1 : ℝ)) / (2 : ℝ) ^ (2 * t) := by ring
        linarith
      have ht1 := hT1 t ht_T1
      linarith
    -- For each `n ≥ 1`, find `k_n` such that `da (n - 1) k_n ≥ 2` (so `0 < (da (n - 1) k_n - 1) / 2^(k_n) ≤ (dirWeight η n)⁻¹`).
    have hkn_ex : ∀ n : ℕ, ∃ k : ℕ, 2 ≤ da (n - 1) k := by
      intro n
      have hwpos : 0 < (dirWeight η ((n - 1) + 1))⁻¹ := inv_pos.mpr (dirWeight_pos η (Nat.succ_pos _))
      have hpow : Tendsto (fun k : ℕ => (3 : ℝ) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul 3
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hpow.eventually (Iio_mem_nhds hwpos))
      refine ⟨k, ?_⟩
      have h1 := (abs_le.mp (hda_approx (n - 1) k)).1
      have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ ^ k < (da (n - 1) k : ℝ) / (2 : ℝ) ^ k := by linarith [hk k le_rfl]
      rw [inv_pow, div_eq_mul_inv] at h2
      have h3 : (2 : ℝ) < (da (n - 1) k : ℝ) := lt_of_mul_lt_mul_right h2 (by positivity)
      have h4 : 2 < da (n - 1) k := by exact_mod_cast h3
      omega
    have hkn_P : ComputablePred (fun p : ℕ × ℕ => 2 ≤ da (p.1 - 1) p.2) :=
      computablePred_nat_le (Computable.const 2)
        (hda_comp.comp (Primrec.nat_sub.to_comp.comp Computable.fst (Computable.const 1)) Computable.snd)
    let kn : ℕ → ℕ := fun n => Nat.find (hkn_ex n)
    have hkn_comp : Computable kn := Computable.find hkn_P hkn_ex
    -- Rational positive lower bound for `(dirWeight η n)⁻¹` (for `n ≥ 1`): `1 / 2^(kn n) < (dirWeight η n)⁻¹`.
    -- Actually `(da (n - 1) (kn n) - 1) / 2^(kn n) ≥ 1 / 2^(kn n)` and `≤ (dirWeight η n)⁻¹`,
    -- so `q_n := 1 / 2^(kn n + 1) < (dirWeight η n)⁻¹`!
    have hqn_lt : ∀ n ≥ 1, (2 : ℝ)⁻¹ ^ (kn n + 1) < (dirWeight η n)⁻¹ := by
      intro n hn
      have hge2 : 2 ≤ da (n - 1) (kn n) := Nat.find_spec (hkn_ex n)
      have h1 := (abs_le.mp (hda_approx (n - 1) (kn n))).2
      rw [show n - 1 + 1 = n by omega] at h1
      have hda_ge : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (kn n) ≤ (da (n - 1) (kn n) : ℝ) / (2 : ℝ) ^ (kn n) := by
        rw [inv_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge2) (by positivity)
      have hlt : (2 : ℝ)⁻¹ ^ (kn n + 1) < (2 : ℝ)⁻¹ ^ (kn n) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (kn n) by positivity]
      linarith
    -- Now on input `n`: search for `t` where EITHER `reachesOneWithin n t = true` OR
    -- `((fM t + 1) * 2^t - sNum t) * 2^(kn n + 1) < 2^(2 * t)` (i.e. `u(t) - s(t) < 2^(-(kn n + 1))`)!
    let stopPred : ℕ → ℕ → Prop := fun n t =>
      reachesOneWithin n t = true ∨
      ((fM t + 1) * 2 ^ t - sNum t) * 2 ^ (kn n + 1) < 2 ^ (2 * t)
    have hstop_comp : ComputablePred (fun p : ℕ × ℕ => stopPred p.1 p.2) := by
      refine computablePred_or ?_ ?_
      · refine Computable.computablePred ?_
        exact (primrec_reachesOneWithin.to_comp).of_eq fun p => by simp
      · have hf1 : Computable (fun p : ℕ × ℕ => (fM p.2 + 1) * 2 ^ p.2) :=
          Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp (hfM.comp Computable.snd)) (computable_pow2.comp Computable.snd)
        have hs1 : Computable (fun p : ℕ × ℕ => sNum p.2) := hsNum_comp.comp Computable.snd
        have h2kn : Computable (fun p : ℕ × ℕ => 2 ^ (kn p.1 + 1)) :=
          computable_pow2.comp (Primrec.succ.to_comp.comp (hkn_comp.comp Computable.fst))
        have h2t : Computable (fun p : ℕ × ℕ => 2 ^ (2 * p.2)) :=
          computable_pow2.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
        exact computablePred_nat_lt
          (Primrec.nat_mul.to_comp.comp (Primrec.nat_sub.to_comp.comp hf1 hs1) h2kn) h2t
    have hstop_ex : ∀ n : ℕ, ∃ t : ℕ, stopPred n t := by
      intro n
      obtain ⟨t, ht⟩ := hgap_tendsto ((2 : ℝ)⁻¹ ^ (kn n + 1)) (by positivity)
      refine ⟨t, Or.inr ?_⟩
      -- Note `(fM t + 1) / 2^t ≥ dirichletMass η basin ≥ sNum t / 2^(2*t)`, so `sNum t ≤ (fM t + 1) * 2^t`.
      have hu_ge_m : dirichletMass η basin ≤ ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
        have h1 := (abs_le.mp (hMapprox t)).1
        rw [inv_pow] at h1
        push_cast; rw [add_div]; linarith [show 1 / (2 : ℝ) ^ t = ((2 : ℝ) ^ t)⁻¹ by rw [one_div]]
      have hs_le_u : sNum t ≤ (fM t + 1) * 2 ^ t := by
        have h1 : (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) ≤ ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t :=
          (hs_le_mass t).trans hu_ge_m
        have h2 : (sNum t : ℝ) ≤ ((fM t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t := by
          have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (2 * t)) (by positivity : (0 : ℝ) < 2 ^ t)).mp h1
          rw [two_mul, pow_add] at this
          exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 2 ^ t)
        exact_mod_cast h2
      have hdiffR : (((fM t + 1) * 2 ^ t - sNum t : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) =
          ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) := by
        rw [Nat.cast_sub hs_le_u]; push_cast
        rw [two_mul, pow_add]; field_simp [show (2 : ℝ) ^ t ≠ 0 by positivity]
      rw [← hdiffR, inv_pow] at ht
      have hmul : (((fM t + 1) * 2 ^ t - sNum t : ℕ) : ℝ) * (2 : ℝ) ^ (kn n + 1) < (2 : ℝ) ^ (2 * t) := by
        have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (2 * t))).mp ht
        have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 ^ (kn n + 1))
        field_simp [show (2 : ℝ) ^ (kn n + 1) ≠ 0 by positivity] at h2
        linarith
      exact_mod_cast hmul
    let tFind : ℕ → ℕ := fun n => Nat.find (hstop_ex n)
    have htFind_comp : Computable tFind := Computable.find hstop_comp hstop_ex
    -- Decision procedure: `if n = 0 then false else reachesOneWithin n (tFind n)`!
    refine ComputablePred.computable_iff.mpr ⟨fun n => if n = 0 then false else reachesOneWithin n (tFind n), ?_, ?_⟩
    · have hzero : Computable (fun n : ℕ => decide (n = 0)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.to_comp
      exact (Computable.cond hzero (Computable.const false)
        (primrec_reachesOneWithin.to_comp.comp Computable.id htFind_comp)).of_eq fun n => by
        by_cases h0 : n = 0 <;> simp [h0]
    · funext n
      apply propext
      by_cases h0 : n = 0
      · subst h0
        simp only [↓reduceIte, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs⟩
        have h0step : ∀ m, Collatz.step^[m] 0 = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih]; decide
        rw [h0step s] at hs; omega
      · simp only [h0, ↓reduceIte]
        constructor
        · intro hin
          by_contra hnot
          have hfalse : reachesOneWithin n (tFind n) = false := Bool.eq_false_iff.mpr hnot
          rcases Nat.find_spec (hstop_ex n) with hr | hgap
          · rw [hr] at hfalse; cases hfalse
          · -- Contradiction: `n ∈ basin`, `n ∉ enumBasin (tFind n)` → `dirichletMass η basin - s(t) ≥ (dirWeight η n)⁻¹ > 2^(-(kn n + 1))`!
            set t := tFind n
            have hu_ge_m : dirichletMass η basin ≤ ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
              have h1 := (abs_le.mp (hMapprox t)).1
              rw [inv_pow] at h1
              push_cast; rw [add_div]; linarith [show 1 / (2 : ℝ) ^ t = ((2 : ℝ) ^ t)⁻¹ by rw [one_div]]
            have hdiff_lt : ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) < (2 : ℝ)⁻¹ ^ (kn n + 1) := by
              have hcast : (((fM t + 1) * 2 ^ t - sNum t : ℕ) : ℝ) * (2 : ℝ) ^ (kn n + 1) < (2 : ℝ) ^ (2 * t) := by
                exact_mod_cast hgap
              have hs_le_u : sNum t ≤ (fM t + 1) * 2 ^ t := by
                have h1 : (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) ≤ ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t :=
                  (hs_le_mass t).trans hu_ge_m
                have h2 : (sNum t : ℝ) ≤ ((fM t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t := by
                  have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (2 * t)) (by positivity : (0 : ℝ) < 2 ^ t)).mp h1
                  rw [two_mul, pow_add] at this
                  exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 2 ^ t)
                exact_mod_cast h2
              have hdiffR : (((fM t + 1) * 2 ^ t - sNum t : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) =
                  ((fM t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t - (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) := by
                rw [Nat.cast_sub hs_le_u]; push_cast
                rw [two_mul, pow_add]; field_simp [show (2 : ℝ) ^ t ≠ 0 by positivity]
              rw [← hdiffR, inv_pow]
              rw [div_lt_iff₀ (by positivity)]
              have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (kn n + 1))).mpr hcast
              rw [div_eq_mul_inv] at h1
              calc (((fM t + 1) * 2 ^ t - sNum t : ℕ) : ℝ)
                  < (2 : ℝ) ^ (2 * t) * ((2 : ℝ) ^ (kn n + 1))⁻¹ := h1
                _ = ((2 : ℝ) ^ (kn n + 1))⁻¹ * (2 : ℝ) ^ (2 * t) := mul_comm _ _
            -- Show `sNum t / 2^(2*t) + (dirWeight η n)⁻¹ ≤ dirichletMass η basin` since `n - 1` is omitted!
            have hmass_ge : (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) + (dirWeight η n)⁻¹ ≤ dirichletMass η basin := by
              -- Use `Finset.range (max t n)`!
              set M := max t n
              have hsum_le : (sNum t : ℝ) / (2 : ℝ) ^ (2 * t) + (dirWeight η n)⁻¹ ≤
                  ∑ i ∈ Finset.range M, (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) := by
                have hmem : n - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
                rw [← Finset.add_sum_erase _ _ hmem]
                have hterm_n : (if (n - 1) + 1 ∈ basin then (dirWeight η ((n - 1) + 1))⁻¹ else 0) = (dirWeight η n)⁻¹ := by
                  rw [show n - 1 + 1 = n by omega]; simp only [hin, ↓reduceIte]
                rw [hterm_n, add_comm]
                gcongr
                unfold sNum; rw [Nat.cast_sum, Finset.sum_div]
                -- Every `i ∈ range t` with `reachesOneWithin (i + 1) t = true` has `i ≠ n - 1` (since `hfalse`)!
                have h1 : ∑ i ∈ Finset.range t, ((if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) =
                    ∑ i ∈ (Finset.range t).erase (n - 1), ((if reachesOneWithin (i + 1) t then da i (2 * t) - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) := by
                  by_cases hmemt : n - 1 ∈ Finset.range t
                  · rw [← Finset.add_sum_erase _ _ hmemt]
                    have hzero_term : ((if reachesOneWithin ((n - 1) + 1) t then da (n - 1) (2 * t) - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * t) = 0 := by
                      rw [show n - 1 + 1 = n by omega, hfalse]; simp
                    rw [hzero_term, zero_add]
                  · rw [Finset.erase_eq_of_notMem hmemt]
                rw [h1]
                refine (Finset.sum_le_sum fun i _ => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ (Finset.range_mono (le_max_left t n)))
                    (fun i _ _ => by split_ifs <;> [exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos i))).le; exact le_rfl]))
                by_cases hr : reachesOneWithin (i + 1) t = true
                · have hbin : i + 1 ∈ basin := by
                    obtain ⟨s, _, hs⟩ := (reachesOneWithin_iff (i + 1) t).mp hr; exact ⟨s, hs⟩
                  simp only [hr, hbin, ↓reduceIte]
                  by_cases h0' : da i (2 * t) = 0
                  · simp only [h0', Nat.zero_sub, Nat.cast_zero, zero_div]
                    exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos i))).le
                  · have hsub : ((da i (2 * t) - 1 : ℕ) : ℝ) = (da i (2 * t) : ℝ) - 1 := by
                      rw [Nat.cast_sub (by omega)]; push_cast; rfl
                    have h1' := (abs_le.mp (hda_approx i (2 * t))).2
                    rw [inv_pow] at h1'
                    have hdiv : ((da i (2 * t) : ℝ) - 1) / (2 : ℝ) ^ (2 * t) =
                        (da i (2 * t) : ℝ) / (2 : ℝ) ^ (2 * t) - ((2 : ℝ) ^ (2 * t))⁻¹ := by
                      rw [sub_div, one_div]
                    rw [hsub, hdiv]; linarith
                · simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
                  split_ifs
                  · exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos i))).le
                  · exact le_rfl
              have hfin_le : ∑ i ∈ Finset.range M, (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) ≤
                  dirichletMass η basin := by
                have hsub : dirichletMass η basin = ∑' n : ℕ, (if n + 1 ∈ basin then (dirWeight η (n + 1))⁻¹ else 0) := by
                  unfold dirichletMass; rw [← Equiv.pnatEquivNat.symm.tsum_eq]; rfl
                rw [hsub]
                have hsum := summable_indicator_dirWeight_nat hη basin
                exact hsum.sum_le_tsum (Finset.range M) (fun i _ => by split_ifs <;> [exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos i))).le; exact le_rfl])
              exact hsum_le.trans hfin_le
            have hqlt := hqn_lt n (by omega)
            linarith
        · intro hr
          obtain ⟨s, _, hs⟩ := (reachesOneWithin_iff n (tFind n)).mp hr
          exact ⟨s, hs⟩
  · -- `(←)` If `B` is decidable, then `M_η(B)` is computable.
    intro hBdec
    obtain ⟨decB, hdecB_comp, hdecB_eq⟩ := ComputablePred.computable_iff.mp hBdec
    have hdecB_iff : ∀ n, decB n = true ↔ n ∈ basin := fun n => by
      have := congrFun hdecB_eq n; simpa using this.symm
    -- Pick a fixed natural `r ≥ 1` with `1 / r ≤ η - 1` (i.e. `r ≥ 1 / (η - 1)`).
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / (η - 1))
    have hr1 : 1 ≤ r := by
      have : (0 : ℝ) < (r : ℝ) := lt_trans (by positivity) hr
      exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0] at this; simp at this)
    have hη_ge : 1 / (r : ℝ) ≤ η - 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < r)]
      have := (div_lt_iff₀ (show 0 < η - 1 by linarith)).mp hr
      linarith
    -- Choose truncation `N(k) := 3 ^ (2 ^ ((k + 2 + r) * r))` (`Primrec` in `k`!).
    -- Then `1 + log (N k) ≥ (2 ^ ((k + 2 + r) * r))`, so `(1 + log N)^(1 - η) / (η - 1) ≤ r / 2^(k + 2 + r) ≤ 2^(-k-1)`!
    let N : ℕ → ℕ := fun k => 3 ^ (2 ^ ((k + 2 + r) * r))
    have hN_comp : Computable N :=
      primrec_pow.to_comp.comp (Computable.const 3)
        (computable_pow2.comp
          (Primrec.nat_mul.to_comp.comp
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
              (Computable.const r)) (Computable.const r)))
    -- Precision `P(k) := k + 1 + N k` (so `N k * 2^(-P k) ≤ 2^(-k-1)`!).
    let P : ℕ → ℕ := fun k => k + 1 + N k
    have hP_comp : Computable P :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)) hN_comp
    let num : ℕ → ℕ := fun k => ∑ i ∈ Finset.range (N k), if decB (i + 1) then da i (P k) else 0
    have hnum_comp : Computable num := by
      have hterm : Computable₂ (fun k i : ℕ => if decB (i + 1) then da i (P k) else 0) := by
        have hc : Computable (fun t : ℕ × ℕ => decB (t.2 + 1)) :=
          hdecB_comp.comp (Primrec.succ.to_comp.comp Computable.snd)
        have hval : Computable (fun t : ℕ × ℕ => da t.2 (P t.1)) :=
          hda_comp.comp Computable.snd (hP_comp.comp Computable.fst)
        exact (Computable.cond hc hval (Computable.const 0)).of_eq fun t => by dsimp only; cases decB (t.2 + 1) <;> rfl
      exact (computable_sum_range hterm).comp Computable.id hN_comp
    refine ⟨num, fun k => 2 ^ P k, hnum_comp, computable_pow2.comp hP_comp, fun _ => by positivity, fun k => ?_⟩
    -- Error = |(partial approx) - (partial exact)| + (exact tail) ≤ 2^(-k-1) + 2^(-k-1) = 2^(-k).
    have hN_pos : 1 ≤ N k := Nat.one_le_pow _ _ (by decide)
    -- Step A: `|num k / 2^(P k) - ∑_{n ∈ Icc 1 (N k)} 1_B(n) w_n| ≤ N k * 2^(-P k) ≤ 2^(-k-1)`.
    have hpart_err : |(num k : ℝ) / (2 : ℝ) ^ P k -
        ∑ n ∈ Finset.Icc 1 (N k), (if n ∈ basin then (dirWeight η n)⁻¹ else 0)| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      have hIcc : ∑ n ∈ Finset.Icc 1 (N k), (if n ∈ basin then (dirWeight η n)⁻¹ else 0) =
          ∑ i ∈ Finset.range (N k), (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) := by
        apply Finset.sum_bij (fun n _ => n - 1)
        · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
        · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn; rw [show n - 1 + 1 = n by omega]
      rw [hIcc]
      unfold num
      rw [Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.range (N k),
          |((if decB (i + 1) then da i (P k) else 0 : ℕ) : ℝ) / (2 : ℝ) ^ P k -
            (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0)| ≤ (2 : ℝ)⁻¹ ^ P k := by
        intro i _
        by_cases hin : i + 1 ∈ basin
        · have hd : decB (i + 1) = true := (hdecB_iff (i + 1)).mpr hin
          simp only [hin, hd, ↓reduceIte]
          exact hda_approx i (P k)
        · have hd : decB (i + 1) = false := by
            cases h : decB (i + 1)
            · rfl
            · exact absurd ((hdecB_iff (i + 1)).mp h) hin
          simp only [hin, hd, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, sub_zero, abs_zero]
          positivity
      calc |∑ i ∈ Finset.range (N k), (((if decB (i + 1) then da i (P k) else 0 : ℕ) : ℝ) / (2 : ℝ) ^ P k -
              (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0))|
          ≤ ∑ i ∈ Finset.range (N k), |((if decB (i + 1) then da i (P k) else 0 : ℕ) : ℝ) / (2 : ℝ) ^ P k -
              (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (N k), (2 : ℝ)⁻¹ ^ P k := Finset.sum_le_sum hterm
        _ = (N k : ℝ) * (2 : ℝ)⁻¹ ^ P k := by simp
        _ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
            dsimp [P]
            rw [pow_add, mul_comm ((N k : ℝ)), mul_assoc]
            have hle : (2 : ℝ)⁻¹ ^ (N k) * (N k : ℝ) ≤ 1 := by
              rw [inv_pow, mul_comm, ← div_eq_mul_inv, div_le_one (by positivity)]
              exact_mod_cast (Nat.lt_two_pow_self (n := N k)).le
            calc (2 : ℝ)⁻¹ ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (N k) * (N k : ℝ))
                ≤ (2 : ℝ)⁻¹ ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
              _ = (2 : ℝ)⁻¹ ^ (k + 1) := mul_one _
    -- Step B: exact tail `0 ≤ M_η(B) - ∑_{n ≤ N k} 1_B(n) w_n ≤ (1 + log N)^(1 - η) / (η - 1) ≤ 2^(-k-1)`.
    have htail_nn : 0 ≤ dirichletMass η basin - ∑ n ∈ Finset.Icc 1 (N k), (if n ∈ basin then (dirWeight η n)⁻¹ else 0) := by
      have hIcc : ∑ n ∈ Finset.Icc 1 (N k), (if n ∈ basin then (dirWeight η n)⁻¹ else 0) =
          ∑ i ∈ Finset.range (N k), (if i + 1 ∈ basin then (dirWeight η (i + 1))⁻¹ else 0) := by
        apply Finset.sum_bij (fun n _ => n - 1)
        · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
        · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn; rw [show n - 1 + 1 = n by omega]
      have hsub : dirichletMass η basin = ∑' n : ℕ, (if n + 1 ∈ basin then (dirWeight η (n + 1))⁻¹ else 0) := by
        unfold dirichletMass; rw [← Equiv.pnatEquivNat.symm.tsum_eq]; rfl
      rw [hsub, hIcc]
      have hsum := summable_indicator_dirWeight_nat hη basin
      exact sub_nonneg.mpr (hsum.sum_le_tsum (Finset.range (N k)) (fun i _ => by split_ifs <;> [exact (inv_pos.mpr (dirWeight_pos η (Nat.succ_pos i))).le; exact le_rfl]))
    have htail_le : dirichletMass η basin - ∑ n ∈ Finset.Icc 1 (N k), (if n ∈ basin then (dirWeight η n)⁻¹ else 0) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      refine (dirichletMass_tail_le hη basin hN_pos).trans ?_
      -- `1 + log (N k) ≥ 2 ^ ((k + 2 + r) * r)` since `log 3 ≥ 1` (as `e < 3`).
      have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      have hlogN : (2 : ℝ) ^ ((k + 2 + r) * r) ≤ 1 + Real.log (N k : ℝ) := by
        dsimp [N]
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have h1 : ((2 ^ ((k + 2 + r) * r) : ℕ) : ℝ) * 1 ≤ ((2 ^ ((k + 2 + r) * r) : ℕ) : ℝ) * Real.log 3 :=
          mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
        have hcast2 : ((2 ^ ((k + 2 + r) * r) : ℕ) : ℝ) = (2 : ℝ) ^ ((k + 2 + r) * r) := by push_cast; rfl
        rw [← hcast2]; linarith
      have hrpow_le : (1 + Real.log (N k : ℝ)) ^ (1 - η) ≤ (2 : ℝ) ^ (-(k + 2 + r : ℝ)) := by
        have h1 : (1 + Real.log (N k : ℝ)) ^ (1 - η) ≤ ((2 : ℝ) ^ ((k + 2 + r) * r)) ^ (1 - η) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlogN (by linarith)
        have h2 : ((2 : ℝ) ^ ((k + 2 + r) * r)) ^ (1 - η) = (2 : ℝ) ^ ((((k + 2 + r) * r : ℕ) : ℝ) * (1 - η)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [h2] at h1
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmul_le : (r : ℝ) * (1 - η) ≤ -1 := by
          have := mul_le_mul_of_nonneg_left hη_ge (Nat.cast_nonneg r)
          field_simp [hr_ne] at this; linarith
        have h3 : (((k + 2 + r) * r : ℕ) : ℝ) * (1 - η) = ((k + 2 + r : ℕ) : ℝ) * ((r : ℝ) * (1 - η)) := by
          push_cast; ring
        rw [h3]
        have h4 : ((k + 2 + r : ℕ) : ℝ) * ((r : ℝ) * (1 - η)) ≤ ((k + 2 + r : ℕ) : ℝ) * (-1) :=
          mul_le_mul_of_nonneg_left hmul_le (Nat.cast_nonneg _)
        have hcastk : ((k + 2 + r : ℕ) : ℝ) = (k : ℝ) + 2 + (r : ℝ) := by push_cast; rfl
        linarith
      have hdiv_le : (1 + Real.log (N k : ℝ)) ^ (1 - η) / (η - 1) ≤ (r : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2 + r) := by
        have h1 : (1 + Real.log (N k : ℝ)) ^ (1 - η) / (η - 1) ≤ (2 : ℝ) ^ (-(k + 2 + r : ℝ)) / (1 / (r : ℝ)) :=
          div_le_div₀ (by positivity) hrpow_le (by positivity) hη_ge
        have h2 : (2 : ℝ) ^ (-(k + 2 + r : ℝ)) = (2 : ℝ)⁻¹ ^ (k + 2 + r) := by
          rw [show -(k + 2 + r : ℝ) = -((k + 2 + r : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
        rw [h2, one_div, div_inv_eq_mul] at h1
        linarith
      have hr_le_pow : (r : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2 + r) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
        have hr2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        rw [pow_add, inv_pow (2 : ℝ) r]
        have h1 : (r : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr2
        have h2 : (2 : ℝ)⁻¹ ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        calc (r : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 2) * ((2 : ℝ) ^ r)⁻¹)
            = (2 : ℝ)⁻¹ ^ (k + 2) * ((r : ℝ) * ((2 : ℝ) ^ r)⁻¹) := by ring
          _ ≤ (2 : ℝ)⁻¹ ^ (k + 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by linarith
      exact hdiv_le.trans hr_le_pow
    have htri := abs_sub_le ((num k : ℝ) / (2 : ℝ) ^ P k)
      (∑ n ∈ Finset.Icc 1 (N k), (if n ∈ basin then (dirWeight η n)⁻¹ else 0))
      (dirichletMass η basin)
    have htail_abs : |∑ n ∈ Finset.Icc 1 (N k), (if n ∈ basin then (dirWeight η n)⁻¹ else 0) - dirichletMass η basin| ≤
        (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [abs_sub_comm, abs_of_nonneg htail_nn]; exact htail_le
    have hsum : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by rw [pow_succ]; ring
    show |(num k : ℝ) / ((2 ^ (P k) : ℕ) : ℝ) - dirichletMass η basin| ≤ (2 : ℝ)⁻¹ ^ k
    push_cast
    linarith

/-- **Paper 09, Theorem `thm:compute-distance` (Full four-way equivalence):**
For any computable real `η > 1`, computability of `D_η = √(cartierDistSq η)`,
computability of `D_η^2 = cartierDistSq η`, computability of `M_η(B) = dirichletMass η basin`,
and decidability of `B = basin` are all equivalent. -/
theorem computable_distance_equivalences {η : ℝ} (hη : 1 < η) (hηc : IsComputableReal η) :
    (IsComputableReal (Real.sqrt (cartierDistSq η)) ↔ ComputablePred (fun n : ℕ => n ∈ basin)) ∧
    (IsComputableReal (cartierDistSq η) ↔ ComputablePred (fun n : ℕ => n ∈ basin)) ∧
    (IsComputableReal (dirichletMass η basin) ↔ ComputablePred (fun n : ℕ => n ∈ basin)) := by
  have hM_iff := computable_dirichletMass_iff_decidable hη hηc
  have hdist_eq := cartier_dist_sq_eq_inv_tsum hη
  have hM_pos : 0 < dirichletMass η basin := dirichletMass_basin_pos hη
  have hDsq_pos : 0 < cartierDistSq η := by rw [hdist_eq]; exact inv_pos.mpr hM_pos
  have hDsq_iff : IsComputableReal (cartierDistSq η) ↔ IsComputableReal (dirichletMass η basin) := by
    rw [isComputableReal_iff_nonneg hDsq_pos.le, isComputableReal_iff_nonneg hM_pos.le, hdist_eq]
    exact (isComputableNonnegReal_inv_iff hM_pos).symm
  have hD_iff : IsComputableReal (Real.sqrt (cartierDistSq η)) ↔ IsComputableReal (cartierDistSq η) := by
    rw [isComputableReal_iff_nonneg (Real.sqrt_nonneg _), isComputableReal_iff_nonneg hDsq_pos.le]
    exact isComputableNonnegReal_sqrt_iff hDsq_pos
  exact ⟨hD_iff.trans (hDsq_iff.trans hM_iff), hDsq_iff.trans hM_iff, hM_iff⟩

/-- **Paper 09, Theorem `thm:compute-distance` (Parameter invariance):**
Computability of `D_η` at one computable supercritical parameter `η₁ > 1` implies
computability at every computable supercritical parameter `η₂ > 1`. -/
theorem computable_distance_parameter_invariance {η₁ η₂ : ℝ}
    (hη₁ : 1 < η₁) (hη₁c : IsComputableReal η₁)
    (hη₂ : 1 < η₂) (hη₂c : IsComputableReal η₂) :
    IsComputableReal (Real.sqrt (cartierDistSq η₁)) ↔
      IsComputableReal (Real.sqrt (cartierDistSq η₂)) :=
  (computable_distance_equivalences hη₁ hη₁c).1.trans
    (computable_distance_equivalences hη₂ hη₂c).1.symm

end Langlands.Paper09Computability
