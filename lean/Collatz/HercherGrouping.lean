import Mathlib

/-!
# Hercher's grouping argument (Theorem 27) as an abstract amortization lemma

Record `d1d7691c` reports a complete Hercher-style cycle search over
107,663,299,920 nodes, and states its verdict as **conditional on Hercher's
Theorem 27 grouping argument, which is quoted and not re-derived**.  That
conditionality is what this module removes.

Hercher's Theorem 27 (`Theorem_bessereT_Summe` in `vendor/hercher/hercher5.tex`)
states, for the local minima `n_1, ..., n_m` of a Collatz `m`-cycle,

    sum_{i=1}^{m_1} T(n_i) < (97 * m_1 + 73) / 54 * (1 / X_0).

Its proof has two halves.  The number-theoretic half is Corollary 26
(`Korrolar_besserTAbschaetzung`): a case analysis on the run lengths `k_i` and
`l_i` showing that at every index at least one of three consecutive blocks is
"complete".  The other half is a greedy amortization over those blocks, and
contains no number theory at all -- only the block property, a trivial one-term
bound, and a two-term bound.

**This module formalizes the second half and nothing else.**  Corollary 26 is a
hypothesis here, not a theorem: `GroupsAt` is exactly its conclusion, taken as
given.  Nothing below bears on the Collatz conjecture, on cycle exclusion, or on
whether Corollary 26 is true.

The argument is organized as a left-to-right greedy recursion rather than
Hercher's right-hand case split.  The two are the same amortization -- charge
`c` per summand, pay the slack once -- and they reach the same constant, which
`hercher_theorem27` checks by instantiating the abstract bound at Hercher's
exact rationals.
-/

namespace Collatz.HercherGrouping

open Finset

/-- Corollary 26's conclusion at index `i`: one of the next one, two, or three
terms forms a *complete* block, meaning its sum is under `c` per summand.

This is a hypothesis of every theorem below, never a conclusion.  In Hercher's
setting `T i` is `T(n_{i+1})` for the `i`-th local minimum and `c = 97/(54 X_0)`;
establishing it is the whole content of his Corollary 26 and is not done here. -/
def GroupsAt (T : ℕ → ℝ) (c : ℝ) (i : ℕ) : Prop :=
  T i < c ∨ T i + T (i + 1) < 2 * c ∨ T i + T (i + 1) + T (i + 2) < 3 * c

/-- Peel the first summand off a shifted range sum. -/
private lemma sum_range_peel (T : ℕ → ℝ) (start m : ℕ) :
    ∑ i ∈ range (m + 1), T (start + i)
      = T start + ∑ i ∈ range m, T (start + 1 + i) := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
        show start + (n + 1) = start + 1 + n by omega]
      ring

/-- **The amortization lemma.**  If every index starts a complete block of one,
two, or three terms (`hgroup`), and single terms are bounded by `t` and adjacent
pairs by `p`, then any `m` consecutive terms sum to less than `c * m + E`, where
`E` is any slack large enough to absorb a short tail.

The three hypotheses `hE`, `hEt`, `hEp` are exactly the three cases of Hercher's
own proof: the last block is complete, or one term hangs off it, or two do. -/
theorem sum_lt_of_groupsAt
    {T : ℕ → ℝ} {c t p E : ℝ}
    (hgroup : ∀ i, GroupsAt T c i)
    (hone : ∀ i, T i < t)
    (htwo : ∀ i, T i + T (i + 1) < p)
    (hE : 0 < E) (hEt : t ≤ c + E) (hEp : p ≤ 2 * c + E) :
    ∀ m start : ℕ, ∑ i ∈ range m, T (start + i) < c * m + E := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro start
    match m with
    | 0 => simpa using hE
    | 1 =>
        have h := hone start
        have : ∑ i ∈ range 1, T (start + i) = T start := by simp
        rw [this]
        have : t ≤ c * (1 : ℕ) + E := by push_cast; linarith
        linarith
    | 2 =>
        have h := htwo start
        have hsum : ∑ i ∈ range 2, T (start + i) = T start + T (start + 1) := by
          simp [Finset.sum_range_succ]
        rw [hsum]
        have : p ≤ c * (2 : ℕ) + E := by push_cast; linarith
        linarith
    | (n + 3) =>
        -- Peel a complete block of one, two, or three terms off the front and
        -- apply the induction hypothesis to the rest.
        rcases hgroup start with h1 | h2 | h3
        · have hrec := ih (n + 2) (by omega) (start + 1)
          rw [show n + 3 = (n + 2) + 1 by omega, sum_range_peel]
          have : c * ((n + 2 : ℕ) : ℝ) + c = c * ((n + 3 : ℕ) : ℝ) := by
            push_cast; ring
          linarith
        · have hrec := ih (n + 1) (by omega) (start + 2)
          rw [show n + 3 = (n + 2) + 1 by omega, sum_range_peel,
            show n + 2 = (n + 1) + 1 by omega, sum_range_peel]
          have hshift : ∀ i, start + 1 + 1 + i = start + 2 + i := by omega
          simp only [hshift]
          have : c * ((n + 1 : ℕ) : ℝ) + 2 * c = c * ((n + 3 : ℕ) : ℝ) := by
            push_cast; ring
          have hpair : T start + T (start + 1) < 2 * c := h2
          linarith
        · have hrec := ih n (by omega) (start + 3)
          rw [show n + 3 = (n + 2) + 1 by omega, sum_range_peel,
            show n + 2 = (n + 1) + 1 by omega, sum_range_peel,
            show n + 1 = n + 1 by omega, sum_range_peel]
          have hshift : ∀ i, start + 1 + 1 + 1 + i = start + 3 + i := by omega
          simp only [hshift]
          have : c * ((n : ℕ) : ℝ) + 3 * c = c * ((n + 3 : ℕ) : ℝ) := by
            push_cast; ring
          have htriple : T start + T (start + 1) + T (start + 1 + 1) < 3 * c := by
            rw [show start + 1 + 1 = start + 2 by omega]; exact h3
          linarith

/-- **Hercher's Theorem 27**, from Corollary 26 taken as a hypothesis.

`T` is the sequence `i ↦ T(n_{i+1})` of his local-minimum terms and `X₀` is the
verified height.  The three input bounds are, in his numbering: Corollary 26
(`hgroup`), Remark 24's trivial bound `T(n_i) < 3 / X₀` (`hone`), and Lemma 25
at `m₁ = 2`, namely `T(n_i) + T(n_{i+1}) < 89 / (18 X₀)` (`htwo`).

The conclusion is his displayed inequality verbatim. -/
theorem hercher_theorem27
    {T : ℕ → ℝ} {X₀ : ℝ} (hX : 0 < X₀)
    (hgroup : ∀ i, GroupsAt T (97 / 54 * (1 / X₀)) i)
    (hone : ∀ i, T i < 3 * (1 / X₀))
    (htwo : ∀ i, T i + T (i + 1) < 89 / 18 * (1 / X₀)) :
    ∀ m₁ start : ℕ,
      ∑ i ∈ range m₁, T (start + i) < (97 * m₁ + 73) / 54 * (1 / X₀) := by
  have hinv : 0 < 1 / X₀ := by positivity
  intro m₁ start
  have key :=
    sum_lt_of_groupsAt (T := T) (c := 97 / 54 * (1 / X₀)) (t := 3 * (1 / X₀))
      (p := 89 / 18 * (1 / X₀)) (E := 73 / 54 * (1 / X₀))
      hgroup hone htwo (by linarith) (by linarith) (by linarith) m₁ start
  have : 97 / 54 * (1 / X₀) * (m₁ : ℝ) + 73 / 54 * (1 / X₀)
      = (97 * m₁ + 73) / 54 * (1 / X₀) := by ring
  linarith

end Collatz.HercherGrouping
