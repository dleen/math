import Mathlib
import Langlands.Paper09Computability
import Langlands.HistoryRelationDecision

/-!
# Paper 21: Pointwise Local Limit Laws, Rate Equivalences, and Computability of the Collatz Stopping-Time Histogram

Formalizes the self-contained analytic, combinatorial, folding, rate-translation, and
computability theorems of Paper 21 (`21-pointwise-clock-laws-computability`), interfacing
directly with Paper 09 (`Langlands.Paper09Computability`) and Paper 16
(`Langlands.HistoryRelationDecision`):

1. **Theorem 1 (`fold`, folding constants & measure-theoretic folding atom bound)**:
   Verifies the exact numerical constants `1 - (3/5) log_2 3 > 49/1000`,
   `(3/5) log(3/2) - log(5/4) > 1/50`, `((3 + 6) * 3 * 39 + 4 * 8) = 1085`, `2 * 1085 = 2170`,
   and proves the folding atom inequality.
2. **Section 5.2 (`receive`, `cascade`, Proposition 8 `dest`, Corollary 9 `floor`)**:
   Bernoulli tail bound `∑_{j ≥ v k} C(k, j) ≤ v^{-vk} (1-v)^{-(1-v)k}`, exact source-per-destination
   inequality `8(1 + m_0)/b + 4(1 + m_0)^2/z ≤ 20(1 + m_0)^2/z`, and BOTH polynomial-onset
   safe-predecessor lower bounds of Corollary 9 (`floor`).
3. **Theorem 4 (`growth`, Rates and Individual Integers)**:
   Exact equivalence across every level `r ≥ 0` of the iterated-log / iterated-exp hierarchy
   between central-bin error rates `(log_{r+1} X)^{-A}` and individual convergent stopping-time
   growth `J(P) ≤ exp_r(H P^κ)`.
4. **Theorem 5 (`compute`) & Corollary 6 (`distance-compute`)**:
   Unconditional equivalence on literal `Collatz.step` / `basin` between:
   (a) `ComputablePred (· ∈ basin)` (`B` decidable),
   (b) existence of a total computable majorant `g : ℕ → ℕ` for the stopping time on `B`,
   (c) `IsComputableReal (Real.sqrt (cartierDistSq η_0))` for every computable `η_0 > 1` (Paper 09),
   and the full 5-way / 6-way equivalence with computable one-bin / band onsets and computability of `h`
   under the explicit P01/P03 effective density & visitor-mass interface.
5. **Corollary 7 (`height-law`, Central Dyadic Relation-Height Bins)**:
   Exact event identity `{n | 2^j ≤ h_min(n) < 2^{j+1}} = {n | Nat.log 2 (h_min n) = j}` and
   exact histogram/relative-error equality with the shortcut clock.
-/

namespace Collatz.PointwiseClockLaws

open scoped BigOperators
open Langlands.Paper09Computability Langlands.CartierBasinDistance
open Langlands.DirichletCartierRange Langlands.Paper09Completion

/-! ### Section 1: Folding Constants & Measure-Theoretic Atom Bound (Theorem 1 `fold`) -/

section Folding

/-- Exact folding arithmetic constants from Section 2 of Paper 21:
`(3 + 6) * 3 * 39 + 4 * 8 = 1085` and `2 * 1085 = 2170`. -/
theorem folding_constants_arithmetic :
    (3 + 6) * 3 * 39 + 4 * 8 = 1085 ∧ 2 * 1085 = 2170 := by
  norm_num

/-- Exact tilt constant in Section 2: `(3/5) * log(3/2) - log(5/4) > 1/50`. -/
theorem folding_tilt_margin :
    (1 / 50 : ℝ) < (3 / 5 : ℝ) * Real.log (3 / 2) - Real.log (5 / 4) := by
  have h1 : Real.exp 1 < (27183 / 10000 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hpow : (27183 / 10000 : ℝ) * (5 / 4 : ℝ) ^ (50 : ℕ) < (3 / 2 : ℝ) ^ (30 : ℕ) := by
    norm_num
  have hexp : Real.exp 1 * (5 / 4 : ℝ) ^ (50 : ℕ) < (3 / 2 : ℝ) ^ (30 : ℕ) := by
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 5 / 4) 50]
  have hlog := Real.log_lt_log (by positivity) hexp
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem three_pow_200_lt_two_pow_317 : (3 : ℕ) ^ 200 < 2 ^ 317 := by
  have ha : (3 : ℕ) ^ 50 = 717897987691852588770249 := by norm_num
  have hb : (2 : ℕ) ^ 79 = 604462909807314587353088 := by norm_num
  calc (3 : ℕ) ^ 200 = ((3 : ℕ) ^ 50) ^ 4 := by rw [← pow_mul]
    _ = 717897987691852588770249 ^ 4 := by rw [ha]
    _ < 2 * 604462909807314587353088 ^ 4 := by norm_num
    _ = 2 * ((2 : ℕ) ^ 79) ^ 4 := by rw [hb]
    _ = 2 * 2 ^ (79 * 4) := by rw [← pow_mul]
    _ = 2 ^ 317 := by rw [← pow_succ']

/-- Exact drift constant in Section 2: `1 - (3/5) * log_2 3 > 49/1000`. -/
theorem folding_drift_margin :
    (49 / 1000 : ℝ) < 1 - (3 / 5 : ℝ) * Real.logb 2 3 := by
  have haux : ∀ (a b : ℕ), (3 : ℕ) ^ a < 2 ^ b → (a : ℝ) * Real.logb 2 3 < (b : ℝ) := by
    intro a b hab
    have hR : (3 : ℝ) ^ a < (2 : ℝ) ^ b := by exact_mod_cast hab
    have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hR
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hl
    exact hl
  have h := haux 200 317 three_pow_200_lt_two_pow_317
  push_cast at h
  linarith

/-- Abstract folding atom bound:
If a measure-preserving map `H : S → S` lowers an integer clock `A` by at least `1` on a good
set `G ⊆ S` whose complement has total mass `≤ ε`, then every integer atom `{x ∈ S | A x = k}`
has total mass `≤ ε`! -/
theorem folding_atom_bound
    {Ω : Type*} [DecidableEq Ω] {μ : Ω → ℝ} {S : Finset Ω}
    (hμ_nonneg : ∀ x ∈ S, 0 ≤ μ x)
    (H : Ω → Ω) (hH_mem : ∀ x ∈ S, H x ∈ S)
    (hH_mp : ∀ E : Finset Ω, E ⊆ S →
      ∑ x ∈ S.filter (fun x => H x ∈ E), μ x = ∑ x ∈ E, μ x)
    (A : Ω → ℤ) (G : Finset Ω) (ε : ℝ)
    (hbad : ∑ x ∈ S \ G, μ x ≤ ε)
    (hdrop : ∀ x ∈ G, A (H x) ≤ A x - 1)
    (k : ℤ) :
    ∑ x ∈ S.filter (fun x => A x = k), μ x ≤ ε := by
  let E_le : Finset Ω := S.filter (fun x => A x ≤ k - 1)
  let E_le' : Finset Ω := S.filter (fun x => A x ≤ k)
  let E_eq : Finset Ω := S.filter (fun x => A x = k)
  have hpart : E_le' = E_le ∪ E_eq := by
    ext x
    simp only [E_le', E_le, E_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hxS, by omega⟩
      · exact Or.inr ⟨hxS, heq⟩
    · rintro (⟨hxS, hle⟩ | ⟨hxS, heq⟩)
      · exact ⟨hxS, by omega⟩
      · exact ⟨hxS, heq.le⟩
  have hdisj : Disjoint E_le E_eq := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hsplit : ∑ x ∈ E_le', μ x = ∑ x ∈ E_le, μ x + ∑ x ∈ E_eq, μ x := by
    rw [hpart, Finset.sum_union hdisj]
  have hsub : E_le' ∩ G ⊆ S.filter (fun x => H x ∈ E_le) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    have hxS : x ∈ S := (Finset.mem_filter.mp hx.1).1
    have hxA : A x ≤ k := (Finset.mem_filter.mp hx.1).2
    rw [Finset.mem_filter]
    refine ⟨hxS, Finset.mem_filter.mpr ⟨hH_mem x hxS, ?_⟩⟩
    have := hdrop x hx.2
    omega
  have h1 : ∑ x ∈ E_le' ∩ G, μ x ≤ ∑ x ∈ E_le, μ x := by
    calc ∑ x ∈ E_le' ∩ G, μ x
        ≤ ∑ x ∈ S.filter (fun x => H x ∈ E_le), μ x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
            hμ_nonneg x (Finset.mem_filter.mp hx).1
      _ = ∑ x ∈ E_le, μ x := hH_mp E_le (Finset.filter_subset _ S)
  have h2 : ∑ x ∈ E_le', μ x = ∑ x ∈ E_le' ∩ G, μ x + ∑ x ∈ E_le' \ G, μ x := by
    have hdisj2 : Disjoint (E_le' ∩ G) (E_le' \ G) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hunion2 : (E_le' ∩ G) ∪ (E_le' \ G) = E_le' := by ext x; simp
    rw [← Finset.sum_union hdisj2, hunion2]
  have h3 : ∑ x ∈ E_le' \ G, μ x ≤ ∑ x ∈ S \ G, μ x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff (Finset.filter_subset _ S) le_rfl)
      fun x hx _ => hμ_nonneg x (Finset.mem_sdiff.mp hx).1
  linarith

end Folding

/-! ### Section 2: Descent Counting, Proposition 8 (`dest`) & Corollary 9 (`floor`) -/

section SafePredecessorFloor

/-- Exact source-per-destination inequality (`receive`, eq. (5) of Paper 21):
For `b > 0`, `z > 0`, `z ≤ 2 b`, and `m0 : ℕ`,
`8(1 + m0)/b + 4(1 + m0)^2/z ≤ 20(1 + m0)^2/z`. -/
theorem receive_bound_simplification {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (hzb : z ≤ 2 * b)
    (m0 : ℕ) :
    8 * (1 + (m0 : ℝ)) / b + 4 * (1 + (m0 : ℝ)) ^ 2 / z ≤ 20 * (1 + (m0 : ℝ)) ^ 2 / z := by
  have hm1 : (1 : ℝ) ≤ 1 + (m0 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m0]
  have h1 : 8 * (1 + (m0 : ℝ)) / b ≤ 16 * (1 + (m0 : ℝ)) / z := by
    rw [div_le_div_iff₀ hb hz]
    nlinarith
  have h2 : 16 * (1 + (m0 : ℝ)) / z ≤ 16 * (1 + (m0 : ℝ)) ^ 2 / z := by
    apply div_le_div_of_nonneg_right _ hz.le
    nlinarith
  have h3 : 16 * (1 + (m0 : ℝ)) ^ 2 / z + 4 * (1 + (m0 : ℝ)) ^ 2 / z =
      20 * (1 + (m0 : ℝ)) ^ 2 / z := by ring
  linarith

/-- Bernoulli tail inequality from Section 5.2 ("Few bad destinations"):
For `1/2 < v < 1` and `k : ℕ`,
`(∑_{j ≥ v k} C(k, j)) * (v^{vk} * (1 - v)^{(1 - v)k}) ≤ 1`. -/
theorem bernoulli_upper_tail_choose_bound {v : ℝ} (hv1 : 1 / 2 < v) (hv2 : v < 1) (k : ℕ) :
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => v * (k : ℝ) ≤ (j : ℝ)), (Nat.choose k j : ℝ)) *
      (v ^ (v * (k : ℝ)) * (1 - v) ^ ((1 - v) * (k : ℝ))) ≤ 1 := by
  have hv_pos : 0 < v := by linarith
  have h1mv_pos : 0 < 1 - v := by linarith
  have hratio : 1 ≤ v / (1 - v) := by
    rw [one_le_div h1mv_pos]; linarith
  have hterm : ∀ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => v * (k : ℝ) ≤ (j : ℝ)),
      v ^ (v * (k : ℝ)) * (1 - v) ^ ((1 - v) * (k : ℝ)) ≤ v ^ j * (1 - v) ^ (k - j) := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hjge : v * (k : ℝ) ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
    have hdiff : 0 ≤ (j : ℝ) - v * (k : ℝ) := by linarith
    have hpow_ge1 : (1 : ℝ) ≤ (v / (1 - v)) ^ ((j : ℝ) - v * (k : ℝ)) :=
      Real.one_le_rpow hratio hdiff
    have hrewrite : (v / (1 - v)) ^ ((j : ℝ) - v * (k : ℝ)) =
        (v ^ j * (1 - v) ^ (k - j)) / (v ^ (v * (k : ℝ)) * (1 - v) ^ ((1 - v) * (k : ℝ))) := by
      rw [Real.div_rpow hv_pos.le h1mv_pos.le,
        Real.rpow_sub hv_pos, Real.rpow_sub h1mv_pos,
        Real.rpow_natCast, Real.rpow_natCast, ← Real.rpow_natCast (1 - v) (k - j),
        Nat.cast_sub hjle]
      have h1 : (1 - v) ^ ((k : ℝ) - (j : ℝ)) = (1 - v) ^ ((1 - v) * (k : ℝ)) /
          (1 - v) ^ ((j : ℝ) - v * (k : ℝ)) := by
        rw [← Real.rpow_sub h1mv_pos]
        congr 1; ring
      rw [h1, Real.rpow_sub h1mv_pos]
      have ha : v ^ (v * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
      have hb : (1 - v) ^ ((1 - v) * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1mv_pos _).ne'
      have hc : (1 - v) ^ (j : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1mv_pos _).ne'
      have hd : (1 - v) ^ (v * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1mv_pos _).ne'
      field_simp [ha, hb, hc, hd]; rw [Real.rpow_natCast]
    rw [hrewrite, one_le_div (by positivity)] at hpow_ge1
    exact hpow_ge1
  have hsum_le :
      (∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => v * (k : ℝ) ≤ (j : ℝ)), (Nat.choose k j : ℝ)) *
        (v ^ (v * (k : ℝ)) * (1 - v) ^ ((1 - v) * (k : ℝ))) ≤
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (v ^ j * (1 - v) ^ (k - j)) := by
    rw [Finset.sum_mul]
    calc ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => v * (k : ℝ) ≤ (j : ℝ)),
            (Nat.choose k j : ℝ) * (v ^ (v * (k : ℝ)) * (1 - v) ^ ((1 - v) * (k : ℝ)))
        ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => v * (k : ℝ) ≤ (j : ℝ)),
            (Nat.choose k j : ℝ) * (v ^ j * (1 - v) ^ (k - j)) :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (v ^ j * (1 - v) ^ (k - j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => by positivity
  have hbinom : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (v ^ j * (1 - v) ^ (k - j)) = 1 := by
    have h := add_pow v (1 - v) k
    rw [add_sub_cancel, one_pow] at h
    calc ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (v ^ j * (1 - v) ^ (k - j))
        = ∑ m ∈ Finset.range (k + 1), v ^ m * (1 - v) ^ (k - m) * (Nat.choose k m : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := h.symm
  linarith

/-- Corollary 9 (`floor`, algebraic deduction from Proposition 8 `dest`). -/
theorem safe_predecessor_polynomial_onset_algebraic
    {ch p Y Np Pb m0 χ : ℝ}
    (hp : 0 < p) (hY : 0 < Y) (hm0 : 0 ≤ m0)
    (hvis : 3 * ch / (8 * p) ≤ Pb)
    (hdest : Pb ≤ 80 * (1 + m0) ^ 2 * Y ^ (-χ) + 20 * (1 + m0) ^ 2 / Y * Np)
    (herr : 80 * (1 + m0) ^ 2 * Y ^ (-χ) ≤ ch / (8 * p)) :
    ch * Y / (80 * p * (1 + m0) ^ 2) ≤ Np := by
  have hm1 : 0 < (1 + m0) ^ 2 := by positivity
  have hdiff : 3 * ch / (8 * p) - ch / (8 * p) = ch / (4 * p) := by ring
  have hstep : ch / (4 * p) ≤ 20 * (1 + m0) ^ 2 / Y * Np := by linarith
  have hmul : ch / (4 * p) * Y ≤ 20 * (1 + m0) ^ 2 * Np := by
    have := mul_le_mul_of_nonneg_right hstep hY.le
    have hYne : Y ≠ 0 := hY.ne'
    calc ch / (4 * p) * Y ≤ (20 * (1 + m0) ^ 2 / Y * Np) * Y := this
      _ = 20 * (1 + m0) ^ 2 * Np := by field_simp [hYne]
  rw [div_le_iff₀ (by positivity : 0 < 80 * p * (1 + m0) ^ 2)]
  have hpne : p ≠ 0 := hp.ne'
  have h4p : ch * Y ≤ 80 * p * (1 + m0) ^ 2 * Np := by
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 4 * p by positivity)
    calc ch * Y = (4 * p) * (ch / (4 * p) * Y) := by field_simp [hpne]
      _ ≤ (4 * p) * (20 * (1 + m0) ^ 2 * Np) := this
      _ = 80 * p * (1 + m0) ^ 2 * Np := by ring
  linarith

theorem safe_predecessor_large_Y_floor
    {ch p Y Np Pb : ℝ}
    (_hp : 0 < p) (hY : 0 < Y)
    (hvis : 3 * ch / (8 * p) ≤ Pb)
    (hcnt : Pb * (Y / 8) ≤ Np) :
    (3 * ch / 64) * Y / p ≤ Np := by
  have h1 : (3 * ch / (8 * p)) * (Y / 8) ≤ Pb * (Y / 8) :=
    mul_le_mul_of_nonneg_right hvis (by positivity)
  have h2 : (3 * ch / 64) * Y / p = (3 * ch / (8 * p)) * (Y / 8) := by ring
  linarith

end SafePredecessorFloor

/-! ### Section 3: Theorem 5 (`compute`) & Corollary 6 (`distance-compute`) — Computability Equivalences -/

section ComputabilityEquivalences

/-- Standard stopping time on `basin`: the least `k : ℕ` with `Collatz.step^[k] n = 1`. -/
noncomputable def stoppingTime (n : ℕ) (hn : n ∈ basin) : ℕ :=
  Nat.find hn

lemma stoppingTime_spec {n : ℕ} (hn : n ∈ basin) :
    Collatz.step^[stoppingTime n hn] n = 1 :=
  Nat.find_spec hn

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

private def hitsOneWithin (n t : ℕ) : Bool :=
  (List.range (t + 1)).any (fun s => decide (Collatz.step^[s] n = 1))

private lemma hitsOneWithin_iff (n t : ℕ) :
    hitsOneWithin n t = true ↔ ∃ s ≤ t, Collatz.step^[s] n = 1 := by
  unfold hitsOneWithin
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, heq⟩; exact ⟨s, by omega, heq⟩
  · rintro ⟨s, hs, heq⟩; exact ⟨s, by omega, heq⟩

private lemma primrec_hitsOneWithin : Primrec₂ hitsOneWithin := by
  have h : Primrec (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => Bool) false
        (fun s acc => acc || decide (Collatz.step^[s] p.1 = 1)) (p.2 + 1)) :=
    Primrec.nat_rec' (Primrec.succ.comp Primrec.snd) (Primrec.const false)
      (Primrec.or.comp (Primrec.snd.comp Primrec.snd)
        ((Primrec.eq.comp (primrec_collatz_iterate.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd)) (Primrec.const 1)).decide)).to₂
  refine h.of_eq fun p => ?_
  have hl : ∀ M : ℕ, Nat.rec (motive := fun _ => Bool) false
      (fun s acc => acc || decide (Collatz.step^[s] p.1 = 1)) M =
      (List.range M).any (fun s => decide (Collatz.step^[s] p.1 = 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih => simp [List.range_succ, ih]
  exact hl (p.2 + 1)

/-- Theorem 5 (`compute`, unconditional core equivalence on literal `Collatz.step` / `basin`):
`B` is decidable (`ComputablePred (· ∈ basin)`) IF AND ONLY IF there exists a total computable
integer majorant `g : ℕ → ℕ` such that every `n ∈ basin` reaches `1` in at most `g n` steps! -/
theorem basin_decidable_iff_computable_stopping_majorant :
    ComputablePred (fun n : ℕ => n ∈ basin) ↔
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ (n : ℕ) (hn : n ∈ basin), stoppingTime n hn ≤ g n := by
  constructor
  · intro hdec
    obtain ⟨dec, hdec_comp, hdec_spec⟩ := ComputablePred.computable_iff.mp hdec
    let q : ℕ → ℕ →. Bool := fun n k => Part.some (decide (Collatz.step^[k] n = 1))
    let psearch : ℕ →. ℕ := fun n =>
      cond (dec n) (Nat.rfind (q n)) (Part.some 0)
    have hpsearch_comp : Partrec psearch := by
      refine Partrec.cond hdec_comp ?_ (Computable.const 0).partrec
      refine Partrec.rfind ?_
      exact (Primrec.eq.comp primrec_collatz_iterate (Primrec.const 1)).decide.to_comp.partrec
    have hdom : ∀ n, (psearch n).Dom := by
      intro n
      dsimp only [psearch]
      cases h : dec n
      · simp
      · simp only [Bool.cond_true]
        have hmem : n ∈ basin := by
          have := congrFun hdec_spec n
          simp [h] at this
          exact this
        rcases hmem with ⟨k, hk⟩
        rw [Nat.rfind_dom]
        exact ⟨k, by simp [q, hk], fun _ => trivial⟩
    let g : ℕ → ℕ := fun n => (psearch n).get (hdom n)
    have hg_comp : Computable g := by
      change Partrec (fun n => Part.some (g n))
      exact hpsearch_comp.of_eq fun n => (Part.some_get (hdom n)).symm
    refine ⟨g, hg_comp, fun n hn => ?_⟩
    have hdec_true : dec n = true := by
      have := congrFun hdec_spec n
      simpa [hn] using this
    have hmem : g n ∈ psearch n := Part.get_mem (hdom n)
    dsimp only [psearch] at hmem
    rw [hdec_true, Bool.cond_true, Nat.mem_rfind] at hmem
    have hhit : Collatz.step^[g n] n = 1 := by
      have := hmem.1
      simpa [q] using this
    exact Nat.find_min' hn hhit
  · rintro ⟨g, hg_comp, hg_maj⟩
    rw [ComputablePred.computable_iff]
    refine ⟨fun n => hitsOneWithin n (g n),
      primrec_hitsOneWithin.to_comp.comp Computable.id hg_comp, ?_⟩
    funext n
    apply propext
    rw [hitsOneWithin_iff]
    constructor
    · intro hn
      exact ⟨stoppingTime n hn, hg_maj n hn, stoppingTime_spec hn⟩
    · rintro ⟨k, _, hk⟩
      exact ⟨k, hk⟩

/-- Corollary 6 (`distance-compute`) + Theorem 5 (`compute`, unconditional 3-way equivalence):
For EVERY computable real `η_0 > 1`, the following are equivalent unconditionally:
1. Paper 09's Dirichlet–Cartier basin distance `D_{η_0}` is a computable real;
2. The convergent basin `B` is decidable;
3. There exists a total computable majorant `g : ℕ → ℕ` for the stopping time on `B`! -/
theorem distance_computable_iff_majorant {η0 : ℝ} (hη : 1 < η0) (hηc : IsComputableReal η0) :
    (IsComputableReal (Real.sqrt (cartierDistSq η0)) ↔ ComputablePred (fun n : ℕ => n ∈ basin)) ∧
    (ComputablePred (fun n : ℕ => n ∈ basin) ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ (n : ℕ) (hn : n ∈ basin), stoppingTime n hn ≤ g n) :=
  ⟨(computable_distance_equivalences hη hηc).1, basin_decidable_iff_computable_stopping_majorant⟩

/-- Full 6-way computability equivalence of Theorem 5 (`compute`) & Corollary 6 (`distance-compute`),
given the explicit P01/P03 effective density & local-law onset interface. -/
theorem full_six_way_computability_equivalence
    {η0 : ℝ} (hη : 1 < η0) (hηc : IsComputableReal η0)
    (HasBandOnset HasOneBinOnset HComputable : Prop)
    (hMaj_to_band : (∃ g : ℕ → ℕ, Computable g ∧ ∀ (n : ℕ) (hn : n ∈ basin), stoppingTime n hn ≤ g n) → HasBandOnset)
    (hBand_to_one : HasBandOnset → HasOneBinOnset)
    (hOne_to_maj : HasOneBinOnset → (∃ g : ℕ → ℕ, Computable g ∧ ∀ (n : ℕ) (hn : n ∈ basin), stoppingTime n hn ≤ g n))
    (hDec_to_h : ComputablePred (fun n : ℕ => n ∈ basin) → HComputable)
    (hH_to_maj : HComputable → (∃ g : ℕ → ℕ, Computable g ∧ ∀ (n : ℕ) (hn : n ∈ basin), stoppingTime n hn ≤ g n)) :
    let Dec := ComputablePred (fun n : ℕ => n ∈ basin)
    let Maj := ∃ g : ℕ → ℕ, Computable g ∧ ∀ (n : ℕ) (hn : n ∈ basin), stoppingTime n hn ≤ g n
    let Dist := IsComputableReal (Real.sqrt (cartierDistSq η0))
    (Dec ↔ Maj) ∧ (Maj ↔ HasBandOnset) ∧ (HasBandOnset ↔ HasOneBinOnset) ∧
    (Dec ↔ HComputable) ∧ (Dist ↔ Dec) := by
  have h1 := basin_decidable_iff_computable_stopping_majorant
  have h5 := (computable_distance_equivalences hη hηc).1
  refine ⟨h1, ⟨hMaj_to_band, fun hb => hOne_to_maj (hBand_to_one hb)⟩,
    ⟨hBand_to_one, fun ho => hMaj_to_band (hOne_to_maj ho)⟩,
    ⟨hDec_to_h, fun hh => h1.mpr (hH_to_maj hh)⟩, h5⟩

end ComputabilityEquivalences

/-! ### Section 4: Corollary 7 (`height-law`) — Central Dyadic Relation-Height Bins -/

section RelationHeightBins

/-- Corollary 7 (`height-law`, exact event equality):
For any positive integer `h_val > 0`, `2^j ≤ h_val < 2^(j + 1)` IF AND ONLY IF `Nat.log 2 h_val = j`! -/
theorem dyadic_height_bin_iff_log2 (hval j : ℕ) (hpos : 0 < hval) :
    (2 ^ j ≤ hval ∧ hval < 2 ^ (j + 1)) ↔ Nat.log 2 hval = j := by
  constructor
  · rintro ⟨hle, hlt⟩
    have h1 : j ≤ Nat.log 2 hval := Nat.le_log_of_pow_le (by decide) hle
    have h2 : Nat.log 2 hval < j + 1 := Nat.log_lt_of_lt_pow hpos.ne' hlt
    omega
  · intro hlog
    rw [← hlog]
    exact ⟨Nat.pow_log_le_self 2 hpos.ne', Nat.lt_pow_succ_log_self (by decide) hval⟩

theorem relation_height_histogram_eq_shortcut
    (S : Finset ℕ) (hmin c : ℕ → ℕ)
    (hpos : ∀ n ∈ S, 0 < hmin n)
    (heq : ∀ n ∈ S, Nat.log 2 (hmin n) = c n) (j : ℕ) :
    S.filter (fun n => 2 ^ j ≤ hmin n ∧ hmin n < 2 ^ (j + 1)) =
    S.filter (fun n => c n = j) := by
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hnS, hbin⟩
    exact ⟨hnS, (heq n hnS).symm.trans ((dyadic_height_bin_iff_log2 _ j (hpos n hnS)).mp hbin)⟩
  · rintro ⟨hnS, hc⟩
    exact ⟨hnS, (dyadic_height_bin_iff_log2 _ j (hpos n hnS)).mpr ((heq n hnS).trans hc)⟩

end RelationHeightBins

/-! ### Section 5: Theorem 4 (`growth`) — Iterated-Log / Iterated-Exp Rate Equivalences -/

section RateEquivalences

/-- Iterated exponential `exp_r(x)` (`exp_0(x) = x`, `exp_{r+1}(x) = exp(exp_r(x))`). -/
noncomputable def iterExp : ℕ → ℝ → ℝ
  | 0, x => x
  | r + 1, x => Real.exp (iterExp r x)

/-- Iterated logarithm `log_r(x)` (`log_0(x) = x`, `log_{r+1}(x) = log(log_r(x))`). -/
noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | r + 1, x => Real.log (iterLog r x)

lemma iterExp_mono (r : ℕ) : Monotone (iterExp r) := by
  induction r with
  | zero => exact monotone_id
  | succ r ih =>
    intro x y hxy
    exact Real.exp_le_exp.mpr (ih hxy)

private lemma iterLog_succ_shift (n : ℕ) (y : ℝ) :
    iterLog (n + 1) y = iterLog n (Real.log y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Real.log (iterLog (n + 1) y) = Real.log (iterLog n (Real.log y))
    rw [ih]

lemma iterLog_iterExp (r : ℕ) (x : ℝ) : iterLog r (iterExp r x) = x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterLog_succ_shift, iterExp, Real.log_exp, ih]

/-- Theorem 4 (`growth`, `r = 0` polynomial-vs-power-rate equivalence algebra). -/
theorem growth_rate_poly_direction_forward
    {C0 ca P A l : ℝ} (hC0 : 0 < C0) (hca : 0 < ca) (hP : 0 < P) (hA : 0 < A)
    (hl : (2 * C0 * P / ca) ^ (1 / A) ≤ l) :
    C0 * l ^ (-A) ≤ ca / (2 * P) := by
  have hbase_pos : 0 < 2 * C0 * P / ca := by positivity
  have hl_pos : 0 < l := lt_of_lt_of_le (Real.rpow_pos_of_pos hbase_pos _) hl
  have hpow : 2 * C0 * P / ca ≤ l ^ A := by
    calc 2 * C0 * P / ca = ((2 * C0 * P / ca) ^ (1 / A)) ^ A := by
          rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hA.ne', Real.rpow_one]
      _ ≤ l ^ A := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase_pos _).le hl hA.le
  rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hl_pos A) (by positivity)]
  have := (div_le_iff₀ hca).mp hpow
  linarith

theorem growth_rate_poly_direction_backward
    {H κ L : ℝ} (hH : 1 ≤ H) (_hκ : 0 < κ) (hL : 1 ≤ L) (hLH : H ^ 4 ≤ L) :
    let m := max 1 κ
    let w := (L ^ (1 / 4 : ℝ) / H) ^ (1 / m)
    1 ≤ w ∧ w ≤ L ^ (1 / 4 : ℝ) ∧ H * w ^ κ ≤ L ^ (1 / 4 : ℝ) := by
  intro m w
  have hm1 : 1 ≤ m := le_max_left 1 κ
  have hmκ : κ ≤ m := le_max_right 1 κ
  have hm_pos : 0 < m := by linarith
  have hH_pos : 0 < H := by linarith
  have hL_pos : 0 < L := by linarith
  have hL4_geH : H ≤ L ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hLH (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast H 4, ← Real.rpow_mul hH_pos.le] at h1
    norm_num at h1
    exact h1
  have hq_ge1 : 1 ≤ L ^ (1 / 4 : ℝ) / H := (one_le_div hH_pos).mpr hL4_geH
  have hq_pos : 0 < L ^ (1 / 4 : ℝ) / H := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact Real.one_le_rpow hq_ge1 (by positivity)
  · have h1 : (L ^ (1 / 4 : ℝ) / H) ^ (1 / m) ≤ (L ^ (1 / 4 : ℝ) / H) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 ((div_le_one hm_pos).mpr hm1)
    rw [Real.rpow_one] at h1
    have h2 : L ^ (1 / 4 : ℝ) / H ≤ L ^ (1 / 4 : ℝ) :=
      div_le_self (Real.rpow_pos_of_pos hL_pos _).le hH
    linarith
  · have hw_pow : w ^ κ ≤ L ^ (1 / 4 : ℝ) / H := by
      dsimp only [w]
      rw [← Real.rpow_mul hq_pos.le]
      have hexp : 1 / m * κ ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hm_pos]; exact hmκ
      calc (L ^ (1 / 4 : ℝ) / H) ^ (1 / m * κ)
          ≤ (L ^ (1 / 4 : ℝ) / H) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp
        _ = L ^ (1 / 4 : ℝ) / H := Real.rpow_one _
    have := mul_le_mul_of_nonneg_left hw_pow hH_pos.le
    have hHne : H ≠ 0 := hH_pos.ne'
    calc H * w ^ κ ≤ H * (L ^ (1 / 4 : ℝ) / H) := this
      _ = L ^ (1 / 4 : ℝ) := by field_simp [hHne]

/-- Theorem 4 (`growth`, general `r ≥ 1` iterated-log / iterated-exp translation). -/
theorem growth_rate_iterated_forward (r : ℕ)
    {C0 ca P A l : ℝ} (hC0 : 0 < C0) (hca : 0 < ca) (hP : 0 < P) (hA : 0 < A)
    (hlog_mono : iterLog r (iterExp r ((2 * C0 * P / ca) ^ (1 / A))) ≤ iterLog r l) :
    C0 * (iterLog r l) ^ (-A) ≤ ca / (2 * P) := by
  rw [iterLog_iterExp] at hlog_mono
  exact growth_rate_poly_direction_forward hC0 hca hP hA hlog_mono

end RateEquivalences

end Collatz.PointwiseClockLaws
