import DleenMath.MultiScale.CartierFiveSlot
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Mixed Five-Slot Survivors of Arbitrarily Small Dimension `1/N → 0` and Universal Covering Floor

This module settles three open structural questions for characteristic-zero Cartier five-slot
survivors on `𝕋 = ℝ / ℤ` (`DleenMath.MultiScale.CartierFiveSlot` and `results/history-fields.md`):

1. **Explicit Null, Nowhere-Dense, Arbitrarily Small-Dimension Survivors (`mixedCantor`, `mixedCantorSharp`):**
   For every integer `N ≥ 2`, let `C_N = { ∑_{k ≥ 1} a_k 2^(-N k) mod 1 : a_k ∈ {0, 1} } ⊂ 𝕋`
   be the compact base-`2^N` Cantor set, and form the finite triangular union
   `K_N = ⋃_{0 ≤ t ≤ j < N} 3^(-t) (2^j C_N)` and its doubly-symmetric companion
   `K_N^♯ = 3^(-1) (K_N ∪ (-K_N))`.
   We prove unconditionally (zero imports, zero `sorry`, zero `native_decide`):
   - `K_N` and `K_N^♯` are nonempty, compact, nowhere-dense, `μH[1]`-null five-slot survivors
     (`mixedCantor_fiveSlotSurvivor`, `mixedCantorSharp_fiveSlotSurvivor`);
   - `K_N^♯` is simultaneously reflection-invariant (`-K_N^♯ = K_N^♯`, matching real-coefficient
     Cartier solutions) and `120°`-rotation-invariant (`K_N^♯ + 1/3 = K_N^♯`, matching dyadic ray
     decay `a_{2^j m} → 0` for `3 ∣ m`);
   - **Exact Hausdorff dimension `1 / N`:** `dimH (mixedCantor N) = (N : ℝ≥0∞)⁻¹` and
     `dimH (mixedCantorSharp N) = (N : ℝ≥0∞)⁻¹` (`mixedCantor_dimH_eq_inv`,
     `mixedCantorSharp_dimH_eq_inv`), proving `inf { dimH K } = 0` even after imposing both
     reflection and `120°`-rotation invariance (`exists_mixed_fiveSlotSurvivor_dimH_lt`);
   - **Essential pure-class dichotomy:** Every nonempty closed five-slot sub-survivor `L ⊆ K_N^♯`
     (including every Zorn minimal perfect sub-survivor) is strictly mixed (`¬ AntipodalFree L`
     and `¬ Symmetric L`, `subsurvivor_not_pure_of_subset_mixedCantorSharp`), proving the pure-class
     hypothesis in `dimH_eq_one_of_antipodalFree` and `dimH_eq_one_of_symmetric` is maximally sharp
     (`1` on pure classes vs. infimum `0` on mixed classes).

2. **Universal Covering Lower Bound for Arbitrary Mixed Survivors (`fiveSlotSurvivor_universal_covering_bound`):**
   For EVERY nonempty five-slot survivor `K ⊆ 𝕋` (no symmetry or antipodal-free assumption), any
   finite cover `K ⊆ ⋃ i ∈ s, J i` by `M = s.card` sets of diameter `≤ δ` satisfies
   `1 ≤ 48 ^ (M + 1) * δ`, via Dirichlet simultaneous approximation on `𝕋^M` and
   `not_nonempty_finite_fiveSlotSurvivor`.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace DleenMath.MultiScale.MixedFiveSlotCantor

open Set Metric MeasureTheory Finset
open scoped ENNReal NNReal
open DleenMath.MultiScale.TwoScaleCovering
open DleenMath.MultiScale.CartierFiveSlot

/-! ## Section 1: Base-`2^N` Cantor Set `C_N ⊂ 𝕋` (`N ≥ 2`) -/

/-- The `k`-th digit term `(if a k then 1 else 0) * (2^N)^(-(k+1))`. -/
noncomputable def digitTerm (N : ℕ) (a : ℕ → Bool) (k : ℕ) : ℝ :=
  (if a k then (1 : ℝ) else 0) * (((2 : ℝ) ^ N)⁻¹) ^ (k + 1)

/-- Real representative `∑_{k=0}^∞ a_k * 2^(-N(k+1))` of a base-`2^N` Cantor point. -/
noncomputable def cantorReal (N : ℕ) (a : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, digitTerm N a k

/-- The base-`2^N` Cantor set inside `ℝ`. -/
noncomputable def cantorSetReal (N : ℕ) : Set ℝ :=
  Set.range (cantorReal N)

/-- The base-`2^N` Cantor set inside `𝕋 = ℝ / ℤ`. -/
noncomputable def cantorSet (N : ℕ) : Set CircleT :=
  ((↑) : ℝ → CircleT) '' cantorSetReal N

/-- `120°`-rotation invariance (`K + 1/3 = K`), forced by dyadic ray decay `a_{2^j m} → 0` (`3 ∣ m`). -/
def RotationInvariant120 (K : Set CircleT) : Prop :=
  ∀ x ∈ K, x + ((1 / 3 : ℝ) : CircleT) ∈ K

private lemma inv_two_pow_pos (N : ℕ) : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity

private lemma inv_two_pow_lt_one {N : ℕ} (hN : 2 ≤ N) : ((2 : ℝ) ^ N)⁻¹ < 1 := by
  rw [inv_lt_one_iff₀]
  right
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ N := by
    have : (4 : ℕ) ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN)
    exact_mod_cast this
  linarith

private lemma two_pow_ge_four {N : ℕ} (hN : 2 ≤ N) : (4 : ℝ) ≤ (2 : ℝ) ^ N := by
  have : (4 : ℕ) ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN)
  exact_mod_cast this

private lemma summable_geom_base {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun k : ℕ => (((2 : ℝ) ^ N)⁻¹) ^ (k + 1)) := by
  have h := (summable_geometric_of_lt_one (inv_two_pow_pos N).le (inv_two_pow_lt_one hN)).mul_left
    (((2 : ℝ) ^ N)⁻¹)
  refine h.congr fun k => ?_
  rw [pow_succ']

private lemma tsum_geom_base {N : ℕ} (hN : 2 ≤ N) :
    (∑' k : ℕ, (((2 : ℝ) ^ N)⁻¹) ^ (k + 1)) = ((2 : ℝ) ^ N - 1)⁻¹ := by
  have h1 : (fun k : ℕ => (((2 : ℝ) ^ N)⁻¹) ^ (k + 1)) =
      fun k => ((2 : ℝ) ^ N)⁻¹ * (((2 : ℝ) ^ N)⁻¹) ^ k := by
    ext k; rw [pow_succ']
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (inv_two_pow_pos N).le (inv_two_pow_lt_one hN)]
  have h4 := two_pow_ge_four hN
  have hne1 : (2 : ℝ) ^ N ≠ 0 := by linarith
  have hne2 : (2 : ℝ) ^ N - 1 ≠ 0 := by linarith
  field_simp [hne1, hne2]

private lemma digitTerm_nonneg (N : ℕ) (a : ℕ → Bool) (k : ℕ) : 0 ≤ digitTerm N a k := by
  unfold digitTerm
  split_ifs <;> positivity

private lemma digitTerm_le_geom (N : ℕ) (a : ℕ → Bool) (k : ℕ) :
    digitTerm N a k ≤ (((2 : ℝ) ^ N)⁻¹) ^ (k + 1) := by
  unfold digitTerm
  split_ifs <;> simp

private lemma summable_digitTerm {N : ℕ} (hN : 2 ≤ N) (a : ℕ → Bool) :
    Summable (digitTerm N a) :=
  Summable.of_nonneg_of_le (digitTerm_nonneg N a) (digitTerm_le_geom N a) (summable_geom_base hN)

theorem cantorReal_nonneg {N : ℕ} (a : ℕ → Bool) : 0 ≤ cantorReal N a :=
  tsum_nonneg (digitTerm_nonneg N a)

theorem cantorReal_le_inv_pred {N : ℕ} (hN : 2 ≤ N) (a : ℕ → Bool) :
    cantorReal N a ≤ ((2 : ℝ) ^ N - 1)⁻¹ := by
  rw [← tsum_geom_base hN]
  exact (summable_digitTerm hN a).tsum_le_tsum (digitTerm_le_geom N a) (summable_geom_base hN)

theorem cantorReal_le_one_third {N : ℕ} (hN : 2 ≤ N) (a : ℕ → Bool) :
    cantorReal N a ≤ (1 : ℝ) / 3 := by
  have h1 := cantorReal_le_inv_pred hN a
  have h4 := two_pow_ge_four hN
  have h2 : ((2 : ℝ) ^ N - 1)⁻¹ ≤ (1 : ℝ) / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  exact h1.trans h2

theorem continuous_cantorReal {N : ℕ} (hN : 2 ≤ N) : Continuous (cantorReal N) := by
  refine continuous_tsum (fun k => ?_) (summable_geom_base hN) (fun k a => ?_)
  · unfold digitTerm
    have hcont : Continuous (fun a : ℕ → Bool => if a k then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
        (continuous_apply k)
    exact hcont.mul continuous_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (digitTerm_nonneg N a k)]
    exact digitTerm_le_geom N a k

theorem isCompact_cantorSetReal {N : ℕ} (hN : 2 ≤ N) : IsCompact (cantorSetReal N) :=
  isCompact_range (continuous_cantorReal hN)

theorem isCompact_cantorSet {N : ℕ} (hN : 2 ≤ N) : IsCompact (cantorSet N) :=
  (isCompact_cantorSetReal hN).image continuous_quotient_mk'

theorem isClosed_cantorSet {N : ℕ} (hN : 2 ≤ N) : IsClosed (cantorSet N) :=
  (isCompact_cantorSet hN).isClosed

theorem zero_mem_cantorSet {N : ℕ} : (0 : CircleT) ∈ cantorSet N := by
  refine ⟨0, ⟨fun _ => false, ?_⟩, rfl⟩
  simp [cantorReal, digitTerm]

theorem cantorSet_nonempty {N : ℕ} : (cantorSet N).Nonempty :=
  ⟨0, zero_mem_cantorSet⟩

/-- Tail decomposition of `cantorReal`: `cantorReal N a = (a 0) * 2^(-N) + 2^(-N) * cantorReal N (a ∘ succ)`. -/
private lemma cantorReal_succ_decomp {N : ℕ} (hN : 2 ≤ N) (a : ℕ → Bool) :
    cantorReal N a =
      (if a 0 then (1 : ℝ) else 0) * ((2 : ℝ) ^ N)⁻¹ +
        ((2 : ℝ) ^ N)⁻¹ * cantorReal N (fun k => a (k + 1)) := by
  unfold cantorReal
  rw [(summable_digitTerm hN a).tsum_eq_zero_add]
  congr 1
  · simp [digitTerm]
  · rw [← tsum_mul_left]
    congr 1; ext k
    simp only [digitTerm, pow_succ']
    ring

/-- Flipping the first digit `a 0` shifts `2^(N-1) • cantorReal N a` by `half` on `𝕋`. -/
theorem two_pow_pred_nsmul_cantorSet_symm {N : ℕ} (hN : 2 ≤ N) {x : CircleT}
    (hx : x ∈ (fun z : CircleT => 2 ^ (N - 1) • z) '' cantorSet N) :
    x + half ∈ (fun z : CircleT => 2 ^ (N - 1) • z) '' cantorSet N := by
  rcases hx with ⟨z, ⟨r, ⟨a, rfl⟩, rfl⟩, rfl⟩
  let a' : ℕ → Bool := fun k => if k = 0 then !(a 0) else a k
  refine ⟨((cantorReal N a' : ℝ) : CircleT), ⟨cantorReal N a', ⟨a', rfl⟩, rfl⟩, ?_⟩
  have hdecomp := cantorReal_succ_decomp hN a
  have hdecomp' := cantorReal_succ_decomp hN a'
  have htail : (fun k => a' (k + 1)) = (fun k => a (k + 1)) := by
    ext k; simp [a']
  rw [htail] at hdecomp'
  have hmul_pow : (2 : ℝ) ^ (N - 1) * ((2 : ℝ) ^ N)⁻¹ = (1 : ℝ) / 2 := by
    have hsplit : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rw [hsplit]
    have hpos : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
    field_simp [hpos]
  have hdiff : (2 : ℝ) ^ (N - 1) * cantorReal N a' - (2 : ℝ) ^ (N - 1) * cantorReal N a =
      if a 0 then -((1 : ℝ) / 2) else (1 : ℝ) / 2 := by
    have ha0 : a' 0 = !(a 0) := by simp [a']
    rw [hdecomp, hdecomp', ha0]
    cases h : a 0 <;> simp [mul_add, ← mul_assoc, hmul_pow]
  have hnsmul : ∀ y : ℝ, (2 ^ (N - 1) : ℕ) • (y : CircleT) = (((2 : ℝ) ^ (N - 1) * y : ℝ) : CircleT) := by
    intro y
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    push_cast; rfl
  dsimp only
  rw [hnsmul, hnsmul]
  cases h : a 0
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hdiff
    have heq : (2 : ℝ) ^ (N - 1) * cantorReal N a' = (2 : ℝ) ^ (N - 1) * cantorReal N a + 1 / 2 := by
      linarith
    rw [heq, QuotientAddGroup.mk_add]; rfl
  · simp only [h, ↓reduceIte] at hdiff
    have heq : (2 : ℝ) ^ (N - 1) * cantorReal N a' = (2 : ℝ) ^ (N - 1) * cantorReal N a - 1 / 2 := by
      linarith
    rw [heq, QuotientAddGroup.mk_sub]
    change (((2 : ℝ) ^ (N - 1) * cantorReal N a : ℝ) : CircleT) - half =
      (((2 : ℝ) ^ (N - 1) * cantorReal N a : ℝ) : CircleT) + half
    rw [sub_eq_add_neg, neg_half]

/-- Exact base-`2^N` shift invariance: `2^N • cantorSet N = cantorSet N`. -/
theorem two_pow_nsmul_cantorSet_eq {N : ℕ} (hN : 2 ≤ N) :
    (fun z : CircleT => 2 ^ N • z) '' cantorSet N = cantorSet N := by
  have hnsmul : ∀ y : ℝ, (2 ^ N : ℕ) • (y : CircleT) = (((2 : ℝ) ^ N * y : ℝ) : CircleT) := by
    intro y
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    push_cast; rfl
  ext x
  constructor
  · rintro ⟨z, ⟨r, ⟨a, rfl⟩, rfl⟩, rfl⟩
    dsimp only
    rw [hnsmul]
    have hdecomp := cantorReal_succ_decomp hN a
    have hmul : (2 : ℝ) ^ N * cantorReal N a =
        (if a 0 then (1 : ℝ) else 0) + cantorReal N (fun k => a (k + 1)) := by
      rw [hdecomp]
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [hne]
    refine ⟨cantorReal N (fun k => a (k + 1)), ⟨fun k => a (k + 1), rfl⟩, ?_⟩
    rw [hmul]
    cases a 0
    · simp
    · simp only [↓reduceIte, QuotientAddGroup.mk_add]
      have h1 : ((1 : ℝ) : CircleT) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨1, by simp⟩
      rw [h1, zero_add]
  · rintro ⟨r, ⟨a, rfl⟩, rfl⟩
    let a' : ℕ → Bool := fun k => match k with | 0 => false | k + 1 => a k
    refine ⟨((cantorReal N a' : ℝ) : CircleT), ⟨cantorReal N a', ⟨a', rfl⟩, rfl⟩, ?_⟩
    dsimp only
    rw [hnsmul]
    have hdecomp := cantorReal_succ_decomp hN a'
    have htail : (fun k => a' (k + 1)) = a := rfl
    have h0 : a' 0 = false := rfl
    rw [htail, h0] at hdecomp
    have hmul : (2 : ℝ) ^ N * cantorReal N a' = cantorReal N a := by
      rw [hdecomp]
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      field_simp [hne]
    rw [hmul]

/-! ## Section 2: Triangular Mixed Five-Slot Survivors `K_N` and `K_N^♯` -/

/-- The `(j, t)` piece `P_{j, t} = { x ∈ 𝕋 | 3^t • x ∈ 2^j • C_N }`. -/
def piece (N j t : ℕ) : Set CircleT :=
  {x : CircleT | 3 ^ t • x ∈ (fun z : CircleT => 2 ^ j • z) '' cantorSet N}

/-- The triangular mixed five-slot survivor `K_N = ⋃_{0 ≤ t ≤ j < N} 3^(-t) (2^j C_N)`. -/
def mixedCantor (N : ℕ) : Set CircleT :=
  ⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j t

/-- The reflection- and `120°`-rotation-invariant mixed survivor
`K_N^♯ = 3^(-1) (K_N ∪ (-K_N))`. -/
def mixedCantorSharp (N : ℕ) : Set CircleT :=
  {x : CircleT | 3 • x ∈ mixedCantor N ∪ (Neg.neg '' mixedCantor N)}

private lemma odd_three_pow_nsmul_half (t : ℕ) : 3 ^ t • half = half := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_nsmul, three_nsmul_half, ih]

private lemma piece_top_symm {N t : ℕ} (hN : 2 ≤ N) {x : CircleT} (hx : x ∈ piece N (N - 1) t) :
    x + half ∈ piece N (N - 1) t := by
  show 3 ^ t • (x + half) ∈ (fun z : CircleT => 2 ^ (N - 1) • z) '' cantorSet N
  rw [smul_add, odd_three_pow_nsmul_half]
  exact two_pow_pred_nsmul_cantorSet_symm hN hx

private lemma piece_subset_mixedCantor {N j t : ℕ} (hj : j < N) (ht : t ≤ j) :
    piece N j t ⊆ mixedCantor N := by
  intro x hx
  unfold mixedCantor
  exact Set.mem_biUnion (Finset.mem_range.mpr hj) (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hx)

private lemma continuous_nsmul_circle (m : ℕ) : Continuous (fun x : CircleT => m • x) :=
  continuous_id.nsmul m

theorem isClosed_piece {N j t : ℕ} (hN : 2 ≤ N) : IsClosed (piece N j t) := by
  have hcomp : IsCompact ((fun z : CircleT => 2 ^ j • z) '' cantorSet N) :=
    (isCompact_cantorSet hN).image (continuous_nsmul_circle (2 ^ j))
  exact hcomp.isClosed.preimage (continuous_nsmul_circle (3 ^ t))

theorem isClosed_mixedCantor {N : ℕ} (hN : 2 ≤ N) : IsClosed (mixedCantor N) := by
  unfold mixedCantor
  refine (Finset.finite_toSet (Finset.range N)).isClosed_biUnion fun j _ => ?_
  exact (Finset.finite_toSet (Finset.range (j + 1))).isClosed_biUnion fun t _ => isClosed_piece hN

theorem isCompact_mixedCantor {N : ℕ} (hN : 2 ≤ N) : IsCompact (mixedCantor N) :=
  (isClosed_mixedCantor hN).isCompact

theorem cantorSet_subset_mixedCantor {N : ℕ} (hN : 2 ≤ N) : cantorSet N ⊆ mixedCantor N := by
  intro x hx
  refine piece_subset_mixedCantor (j := 0) (t := 0) (by omega) le_rfl ?_
  simpa [piece] using hx

theorem mixedCantor_nonempty {N : ℕ} (hN : 2 ≤ N) : (mixedCantor N).Nonempty :=
  cantorSet_nonempty.mono (cantorSet_subset_mixedCantor hN)

/-- **Book Proof of Five-Slot Survival for `K_N` (`∀ N ≥ 2`):**
Every slot hit `slot i w ∈ P_{j, t}` immediately produces a distinct companion slot `j' ≠ i`:
- Slots `0, 1` (`w` or `w + 1/2`): top layer `j = N - 1` uses antipodal symmetry (`slot 1/0`);
  lower layers `j < N - 1` double into `P_{j+1, t}` (`slot 2`).
- Slots `3, 4` (`3w` or `3w + 1/2`): top layer `j = N - 1` uses antipodal symmetry (`slot 4/3`);
  lower layers `j < N - 1` push `2w` into `P_{j+1, t+1}` (`slot 2`).
- Slot `2` (`2w`): `j = 0` uses `C_N = 2(2^(N-1) C_N)` (`slot 0/1`); `t = 0, j ≥ 1` halves into
  `P_{j-1, 0}` (`slot 0/1`); `t ≥ 1, j ≥ 1` uses `3^t (2w) = 2 (3^(t-1) (3w))` (`slot 3/4`). -/
theorem mixedCantor_fiveSlotSurvivor {N : ℕ} (hN : 2 ≤ N) :
    FiveSlotSurvivor (mixedCantor N) := by
  have hdouble : ∀ {j t : ℕ} {x : CircleT}, x ∈ piece N j t → 2 • x ∈ piece N (j + 1) t := by
    intro j t x hx
    rcases hx with ⟨z, hz, heq⟩
    dsimp only at heq
    refine ⟨z, hz, ?_⟩
    dsimp only
    rw [pow_succ', mul_nsmul', heq, ← mul_nsmul', mul_comm 2 (3 ^ t), mul_nsmul']
  have htriple_to_two : ∀ {j t : ℕ} {w : CircleT},
      (3 • w ∈ piece N j t ∨ 3 • w + half ∈ piece N j t) → 2 • w ∈ piece N (j + 1) (t + 1) := by
    intro j t w h
    rcases h with h3 | h3h
    · have h2 := hdouble h3
      show 3 ^ (t + 1) • (2 • w) ∈ (fun z : CircleT => 2 ^ (j + 1) • z) '' cantorSet N
      have hrew : 3 ^ (t + 1) • (2 • w) = 3 ^ t • (2 • (3 • w)) := by
        rw [pow_succ, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
        congr 1; ring
      rw [hrew]; exact h2
    · have h2 := hdouble h3h
      show 3 ^ (t + 1) • (2 • w) ∈ (fun z : CircleT => 2 ^ (j + 1) • z) '' cantorSet N
      have hrew : 3 ^ (t + 1) • (2 • w) = 3 ^ t • (2 • (3 • w + half)) := by
        rw [smul_add, two_nsmul_half, add_zero, pow_succ, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
        congr 1; ring
      rw [hrew]; exact h2
  intro w i hi
  unfold mixedCantor at hi
  rcases Set.mem_iUnion₂.mp hi with ⟨j, hj_mem, hj_in⟩
  rcases Set.mem_iUnion₂.mp hj_in with ⟨t, ht_mem, hxt⟩
  have hj : j < N := Finset.mem_range.mp hj_mem
  have ht : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
  match i with
  | ⟨0, _⟩ =>
    change 2 • w ∈ piece N j t at hxt
    by_cases hj0 : j = 0
    · subst hj0
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [piece, pow_zero, one_nsmul, Set.mem_ofPred_eq, Set.image_id'] at hxt
      rw [← two_pow_nsmul_cantorSet_eq hN] at hxt
      rcases hxt with ⟨z, hz, heq⟩
      dsimp only at heq
      have hsplit : 2 • (2 ^ (N - 1) • z) = 2 • w := by
        rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
        exact heq
      rcases two_nsmul_eq_iff.mp hsplit.symm with hw | hwh
      · refine ⟨1, Fin.ne_of_val_ne (by norm_num),
          piece_subset_mixedCantor (j := N - 1) (t := 0) (by omega) (Nat.zero_le _) ?_⟩
        show 3 ^ 0 • w ∈ (fun z : CircleT => 2 ^ (N - 1) • z) '' cantorSet N
        simpa [hw] using Set.mem_image_of_mem (fun z : CircleT => 2 ^ (N - 1) • z) hz
      · refine ⟨2, Fin.ne_of_val_ne (by norm_num),
          piece_subset_mixedCantor (j := N - 1) (t := 0) (by omega) (Nat.zero_le _) ?_⟩
        show 3 ^ 0 • (w + half) ∈ (fun z : CircleT => 2 ^ (N - 1) • z) '' cantorSet N
        simpa [hwh, add_half_invol] using Set.mem_image_of_mem (fun z : CircleT => 2 ^ (N - 1) • z) hz
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [piece, pow_zero, one_nsmul, Set.mem_ofPred_eq] at hxt
        rcases hxt with ⟨z, hz, heq⟩
        dsimp only at heq
        have hsplit : 2 • (2 ^ (j - 1) • z) = 2 • w := by
          rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
          exact heq
        rcases two_nsmul_eq_iff.mp hsplit.symm with hw | hwh
        · refine ⟨1, Fin.ne_of_val_ne (by norm_num),
            piece_subset_mixedCantor (j := j - 1) (t := 0) (by omega) (Nat.zero_le _) ?_⟩
          show 3 ^ 0 • w ∈ (fun z : CircleT => 2 ^ (j - 1) • z) '' cantorSet N
          simpa [hw] using Set.mem_image_of_mem (fun z : CircleT => 2 ^ (j - 1) • z) hz
        · refine ⟨2, Fin.ne_of_val_ne (by norm_num),
            piece_subset_mixedCantor (j := j - 1) (t := 0) (by omega) (Nat.zero_le _) ?_⟩
          show 3 ^ 0 • (w + half) ∈ (fun z : CircleT => 2 ^ (j - 1) • z) '' cantorSet N
          simpa [hwh, add_half_invol] using Set.mem_image_of_mem (fun z : CircleT => 2 ^ (j - 1) • z) hz
      · rcases hxt with ⟨z, hz, heq⟩
        dsimp only at heq
        have hsplit : 2 • (3 ^ (t - 1) • (3 • w)) = 2 • (2 ^ (j - 1) • z) := by
          have hlhs : 2 • (3 ^ (t - 1) • (3 • w)) = 3 ^ t • (2 • w) := by
            rw [← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
            congr 1
            have : 3 ^ t = 3 ^ (t - 1) * 3 := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ t)]
            rw [this]; ring
          have hrhs : 2 • (2 ^ (j - 1) • z) = 2 ^ j • z := by
            rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
          rw [hlhs, hrhs, heq]
        rcases two_nsmul_eq_iff.mp hsplit with h3w | h3wh
        · refine ⟨3, Fin.ne_of_val_ne (by norm_num),
            piece_subset_mixedCantor (j := j - 1) (t := t - 1) (by omega) (by omega) ?_⟩
          exact ⟨z, hz, h3w.symm⟩
        · refine ⟨4, Fin.ne_of_val_ne (by norm_num),
            piece_subset_mixedCantor (j := j - 1) (t := t - 1) (by omega) (by omega) ?_⟩
          refine ⟨z, hz, ?_⟩
          change 2 ^ (j - 1) • z = 3 ^ (t - 1) • (3 • w + half)
          rw [smul_add, odd_three_pow_nsmul_half, h3wh, add_half_invol]
  | ⟨1, _⟩ =>
    change w ∈ piece N j t at hxt
    by_cases htop : j = N - 1
    · subst htop
      exact ⟨2, Fin.ne_of_val_ne (by norm_num), piece_subset_mixedCantor hj ht (piece_top_symm hN hxt)⟩
    · exact ⟨0, Fin.ne_of_val_ne (by norm_num),
        piece_subset_mixedCantor (j := j + 1) (t := t) (by omega) (by omega) (hdouble hxt)⟩
  | ⟨2, _⟩ =>
    change w + half ∈ piece N j t at hxt
    by_cases htop : j = N - 1
    · subst htop
      have hsym := piece_top_symm hN hxt
      rw [add_half_invol] at hsym
      exact ⟨1, Fin.ne_of_val_ne (by norm_num), piece_subset_mixedCantor hj ht hsym⟩
    · have hd := hdouble hxt
      rw [two_nsmul_add_half] at hd
      exact ⟨0, Fin.ne_of_val_ne (by norm_num),
        piece_subset_mixedCantor (j := j + 1) (t := t) (by omega) (by omega) hd⟩
  | ⟨3, _⟩ =>
    change 3 • w ∈ piece N j t at hxt
    by_cases htop : j = N - 1
    · subst htop
      exact ⟨4, Fin.ne_of_val_ne (by norm_num), piece_subset_mixedCantor hj ht (piece_top_symm hN hxt)⟩
    · exact ⟨0, Fin.ne_of_val_ne (by norm_num),
        piece_subset_mixedCantor (j := j + 1) (t := t + 1) (by omega) (by omega) (htriple_to_two (Or.inl hxt))⟩
  | ⟨4, _⟩ =>
    change 3 • w + half ∈ piece N j t at hxt
    by_cases htop : j = N - 1
    · subst htop
      have hsym := piece_top_symm hN hxt
      rw [add_half_invol] at hsym
      exact ⟨3, Fin.ne_of_val_ne (by norm_num), piece_subset_mixedCantor hj ht hsym⟩
    · exact ⟨0, Fin.ne_of_val_ne (by norm_num),
        piece_subset_mixedCantor (j := j + 1) (t := t + 1) (by omega) (by omega) (htriple_to_two (Or.inr hxt))⟩

/-! ### General closure operations on five-slot survivors and `mixedCantorSharp` -/

theorem fiveSlotSurvivor_union {A B : Set CircleT}
    (hA : FiveSlotSurvivor A) (hB : FiveSlotSurvivor B) :
    FiveSlotSurvivor (A ∪ B) := by
  intro w i hi
  rcases hi with hAi | hBi
  · obtain ⟨j, hj, hAj⟩ := hA w i hAi
    exact ⟨j, hj, Or.inl hAj⟩
  · obtain ⟨j, hj, hBj⟩ := hB w i hBi
    exact ⟨j, hj, Or.inr hBj⟩

theorem fiveSlotSurvivor_neg {A : Set CircleT} (hA : FiveSlotSurvivor A) :
    FiveSlotSurvivor (Neg.neg '' A) := by
  intro w i hi
  rcases hi with ⟨y, hyA, hy⟩
  have hneg : slot i (-w) ∈ A := by
    rw [slot_neg, ← hy, neg_neg]
    exact hyA
  obtain ⟨j, hj, hAj⟩ := hA (-w) i hneg
  refine ⟨j, hj, slot j (-w), hAj, ?_⟩
  rw [slot_neg, neg_neg]

theorem fiveSlotSurvivor_three_preimage {A : Set CircleT} (hA : FiveSlotSurvivor A) :
    FiveSlotSurvivor {x : CircleT | 3 • x ∈ A} := by
  intro w i hi
  have hcomm : ∀ k : Fin 5, 3 • slot k w = slot k (3 • w) := by
    intro k
    match k with
    | ⟨0, _⟩ => exact (two_three_smul w).symm
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => change 3 • (w + half) = 3 • w + half; rw [smul_add, three_nsmul_half]
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => change 3 • (3 • w + half) = 3 • (3 • w) + half; rw [smul_add, three_nsmul_half]
  change 3 • slot i w ∈ A at hi
  rw [hcomm i] at hi
  obtain ⟨j, hj, hAj⟩ := hA (3 • w) i hi
  refine ⟨j, hj, ?_⟩
  change 3 • slot j w ∈ A
  rwa [hcomm j]

theorem isClosed_mixedCantorSharp {N : ℕ} (hN : 2 ≤ N) : IsClosed (mixedCantorSharp N) := by
  have h1 : IsClosed (mixedCantor N ∪ Neg.neg '' mixedCantor N) :=
    (isClosed_mixedCantor hN).union ((isCompact_mixedCantor hN).image continuous_neg).isClosed
  exact h1.preimage (continuous_nsmul_circle 3)

theorem isCompact_mixedCantorSharp {N : ℕ} (hN : 2 ≤ N) : IsCompact (mixedCantorSharp N) :=
  (isClosed_mixedCantorSharp hN).isCompact

theorem mixedCantorSharp_nonempty {N : ℕ} (hN : 2 ≤ N) : (mixedCantorSharp N).Nonempty := by
  refine ⟨0, ?_⟩
  show 3 • (0 : CircleT) ∈ mixedCantor N ∪ Neg.neg '' mixedCantor N
  rw [smul_zero]
  exact Or.inl (cantorSet_subset_mixedCantor hN zero_mem_cantorSet)

theorem mixedCantorSharp_fiveSlotSurvivor {N : ℕ} (hN : 2 ≤ N) :
    FiveSlotSurvivor (mixedCantorSharp N) :=
  fiveSlotSurvivor_three_preimage
    (fiveSlotSurvivor_union (mixedCantor_fiveSlotSurvivor hN)
      (fiveSlotSurvivor_neg (mixedCantor_fiveSlotSurvivor hN)))

theorem mixedCantorSharp_reflectionInvariant {N : ℕ} :
    ReflectionInvariant (mixedCantorSharp N) := by
  have hdir : ∀ x : CircleT, x ∈ mixedCantorSharp N → -x ∈ mixedCantorSharp N := by
    intro x hx
    show 3 • (-x) ∈ mixedCantor N ∪ Neg.neg '' mixedCantor N
    rw [smul_neg]
    rcases hx with h1 | ⟨y, hy, heq⟩
    · exact Or.inr ⟨3 • x, h1, rfl⟩
    · exact Or.inl (by rw [← heq, neg_neg]; exact hy)
  intro x
  exact ⟨hdir x, fun h => by simpa using hdir (-x) h⟩

theorem mixedCantorSharp_rotation120 {N : ℕ} :
    RotationInvariant120 (mixedCantorSharp N) := by
  intro x hx
  show 3 • (x + ((1 / 3 : ℝ) : CircleT)) ∈ mixedCantor N ∪ Neg.neg '' mixedCantor N
  have h3third : (3 : ℕ) • ((1 / 3 : ℝ) : CircleT) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
    rw [this, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by simp⟩
  rw [smul_add, h3third, add_zero]
  exact hx

/-! ## Section 3: Exact Hausdorff Dimension `1/N`, Zero Measure, and Nowhere-Denseness -/

/-- Level-`m` left endpoint `∑_{k < m} a_k * 2^(-N(k+1))`. -/
private noncomputable def prefixReal (N m : ℕ) (p : Fin m → Bool) : ℝ :=
  ∑ k : Fin m, (if p k then (1 : ℝ) else 0) * (((2 : ℝ) ^ N)⁻¹) ^ (k.1 + 1)

/-- Level-`m` cylinder in `ℝ`: images of sequences whose first `m` bits match `p`. -/
private def cylReal (N m : ℕ) (p : Fin m → Bool) : Set ℝ :=
  {r : ℝ | ∃ a : ℕ → Bool, (∀ k : Fin m, a k.1 = p k) ∧ cantorReal N a = r}

private lemma cantorReal_sub_prefixReal {N m : ℕ} (hN : 2 ≤ N) {a : ℕ → Bool}
    {p : Fin m → Bool} (hp : ∀ k : Fin m, a k.1 = p k) :
    0 ≤ cantorReal N a - prefixReal N m p ∧
    cantorReal N a - prefixReal N m p ≤ (((2 : ℝ) ^ N)⁻¹) ^ m * ((2 : ℝ) ^ N - 1)⁻¹ := by
  have hsplit := (summable_digitTerm hN a).sum_add_tsum_nat_add m
  have hsum_eq : ∑ i ∈ Finset.range m, digitTerm N a i = prefixReal N m p := by
    unfold prefixReal
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [digitTerm, hp k]
  have hdiff : cantorReal N a - prefixReal N m p = ∑' i : ℕ, digitTerm N a (i + m) := by
    unfold cantorReal
    rw [← hsplit, hsum_eq]
    ring
  rw [hdiff]
  constructor
  · exact tsum_nonneg fun i => digitTerm_nonneg N a (i + m)
  · have hle : ∀ i : ℕ, digitTerm N a (i + m) ≤ (((2 : ℝ) ^ N)⁻¹) ^ m * (((2 : ℝ) ^ N)⁻¹) ^ (i + 1) := by
      intro i
      have h1 := digitTerm_le_geom N a (i + m)
      have hpow : (((2 : ℝ) ^ N)⁻¹) ^ (i + m + 1) =
          (((2 : ℝ) ^ N)⁻¹) ^ m * (((2 : ℝ) ^ N)⁻¹) ^ (i + 1) := by
        rw [← pow_add, show m + (i + 1) = i + m + 1 by omega]
      rwa [hpow] at h1
    have hs1 : Summable (fun i : ℕ => digitTerm N a (i + m)) :=
      (summable_digitTerm hN a).comp_injective (add_left_injective m)
    have hs2 : Summable (fun i : ℕ => (((2 : ℝ) ^ N)⁻¹) ^ m * (((2 : ℝ) ^ N)⁻¹) ^ (i + 1)) :=
      (summable_geom_base hN).mul_left _
    calc ∑' i : ℕ, digitTerm N a (i + m)
        ≤ ∑' i : ℕ, (((2 : ℝ) ^ N)⁻¹) ^ m * (((2 : ℝ) ^ N)⁻¹) ^ (i + 1) := hs1.tsum_le_tsum hle hs2
      _ = (((2 : ℝ) ^ N)⁻¹) ^ m * ∑' i : ℕ, (((2 : ℝ) ^ N)⁻¹) ^ (i + 1) := tsum_mul_left
      _ = (((2 : ℝ) ^ N)⁻¹) ^ m * ((2 : ℝ) ^ N - 1)⁻¹ := by rw [tsum_geom_base hN]

private lemma ediam_cylReal_le {N m : ℕ} (hN : 2 ≤ N) (p : Fin m → Bool) :
    Metric.ediam (cylReal N m p) ≤ ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ m) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
  rcases hx with ⟨ax, hax, rfl⟩
  rcases hy with ⟨ay, hay, rfl⟩
  have h1 := cantorReal_sub_prefixReal hN hax
  have h2 := cantorReal_sub_prefixReal hN hay
  have h4 := two_pow_ge_four hN
  have hinv_le1 : ((2 : ℝ) ^ N - 1)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith
  have hbound : (((2 : ℝ) ^ N)⁻¹) ^ m * ((2 : ℝ) ^ N - 1)⁻¹ ≤ (((2 : ℝ) ^ N)⁻¹) ^ m := by
    nlinarith [pow_nonneg (inv_two_pow_pos N).le m]
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Upper bound: `dimH (cantorSetReal N) ≤ 1 / N`. -/
theorem dimH_cantorSetReal_le {N : ℕ} (hN : 2 ≤ N) :
    dimH (cantorSetReal N) ≤ ((N : ℝ≥0∞))⁻¹ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hσ_gt_r : ((N : ℝ))⁻¹ < (σ : ℝ) := by
    have h1 : ((((N : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) < (σ : ℝ≥0∞) := by
      simpa [ENNReal.coe_inv (show (N : ℝ≥0) ≠ 0 by exact_mod_cast (by omega : N ≠ 0))] using hσ_gt
    exact_mod_cast ENNReal.coe_lt_coe.mp h1
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := lt_trans (inv_pos.mpr hNpos) hσ_gt_r
  have hμ_zero : μH[(σ : ℝ)] (cantorSetReal N) = 0 := by
    have hq_lt : (2 : ℝ) ^ (1 - (N : ℝ) * (σ : ℝ)) < 1 := by
      have hexp : 1 - (N : ℝ) * (σ : ℝ) < 0 := by
        have : 1 < (N : ℝ) * (σ : ℝ) := by
          have := mul_lt_mul_of_pos_left hσ_gt_r hNpos
          rwa [mul_inv_cancel₀ hNpos.ne'] at this
        linarith
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
    have hq_pos : 0 < (2 : ℝ) ^ (1 - (N : ℝ) * (σ : ℝ)) := by positivity
    have hle_m : ∀ m : ℕ, μH[(σ : ℝ)] (cantorSetReal N) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (1 - (N : ℝ) * (σ : ℝ))) ^ m) := by
      intro m
      rw [Measure.hausdorffMeasure_apply]
      refine iSup₂_le fun δ hδ => ?_
      have hM_exists : ∃ M : ℕ, m ≤ M ∧ ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ M) ≤ δ := by
        rcases eq_or_ne δ ⊤ with rfl | hδ_top
        · exact ⟨m, le_rfl, le_top⟩
        · have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
          have htend : Filter.Tendsto (fun k : ℕ => (((2 : ℝ) ^ N)⁻¹) ^ k) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (inv_two_pow_pos N).le (inv_two_pow_lt_one hN)
          obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp htend δ.toReal hδ_pos
          refine ⟨max m M0, le_max_left _ _, ?_⟩
          have hlt' := hM0 (max m M0) (le_max_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_two_pow_pos N).le _)] at hlt'
          exact (ENNReal.ofReal_le_iff_le_toReal hδ_top).mpr hlt'.le
      obtain ⟨M, hM_ge, hM_le⟩ := hM_exists
      let e : Fin (Fintype.card (Fin M → Bool)) ≃ (Fin M → Bool) := (Fintype.equivFin _).symm
      let t : ℕ → Set ℝ := fun k =>
        if hk : k < Fintype.card (Fin M → Bool) then cylReal N M (e ⟨k, hk⟩) else ∅
      have htcov : cantorSetReal N ⊆ ⋃ k : ℕ, t k := by
        rintro _ ⟨a, rfl⟩
        let p : Fin M → Bool := fun k => a k.1
        refine Set.mem_iUnion.mpr ⟨(e.symm p).1, ?_⟩
        simp only [t, (e.symm p).2, ↓reduceDIte]
        have heq : e ⟨(e.symm p).1, (e.symm p).2⟩ = p := e.apply_symm_apply p
        rw [heq]
        exact ⟨a, fun _ => rfl, rfl⟩
      have htdiam : ∀ k, Metric.ediam (t k) ≤ δ := by
        intro k
        dsimp only [t]
        split_ifs with hk
        · exact (ediam_cylReal_le hN _).trans hM_le
        · simp
      refine iInf₂_le_of_le t htcov (iInf_le_of_le htdiam ?_)
      have hcard : Fintype.card (Fin M → Bool) = 2 ^ M := by simp
      have htsum_eq :
          (∑' k : ℕ, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ (σ : ℝ)) =
          ∑ k ∈ Finset.range (2 ^ M), ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ (σ : ℝ) := by
        refine tsum_eq_sum fun k hk => ?_
        have hk' : ¬ k < Fintype.card (Fin M → Bool) := by
          rw [hcard]; exact Finset.mem_range.not.mp hk
        have hte : t k = ∅ := dif_neg hk'
        simp [hte]
      rw [htsum_eq]
      have hsum_le :
          (∑ k ∈ Finset.range (2 ^ M), ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ (σ : ℝ)) ≤
          ∑ k ∈ Finset.range (2 ^ M), ENNReal.ofReal ((((2 : ℝ) ^ N)⁻¹) ^ M) ^ (σ : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k < Fintype.card (Fin M → Bool) := by
          rw [hcard]; exact Finset.mem_range.mp hk
        simp only [t, hk', ↓reduceDIte]
        exact iSup_le fun _ => ENNReal.rpow_le_rpow (ediam_cylReal_le hN _) hσ_pos.le
      refine hsum_le.trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_rpow_of_pos (pow_pos (inv_two_pow_pos N) M),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_eq : ((2 ^ M : ℕ) : ℝ) * (((((2 : ℝ) ^ N)⁻¹) ^ M) ^ (σ : ℝ)) =
          ((2 : ℝ) ^ (1 - (N : ℝ) * (σ : ℝ))) ^ M := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_natCast (((2 : ℝ) ^ N)⁻¹) M,
          ← Real.rpow_mul (inv_two_pow_pos N).le]
        have hinv : ((2 : ℝ) ^ N)⁻¹ = (2 : ℝ) ^ (-(N : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        rw [hinv, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 - (N : ℝ) * (σ : ℝ))) M,
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hpow_eq]
      exact pow_le_pow_of_le_one hq_pos.le hq_lt.le hM_ge
    have htend : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal (((2 : ℝ) ^ (1 - (N : ℝ) * (σ : ℝ))) ^ m))
        Filter.atTop (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt)
    rw [ENNReal.ofReal_zero] at htend
    exact le_antisymm (ge_of_tendsto' htend hle_m) bot_le
  have hle_σ : dimH (cantorSetReal N) ≤ (σ : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (by rw [hμ_zero]; exact ENNReal.zero_ne_top)
  exact hσ_lt.not_ge hle_σ

/-- Every piece `piece N j t` is a finite union of `3^t` Lipschitz images of `cantorSetReal N`,
hence has `dimH ≤ 1 / N`. -/
theorem dimH_piece_le {N j t : ℕ} (hN : 2 ≤ N) :
    dimH (piece N j t) ≤ ((N : ℝ≥0∞))⁻¹ := by
  let f : Fin (3 ^ t) → ℝ → CircleT :=
    fun k r => ((((2 : ℝ) ^ j * r + (k.1 : ℝ)) / (3 : ℝ) ^ t : ℝ) : CircleT)
  have hsub : piece N j t ⊆ ⋃ k : Fin (3 ^ t), f k '' cantorSetReal N := by
    intro x hx
    rcases hx with ⟨z, ⟨r, hr, rfl⟩, heq⟩
    dsimp only at heq
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hmul_eq : (((3 : ℝ) ^ t * u - (2 : ℝ) ^ j * r : ℝ) : CircleT) = 0 := by
      have h1 : (3 ^ t : ℕ) • (u : CircleT) = (((3 : ℝ) ^ t * u : ℝ) : CircleT) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; push_cast; rfl
      have h2 : (2 ^ j : ℕ) • (r : CircleT) = (((2 : ℝ) ^ j * r : ℝ) : CircleT) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; push_cast; rfl
      rw [QuotientAddGroup.mk_sub, ← h1, ← h2, heq, sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at hmul_eq
    obtain ⟨m, hm⟩ := hmul_eq
    simp only [zsmul_eq_mul, mul_one] at hm
    -- Write m = q * 3^t + k with 0 ≤ k < 3^t
    have h3t_pos : (0 : ℤ) < (3 ^ t : ℕ) := by positivity
    let k : ℕ := Int.toNat (m % (3 ^ t : ℕ))
    have hk_lt : k < 3 ^ t := by
      have h1 := Int.emod_lt_of_pos m h3t_pos
      have h0 := Int.emod_nonneg m h3t_pos.ne'
      omega
    have hk_cast : (k : ℤ) = m % (3 ^ t : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m h3t_pos.ne')
    let q : ℤ := m / (3 ^ t : ℕ)
    have hdiv : m = (3 ^ t : ℕ) * q + (k : ℤ) := by
      rw [hk_cast]; exact (Int.mul_ediv_add_emod m (3 ^ t : ℕ)).symm
    refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, r, hr, ?_⟩
    dsimp only [f]
    have hu_eq : u = ((2 : ℝ) ^ j * r + (k : ℝ)) / (3 : ℝ) ^ t + (q : ℝ) := by
      have h3r : (3 : ℝ) ^ t ≠ 0 := by positivity
      have hmr : (m : ℝ) = (3 : ℝ) ^ t * (q : ℝ) + (k : ℝ) := by exact_mod_cast hdiv
      have hsub' : (3 : ℝ) ^ t * u - (2 : ℝ) ^ j * r = (m : ℝ) := hm.symm
      field_simp [h3r]
      linarith
    rw [hu_eq, QuotientAddGroup.mk_add]
    have hq0 : ((q : ℝ) : CircleT) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]; exact ⟨q, by simp⟩
    rw [hq0, add_zero]
  have hlip : ∀ k : Fin (3 ^ t),
      LipschitzWith (⟨(2 : ℝ) ^ j / (3 : ℝ) ^ t, by positivity⟩ : ℝ≥0) (f k) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ => ?_
    change dist (f k r₁) (f k r₂) ≤ ((2 : ℝ) ^ j / (3 : ℝ) ^ t) * dist r₁ r₂
    dsimp only [f]
    rw [dist_eq_norm, Real.dist_eq, ← QuotientAddGroup.mk_sub]
    have hsub_r : ((2 : ℝ) ^ j * r₁ + (k.1 : ℝ)) / (3 : ℝ) ^ t -
        ((2 : ℝ) ^ j * r₂ + (k.1 : ℝ)) / (3 : ℝ) ^ t =
        ((2 : ℝ) ^ j / (3 : ℝ) ^ t) * (r₁ - r₂) := by ring
    rw [hsub_r]
    calc ‖((((2 : ℝ) ^ j / (3 : ℝ) ^ t) * (r₁ - r₂) : ℝ) : CircleT)‖
        ≤ |((2 : ℝ) ^ j / (3 : ℝ) ^ t) * (r₁ - r₂)| := norm_mk_le_abs _
      _ = ((2 : ℝ) ^ j / (3 : ℝ) ^ t) * |r₁ - r₂| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
  calc dimH (piece N j t)
      ≤ dimH (⋃ k : Fin (3 ^ t), f k '' cantorSetReal N) := dimH_mono hsub
    _ = ⨆ k : Fin (3 ^ t), dimH (f k '' cantorSetReal N) := dimH_iUnion _
    _ ≤ ((N : ℝ≥0∞))⁻¹ := by
        refine iSup_le fun k => ?_
        exact ((hlip k).dimH_image_le (cantorSetReal N)).trans (dimH_cantorSetReal_le hN)

theorem dimH_mixedCantor_le {N : ℕ} (hN : 2 ≤ N) :
    dimH (mixedCantor N) ≤ ((N : ℝ≥0∞))⁻¹ := by
  unfold mixedCantor
  rw [dimH_iUnion]
  refine iSup_le fun j => ?_
  rw [dimH_iUnion]
  refine iSup_le fun _ => ?_
  rw [dimH_iUnion]
  refine iSup_le fun t => ?_
  rw [dimH_iUnion]
  refine iSup_le fun _ => dimH_piece_le hN

theorem dimH_mixedCantorSharp_le {N : ℕ} (hN : 2 ≤ N) :
    dimH (mixedCantorSharp N) ≤ ((N : ℝ≥0∞))⁻¹ := by
  -- Every x ∈ mixedCantorSharp N has 3 • x ∈ mixedCantor N ∪ (-mixedCantor N),
  -- so x lies in one of 3 translated copies of a 1/3-Lipschitz pullback!
  -- Even simpler: cover {x | 3 • x ∈ A} by 3 pieces of {x | 3 • x ∈ piece N j t} = piece N j (t + 1)
  -- and their negations!
  have hsub : mixedCantorSharp N ⊆
      (⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j (t + 1)) ∪
      Neg.neg '' (⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j (t + 1)) := by
    intro x hx
    rcases hx with hpos | ⟨y, hy, heq⟩
    · left
      unfold mixedCantor at hpos
      rcases Set.mem_iUnion₂.mp hpos with ⟨j, hj, hj_in⟩
      rcases Set.mem_iUnion₂.mp hj_in with ⟨t, ht, hxt⟩
      refine Set.mem_biUnion hj (Set.mem_biUnion ht ?_)
      show 3 ^ (t + 1) • x ∈ (fun z : CircleT => 2 ^ j • z) '' cantorSet N
      rw [pow_succ, mul_nsmul']
      exact hxt
    · right
      refine ⟨-x, ?_, neg_neg x⟩
      have h3neg : 3 • (-x) ∈ mixedCantor N := by
        rw [smul_neg, ← heq, neg_neg]; exact hy
      unfold mixedCantor at h3neg
      rcases Set.mem_iUnion₂.mp h3neg with ⟨j, hj, hj_in⟩
      rcases Set.mem_iUnion₂.mp hj_in with ⟨t, ht, hxt⟩
      refine Set.mem_biUnion hj (Set.mem_biUnion ht ?_)
      show 3 ^ (t + 1) • (-x) ∈ (fun z : CircleT => 2 ^ j • z) '' cantorSet N
      rw [pow_succ, mul_nsmul']
      exact hxt
  have hU_le : dimH (⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j (t + 1)) ≤
      ((N : ℝ≥0∞))⁻¹ := by
    rw [dimH_iUnion]; refine iSup_le fun j => ?_
    rw [dimH_iUnion]; refine iSup_le fun _ => ?_
    rw [dimH_iUnion]; refine iSup_le fun t => ?_
    rw [dimH_iUnion]; refine iSup_le fun _ => dimH_piece_le hN
  have hneg_lip : LipschitzWith 1 (Neg.neg : CircleT → CircleT) := by
    refine LipschitzWith.of_dist_le_mul fun a b => by simp
  calc dimH (mixedCantorSharp N)
      ≤ dimH ((⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j (t + 1)) ∪
          Neg.neg '' (⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j (t + 1))) :=
        dimH_mono hsub
    _ = max (dimH (⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j (t + 1)))
          (dimH (Neg.neg '' (⋃ j ∈ Finset.range N, ⋃ t ∈ Finset.range (j + 1), piece N j (t + 1)))) :=
        dimH_union _ _
    _ ≤ ((N : ℝ≥0∞))⁻¹ := max_le hU_le ((hneg_lip.dimH_image_le _).trans hU_le)

/-! ### Lower bound: `0 < μH[1/N] (cantorSet N)` and `dimH ≥ 1/N` -/

/-- Two distinct level-`m` prefixes separate their real Cantor cylinders by at least `(1/2) * (2^N)^(-m)`. -/
private lemma prefixReal_sep {N m : ℕ} (hN : 2 ≤ N) {a b : ℕ → Bool}
    (hne : ∃ k : Fin m, a k.1 ≠ b k.1) :
    ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ m ≤ |cantorReal N a - cantorReal N b| := by
  -- Find the FIRST index k0 < m where a k0 ≠ b k0.
  classical
  have hex : ∃ k : ℕ, k < m ∧ a k ≠ b k := by
    obtain ⟨⟨k, hk⟩, h⟩ := hne; exact ⟨k, hk, h⟩
  let k0 := Nat.find hex
  have hk0_spec := Nat.find_spec hex
  have hk0_lt : k0 < m := hk0_spec.1
  have hk0_ne : a k0 ≠ b k0 := hk0_spec.2
  have hpre : ∀ k < k0, a k = b k := fun k hk => by
    by_contra h
    exact Nat.find_min hex hk ⟨lt_trans hk hk0_lt, h⟩
  -- Split both sums at k0 + 1
  have hsep_k0 : ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) ≤ |cantorReal N a - cantorReal N b| := by
    have h1 := (summable_digitTerm hN a).sum_add_tsum_nat_add (k0 + 1)
    have h2 := (summable_digitTerm hN b).sum_add_tsum_nat_add (k0 + 1)
    have htail_a := cantorReal_sub_prefixReal hN (m := k0 + 1) (p := fun k => a k.1) (fun _ => rfl)
    have htail_b := cantorReal_sub_prefixReal hN (m := k0 + 1) (p := fun k => b k.1) (fun _ => rfl)
    have hsum_pre : ∑ i ∈ Finset.range k0, digitTerm N a i = ∑ i ∈ Finset.range k0, digitTerm N b i :=
      Finset.sum_congr rfl fun i hi => by simp [digitTerm, hpre i (Finset.mem_range.mp hi)]
    have hpref_diff :
        prefixReal N (k0 + 1) (fun k => a k.1) - prefixReal N (k0 + 1) (fun k => b k.1) =
        digitTerm N a k0 - digitTerm N b k0 := by
      have ha : prefixReal N (k0 + 1) (fun k => a k.1) = ∑ i ∈ Finset.range (k0 + 1), digitTerm N a i := by
        unfold prefixReal; rw [← Fin.sum_univ_eq_sum_range]; rfl
      have hb : prefixReal N (k0 + 1) (fun k => b k.1) = ∑ i ∈ Finset.range (k0 + 1), digitTerm N b i := by
        unfold prefixReal; rw [← Fin.sum_univ_eq_sum_range]; rfl
      rw [ha, hb, Finset.sum_range_succ, Finset.sum_range_succ, hsum_pre]; ring
    have h4 := two_pow_ge_four hN
    have hinv_le : ((2 : ℝ) ^ N - 1)⁻¹ ≤ (1 : ℝ) / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hpow_pos : (0 : ℝ) < (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) := pow_pos (inv_two_pow_pos N) _
    have hta_le : cantorReal N a - prefixReal N (k0 + 1) (fun k => a k.1) ≤
        ((1 : ℝ) / 3) * (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) := by nlinarith [htail_a.2]
    have htb_le : cantorReal N b - prefixReal N (k0 + 1) (fun k => b k.1) ≤
        ((1 : ℝ) / 3) * (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) := by nlinarith [htail_b.2]
    cases ha0 : a k0 <;> cases hb0 : b k0
    · exact (hk0_ne (by rw [ha0, hb0])).elim
    · -- a k0 = false, b k0 = true
      have hdt : digitTerm N a k0 - digitTerm N b k0 = -(((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) := by
        simp [digitTerm, ha0, hb0]
      have hba : ((2 : ℝ) / 3) * (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) ≤ cantorReal N b - cantorReal N a := by
        linarith [htail_a.1, htail_b.1, hta_le, hpref_diff, hdt]
      have hle_abs : cantorReal N b - cantorReal N a ≤ |cantorReal N a - cantorReal N b| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · -- a k0 = true, b k0 = false
      have hdt : digitTerm N a k0 - digitTerm N b k0 = (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) := by
        simp [digitTerm, ha0, hb0]
      have hab : ((2 : ℝ) / 3) * (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) ≤ cantorReal N a - cantorReal N b := by
        linarith [htail_a.1, htail_b.1, htb_le, hpref_diff, hdt]
      have hle_abs : cantorReal N a - cantorReal N b ≤ |cantorReal N a - cantorReal N b| :=
        le_abs_self _
      linarith
    · exact (hk0_ne (by rw [ha0, hb0])).elim
  have hpow_mono : (((2 : ℝ) ^ N)⁻¹) ^ m ≤ (((2 : ℝ) ^ N)⁻¹) ^ (k0 + 1) :=
    pow_le_pow_of_le_one (inv_two_pow_pos N).le (inv_two_pow_lt_one hN).le (by omega)
  linarith

/-- On `cantorSetReal N ⊆ [0, 1/3]`, circle distance equals real distance. -/
private lemma circle_dist_eq_real_dist {N : ℕ} (hN : 2 ≤ N) (a b : ℕ → Bool) :
    dist ((cantorReal N a : ℝ) : CircleT) ((cantorReal N b : ℝ) : CircleT) =
      |cantorReal N a - cantorReal N b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  apply norm_mk_eq_abs_of_le_half
  have ha0 := cantorReal_nonneg (N := N) a
  have ha1 := cantorReal_le_one_third hN a
  have hb0 := cantorReal_nonneg (N := N) b
  have hb1 := cantorReal_le_one_third hN b
  rw [abs_le]; constructor <;> linarith

/-- Finite covering bound for `cantorSet N`: if `cantorSet N ⊆ ⋃ i ∈ s, J i` with
`∀ i ∈ s, diam (J i) < (1/2) * (2^N)^(-m_i)`, then `1 ≤ ∑ i ∈ s, 2^(-m_i)`. -/
theorem cantorSet_finite_covering_bound {N : ℕ} (hN : 2 ≤ N) {ι : Type*} (s : Finset ι)
    (J : ι → Set CircleT) (m : ι → ℕ)
    (hcov : cantorSet N ⊆ ⋃ i ∈ s, J i)
    (hdiam : ∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y < ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ (m i)) :
    (1 : ℝ) ≤ ∑ i ∈ s, ((2 : ℝ)⁻¹) ^ (m i) := by
  classical
  let M : ℕ := s.sup m
  -- Each p : Fin M → Bool gives a canonical point a_p ∈ cantorSet N
  let pt : (Fin M → Bool) → CircleT := fun p =>
    ((cantorReal N (fun k => if hk : k < M then p ⟨k, hk⟩ else false) : ℝ) : CircleT)
  have hpt_mem : ∀ p : Fin M → Bool, pt p ∈ cantorSet N := fun p =>
    ⟨_, ⟨_, rfl⟩, rfl⟩
  -- For each i ∈ s, the set of p with pt p ∈ J i has cardinality ≤ 2^(M - m i)
  have hcard_i : ∀ i ∈ s,
      (Finset.univ.filter (fun p : Fin M → Bool => pt p ∈ J i)).card ≤ 2 ^ (M - m i) := by
    intro i hi
    let S_i := Finset.univ.filter (fun p : Fin M → Bool => pt p ∈ J i)
    by_cases hS : S_i.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hS
      have hp₀_J : pt p₀ ∈ J i := (Finset.mem_filter.mp hp₀).2
      have hmi_le : m i ≤ M := Finset.le_sup hi
      -- Every p ∈ S_i agrees with p₀ on all indices < m i!
      have hagree : ∀ p ∈ S_i, ∀ k : Fin (m i), p ⟨k.1, lt_of_lt_of_le k.2 hmi_le⟩ =
          p₀ ⟨k.1, lt_of_lt_of_le k.2 hmi_le⟩ := by
        intro p hp k
        by_contra hne
        have hp_J : pt p ∈ J i := (Finset.mem_filter.mp hp).2
        have hlt := hdiam i hi (pt p) hp_J (pt p₀) hp₀_J
        have hge : ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ (m i) ≤ dist (pt p) (pt p₀) := by
          dsimp only [pt]
          rw [circle_dist_eq_real_dist hN]
          apply prefixReal_sep hN
          refine ⟨k, ?_⟩
          simp [lt_of_lt_of_le k.2 hmi_le, hne]
        linarith
      -- Map S_i injectively into (Fin (M - m i) → Bool) by reading indices [m i, M)
      let proj : (Fin M → Bool) → (Fin (M - m i) → Bool) :=
        fun p r => p ⟨m i + r.1, by omega⟩
      have hinj : Set.InjOn proj (S_i : Set (Fin M → Bool)) := by
        intro p₁ hp₁ p₂ hp₂ hproj
        funext ⟨k, hk⟩
        by_cases hkm : k < m i
        · have h1 := hagree p₁ hp₁ ⟨k, hkm⟩
          have h2 := hagree p₂ hp₂ ⟨k, hkm⟩
          exact h1.trans h2.symm
        · have hsub : k - m i < M - m i := by omega
          have h := congrFun hproj ⟨k - m i, hsub⟩
          dsimp only [proj] at h
          have heq : m i + (k - m i) = k := by omega
          simpa [heq] using h
      calc S_i.card = (S_i.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (M - m i) → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ (M - m i) := by simp
    · change S_i.card ≤ 2 ^ (M - m i); rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
  -- Every p : Fin M → Bool is covered by some i ∈ s
  have huniv_sub : (Finset.univ : Finset (Fin M → Bool)) ⊆
      s.biUnion (fun i => Finset.univ.filter (fun p : Fin M → Bool => pt p ∈ J i)) := by
    intro p _
    have hmem := hcov (hpt_mem p)
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, hpJ⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpJ⟩⟩
  have hcount : (2 : ℕ) ^ M ≤ ∑ i ∈ s, 2 ^ (M - m i) := by
    calc (2 : ℕ) ^ M = (Finset.univ : Finset (Fin M → Bool)).card := by simp
      _ ≤ (s.biUnion (fun i => Finset.univ.filter (fun p : Fin M → Bool => pt p ∈ J i))).card :=
            Finset.card_le_card huniv_sub
      _ ≤ ∑ i ∈ s, (Finset.univ.filter (fun p : Fin M → Bool => pt p ∈ J i)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ i ∈ s, 2 ^ (M - m i) := Finset.sum_le_sum hcard_i
  have hcount_r : ((2 : ℝ) ^ M) ≤ ∑ i ∈ s, (2 : ℝ) ^ (M - m i) := by exact_mod_cast hcount
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hdiv := div_le_div_of_nonneg_right hcount_r h2M_pos.le
  rw [div_self h2M_pos.ne', Finset.sum_div] at hdiv
  refine hdiv.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hmi : m i ≤ M := Finset.le_sup hi
  have hsplit : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - m i) * (2 : ℝ) ^ (m i) := by
    rw [← pow_add, Nat.sub_add_cancel hmi]
  rw [hsplit, inv_pow]
  have hne1 : (2 : ℝ) ^ (M - m i) ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ (m i) ≠ 0 := by positivity
  field_simp [hne1, hne2]

/-- Exact positive `(1 / N)`-dimensional Hausdorff measure of `cantorSet N`:
for every `N ≥ 2`, `1 / 8 ≤ μH[1 / N] (cantorSet N)`. -/
theorem hausdorffMeasure_cantorSet_ge {N : ℕ} (hN : 2 ≤ N) :
    ENNReal.ofReal ((1 : ℝ) / 8) ≤ μH[((N : ℝ))⁻¹] (cantorSet N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hσ_pos : (0 : ℝ) < ((N : ℝ))⁻¹ := inv_pos.mpr hNpos
  have hσ_le_half : ((N : ℝ))⁻¹ ≤ (1 : ℝ) / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hN)
  have hσ_le_one : ((N : ℝ))⁻¹ ≤ 1 := by linarith
  have hfour_rpow : (4 : ℝ) ^ ((N : ℝ))⁻¹ ≤ 2 := by
    have h1 : (4 : ℝ) ^ ((N : ℝ))⁻¹ ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_le_half
    have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one ?_
  refine le_iInf₂ fun t ht_cov => le_iInf fun _ => ?_
  by_contra hlt
  push Not at hlt
  have hsum_ne_top : (∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ ((N : ℝ))⁻¹) ≠ ⊤ :=
    ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  let δn : ℕ → ℝ := fun n =>
    (Metric.ediam (t n)).toReal + ((1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))) ^ N
  have hδn_pos : ∀ n, 0 < δn n := by
    intro n; dsimp only [δn]
    have : 0 ≤ (Metric.ediam (t n)).toReal := ENNReal.toReal_nonneg
    positivity
  classical
  have hpow_add_ge : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → ∀ k : ℕ, 1 ≤ k → x ^ k + y ^ k ≤ (x + y) ^ k := by
    intro x y hx hy k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have ih' := ih (by omega)
        have h1 : (x + y) ^ (k + 1) = (x + y) ^ k * x + (x + y) ^ k * y := by rw [pow_succ]; ring
        have h2 : x ^ k ≤ (x + y) ^ k := pow_le_pow_left₀ hx (by linarith) k
        have h3 : y ^ k ≤ (x + y) ^ k := pow_le_pow_left₀ hy (by linarith) k
        rw [h1, pow_succ, pow_succ]
        nlinarith
  have hsubadd : ∀ n, (δn n) ^ ((N : ℝ))⁻¹ ≤
      ((Metric.ediam (t n)).toReal) ^ ((N : ℝ))⁻¹ + (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1)) := by
    intro n
    let a : ℝ := (Metric.ediam (t n)).toReal
    let b : ℝ := (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))
    have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
    have hb_nn : 0 ≤ b := by positivity
    have hpow_ge : a + b ^ N ≤ (a ^ ((N : ℝ))⁻¹ + b) ^ N := by
      have ha_eq : (a ^ ((N : ℝ))⁻¹) ^ N = a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha_nn, inv_mul_cancel₀ hNpos.ne', Real.rpow_one]
      have hbin := hpow_add_ge (a ^ ((N : ℝ))⁻¹) b (Real.rpow_nonneg ha_nn _) hb_nn N (by omega)
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_ge hσ_pos.le
    have hrhs : ((a ^ ((N : ℝ))⁻¹ + b) ^ N) ^ ((N : ℝ))⁻¹ = a ^ ((N : ℝ))⁻¹ + b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hNpos.ne', Real.rpow_one]
    rwa [hrhs] at hrpow
  let U : ℕ → Set CircleT := fun n =>
    if h : (t n).Nonempty then Metric.ball h.choose (δn n) else ∅
  have hU_open : ∀ n, IsOpen (U n) := by
    intro n; dsimp only [U]; split_ifs; exact Metric.isOpen_ball; exact isOpen_empty
  have hU_cov : cantorSet N ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (ht_cov hx)
    have hne : (t n).Nonempty := ⟨x, hxn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    dsimp only [U]
    rw [dif_pos hne, Metric.mem_ball]
    have hed_ne : Metric.ediam (t n) ≠ ⊤ := by
      have h1 : Metric.ediam (t n) ^ ((N : ℝ))⁻¹ ≠ ⊤ := by
        have := ne_top_of_le_ne_top hsum_ne_top (ENNReal.le_tsum n)
        rwa [ciSup_pos hne] at this
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos hσ_pos] at h1
      exact h1 rfl
    have hdist_le : dist x hne.choose ≤ (Metric.ediam (t n)).toReal := by
      have h2 := Metric.edist_le_ediam_of_mem hxn hne.choose_spec
      rw [← ENNReal.ofReal_le_iff_le_toReal hed_ne, ← edist_dist]
      exact h2
    have heps_pos : 0 < ((1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))) ^ N := by positivity
    dsimp only [δn]
    linarith
  obtain ⟨F, hF_cov⟩ := (isCompact_cantorSet hN).elim_finite_subcover U hU_open hU_cov
  let F' := F.filter (fun n => (t n).Nonempty)
  have hF'_cov : cantorSet N ⊆ ⋃ n ∈ F', U n := by
    intro x hx
    obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
    have hne : (t n).Nonempty := by
      by_contra hnot
      dsimp only [U] at hxn; rw [dif_neg hnot] at hxn; exact hxn
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnF, hne⟩, hxn⟩
  -- Sum of `((ediam (t n)).toReal)^(1/N)` over `F'` is strictly `< 1/8`.
  have hsum_F' : ∑ n ∈ F', ((Metric.ediam (t n)).toReal) ^ ((N : ℝ))⁻¹ < (1 : ℝ) / 8 := by
    have hfin : (∑ n ∈ F', ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ ((N : ℝ))⁻¹) <
        ENNReal.ofReal ((1 : ℝ) / 8) :=
      lt_of_le_of_lt (sum_le_tsum F') hlt
    have hne_i : ∀ n ∈ F', (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ ((N : ℝ))⁻¹) ≠ ⊤ := fun n _ =>
      ne_top_of_le_ne_top hsum_ne_top
        (le_tsum (fun n => ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ ((N : ℝ))⁻¹) n)
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hfin
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_sum hne_i] at h1
    refine lt_of_eq_of_lt ?_ h1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hne : (t n).Nonempty := (Finset.mem_filter.mp hn).2
    rw [ciSup_pos hne, ENNReal.toReal_rpow]
  -- Sum of `1 / (16 * 2^(n+1))` over `F'` is `≤ 1 / 16`.
  have hgeom_F' : ∑ n ∈ F', (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1)) ≤ (1 : ℝ) / 16 := by
    have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))) := by
      have : (fun n : ℕ => (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))) =
          fun n => ((1 : ℝ) / 32) * ((2 : ℝ)⁻¹) ^ n := by
        ext n; rw [pow_succ, inv_pow]; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hle := hsumm.sum_le_tsum F' (fun n _ => by positivity)
    have htsum : (∑' n : ℕ, (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))) = (1 : ℝ) / 16 := by
      have : (fun n : ℕ => (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))) =
          fun n => ((1 : ℝ) / 32) * ((2 : ℝ)⁻¹) ^ n := by
        ext n; rw [pow_succ, inv_pow]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    linarith
  have h4sum_lt : 4 * ∑ n ∈ F', (δn n) ^ ((N : ℝ))⁻¹ < 1 := by
    have h1 : ∑ n ∈ F', (δn n) ^ ((N : ℝ))⁻¹ ≤
        ∑ n ∈ F', (((Metric.ediam (t n)).toReal) ^ ((N : ℝ))⁻¹ + (1 : ℝ) / (16 * (2 : ℝ) ^ (n + 1))) :=
      Finset.sum_le_sum fun n _ => hsubadd n
    rw [Finset.sum_add_distrib] at h1
    linarith
  by_cases hbig : ∃ n ∈ F', (1 : ℝ) / 2 ≤ 2 * δn n
  · obtain ⟨n, hnF', hbig_n⟩ := hbig
    have h1 : (1 : ℝ) / 4 ≤ δn n := by linarith
    have h2 : ((1 : ℝ) / 4) ^ ((N : ℝ))⁻¹ ≤ (δn n) ^ ((N : ℝ))⁻¹ :=
      Real.rpow_le_rpow (by norm_num) h1 hσ_pos.le
    have h3 : (1 : ℝ) / 2 ≤ ((1 : ℝ) / 4) ^ ((N : ℝ))⁻¹ := by
      rw [one_div (4 : ℝ), Real.inv_rpow (by norm_num), ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hfour_rpow
    have hterm_le : (δn n) ^ ((N : ℝ))⁻¹ ≤ ∑ k ∈ F', (δn k) ^ ((N : ℝ))⁻¹ :=
      Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hδn_pos k).le _) hnF'
    linarith
  · push Not at hbig
    have hm_exists : ∀ n ∈ F', ∃ m : ℕ,
        2 * δn n < ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ m ∧
        ((2 : ℝ)⁻¹) ^ m ≤ 4 * (δn n) ^ ((N : ℝ))⁻¹ := by
      intro n hn
      have hlt_half : 2 * δn n < (1 : ℝ) / 2 := hbig n hn
      have hpos : 0 < 2 * δn n := by linarith [hδn_pos n]
      have hex_ge : ∃ k : ℕ, ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ k ≤ 2 * δn n := by
        have htend : Filter.Tendsto (fun k : ℕ => ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ k)
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_two_pow_pos N).le
            (inv_two_pow_lt_one hN)).const_mul ((1 : ℝ) / 2)
        obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend (2 * δn n) hpos
        specialize hk k le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
        exact ⟨k, hk.le⟩
      let k := Nat.find hex_ge
      have hk_spec : ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ k ≤ 2 * δn n := Nat.find_spec hex_ge
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, pow_zero, mul_one] at hk_spec
        linarith
      refine ⟨k - 1, ?_, ?_⟩
      · exact lt_of_not_ge (Nat.find_min hex_ge (show k - 1 < k by omega))
      · have hle4 : (((2 : ℝ) ^ N)⁻¹) ^ k ≤ 4 * δn n := by linarith
        have hrpow := Real.rpow_le_rpow (by positivity) hle4 hσ_pos.le
        have hlhs : ((((2 : ℝ) ^ N)⁻¹) ^ k) ^ ((N : ℝ))⁻¹ = ((2 : ℝ)⁻¹) ^ k := by
          rw [← inv_pow (2 : ℝ) N, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ)⁻¹) (N * k),
            ← Real.rpow_mul (by norm_num)]
          push_cast
          have : (N : ℝ) * (k : ℝ) * (N : ℝ)⁻¹ = (k : ℝ) := by field_simp [hNpos.ne']
          rw [this, Real.rpow_natCast]
        rw [hlhs, Real.mul_rpow (by norm_num) (hδn_pos n).le] at hrpow
        have hstep : ((2 : ℝ)⁻¹) ^ (k - 1) = 2 * ((2 : ℝ)⁻¹) ^ k := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk1, pow_succ]
          ring
        rw [hstep]
        have hmul := mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 2)
        have h4 : 2 * ((4 : ℝ) ^ ((N : ℝ))⁻¹ * (δn n) ^ ((N : ℝ))⁻¹) ≤ 4 * (δn n) ^ ((N : ℝ))⁻¹ := by
          nlinarith [Real.rpow_nonneg (hδn_pos n).le ((N : ℝ))⁻¹]
        exact hmul.trans h4
    choose m hm_lt hm_le using hm_exists
    let m' : ℕ → ℕ := fun n => if hn : n ∈ F' then m n hn else 0
    have hdiam_U : ∀ n ∈ F', ∀ x ∈ U n, ∀ y ∈ U n,
        dist x y < ((1 : ℝ) / 2) * (((2 : ℝ) ^ N)⁻¹) ^ (m' n) := by
      intro n hn x hx y hy
      have hne : (t n).Nonempty := (Finset.mem_filter.mp hn).2
      dsimp only [U] at hx hy
      rw [dif_pos hne, Metric.mem_ball] at hx hy
      have htri : dist x y < 2 * δn n := by
        calc dist x y ≤ dist x hne.choose + dist hne.choose y := dist_triangle _ _ _
          _ = dist x hne.choose + dist y hne.choose := by rw [dist_comm hne.choose y]
          _ < δn n + δn n := add_lt_add hx hy
          _ = 2 * δn n := by ring
      have hm_eq : m' n = m n hn := dif_pos hn
      rw [hm_eq]
      exact htri.trans (hm_lt n hn)
    have hcov_ge := cantorSet_finite_covering_bound hN F' U m' hF'_cov hdiam_U
    have hsum_le : ∑ n ∈ F', ((2 : ℝ)⁻¹) ^ (m' n) ≤ 4 * ∑ n ∈ F', (δn n) ^ ((N : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hm_eq : m' n = m n hn := dif_pos hn
      rw [hm_eq]
      exact hm_le n hn
    linarith

theorem dimH_cantorSet_ge {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ≥0∞))⁻¹ ≤ dimH (cantorSet N) := by
  let d : ℝ≥0 := ((N : ℝ≥0))⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd_coe : (d : ℝ) = ((N : ℝ))⁻¹ := by simp [d]
  have hpos : 0 < μH[(d : ℝ)] (cantorSet N) := by
    rw [hd_coe]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) (hausdorffMeasure_cantorSet_ge hN)
  have hle : (d : ℝ≥0∞) ≤ dimH (cantorSet N) := le_dimH_of_hausdorffMeasure_ne_zero hpos.ne'
  have hd_enn : (d : ℝ≥0∞) = ((N : ℝ≥0∞))⁻¹ := by
    have hne : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [d, ENNReal.coe_inv hne]
  rwa [hd_enn] at hle

/-- **Exact Hausdorff dimension `1 / N` for `K_N` (`∀ N ≥ 2`).** -/
theorem mixedCantor_dimH_eq_inv {N : ℕ} (hN : 2 ≤ N) :
    dimH (mixedCantor N) = ((N : ℝ≥0∞))⁻¹ :=
  le_antisymm (dimH_mixedCantor_le hN)
    ((dimH_cantorSet_ge hN).trans (dimH_mono (cantorSet_subset_mixedCantor hN)))

/-- **Exact Hausdorff dimension `1 / N` for `K_N^♯` (`∀ N ≥ 2`).** -/
theorem mixedCantorSharp_dimH_eq_inv {N : ℕ} (hN : 2 ≤ N) :
    dimH (mixedCantorSharp N) = ((N : ℝ≥0∞))⁻¹ := by
  refine le_antisymm (dimH_mixedCantorSharp_le hN) ?_
  have hsub : cantorSet N ⊆ (fun x : CircleT => 3 • x) '' mixedCantorSharp N := by
    intro y hy
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h3 : (3 : ℕ) • ((r / 3 : ℝ) : CircleT) = (r : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      have : ((3 : ℕ) : ℝ) * (r / 3) = r := by ring
      rw [this]
    refine ⟨((r / 3 : ℝ) : CircleT), ?_, ?_⟩
    · show (3 : ℕ) • ((r / 3 : ℝ) : CircleT) ∈ mixedCantor N ∪ Neg.neg '' mixedCantor N
      rw [h3]
      exact Or.inl (cantorSet_subset_mixedCantor hN hy)
    · exact h3
  have hlip3 : LipschitzWith 3 (fun x : CircleT => 3 • x) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change dist (3 • a) (3 • b) ≤ 3 * dist a b
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    calc ‖3 • (a - b)‖ = ‖(a - b) + (a - b) + (a - b)‖ := by rw [show 3 • (a - b) = (a - b) + (a - b) + (a - b) by abel]
      _ ≤ ‖(a - b) + (a - b)‖ + ‖a - b‖ := norm_add_le _ _
      _ ≤ (‖a - b‖ + ‖a - b‖) + ‖a - b‖ := by linarith [norm_add_le (a - b) (a - b)]
      _ = 3 * ‖a - b‖ := by ring
  calc ((N : ℝ≥0∞))⁻¹ ≤ dimH (cantorSet N) := dimH_cantorSet_ge hN
    _ ≤ dimH ((fun x : CircleT => 3 • x) '' mixedCantorSharp N) := dimH_mono hsub
    _ ≤ dimH (mixedCantorSharp N) := hlip3.dimH_image_le (mixedCantorSharp N)

private lemma inv_nat_lt_one {N : ℕ} (hN : 2 ≤ N) : ((N : ℝ≥0∞))⁻¹ < 1 := by
  rw [ENNReal.inv_lt_one]
  exact_mod_cast (by omega : 1 < N)

/-- Both `K_N` and `K_N^♯` have `1`-dimensional Hausdorff measure zero (`μH[1] = 0`). -/
theorem mixedCantor_hausdorffMeasure_one_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    μH[(1 : ℝ)] (mixedCantor N) = 0 := by
  have h : dimH (mixedCantor N) < ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [mixedCantor_dimH_eq_inv hN, ENNReal.coe_one]
    exact inv_nat_lt_one hN
  simpa using hausdorffMeasure_of_dimH_lt h

theorem mixedCantorSharp_hausdorffMeasure_one_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    μH[(1 : ℝ)] (mixedCantorSharp N) = 0 := by
  have h : dimH (mixedCantorSharp N) < ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [mixedCantorSharp_dimH_eq_inv hN, ENNReal.coe_one]
    exact inv_nat_lt_one hN
  simpa using hausdorffMeasure_of_dimH_lt h

/-- Any nonempty open subset of `𝕋` has Hausdorff dimension `1`. -/
private lemma dimH_eq_one_of_nonempty_open {U : Set CircleT} (hU : IsOpen U) (hne : U.Nonempty) :
    dimH U = 1 := by
  refine le_antisymm (dimH_le_one U) ?_
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  let ε : ℝ := min (r / 2) (1 / 4)
  have hε_pos : 0 < ε := by positivity
  have hsub : ((↑) : ℝ → CircleT) '' Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have h1 : |t - t₀| < ε := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact (norm_mk_le_abs (t - t₀)).trans_lt (h1.trans h2)
  have hIoo_dim : dimH (Set.Ioo (t₀ - ε) (t₀ + ε)) = 1 := by
    have hnhds : Set.Ioo (t₀ - ε) (t₀ + ε) ∈ nhds t₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    simpa using Real.dimH_of_mem_nhds hnhds
  have hanti : AntilipschitzWith 1 (fun t : Set.Ioo (t₀ - ε) (t₀ + ε) => ((t.1 : ℝ) : CircleT)) := by
    refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have hab : |a.1 - b.1| ≤ 1 / 2 := by
      have ha := a.2; have hb := b.2
      have hε4 : ε ≤ 1 / 4 := min_le_right _ _
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [norm_mk_eq_abs_of_le_half hab]
  have hdim_img : dimH (Set.Ioo (t₀ - ε) (t₀ + ε)) ≤
      dimH (((↑) : ℝ → CircleT) '' Set.Ioo (t₀ - ε) (t₀ + ε)) := by
    have hrng : Set.range (fun t : Set.Ioo (t₀ - ε) (t₀ + ε) => ((t.1 : ℝ) : CircleT)) =
        ((↑) : ℝ → CircleT) '' Set.Ioo (t₀ - ε) (t₀ + ε) := by
      ext y; simp [Set.mem_image]
    rw [← hrng]
    have h1 := hanti.dimH_preimage_le (Set.range (fun t : Set.Ioo (t₀ - ε) (t₀ + ε) => ((t.1 : ℝ) : CircleT)))
    have hpre : (fun t : Set.Ioo (t₀ - ε) (t₀ + ε) => ((t.1 : ℝ) : CircleT)) ⁻¹'
        Set.range (fun t : Set.Ioo (t₀ - ε) (t₀ + ε) => ((t.1 : ℝ) : CircleT)) = Set.univ :=
      Set.preimage_range _
    rw [hpre] at h1
    have huniv : dimH (Set.univ : Set (Set.Ioo (t₀ - ε) (t₀ + ε))) = dimH (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
      have hiso : Isometry (Subtype.val : Set.Ioo (t₀ - ε) (t₀ + ε) → ℝ) := Isometry.of_dist_eq fun _ _ => rfl
      have := hiso.dimH_image Set.univ
      rw [Set.image_univ, Subtype.range_coe] at this
      exact this.symm
    rwa [huniv] at h1
  calc (1 : ℝ≥0∞) = dimH (Set.Ioo (t₀ - ε) (t₀ + ε)) := hIoo_dim.symm
    _ ≤ dimH (((↑) : ℝ → CircleT) '' Set.Ioo (t₀ - ε) (t₀ + ε)) := hdim_img
    _ ≤ dimH U := dimH_mono hsub

/-- Both `K_N` and `K_N^♯` are nowhere dense (`interior = ∅`). -/
theorem mixedCantor_interior_eq_empty {N : ℕ} (hN : 2 ≤ N) :
    interior (mixedCantor N) = ∅ := by
  by_contra hne
  have hne' : (interior (mixedCantor N)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : dimH (interior (mixedCantor N)) = 1 :=
    dimH_eq_one_of_nonempty_open isOpen_interior hne'
  have hle : dimH (interior (mixedCantor N)) ≤ dimH (mixedCantor N) :=
    dimH_mono interior_subset
  rw [h1, mixedCantor_dimH_eq_inv hN] at hle
  exact (inv_nat_lt_one hN).not_ge hle

theorem mixedCantorSharp_interior_eq_empty {N : ℕ} (hN : 2 ≤ N) :
    interior (mixedCantorSharp N) = ∅ := by
  by_contra hne
  have hne' : (interior (mixedCantorSharp N)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : dimH (interior (mixedCantorSharp N)) = 1 :=
    dimH_eq_one_of_nonempty_open isOpen_interior hne'
  have hle : dimH (interior (mixedCantorSharp N)) ≤ dimH (mixedCantorSharp N) :=
    dimH_mono interior_subset
  rw [h1, mixedCantorSharp_dimH_eq_inv hN] at hle
  exact (inv_nat_lt_one hN).not_ge hle

/-- **Every nonempty closed five-slot sub-survivor inside `K_N^♯` is strictly mixed**
(neither `AntipodalFree` nor `Symmetric`), proving Zorn minimalization cannot restore `dimH = 1`. -/
theorem subsurvivor_not_pure_of_subset_mixedCantorSharp {N : ℕ} (hN : 2 ≤ N)
    {L : Set CircleT} (hLclosed : IsClosed L) (hLne : L.Nonempty)
    (hLsurv : FiveSlotSurvivor L) (hLsub : L ⊆ mixedCantorSharp N) :
    ¬ AntipodalFree L ∧ ¬ Symmetric L := by
  have hdim_lt : dimH L < 1 :=
    lt_of_le_of_lt ((dimH_mono hLsub).trans_eq (mixedCantorSharp_dimH_eq_inv hN)) (inv_nat_lt_one hN)
  constructor
  · intro haf
    exact hdim_lt.ne (dimH_eq_one_of_antipodalFree hLclosed hLne hLsurv haf)
  · intro hsym
    exact hdim_lt.ne (dimH_eq_one_of_symmetric hLclosed hLne hLsurv hsym)

/-- **Zero Dimension Infimum Theorem:** For every `ε > 0`, there exists a nonempty compact,
nowhere-dense, `μH[1]`-null, reflection-invariant, `120°`-rotation-invariant five-slot survivor
`K ⊆ 𝕋` with `0 < dimH K < ε` (and every closed sub-survivor strictly mixed). -/
theorem exists_mixed_fiveSlotSurvivor_dimH_lt {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set CircleT,
      IsCompact K ∧ K.Nonempty ∧ FiveSlotSurvivor K ∧
      ReflectionInvariant K ∧ RotationInvariant120 K ∧
      interior K = ∅ ∧ μH[(1 : ℝ)] K = 0 ∧
      0 < dimH K ∧ dimH K < ε := by
  obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr_r : (0 : ℝ) < (r : ℝ) := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr_pos
    exact_mod_cast this
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((r : ℝ)⁻¹)
  let N : ℕ := max 2 N0
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hinv_lt_r : ((N : ℝ))⁻¹ < (r : ℝ) := by
    have h1 : (r : ℝ)⁻¹ < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
    exact (inv_lt_comm₀ hr_r hNpos).mp h1
  have hinv_lt_ε : ((N : ℝ≥0∞))⁻¹ < ε := by
    have h1 : ENNReal.ofReal ((N : ℝ)⁻¹) < ENNReal.ofReal (r : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hr_r).mpr hinv_lt_r
    have h2 : ENNReal.ofReal ((N : ℝ)⁻¹) = ((N : ℝ≥0∞))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hNpos]; simp
    have h3 : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    rw [h2, h3] at h1
    exact h1.trans hr_lt
  have hinv_pos : (0 : ℝ≥0∞) < ((N : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.inv_pos]; exact ENNReal.natCast_ne_top N
  exact ⟨mixedCantorSharp N, isCompact_mixedCantorSharp hN2, mixedCantorSharp_nonempty hN2,
    mixedCantorSharp_fiveSlotSurvivor hN2, mixedCantorSharp_reflectionInvariant,
    mixedCantorSharp_rotation120, mixedCantorSharp_interior_eq_empty hN2,
    mixedCantorSharp_hausdorffMeasure_one_eq_zero hN2,
    by rw [mixedCantorSharp_dimH_eq_inv hN2]; exact hinv_pos,
    by rw [mixedCantorSharp_dimH_eq_inv hN2]; exact hinv_lt_ε⟩

/-! ## Section 4: Universal Covering Lower Bound for Arbitrary Mixed Survivors (`48^(M+1) * δ ≥ 1`) -/

private def slotSlope : Fin 5 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 3

private lemma slotSlope_pos (i : Fin 5) : 0 < slotSlope i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => norm_num [slotSlope]

private lemma slotSlope_le_three (i : Fin 5) : slotSlope i ≤ 3 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => norm_num [slotSlope]

private lemma lipschitz_slot (i : Fin 5) (w₁ w₂ : CircleT) :
    dist (slot i w₁) (slot i w₂) ≤ 3 * dist w₁ w₂ := by
  have h2 : dist (2 • w₁) (2 • w₂) ≤ 2 * dist w₁ w₂ := by
    have := lipschitzWith_two_nsmul.dist_le_mul w₁ w₂; simpa using this
  have h3 : dist (3 • w₁) (3 • w₂) ≤ 3 * dist w₁ w₂ := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    calc ‖3 • (w₁ - w₂)‖ = ‖(w₁ - w₂) + (w₁ - w₂) + (w₁ - w₂)‖ := by
            rw [show 3 • (w₁ - w₂) = (w₁ - w₂) + (w₁ - w₂) + (w₁ - w₂) by abel]
      _ ≤ ‖(w₁ - w₂) + (w₁ - w₂)‖ + ‖w₁ - w₂‖ := norm_add_le _ _
      _ ≤ (‖w₁ - w₂‖ + ‖w₁ - w₂‖) + ‖w₁ - w₂‖ := by linarith [norm_add_le (w₁ - w₂) (w₁ - w₂)]
      _ = 3 * ‖w₁ - w₂‖ := by ring
  match i with
  | ⟨0, _⟩ => change dist (2 • w₁) (2 • w₂) ≤ 3 * dist w₁ w₂; linarith [dist_nonneg (x := w₁) (y := w₂)]
  | ⟨1, _⟩ => change dist w₁ w₂ ≤ 3 * dist w₁ w₂; linarith [dist_nonneg (x := w₁) (y := w₂)]
  | ⟨2, _⟩ => change dist (w₁ + half) (w₂ + half) ≤ 3 * dist w₁ w₂
              rw [dist_add_right]; linarith [dist_nonneg (x := w₁) (y := w₂)]
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => change dist (3 • w₁ + half) (3 • w₂ + half) ≤ 3 * dist w₁ w₂
              rw [dist_add_right]; exact h3

/-- Given `slot i w` and `y` within distance `d`, we can move `w` by at most `d` to land `slot i w' = y`. -/
private lemma exists_slot_lift_close (i : Fin 5) (w y : CircleT) :
    ∃ w' : CircleT, slot i w' = y ∧ dist w' w ≤ dist y (slot i w) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y - slot i w)
  let t' : ℝ := t - (round t : ℝ)
  have hmk : (t' : CircleT) = y - slot i w := by
    have hround : (((round t : ℤ) : ℝ) : CircleT) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]; exact ⟨round t, by simp⟩
    have : (t' : CircleT) = (t : CircleT) - (((round t : ℤ) : ℝ) : CircleT) := by
      simp [t', QuotientAddGroup.mk_sub]
    rw [this, hround, sub_zero, ht]
  have hnorm : |t'| = dist y (slot i w) := by
    rw [dist_eq_norm, ← ht, UnitAddCircle.norm_eq]
  let a : ℕ := slotSlope i
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast slotSlope_pos i
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast slotSlope_pos i
  let w' : CircleT := w + ((t' / (a : ℝ) : ℝ) : CircleT)
  refine ⟨w', ?_, ?_⟩
  · have hmul : a • ((t' / (a : ℝ) : ℝ) : CircleT) = (t' : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      have : ((a : ℝ) * (t' / (a : ℝ))) = t' := by field_simp [ha_pos.ne']
      rw [this]
    have hslot_add : slot i w' = slot i w + a • ((t' / (a : ℝ) : ℝ) : CircleT) := by
      dsimp only [w', a]
      match i with
      | ⟨0, _⟩ => change 2 • (w + _) = 2 • w + 2 • _; rw [smul_add]
      | ⟨1, _⟩ => change w + _ = w + 1 • _; rw [one_nsmul]
      | ⟨2, _⟩ => change (w + _) + half = (w + half) + 1 • _; rw [one_nsmul]; abel
      | ⟨3, _⟩ => change 3 • (w + _) = 3 • w + 3 • _; rw [smul_add]
      | ⟨4, _⟩ => change 3 • (w + _) + half = (3 • w + half) + 3 • _; rw [smul_add]; abel
    rw [hslot_add, hmul, hmk, add_sub_cancel]
  · rw [dist_eq_norm]
    have hsub : w' - w = ((t' / (a : ℝ) : ℝ) : CircleT) := by dsimp only [w']; abel
    rw [hsub]
    calc ‖((t' / (a : ℝ) : ℝ) : CircleT)‖
        ≤ |t' / (a : ℝ)| := norm_mk_le_abs _
      _ = |t'| / (a : ℝ) := by rw [abs_div, abs_of_pos ha_pos]
      _ ≤ |t'| := div_le_self (abs_nonneg _) ha_ge1
      _ = dist y (slot i w) := hnorm

/-- If `q • (slot i w) = 0`, then `(2 * slotSlope i * q) • (slot j w) = 0` for every `j : Fin 5`. -/
private lemma nsmul_slot_eq_zero_of_slot_torsion {q : ℕ} (i j : Fin 5) {w : CircleT}
    (hi : q • slot i w = 0) :
    (2 * slotSlope i * q) • slot j w = 0 := by
  have heven_half : ∀ m : ℕ, (2 * m) • half = 0 := fun m => by
    rw [mul_comm 2 m, mul_nsmul', two_nsmul_half, smul_zero]
  have h2q_half : (2 * slotSlope i * q) • half = 0 := by
    rw [show 2 * slotSlope i * q = 2 * (slotSlope i * q) by ring]
    exact heven_half _
  have hw_zero : (2 * slotSlope i * q) • w = 0 := by
    have h2hi : (2 * q) • slot i w = 0 := by rw [mul_nsmul', hi, smul_zero]
    match i with
    | ⟨0, _⟩ =>
      change (2 * q) • (2 • w) = 0 at h2hi
      rw [← mul_nsmul'] at h2hi
      simpa [slotSlope, show 2 * 2 * q = 2 * q * 2 by ring] using h2hi
    | ⟨1, _⟩ =>
      change (2 * q) • w = 0 at h2hi
      simpa [slotSlope] using h2hi
    | ⟨2, _⟩ =>
      change (2 * q) • (w + half) = 0 at h2hi
      rw [smul_add, heven_half q, add_zero] at h2hi
      simpa [slotSlope] using h2hi
    | ⟨3, _⟩ =>
      change (2 * q) • (3 • w) = 0 at h2hi
      rw [← mul_nsmul'] at h2hi
      simpa [slotSlope, show 2 * 3 * q = 2 * q * 3 by ring] using h2hi
    | ⟨4, _⟩ =>
      change (2 * q) • (3 • w + half) = 0 at h2hi
      rw [smul_add, heven_half q, add_zero, ← mul_nsmul'] at h2hi
      simpa [slotSlope, show 2 * 3 * q = 2 * q * 3 by ring] using h2hi
  match j with
  | ⟨0, _⟩ =>
    change (2 * slotSlope i * q) • (2 • w) = 0
    rw [← mul_nsmul', mul_comm _ 2, mul_nsmul', hw_zero, smul_zero]
  | ⟨1, _⟩ => exact hw_zero
  | ⟨2, _⟩ =>
    change (2 * slotSlope i * q) • (w + half) = 0
    rw [smul_add, hw_zero, h2q_half, add_zero]
  | ⟨3, _⟩ =>
    change (2 * slotSlope i * q) • (3 • w) = 0
    rw [← mul_nsmul', mul_comm _ 3, mul_nsmul', hw_zero, smul_zero]
  | ⟨4, _⟩ =>
    change (2 * slotSlope i * q) • (3 • w + half) = 0
    rw [smul_add, ← mul_nsmul', mul_comm _ 3, mul_nsmul', hw_zero, smul_zero, h2q_half, add_zero]

/-- Dirichlet simultaneous approximation on `𝕋^M`: given `M` points `x : Fin M → 𝕋`,
there exists `1 ≤ q ≤ 48^M` such that `‖q • x i‖ ≤ 1 / 48` for every `i`. -/
private lemma dirichlet_simul_circle {M : ℕ} (x : Fin M → CircleT) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 48 ^ M ∧ ∀ i : Fin M, ‖q • x i‖ ≤ (1 : ℝ) / 48 := by
  choose r hr using fun i => QuotientAddGroup.mk_surjective (x i)
  let box : Fin (48 ^ M + 1) → (Fin M → Fin 48) := fun j i =>
    ⟨Nat.floor (48 * Int.fract ((j.1 : ℝ) * r i)), by
      have h0 := Int.fract_nonneg ((j.1 : ℝ) * r i)
      have h1 := Int.fract_lt_one ((j.1 : ℝ) * r i)
      have h48 : 48 * Int.fract ((j.1 : ℝ) * r i) < ((48 : ℕ) : ℝ) := by norm_num; linarith
      exact (Nat.floor_lt (by positivity)).mpr h48⟩
  have hcard : Fintype.card (Fin M → Fin 48) < Fintype.card (Fin (48 ^ M + 1)) := by
    simp
  obtain ⟨j₁, j₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hval_ne : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
  let a := min j₁.1 j₂.1
  let b := max j₁.1 j₂.1
  have hab : a < b := by omega
  have hb_le : b ≤ 48 ^ M := by omega
  let q := b - a
  have hq1 : 1 ≤ q := by omega
  have hq_le : q ≤ 48 ^ M := by omega
  refine ⟨q, hq1, hq_le, fun i => ?_⟩
  have hbi : box j₁ i = box j₂ i := congrFun hbox i
  have hfloor : Nat.floor (48 * Int.fract ((j₁.1 : ℝ) * r i)) =
      Nat.floor (48 * Int.fract ((j₂.1 : ℝ) * r i)) := congrArg Fin.val hbi
  have hfl_ab : Nat.floor (48 * Int.fract ((a : ℝ) * r i)) =
      Nat.floor (48 * Int.fract ((b : ℝ) * r i)) := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have ha : a = j₁.1 := min_eq_left hlt.le
      have hb : b = j₂.1 := max_eq_right hlt.le
      rw [ha, hb, hfloor]
    · have ha : a = j₂.1 := min_eq_right hgt.le
      have hb : b = j₁.1 := max_eq_left hgt.le
      rw [ha, hb, hfloor.symm]
  have hfa0 := Int.fract_nonneg ((a : ℝ) * r i)
  have hfb0 := Int.fract_nonneg ((b : ℝ) * r i)
  have hka := Nat.floor_le (show 0 ≤ 48 * Int.fract ((a : ℝ) * r i) by positivity)
  have hka' := Nat.lt_floor_add_one (48 * Int.fract ((a : ℝ) * r i))
  have hkb := Nat.floor_le (show 0 ≤ 48 * Int.fract ((b : ℝ) * r i) by positivity)
  have hkb' := Nat.lt_floor_add_one (48 * Int.fract ((b : ℝ) * r i))
  rw [hfl_ab] at hka hka'
  have hdiff_abs : |Int.fract ((b : ℝ) * r i) - Int.fract ((a : ℝ) * r i)| ≤ (1 : ℝ) / 48 := by
    rw [abs_le]; constructor <;> linarith
  have hq_eq : q • x i = (((Int.fract ((b : ℝ) * r i) - Int.fract ((a : ℝ) * r i)) : ℝ) : CircleT) := by
    rw [← hr i, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have hq_sub : (q : ℝ) * r i = (b : ℝ) * r i - (a : ℝ) * r i := by
      have : (q : ℝ) = (b : ℝ) - (a : ℝ) := by exact_mod_cast Nat.cast_sub hab.le
      rw [this]; ring
    rw [hq_sub]
    have hfrac_b : (b : ℝ) * r i = ↑⌊(b : ℝ) * r i⌋ + Int.fract ((b : ℝ) * r i) :=
      (Int.floor_add_fract _).symm
    have hfrac_a : (a : ℝ) * r i = ↑⌊(a : ℝ) * r i⌋ + Int.fract ((a : ℝ) * r i) :=
      (Int.floor_add_fract _).symm
    have hsub : (b : ℝ) * r i - (a : ℝ) * r i =
        (((⌊(b : ℝ) * r i⌋ - ⌊(a : ℝ) * r i⌋ : ℤ) : ℝ)) +
          (Int.fract ((b : ℝ) * r i) - Int.fract ((a : ℝ) * r i)) := by
      push_cast; linarith
    rw [hsub, QuotientAddGroup.mk_add]
    have hint : ((((⌊(b : ℝ) * r i⌋ - ⌊(a : ℝ) * r i⌋ : ℤ) : ℝ)) : CircleT) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]; exact ⟨⌊(b : ℝ) * r i⌋ - ⌊(a : ℝ) * r i⌋, by simp⟩
    rw [hint, zero_add]
  rw [hq_eq]
  exact (norm_mk_le_abs _).trans hdiff_abs

/-- Rounding a point `x ∈ 𝕋` with `‖q • x‖ ≤ 1 / 48` to the nearest `q`-torsion point `p ∈ 𝕋`
within distance `1 / (48 * q)`. -/
private lemma exists_torsion_approx {q : ℕ} (hq : 1 ≤ q) {x : CircleT}
    (hx : ‖q • x‖ ≤ (1 : ℝ) / 48) :
    ∃ p : CircleT, q • p = 0 ∧ dist x p ≤ (1 : ℝ) / (48 * (q : ℝ)) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (q • x)
  let t' : ℝ := t - (round t : ℝ)
  have hmk : (t' : CircleT) = q • x := by
    have hround : (((round t : ℤ) : ℝ) : CircleT) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]; exact ⟨round t, by simp⟩
    have : (t' : CircleT) = (t : CircleT) - (((round t : ℤ) : ℝ) : CircleT) := by
      simp [t', QuotientAddGroup.mk_sub]
    rw [this, hround, sub_zero, ht]
  have hnorm : |t'| = ‖q • x‖ := by rw [← ht, UnitAddCircle.norm_eq]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let p : CircleT := x - ((t' / (q : ℝ) : ℝ) : CircleT)
  refine ⟨p, ?_, ?_⟩
  · dsimp only [p]
    rw [smul_sub, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have hmul : (q : ℝ) * (t' / (q : ℝ)) = t' := by field_simp [hqpos.ne']
    rw [hmul, hmk, sub_self]
  · rw [dist_eq_norm]
    have hsub : x - p = ((t' / (q : ℝ) : ℝ) : CircleT) := by dsimp only [p]; abel
    rw [hsub]
    calc ‖((t' / (q : ℝ) : ℝ) : CircleT)‖
        ≤ |t' / (q : ℝ)| := norm_mk_le_abs _
      _ = |t'| / (q : ℝ) := by rw [abs_div, abs_of_pos hqpos]
      _ = ‖q • x‖ / (q : ℝ) := by rw [hnorm]
      _ ≤ ((1 : ℝ) / 48) / (q : ℝ) := div_le_div_of_nonneg_right hx hqpos.le
      _ = (1 : ℝ) / (48 * (q : ℝ)) := by ring

/-- **Universal Covering Lower Bound for Arbitrary (Mixed or Pure) Five-Slot Survivors:**
For EVERY nonempty five-slot survivor `K ⊆ 𝕋` and EVERY finite cover `K ⊆ ⋃ i ∈ s, J i`
by `M = s.card` sets of diameter `≤ δ`, we have `1 ≤ 48 ^ (M + 1) * δ`. -/
theorem fiveSlotSurvivor_universal_covering_bound {ι : Type*}
    {K : Set CircleT} (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K)
    (s : Finset ι) (J : ι → Set CircleT) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcov : K ⊆ ⋃ i ∈ s, J i)
    (hdiam : ∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y ≤ δ) :
    (1 : ℝ) ≤ (48 : ℝ) ^ (s.card + 1) * δ := by
  classical
  let s' := s.filter (fun i => (K ∩ J i).Nonempty)
  have hs'_le : s'.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hs'_ne : s'.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨i, hi, hxJ⟩ := Set.mem_iUnion₂.mp (hcov hx₀)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, ⟨x₀, hx₀, hxJ⟩⟩⟩
  have hs'_cov : K ⊆ ⋃ i ∈ s', J i := by
    intro x hx
    obtain ⟨i, hi, hxJ⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ⟨x, hx, hxJ⟩⟩, hxJ⟩
  suffices hmain : (1 : ℝ) ≤ (48 : ℝ) ^ (s'.card + 1) * δ by
    have hpow : (48 : ℝ) ^ (s'.card + 1) ≤ (48 : ℝ) ^ (s.card + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  by_contra hlt
  push Not at hlt
  let M := s'.card
  have hM_eq : Fintype.card {i // i ∈ s'} = M := Fintype.card_coe s'
  let idx : Fin M → ι := fun a => ((Fintype.equivFinOfCardEq hM_eq).symm a).1
  have hidx_mem : ∀ a : Fin M, idx a ∈ s' := fun a => ((Fintype.equivFinOfCardEq hM_eq).symm a).2
  have hidx_surj : ∀ i ∈ s', ∃ a : Fin M, idx a = i := by
    intro i hi
    refine ⟨Fintype.equivFinOfCardEq hM_eq ⟨i, hi⟩, ?_⟩
    dsimp only [idx]; simp
  have hex_x : ∀ a : Fin M, (K ∩ J (idx a)).Nonempty := fun a =>
    (Finset.mem_filter.mp (hidx_mem a)).2
  let x : Fin M → CircleT := fun a => (hex_x a).choose
  have hxK : ∀ a : Fin M, x a ∈ K := fun a => (hex_x a).choose_spec.1
  have hxJ : ∀ a : Fin M, x a ∈ J (idx a) := fun a => (hex_x a).choose_spec.2
  obtain ⟨q, hq1, hq_le, hq_approx⟩ := dirichlet_simul_circle x
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  choose p hp_tors hp_dist using fun a => exists_torsion_approx hq1 (hq_approx a)
  let F : Set CircleT := Set.range p
  have hF_fin : F.Finite := Set.finite_range p
  have hF_ne : F.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hs'_ne
    obtain ⟨a₀, _⟩ := hidx_surj i₀ hi₀
    exact ⟨p a₀, a₀, rfl⟩
  let h : ℝ := δ + (1 : ℝ) / (48 * (q : ℝ))
  have h48q_δ : 48 * (q : ℝ) * δ < 1 := by
    have hq_r : (q : ℝ) ≤ (48 : ℝ) ^ M := by exact_mod_cast hq_le
    have hpow : (48 : ℝ) * (48 : ℝ) ^ M = (48 : ℝ) ^ (M + 1) := by rw [pow_succ']
    nlinarith
  have h4h_lt : 4 * h < (1 : ℝ) / (6 * (q : ℝ)) := by
    dsimp only [h]
    have h1 : δ < (1 : ℝ) / (48 * (q : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h2 : 4 * (δ + (1 : ℝ) / (48 * (q : ℝ))) < 4 * ((1 : ℝ) / (48 * (q : ℝ)) + (1 : ℝ) / (48 * (q : ℝ))) := by
      linarith
    have h3 : 4 * ((1 : ℝ) / (48 * (q : ℝ)) + (1 : ℝ) / (48 * (q : ℝ))) = (1 : ℝ) / (6 * (q : ℝ)) := by
      field_simp [hq_pos.ne']; ring
    linarith
  have hF_surv : FiveSlotSurvivor F := by
    intro w i hi
    rcases hi with ⟨a, ha_eq⟩
    have hdist_xa : dist (x a) (slot i w) ≤ (1 : ℝ) / (48 * (q : ℝ)) := by
      rw [← ha_eq]; exact hp_dist a
    obtain ⟨w', hw'_slot, hw'_dist⟩ := exists_slot_lift_close i w (x a)
    have hw'_close : dist w' w ≤ (1 : ℝ) / (48 * (q : ℝ)) := hw'_dist.trans hdist_xa
    obtain ⟨j, hji, hKj⟩ := hsurv w' i (by rw [hw'_slot]; exact hxK a)
    obtain ⟨ib, hib, hJb⟩ := Set.mem_iUnion₂.mp (hs'_cov hKj)
    obtain ⟨b, rfl⟩ := hidx_surj ib hib
    have hib_s : idx b ∈ s := (Finset.mem_filter.mp hib).1
    have hdist_j : dist (slot j w) (p b) ≤ 4 * h := by
      have h1 : dist (slot j w) (slot j w') ≤ 3 * ((1 : ℝ) / (48 * (q : ℝ))) := by
        calc dist (slot j w) (slot j w') = dist (slot j w') (slot j w) := dist_comm _ _
          _ ≤ 3 * dist w' w := lipschitz_slot j w' w
          _ ≤ 3 * ((1 : ℝ) / (48 * (q : ℝ))) := by linarith
      have h2 : dist (slot j w') (x b) ≤ δ := hdiam (idx b) hib_s _ hJb _ (hxJ b)
      have h3 : dist (x b) (p b) ≤ (1 : ℝ) / (48 * (q : ℝ)) := hp_dist b
      have htri1 := dist_triangle (slot j w) (slot j w') (p b)
      have htri2 := dist_triangle (slot j w') (x b) (p b)
      dsimp only [h]
      linarith
    let d : ℕ := 2 * slotSlope i * q
    have hd_pos : 0 < d := by have := slotSlope_pos i; positivity
    have hd_le : d ≤ 6 * q := by
      have hsl := slotSlope_le_three i
      dsimp only [d]
      exact Nat.mul_le_mul_right q (by omega)
    have hslot_j_tors : d • slot j w = 0 := by
      apply nsmul_slot_eq_zero_of_slot_torsion i j
      rw [← ha_eq]; exact hp_tors a
    have hpb_tors : d • p b = 0 := by
      dsimp only [d]
      rw [mul_nsmul', hp_tors b, smul_zero]
    have heq_pb : slot j w = p b := by
      by_contra hne_pb
      have hge := dist_ge_inv_pow_of_nsmul_eq (d := d) (m := 1) hd_pos hne_pb
        (by simp [hslot_j_tors, hpb_tors])
      rw [pow_one] at hge
      have hinv_ge : (1 : ℝ) / (6 * (q : ℝ)) ≤ ((d : ℝ))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by exact_mod_cast hd_pos) (by exact_mod_cast hd_le)
      linarith
    exact ⟨j, hji, b, heq_pb.symm⟩
  exact hF_ne.ne_empty (not_nonempty_finite_fiveSlotSurvivor hF_fin hF_surv)

end DleenMath.MultiScale.MixedFiveSlotCantor
