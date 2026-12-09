import Langlands.RecordPivotAbundance
import Langlands.RecordPivotDegree
import Langlands.RecordPivotRotation
import Langlands.RecordPivotSieveLimit
import Langlands.RecordPivotSign

/-!
# The quantitative arithmetic part of Theorem A

The sieve is applied to the entire affine parameter interval before restricting
to the fixed sign class. Its exceptional incidences pay for deleting individual
pairs at their two earliest owner sites. The surviving cuts are on the actual
path and supply independent cube classes in the literal Eisenstein compositum.

The elliptic rank gains, local-to-global root number formula, and central
vanishing implication in the manuscript are external to this theorem.
-/

namespace Langlands.RecordPivotTheorem

open Filter Finset
open Collision RecordPivotAbundance RecordPivotDegree RecordPivotPath
open RecordPivotPrivate RecordPivotRotation RecordPivotSieve
open scoped Classical Topology

noncomputable section

/-- At every prefix index, the state is affine in the offset into the full
shell. A missing private prime is precisely the bad event of the finite sieve. -/
private theorem state_badCard_mul_le_budget {ε X : ℝ} (hε : 0 < ε) (hX : 2 < X)
    {i : ℕ} (hi : i ≤ scaleLength ε X) :
    let h := scaleLength ε X
    let a := shellStart h X
    let U := shellWidth h X
    (((range U).filter (fun v => ¬ HasPrivatePrime h (state h (a + v) i))).card : ℝ) *
        Real.log (X / 2) ≤ finiteBudget (collisionModulus h) (scaleStateCeil ε X) U := by
  dsimp only
  let h := scaleLength ε X
  let a := shellStart h X
  let U := shellWidth h X
  let A : ℕ := 3 ^ (i + 1) * 2 ^ (h + 1 - i)
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := shellStart_pos (by linarith)
  have hu (v : ℕ) : 0 < a + v := by omega
  have heq (v : ℕ) : affineState A a v = state h (a + v) i := rfl
  have hb (v : ℕ) (hv : v ∈ range U) :
      X / 2 ≤ (affineState A a v : ℝ) ∧ affineState A a v ≤ scaleStateCeil ε X := by
    rw [heq]
    exact state_bounds_at_scale hε (by linarith) (hu v) hi
      ((offset_iff_seed_mem_shell (by linarith : 0 ≤ X)).mp (mem_range.mp hv))
  have hnz (v : ℕ) (_hv : v ∈ range U) : affineState A a v ≠ 0 := by
    rw [heq]
    exact (state_odd (hu v) hi).pos.ne'
  have hl (v : ℕ) (hv : v ∈ range U) :
      Real.log (X / 2) ≤ Real.log (affineState A a v : ℝ) :=
    Real.log_le_log (by linarith) (hb v hv).1
  have hfilter :
      (range U).filter (fun v => ¬ HasPrivatePrime h (state h (a + v) i)) =
        (range U).filter (fun v => ¬ HasSimpleOutside (collisionModulus h) (affineState A a v)) := by
    apply filter_congr
    intro v _
    simp only [heq, HasSimpleOutside, HasPrivatePrime]
  rw [hfilter]
  exact badCard_mul_le_finiteBudget (M := collisionModulus h)
    (collisionModulus_pos h).ne' hA ha hnz (fun v hv => (hb v hv).2) hl

/-- The literal shell, state ceiling, and collision modulus satisfy all three
growth hypotheses of the slope independent sieve limit. -/
private theorem tendsto_shellBudget_ratio {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (fun X : ℝ =>
      finiteBudget (collisionModulus (scaleLength ε X)) (scaleStateCeil ε X)
        (shellWidth (scaleLength ε X) X) /
      ((shellWidth (scaleLength ε X) X : ℝ) * Real.log (X / 2))) atTop (𝓝 0) := by
  let α := ε / (4 * Real.log 2)
  let D := Real.log 6 + α ^ 2 * Real.log 3
  let C := max 24 D
  have h24 : 24 ≤ C := le_max_left _ _
  have hD : D ≤ C := le_max_right _ _
  refine tendsto_finiteBudget_ratio (fun X => collisionModulus (scaleLength ε X))
    (scaleStateCeil ε) (fun X => shellWidth (scaleLength ε X) X) (C := C)
    (by linarith) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_shellWidth_scale_lower hε hε'] with X hX hW
    calc
      X ^ (3 / 4 : ℝ) ≤ X ^ (1 - ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ ≤ 24 * (shellWidth (scaleLength ε X) X : ℝ) := by linarith
      _ ≤ C * (shellWidth (scaleLength ε X) X : ℝ) :=
        mul_le_mul_of_nonneg_right h24 (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX₀ : 0 < X := by linarith
    refine ⟨Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos hX₀ _)), ?_⟩
    calc
      (scaleStateCeil ε X : ℝ) ≤ 3 * X ^ (1 + ε / 4) := scaleStateCeil_le hε hX
      _ ≤ C * X ^ (5 / 4 : ℝ) := mul_le_mul (by linarith)
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX hL
    have hlog₃ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog₆ : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hsq : (scaleLength ε X : ℝ) ^ 2 ≤ (α * Real.log X) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (scaleLength_log_bounds hε hX).2 _
    have hL₂ : 1 ≤ (Real.log X) ^ 2 := one_le_pow₀ hL
    calc
      Real.log (collisionModulus (scaleLength ε X) : ℝ) ≤
          Real.log 6 + (scaleLength ε X : ℝ) ^ 2 * Real.log 3 :=
        log_collisionModulus_le _
      _ ≤ Real.log 6 * (Real.log X) ^ 2 + (α * Real.log X) ^ 2 * Real.log 3 := by
        have h₆ := mul_le_mul_of_nonneg_left hL₂ hlog₆
        rw [mul_one] at h₆
        exact add_le_add h₆ (mul_le_mul_of_nonneg_right hsq hlog₃)
      _ = D * (Real.log X) ^ 2 := by dsimp [D]; ring
      _ ≤ C * (Real.log X) ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)

/-- The limiting budget makes the total bad incidence count small enough
to pay for the Markov deletion even after passing to the sign class. -/
private theorem eventually_markov_budget {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      let h := scaleLength ε X
      let a := shellStart h X
      let U := shellWidth h X
      2 * badIncidences (range U) h (fun v i => HasPrivatePrime h (state h (a + v) i)) ≤
        (h / 160000 + 1) * (U / signModulus) := by
  let d : ℝ := 1280000 * (signModulus : ℝ)
  have hm : 0 < signModulus := by decide
  have hd : 0 < d := by
    have hm' : 0 < (signModulus : ℝ) := by exact_mod_cast hm
    dsimp [d]
    positivity
  have hratio := (tendsto_order.mp (tendsto_shellBudget_ratio hε hε')).2
    (1 / d) (one_div_pos.mpr hd)
  filter_upwards [eventually_gt_atTop (2 : ℝ), eventually_shell_scale hε hε',
    (tendsto_scaleLength_atTop hε hε').eventually_ge_atTop 1, hratio] with X hX hS hh hR
  dsimp only
  let h := scaleLength ε X
  let a := shellStart h X
  let U := shellWidth h X
  let V := scaleStateCeil ε X
  let B := Real.log (X / 2)
  let I := badIncidences (range U) h (fun v i => HasPrivatePrime h (state h (a + v) i))
  have hB : 0 < B := Real.log_pos (by linarith)
  have hY : 1 ≤ X ^ (1 - ε) := Real.one_le_rpow hS.1 (by linarith)
  have hUs : (2 : ℝ) ≤ ((U / signModulus : ℕ) : ℝ) := by linarith only [hS.2.1, hY]
  have hUs' : 2 ≤ U / signModulus := by exact_mod_cast hUs
  have hU : 2 * signModulus ≤ U :=
    (Nat.mul_le_mul_right _ hUs').trans (Nat.div_mul_le_self U signModulus)
  have hU₀ : (0 : ℝ) < U := by
    exact_mod_cast (show 0 < U by omega)
  have hR' : finiteBudget (collisionModulus h) V U ≤ ((U : ℝ) / d) * B := by
    have hlt := (div_lt_iff₀ (mul_pos hU₀ hB)).mp hR
    calc
      _ ≤ (1 / d) * ((U : ℝ) * B) := hlt.le
      _ = _ := by ring
  have hI : (I : ℝ) * B ≤ ((h + 1 : ℕ) : ℝ) * finiteBudget (collisionModulus h) V U := by
    refine badIncidences_mul_le_stateBudget (range U) h _ B _ ?_
    intro i hi
    exact state_badCard_mul_le_budget hε hX (i := i) (Nat.lt_succ_iff.mp (mem_range.mp hi))
  apply markov_budget_of_mean_bound hh hU
  apply (mul_le_mul_iff_left₀ hB).mp
  calc
    (I : ℝ) * B ≤ ((h + 1 : ℕ) : ℝ) * finiteBudget (collisionModulus h) V U := hI
    _ ≤ ((h + 1 : ℕ) : ℝ) * (((U : ℝ) / d) * B) :=
      mul_le_mul_of_nonneg_left hR' (Nat.cast_nonneg _)
    _ = _ := by change _ = (((h + 1 : ℕ) : ℝ) * (U : ℝ) / d) * B; ring

private theorem eventually_stateCeil_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (scaleStateCeil ε X : ℝ) < X ^ (1 + ε) := by
  have ht := tendsto_rpow_atTop (show 0 < 3 * ε / 4 by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_gt_atTop 3] with X hX hp
  have hX₀ : 0 < X := by linarith
  calc
    _ ≤ 3 * X ^ (1 + ε / 4) := scaleStateCeil_le hε hX
    _ < X ^ (3 * ε / 4) * X ^ (1 + ε / 4) :=
      mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hX₀ _)
    _ = X ^ (1 + ε) := by
      rw [← Real.rpow_add hX₀, show 3 * ε / 4 + (1 + ε / 4) = 1 + ε by ring]

/-- A finite set of first departures on one literal path. Each index gives
two consecutive records, at levels indexed by the supplied level function.
The switch and joint degree use the receiver at those same departures. -/
def HasRecordPairs (ε X c : ℝ) (y : ℕ) : Prop :=
  ∃ h u : ℕ, ∃ P : Finset ℕ, ∃ level : ℕ → ℕ,
    y = seed h u ∧ 0 < u ∧ SeedClass h u ∧
    c * Real.log X ≤ (P.card : ℝ) ∧
    (∀ k ≤ h, (oddState y k : ℝ) < X ^ (1 + ε)) ∧
    (∀ i ∈ P, AdmittedDyadicPair h u i (level i) ∧
      (2 : ℝ) ^ (level i + 1) < X ^ (1 + ε) ∧
      padicValRat 5 (CrossingThreeReceivers.Row.twoTwo.ratio (oddState y i : ℚ)) = 1 ∧
      padicValRat 5 (CrossingThreeReceivers.Row.twoTwo.ratio (oddState y (i + 1) : ℚ)) = 0) ∧
    (∀ i ∈ P, ∀ j ∈ P, i < j → level i + 1 < level j) ∧
    (∀ a : P × Fin 2 → ZMod 3,
      (∃ b : RadicalField.K, b ^ 3 =
        (SeamPrivateRotation.weightedRadicand (pairedReceiverRadicand h u P) a : RadicalField.K)) →
      a = 0) ∧
    Module.finrank RadicalField.K (radicalExtension (pairedReceiverRadicand h u P)) =
      3 ^ (2 * P.card)

/-- Theorem A's arithmetic endpoint: for every prescribed exponent loss,
all sufficiently large shells contain the stated number of distinct starts
with logarithmically many disjoint adjacent pairs, an exact five-valuation
switch, and the full joint degree over the literal Eisenstein field. -/
theorem theoremA_arithmetic {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ c > 0, ∀ᶠ X : ℝ in atTop,
      ∃ seeds : Finset ℕ, X ^ (1 - ε) ≤ (seeds.card : ℝ) ∧
        ∀ y ∈ seeds, X / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ X ∧ Odd y ∧ ¬ 3 ∣ y ∧
          HasRecordPairs ε X c y := by
  let δ : ℝ := 1 / 80000
  have hδ : 0 < δ := by norm_num [δ]
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨δ * (ε / (8 * Real.log 2)), by positivity, ?_⟩
  filter_upwards [eventually_shell_scale hε hε', eventually_markov_budget hε hε',
    (tendsto_scaleLength_atTop hε hε').eventually_ge_atTop 320000,
    eventually_stateCeil_lt hε] with X hS hBudget hh hCap
  let h := scaleLength ε X
  let a := shellStart h X
  let U := shellWidth h X
  let pairs (u : ℕ) := phaseIndices (seedPhase h u) h
  let privateOwner (u i : ℕ) := HasPrivatePrime h (state h u i)
  obtain ⟨r, _, hr⟩ := exists_crt_class h
  have ha : 0 < a := shellStart_pos (by linarith only [hS.1])
  have hadm (v : ℕ) (_hv : v ∈ sampledParams a U r) (i : ℕ) (hi : i ∈ pairs (a + v)) :
      4 ≤ i ∧ i + 1 ≤ h ∧ 50 ∣ i := by
    have hu : 0 < a + v := by omega
    have hp := isDyadicPair_of_mem_phaseIndices hu hi
    have hh' := hp.index_upper
    exact ⟨hp.index_lower, by omega, hp.index_stride⟩
  have hslack : δ * (h : ℝ) ≤ (((h - 5) / 40000 - h / 160000 : ℕ) : ℝ) := by
    calc
      _ = (h : ℝ) / 80000 := by dsimp [δ]; ring
      _ ≤ _ := default_cutoff_retains hh
  obtain ⟨seeds, hseeds, hgood⟩ := abundance_at_scale hS.1 hδ.le
    (h := h) (a := a) (U := U) (r := r) (T := h / 160000) (K := (h - 5) / 40000)
    rfl rfl hS.2.1 hS.2.2 hslack privateOwner pairs hadm
    (fun v _ => recordPhase_count (seedPhase h (a + v)) h) hBudget
  refine ⟨seeds, hseeds, ?_⟩
  intro y hy
  obtain ⟨hlo, hup, hodd, hthree, u, hyu, hu, hc, hcard, hkeep⟩ := hgood y hy
  let P := goodPairs (pairs u) (badStates h u privateOwner)
  let level := firstLevel (seedPhase h u)
  have hclass : SeedClass h u := (hr u).mpr (by
    simpa only [signModulus, Nat.mul_assoc] using hc)
  have hp (i : ℕ) (hi : i ∈ P) : IsDyadicPair h u i (level i) :=
    isDyadicPair_of_mem_phaseIndices hu (hkeep i hi).1
  have hprivate (i : ℕ) (hi : i ∈ P) :
      HasPrivatePrime h (state h u (i - 2)) ∧ HasPrivatePrime h (state h u (i - 1)) :=
    (hkeep i hi).2
  have hshell : X / 2 ≤ (seed h u : ℝ) ∧ (seed h u : ℝ) ≤ X := by
    rw [← hyu]
    exact ⟨hlo, hup⟩
  have hprefix (k : ℕ) (hk : k ≤ h) : (oddState y k : ℝ) < X ^ (1 + ε) := by
    rw [hyu, oddState_eq_state hu hk]
    have hs := state_bounds_at_scale hε hS.1 hu hk hshell
    exact (show (state h u k : ℝ) ≤ (scaleStateCeil ε X : ℝ) by
      exact_mod_cast hs.2).trans_lt hCap
  refine ⟨hlo, hup, hodd, hthree, h, u, P, level, hyu, hu, hclass, hcard, hprefix,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hpair := hp i hi
    have hadmitted := admit_dyadic_pair hu hclass hpair
    have hi' : i < h := by have := hpair.index_upper; omega
    have hres : Int.ModEq 125 (oddState (seed h u) i : ℤ) 108 :=
      Int.natCast_modEq_iff.mpr hadmitted.left_residue
    have hswitch := RecordPivotSign.actual_five_switch (seed h u) i (hadmitted.clock_one i hi') hres
    refine ⟨hadmitted, ?_, ?_⟩
    · rw [hyu] at hprefix
      exact hpair.second.1.trans (hprefix (i + 2) (by have := hpair.index_upper; omega))
    · simpa only [hyu, RecordPivotSign.f, Int.cast_natCast] using hswitch
  · intro i hi j hj hij
    exact dyadicPair_disjoint (hp i hi) (hp j hj) hij
  · exact paired_coeff_eq_zero_of_base_cube hu P (fun i hi => ⟨level i, hp i hi⟩) hprivate
  · exact paired_radicalExtension_degree hu P (fun i hi => ⟨level i, hp i hi⟩) hprivate

end

end Langlands.RecordPivotTheorem
