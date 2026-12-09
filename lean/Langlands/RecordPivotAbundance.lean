import Langlands.RecordPivotPath
import Langlands.RecordPivotSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Selecting many seeds and many pairs per seed

The parameter is written as a physical offset `u = a + v`. Count missing
private owners on the entire interval before restricting to the sign class.
Distinct sampled pairs have disjoint earliest-owner slots, so losing a pair
costs one distinct bad state. The finite selection argument does not assume
independence of the statewise losses or independence from the sign class.
-/

open scoped BigOperators

namespace Langlands.RecordPivotAbundance

open Finset Filter

/-- The fixed modulus for the prescribed local sign data. -/
def signModulus : ℕ := 125 * 13 * 19

/-- The offsets in a prescribed sign class of the physical parameters. -/
def sampledParams (a U r : ℕ) : Finset ℕ :=
  (range U).filter (fun v => Nat.ModEq signModulus (a + v) r)

theorem card_sampledParams (a U r : ℕ) :
    U / signModulus ≤ (sampledParams a U r).card ∧
      (sampledParams a U r).card ≤ U / signModulus + 1 := by
  have hm : 0 < signModulus := by decide
  let r' := r + signModulus - a % signModulus
  have hr' : Nat.ModEq signModulus (a + r') r := by
    have hsum : a % signModulus + r' = r + signModulus := by
      have hlt := Nat.mod_lt a hm
      dsimp [r']
      omega
    calc
      _ ≡ a % signModulus + r' [MOD signModulus] :=
        (Nat.mod_modEq _ _).symm.add_right _
      _ ≡ r [MOD signModulus] := by rw [hsum]; simp [Nat.ModEq]
  have heq : sampledParams a U r =
      (range U).filter (fun v => Nat.ModEq signModulus v r') := by
    ext v
    simp only [sampledParams, mem_filter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hv
      exact Nat.ModEq.add_left_cancel' a (hv.trans hr'.symm)
    · intro hv
      exact (hv.add_left a).trans hr'
  rw [heq]
  exact RecordPivotSieve.card_range_modEq_bounds hm

noncomputable section

open scoped Classical

/-- State indices in the prefix that lack a usable private owner. -/
def badStates (h u : ℕ) (privateOwner : ℕ → ℕ → Prop) : Finset ℕ :=
  (range (h + 1)).filter (fun i => ¬ privateOwner u i)

/-- The number of bad parameter-state incidences, counted by parameter. -/
def badIncidences (A : Finset ℕ) (h : ℕ) (privateOwner : ℕ → ℕ → Prop) : ℕ :=
  ∑ u ∈ A, (badStates h u privateOwner).card

/-- The very same incidences, counted by state; the statewise sieve can be
applied before the record times or the congruence class are selected. -/
theorem badIncidences_eq_sum_by_state (A : Finset ℕ) (h : ℕ)
    (privateOwner : ℕ → ℕ → Prop) :
    badIncidences A h privateOwner =
      ∑ i ∈ range (h + 1), (A.filter (fun u => ¬ privateOwner u i)).card := by
  classical
  simp only [badIncidences, badStates, card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Turn the uniform bound for one state into a budget for all prefix
states, with no condition on correlations between states. -/
theorem badIncidences_mul_le_stateBudget (A : Finset ℕ) (h : ℕ)
    (privateOwner : ℕ → ℕ → Prop) (B C : ℝ)
    (hb : ∀ i ∈ range (h + 1),
      ((A.filter (fun u => ¬ privateOwner u i)).card : ℝ) * B ≤ C) :
    (badIncidences A h privateOwner : ℝ) * B ≤ ((h + 1 : ℕ) : ℝ) * C := by
  classical
  rw [badIncidences_eq_sum_by_state, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ _i ∈ range (h + 1), C := sum_le_sum hb
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Finite Markov inequality, with the strict cutoff at `T + 1`. -/
theorem card_heavy_mul_le_badIncidences (A : Finset ℕ) (h T : ℕ)
    (privateOwner : ℕ → ℕ → Prop) :
    (T + 1) * (A.filter (fun u => T < (badStates h u privateOwner).card)).card ≤
      badIncidences A h privateOwner := by
  classical
  let heavy := A.filter (fun u => T < (badStates h u privateOwner).card)
  change (T + 1) * heavy.card ≤ _
  calc
    (T + 1) * heavy.card = ∑ _u ∈ heavy, (T + 1) := by
      rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ u ∈ heavy, (badStates h u privateOwner).card :=
      sum_le_sum fun _ hu => Nat.succ_le_of_lt (mem_filter.mp hu).2
    _ ≤ badIncidences A h privateOwner := by
      exact sum_le_sum_of_subset (filter_subset _ _)

/-- At adjacent departures `i,i+1` keep the pair only when both earliest
owner indices `i-2,i-1` survive. -/
def goodPairs (P B : Finset ℕ) : Finset ℕ :=
  P.filter (fun i => i - 2 ∉ B ∧ i - 1 ∉ B)

/-- A lost pair charges its first bad owner. The two possible owner indices
at different multiples of 50 do not overlap, so this charge is injective. -/
theorem card_pairs_le_card_goodPairs_add_card_badStates
    (P B : Finset ℕ) (hadm : ∀ i ∈ P, 4 ≤ i ∧ 50 ∣ i) :
    P.card ≤ (goodPairs P B).card + B.card := by
  classical
  let lost := P.filter (fun i => ¬ (i - 2 ∉ B ∧ i - 1 ∉ B))
  let charge (i : ℕ) := if i - 2 ∈ B then i - 2 else i - 1
  have hbound (i : ℕ) : i - 2 ≤ charge i ∧ charge i ≤ i - 1 := by
    dsimp [charge]
    split <;> omega
  have hlost : lost.card ≤ B.card := by
    apply card_le_card_of_injOn charge
    · intro i hi
      have hib := (mem_filter.mp hi).2
      dsimp [charge]
      split
      · assumption
      · rename_i hn
        by_contra h
        exact hib ⟨hn, h⟩
    · intro i hi j hj hij
      have ⟨hilo, k, hk⟩ := hadm i (mem_filter.mp hi).1
      have ⟨hjlo, l, hl⟩ := hadm j (mem_filter.mp hj).1
      have ⟨hi₁, hi₂⟩ := hbound i
      have ⟨hj₁, hj₂⟩ := hbound j
      omega
  have hsplit : (goodPairs P B).card + lost.card = P.card :=
    card_filter_add_card_filter_not (s := P) (fun i => i - 2 ∉ B ∧ i - 1 ∉ B)
  omega

/-- The explicit finite count. The incidence budget is measured on all
`U` offsets; only after paying it do we retain the prescribed sign class.
For a seed kept at threshold `T`, at most `T` of its actual sampled pairs
are lost. `privateOwner` and `pairs` take the physical parameter, not
its offset. -/
theorem abundance_of_finite_bounds
    (h a U r T K : ℕ) (privateOwner : ℕ → ℕ → Prop) (pairs : ℕ → Finset ℕ)
    (hadm : ∀ v ∈ sampledParams a U r, ∀ i ∈ pairs (a + v),
      4 ≤ i ∧ i + 1 ≤ h ∧ 50 ∣ i)
    (hpairs : ∀ v ∈ sampledParams a U r, K ≤ (pairs (a + v)).card)
    (hbudget : 2 * badIncidences (range U) h (fun v => privateOwner (a + v)) ≤
      (T + 1) * (U / signModulus)) :
    ∃ good : Finset ℕ, good ⊆ sampledParams a U r ∧
      U / signModulus ≤ 2 * good.card ∧
      ∀ v ∈ good,
        let retained := goodPairs (pairs (a + v)) (badStates h (a + v) privateOwner)
        K - T ≤ retained.card ∧
          ∀ i ∈ retained, i ∈ pairs (a + v) ∧
            privateOwner (a + v) (i - 2) ∧ privateOwner (a + v) (i - 1) := by
  classical
  let S := sampledParams a U r
  let B (v : ℕ) := (badStates h (a + v) privateOwner).card
  let G := S.filter (fun v => B v ≤ T)
  let H := S.filter (fun v => T < B v)
  have hsplit : G.card + H.card = S.card := by
    simpa [G, H, not_le] using
      (card_filter_add_card_filter_not (s := S) (fun v => B v ≤ T))
  have hS : S ⊆ range U := filter_subset _ _
  have hH : H ⊆ (range U).filter (fun v => T < B v) := by
    intro v hv
    have hh := mem_filter.mp hv
    exact mem_filter.mpr ⟨hS hh.1, hh.2⟩
  have hMarkov : (T + 1) * H.card ≤
      badIncidences (range U) h (fun v => privateOwner (a + v)) := by
    exact (Nat.mul_le_mul_left _ (card_le_card hH)).trans
      (card_heavy_mul_le_badIncidences (range U) h T (fun v => privateOwner (a + v)))
  have hmul : (T + 1) * (2 * H.card) ≤ (T + 1) * (U / signModulus) := calc
    _ = 2 * ((T + 1) * H.card) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 2 hMarkov).trans hbudget
  have hHcount : 2 * H.card ≤ U / signModulus :=
    le_of_mul_le_mul_left hmul (by omega : 0 < T + 1)
  have hScount : U / signModulus ≤ S.card := (card_sampledParams a U r).1
  refine ⟨G, filter_subset _ _, by omega, ?_⟩
  intro v hv
  have ⟨hvS, hvB⟩ := mem_filter.mp hv
  have hAttrition := card_pairs_le_card_goodPairs_add_card_badStates
    (pairs (a + v)) (badStates h (a + v) privateOwner) (fun i hi =>
      ⟨(hadm v hvS i hi).1, (hadm v hvS i hi).2.2⟩)
  have hp := hpairs v hvS
  change (badStates h (a + v) privateOwner).card ≤ T at hvB
  refine ⟨by omega, ?_⟩
  intro i hi
  change i ∈ (pairs (a + v)).filter (fun j =>
    j - 2 ∉ badStates h (a + v) privateOwner ∧ j - 1 ∉ badStates h (a + v) privateOwner) at hi
  obtain ⟨hiP, hi₂, hi₁⟩ := mem_filter.mp hi
  obtain ⟨_, hih, _⟩ := hadm v hvS i hiP
  refine ⟨hiP, ?_, ?_⟩
  · by_contra hn
    exact hi₂ (mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩)
  · by_contra hn
    exact hi₁ (mem_filter.mpr ⟨mem_range.mpr (by omega), hn⟩)

/-- Coefficient of the parameter in the physical start plus one. -/
def seedSlope (h : ℕ) : ℕ := 6 * 2 ^ h

theorem seedSlope_pos (h : ℕ) : 0 < seedSlope h := by
  unfold seedSlope
  positivity

theorem seed_eq_slope (h u : ℕ) : RecordPivotPath.seed h u = seedSlope h * u - 1 := by
  rw [RecordPivotPath.seed_formula, seedSlope, pow_succ,
    show 3 * (2 ^ h * 2) * u = 6 * 2 ^ h * u by ring]

private theorem cast_seedSlope (h : ℕ) : (seedSlope h : ℝ) = 6 * (2 : ℝ) ^ h := by
  norm_num [seedSlope]

private theorem cast_seed {h u : ℕ} (hu : 0 < u) :
    (RecordPivotPath.seed h u : ℝ) = (seedSlope h : ℝ) * (u : ℝ) - 1 := by
  have hprod := Nat.mul_pos (seedSlope_pos h) hu
  simp only [seed_eq_slope, Nat.cast_sub (show 1 ≤ seedSlope h * u by omega),
    Nat.cast_mul, Nat.cast_one]

/-- The least candidate parameter for the starting shell. -/
def shellStart (h : ℕ) (X : ℝ) : ℕ :=
  ⌈(X / 2 + 1) / (seedSlope h : ℝ)⌉₊

/-- The upper endpoint of the parameter interval, excluded. -/
def shellStop (h : ℕ) (X : ℝ) : ℕ :=
  ⌊(X + 1) / (seedSlope h : ℝ)⌋₊ + 1

/-- Number of consecutive parameters before the fixed congruence restriction. -/
def shellWidth (h : ℕ) (X : ℝ) : ℕ := shellStop h X - shellStart h X

theorem shellStart_pos {h : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 < shellStart h X := by
  have hs : 0 < (seedSlope h : ℝ) := by exact_mod_cast seedSlope_pos h
  exact Nat.ceil_pos.mpr (div_pos (by linarith) hs)

/-- The actual start is in the closed shell precisely for the offsets in
the chosen parameter interval. -/
theorem offset_iff_seed_mem_shell {h v : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    v < shellWidth h X ↔
      X / 2 ≤ (RecordPivotPath.seed h (shellStart h X + v) : ℝ) ∧
        (RecordPivotPath.seed h (shellStart h X + v) : ℝ) ≤ X := by
  let a := shellStart h X
  let u := a + v
  have ha : 0 < a := shellStart_pos hX
  have hu : 0 < u := by dsimp [u]; omega
  have hs : 0 < (seedSlope h : ℝ) := by exact_mod_cast seedSlope_pos h
  have hXU : 0 ≤ (X + 1) / (seedSlope h : ℝ) := div_nonneg (by linarith) hs.le
  change v < shellWidth h X ↔
    X / 2 ≤ (RecordPivotPath.seed h u : ℝ) ∧ (RecordPivotPath.seed h u : ℝ) ≤ X
  rw [cast_seed hu]
  have hlow : X / 2 + 1 ≤ (u : ℝ) * (seedSlope h : ℝ) :=
    (div_le_iff₀ hs).mp (Nat.ceil_le.mp (show a ≤ u by dsimp [u]; omega))
  have hiff : u < shellStop h X ↔ (u : ℝ) * (seedSlope h : ℝ) ≤ X + 1 := by
    unfold shellStop
    rw [Nat.lt_succ_iff, Nat.le_floor_iff hXU, le_div_iff₀ hs]
  have hwidth : v < shellWidth h X ↔ u < shellStop h X := by
    dsimp [shellWidth, u, a]
    omega
  rw [hwidth, hiff]
  constructor <;> intro hv
  · constructor <;> linarith
  · linarith [hv.2]

/-- Rounding the two ends of the physical interval costs at most one in
its length. This is the whole interval, before keeping the sign class. -/
theorem shellWidth_lower {h : ℕ} {X : ℝ} (hX : 0 ≤ X) :
    X / (2 * (seedSlope h : ℝ)) - 1 ≤ (shellWidth h X : ℝ) := by
  have hs : 0 < (seedSlope h : ℝ) := by exact_mod_cast seedSlope_pos h
  have ha : (shellStart h X : ℝ) < (X / 2 + 1) / (seedSlope h : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hs.le)
  have hb : (X + 1) / (seedSlope h : ℝ) < (shellStop h X : ℝ) := by
    simpa only [shellStop, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((X + 1) / (seedSlope h : ℝ)))
  have hcast : (shellStop h X : ℝ) ≤ (shellStart h X : ℝ) + (shellWidth h X : ℝ) := by
    exact_mod_cast (show shellStop h X ≤ shellStart h X + shellWidth h X by
      unfold shellWidth
      omega)
  have hdiff : (X + 1) / (seedSlope h : ℝ) - (X / 2 + 1) / (seedSlope h : ℝ) =
      X / (2 * (seedSlope h : ℝ)) := by
    rw [← sub_div, show X + 1 - (X / 2 + 1) = X / 2 by ring, div_div]
  linarith

/-- Prefix length chosen in the record theorem. -/
def scaleLength (ε X : ℝ) : ℕ :=
  ⌊(ε / (4 * Real.log 2)) * Real.log X⌋₊

theorem scaleLength_log_bounds {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    (ε / (4 * Real.log 2)) * Real.log X - 1 < (scaleLength ε X : ℝ) ∧
      (scaleLength ε X : ℝ) ≤ (ε / (4 * Real.log 2)) * Real.log X := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX := Real.log_nonneg hX
  exact ⟨Nat.sub_one_lt_floor _, Nat.floor_le (by positivity)⟩

theorem two_pow_scaleLength_le {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    (2 : ℝ) ^ scaleLength ε X ≤ X ^ (ε / 4) := by
  have hX' : 0 < X := by linarith
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.pow_le_iff_le_log (by norm_num) (Real.rpow_pos_of_pos hX' _), Real.log_rpow hX']
  calc
    _ ≤ ((ε / (4 * Real.log 2)) * Real.log X) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (scaleLength_log_bounds hε hX).2 hlog₂.le
    _ = _ := by field_simp [hlog₂.ne']

theorem shellWidth_scale_lower {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    X ^ (1 - ε / 4) / 12 - 1 ≤ (shellWidth (scaleLength ε X) X : ℝ) := by
  let h := scaleLength ε X
  have hX' : 0 < X := by linarith
  have hs : 0 < (seedSlope h : ℝ) := by exact_mod_cast seedSlope_pos h
  have hp : (seedSlope h : ℝ) ≤ 6 * X ^ (ε / 4) := by
    rw [cast_seedSlope]
    exact mul_le_mul_of_nonneg_left (two_pow_scaleLength_le hε hX) (by norm_num)
  have hdiv : X / (12 * X ^ (ε / 4)) ≤ X / (2 * (seedSlope h : ℝ)) :=
    div_le_div_of_nonneg_left hX'.le (by positivity) (by linarith)
  have heq : X ^ (1 - ε / 4) / 12 = X / (12 * X ^ (ε / 4)) := by
    rw [Real.rpow_sub hX', Real.rpow_one, div_div, mul_comm (X ^ (ε / 4)) 12]
  rw [heq]
  exact (sub_le_sub_right hdiv 1).trans (shellWidth_lower hX'.le)

theorem eventually_shellWidth_scale_lower {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      X ^ (1 - ε / 4) / 24 ≤ (shellWidth (scaleLength ε X) X : ℝ) := by
  have hp := tendsto_rpow_atTop (show 0 < 1 - ε / 4 by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hp.eventually_ge_atTop 24] with X hX hP
  linarith [shellWidth_scale_lower hε hX]

/-- The factor of two pays for the Markov deletion and the fixed modulus.
The seed count and the logarithmic time count are unconditional consequences
of the literal affine shell, independently of the arithmetic sieve. -/
theorem eventually_shell_scale {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧
      2 * X ^ (1 - ε) ≤ ((shellWidth (scaleLength ε X) X / signModulus : ℕ) : ℝ) ∧
      (ε / (8 * Real.log 2)) * Real.log X ≤ (scaleLength ε X : ℝ) := by
  have hm : 0 < signModulus := by decide
  have hm' : 0 < (signModulus : ℝ) := by exact_mod_cast hm
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α := ε / (4 * Real.log 2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hpow := tendsto_rpow_atTop (show 0 < 3 * ε / 4 by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hpow.eventually_ge_atTop (48 * (signModulus : ℝ)),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 / α)] with X hX hP hL
  let h := scaleLength ε X
  let U := shellWidth h X
  have hX' : 0 < X := by linarith
  have hU : X ^ (1 - ε / 4) / 12 - 1 ≤ (U : ℝ) := shellWidth_scale_lower hε hX
  have hfloor : U < signModulus * (U / signModulus) + signModulus := by
    have hrem := Nat.mod_lt U hm
    have hdiv := Nat.mod_add_div U signModulus
    omega
  have hfloor' : (U : ℝ) < (signModulus : ℝ) * ((U / signModulus : ℕ) : ℝ) +
      (signModulus : ℝ) := by exact_mod_cast hfloor
  have hY : 1 ≤ X ^ (1 - ε) := Real.one_le_rpow hX (by linarith)
  have hYpow : X ^ (1 - ε / 4) = X ^ (1 - ε) * X ^ (3 * ε / 4) := by
    rw [← Real.rpow_add hX']
    congr 1
    ring
  have hW : 48 * (signModulus : ℝ) * X ^ (1 - ε) ≤ X ^ (1 - ε / 4) := by
    rw [hYpow, mul_comm (X ^ (1 - ε)) (X ^ (3 * ε / 4))]
    exact mul_le_mul_of_nonneg_right hP (by positivity)
  have hm1 : 1 ≤ (signModulus : ℝ) := by exact_mod_cast (show 1 ≤ signModulus by omega)
  have hmY : (signModulus : ℝ) ≤ (signModulus : ℝ) * X ^ (1 - ε) := by
    simpa using mul_le_mul_of_nonneg_left hY hm'.le
  refine ⟨hX, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hm').mp
    nlinarith only [hU, hfloor', hW, hm1, hmY]
  · have h2 : 2 ≤ α * Real.log X := by
      rw [mul_comm]
      exact (div_le_iff₀ hα).mp hL
    have hlen := (scaleLength_log_bounds hε hX).1
    have heq : (ε / (8 * Real.log 2)) * Real.log X = α * Real.log X / 2 := by
      dsimp [α]
      field_simp [hlog₂.ne']
      ring
    rw [heq]
    change α * Real.log X - 1 < (h : ℝ) at hlen
    change α * Real.log X / 2 ≤ (h : ℝ)
    linarith

theorem tendsto_scaleLength_atTop {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (scaleLength ε) atTop atTop := by
  refine tendsto_atTop.mpr (fun n => ?_)
  let β := ε / (8 * Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < β := by dsimp [β]; positivity
  filter_upwards [eventually_shell_scale hε hε',
    Real.tendsto_log_atTop.eventually_ge_atTop ((n : ℝ) / β)] with X hX hN
  have hN' : (n : ℝ) ≤ β * Real.log X := by
    rw [mul_comm]
    exact (div_le_iff₀ hβ).mp hN
  exact_mod_cast hN'.trans hX.2.2

/-- A common natural ceiling on every state on the sampled prefixes. -/
def scaleStateCeil (ε X : ℝ) : ℕ := ⌈2 * X ^ (1 + ε / 4)⌉₊

theorem scaleStateCeil_le {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    (scaleStateCeil ε X : ℝ) ≤ 3 * X ^ (1 + ε / 4) := by
  have hp : 1 ≤ X ^ (1 + ε / 4) := Real.one_le_rpow hX (by linarith)
  have hc : (scaleStateCeil ε X : ℝ) < 2 * X ^ (1 + ε / 4) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

private theorem ratio_pow_scaleLength_le {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    (3 / 2 : ℝ) ^ scaleLength ε X ≤ X ^ (ε / 4) :=
  (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (two_pow_scaleLength_le hε hX)

theorem state_bounds_at_scale {ε X : ℝ} {u i : ℕ} (hε : 0 < ε) (hX : 1 ≤ X)
    (hu : 0 < u) (hi : i ≤ scaleLength ε X)
    (hseed : X / 2 ≤ (RecordPivotPath.seed (scaleLength ε X) u : ℝ) ∧
      (RecordPivotPath.seed (scaleLength ε X) u : ℝ) ≤ X) :
    X / 2 ≤ (RecordPivotPath.state (scaleLength ε X) u i : ℝ) ∧
      RecordPivotPath.state (scaleLength ε X) u i ≤ scaleStateCeil ε X := by
  have h := RecordPivotPath.oddState_add_one_le_ratio_pow hu hi
  rw [RecordPivotPath.oddState_eq_state hu hi] at h
  have hX' : 0 < X := by linarith
  have hy : (RecordPivotPath.seed (scaleLength ε X) u : ℝ) + 1 ≤ 2 * X := by linarith [hseed.2]
  have hpow := ratio_pow_scaleLength_le hε hX
  have hupper : (RecordPivotPath.state (scaleLength ε X) u i : ℝ) + 1 ≤
      2 * X ^ (1 + ε / 4) := calc
    _ ≤ _ := h
    _ ≤ X ^ (ε / 4) * (2 * X) := mul_le_mul hpow hy (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hX', Real.rpow_one]; ring
  have hceil : 2 * X ^ (1 + ε / 4) ≤ (scaleStateCeil ε X : ℝ) := Nat.le_ceil _
  refine ⟨hseed.1.trans ?_, ?_⟩
  · exact_mod_cast RecordPivotPath.state_le_state hu (Nat.zero_le i) hi
  · have hcast : (RecordPivotPath.state (scaleLength ε X) u i : ℝ) ≤
        (scaleStateCeil ε X : ℝ) := by linarith
    exact_mod_cast hcast

/-- The chosen dyadic levels remain strictly below the theorem's height cap. -/
theorem eventually_pair_height {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u i j : ℕ, 0 < u →
      (RecordPivotPath.seed (scaleLength ε X) u : ℝ) ≤ X →
      RecordPivotPath.IsDyadicPair (scaleLength ε X) u i j →
      (2 : ℝ) ^ (j + 1) < X ^ (1 + ε) := by
  have hp := tendsto_rpow_atTop (show 0 < 3 * ε / 4 by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hp.eventually_ge_atTop 2] with X hX hP
  intro u i j hu hy hij
  have hX' : 0 < X := by linarith
  have hpow : X ^ (ε / 4) * X * X ^ (3 * ε / 4) = X ^ (1 + ε) := by
    calc
      _ = X ^ (ε / 4) * X ^ (1 : ℝ) * X ^ (3 * ε / 4) := by rw [Real.rpow_one]
      _ = X ^ (ε / 4 + 1 + 3 * ε / 4) := by rw [Real.rpow_add hX', Real.rpow_add hX']
      _ = _ := by
        congr 1
        ring
  calc
    _ < _ := RecordPivotPath.dyadicPair_height_lt hu hij
    _ ≤ X ^ (ε / 4) * (2 * X) := mul_le_mul (ratio_pow_scaleLength_le hε hX)
      (by linarith) (by positivity) (by positivity)
    _ = X ^ (ε / 4) * X * 2 := by ring
    _ ≤ X ^ (ε / 4) * X * X ^ (3 * ε / 4) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := hpow

/-- The explicit rotation bound leaves a positive linear count even after
discarding the prescribed maximum number of bad owners. -/
theorem default_cutoff_retains {h : ℕ} (hh : 320000 ≤ h) :
    (h : ℝ) / 80000 ≤ (((h - 5) / 40000 - h / 160000 : ℕ) : ℝ) := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 80000)).mpr
  have hn : h ≤ ((h - 5) / 40000 - h / 160000) * 80000 := by omega
  exact_mod_cast hn

/-- A uniform per-state bad fraction small enough to survive restriction to
the fixed sign class. The factor two in the shell count is included explicitly. -/
theorem markov_budget_of_mean_bound {h U I : ℕ} (hh : 1 ≤ h)
    (hU : 2 * signModulus ≤ U)
    (hI : (I : ℝ) ≤ ((h + 1 : ℕ) : ℝ) * (U : ℝ) / (1280000 * (signModulus : ℝ))) :
    2 * I ≤ (h / 160000 + 1) * (U / signModulus) := by
  have hm : 0 < signModulus := by decide
  have hm' : 0 < (signModulus : ℝ) := by exact_mod_cast hm
  have hdivU : U < signModulus * (U / signModulus) + signModulus := by
    have hrem := Nat.mod_lt U hm
    have hsum := Nat.mod_add_div U signModulus
    omega
  have hdivU' : (U : ℝ) < (signModulus : ℝ) * ((U / signModulus : ℕ) : ℝ) +
      (signModulus : ℝ) := by exact_mod_cast hdivU
  have hU' : 2 * (signModulus : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hUF : (U : ℝ) / (2 * (signModulus : ℝ)) ≤ ((U / signModulus : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (signModulus : ℝ))).mpr
    nlinarith only [hdivU', hU']
  have hdivh : h ≤ (h / 160000 + 1) * 160000 := by omega
  have hhF : (h : ℝ) / 160000 ≤ ((h / 160000 + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 160000)).mpr
    exact_mod_cast hdivh
  have h2h : ((h + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
    exact_mod_cast (show h + 1 ≤ 2 * h by omega)
  have hb : 2 * (I : ℝ) ≤ ((h / 160000 + 1 : ℕ) : ℝ) *
      ((U / signModulus : ℕ) : ℝ) := calc
    _ ≤ 2 * (((h + 1 : ℕ) : ℝ) * (U : ℝ) / (1280000 * (signModulus : ℝ))) :=
      mul_le_mul_of_nonneg_left hI (by norm_num)
    _ ≤ 2 * ((2 * (h : ℝ)) * (U : ℝ) / (1280000 * (signModulus : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2h (Nat.cast_nonneg _))
          (by positivity)) (by norm_num)
    _ = ((h : ℝ) / 160000) * ((U : ℝ) / (2 * (signModulus : ℝ))) := by
      field_simp [hm'.ne']
      ring
    _ ≤ _ := mul_le_mul hhF hUF (by positivity) (by positivity)
  exact_mod_cast hb

/-- Realize any finite offset set as distinct physical starting integers. -/
theorem card_seed_image {h a : ℕ} (ha : 0 < a) (A : Finset ℕ) :
    (A.image (fun v => RecordPivotPath.seed h (a + v))).card = A.card := by
  apply card_image_of_injective
  intro v w hvw
  have hv : 0 < a + v := by omega
  have hw : 0 < a + w := by omega
  have he : (RecordPivotPath.seed h (a + v) : ℝ) =
      (RecordPivotPath.seed h (a + w) : ℝ) := by exact_mod_cast hvw
  rw [cast_seed hv, cast_seed hw] at he
  have hm : (seedSlope h : ℝ) * ((a + v : ℕ) : ℝ) =
      (seedSlope h : ℝ) * ((a + w : ℕ) : ℝ) := by linarith
  have hn : (seedSlope h : ℝ) ≠ 0 := by exact_mod_cast (seedSlope_pos h).ne'
  have hvw' : a + v = a + w := by exact_mod_cast (mul_left_cancel₀ hn hm)
  exact Nat.add_left_cancel hvw'

/-- From the finite incidence budget and the available pairs, obtain
distinct odd, three-free starts in the exact physical shell and a positive
logarithmic count on each start. The numeric scale bounds on the seed and
pair counts are supplied by `eventually_shell_scale`. -/
theorem abundance_at_scale {ε δ X : ℝ} {h a U r T K : ℕ}
    (hX : 1 ≤ X) (hδ : 0 ≤ δ)
    (ha : a = shellStart h X) (hU : U = shellWidth h X)
    (hseeds : 2 * X ^ (1 - ε) ≤ ((U / signModulus : ℕ) : ℝ))
    (hLen : (ε / (8 * Real.log 2)) * Real.log X ≤ (h : ℝ))
    (hslack : δ * (h : ℝ) ≤ ((K - T : ℕ) : ℝ))
    (privateOwner : ℕ → ℕ → Prop) (pairs : ℕ → Finset ℕ)
    (hadm : ∀ v ∈ sampledParams a U r, ∀ i ∈ pairs (a + v),
      4 ≤ i ∧ i + 1 ≤ h ∧ 50 ∣ i)
    (hpairs : ∀ v ∈ sampledParams a U r, K ≤ (pairs (a + v)).card)
    (hbudget : 2 * badIncidences (range U) h (fun v => privateOwner (a + v)) ≤
      (T + 1) * (U / signModulus)) :
    ∃ seeds : Finset ℕ, X ^ (1 - ε) ≤ (seeds.card : ℝ) ∧
      ∀ y ∈ seeds, X / 2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ X ∧ Odd y ∧ ¬ 3 ∣ y ∧
        ∃ u : ℕ, y = RecordPivotPath.seed h u ∧ 0 < u ∧ Nat.ModEq signModulus u r ∧
          let retained := goodPairs (pairs u) (badStates h u privateOwner)
          (δ * (ε / (8 * Real.log 2))) * Real.log X ≤ (retained.card : ℝ) ∧
            ∀ i ∈ retained, i ∈ pairs u ∧ privateOwner u (i - 2) ∧ privateOwner u (i - 1) := by
  obtain ⟨G, hGS, hGcard, hG⟩ :=
    abundance_of_finite_bounds h a U r T K privateOwner pairs hadm hpairs hbudget
  have hX₀ : 0 ≤ X := by linarith
  have ha' : 0 < a := by rw [ha]; exact shellStart_pos hX₀
  refine ⟨G.image (fun v => RecordPivotPath.seed h (a + v)), ?_, ?_⟩
  · rw [card_seed_image ha']
    have hc : ((U / signModulus : ℕ) : ℝ) ≤ 2 * (G.card : ℝ) := by exact_mod_cast hGcard
    linarith
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have hvS := hGS hv
    change v ∈ (range U).filter (fun w => Nat.ModEq signModulus (a + w) r) at hvS
    obtain ⟨hvU, hvC⟩ := mem_filter.mp hvS
    have hvW : v < shellWidth h X := by simpa [hU] using mem_range.mp hvU
    have hsh := (offset_iff_seed_mem_shell hX₀).mp hvW
    rw [← ha] at hsh
    have hu : 0 < a + v := by omega
    have hret := hG v hv
    refine ⟨hsh.1, hsh.2, RecordPivotPath.seed_odd hu, RecordPivotPath.seed_not_three_dvd hu,
      a + v, rfl, hu, hvC, ?_, hret.2⟩
    have hc : ((K - T : ℕ) : ℝ) ≤
        ((goodPairs (pairs (a + v)) (badStates h (a + v) privateOwner)).card : ℝ) := by
      exact_mod_cast hret.1
    calc
      _ = δ * ((ε / (8 * Real.log 2)) * Real.log X) := by ring
      _ ≤ δ * (h : ℝ) := mul_le_mul_of_nonneg_left hLen hδ
      _ ≤ _ := hslack.trans hc

end

end Langlands.RecordPivotAbundance
