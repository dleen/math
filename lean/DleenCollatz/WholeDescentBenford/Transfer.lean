import DleenCollatz.WholeDescentBenford.Orbit

/-!
# Paper 23: exceptional sets and stopped-window transfer

The source interface below uses real probabilities of events. It supports finite
uniform sampling and does not impose independence on successive windows.
`stopped_window_transfer_of_controls` separates the deterministic window split
from its probability bounds; producing those bounds from the paper's landing
comparison and prefix coupling is an additional obligation.
-/

namespace Collatz.WholeDescentBenford

open Finset Filter
open scoped Topology Classical

/-- The elementary event inequalities needed by all transfer arguments. -/
structure Source where
  mass : Set ℕ → ℝ
  nonneg : ∀ E, 0 ≤ mass E
  mono : ∀ {E F}, E ⊆ F → mass E ≤ mass F
  subadd : ∀ E F, mass (E ∪ F) ≤ mass E + mass F
  empty : mass ∅ = 0

noncomputable def uniformSource (s : Finset ℕ) : Source := by
  classical
  refine ⟨fun E => (∑ n ∈ s, E.indicator (fun _ => (1 : ℝ)) n) / s.card,
    ?_, ?_, ?_, ?_⟩
  · intro E
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg (fun n _ => Set.indicator_nonneg (fun _ _ => by positivity) n)
  · intro E F h
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro n hn
    by_cases he : n ∈ E
    · simp [he, h he]
    · simp only [Set.indicator_of_notMem he]
      exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro E F
    have h : (∑ n ∈ s, (E ∪ F).indicator (fun _ => (1 : ℝ)) n) ≤
        (∑ n ∈ s, E.indicator (fun _ => (1 : ℝ)) n) +
          ∑ n ∈ s, F.indicator (fun _ => (1 : ℝ)) n := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro n hn
      by_cases he : n ∈ E <;> by_cases hf : n ∈ F <;> simp [he, hf]
    simpa only [add_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)
  · simp

@[simp] theorem uniformSource_mass (s : Finset ℕ) (E : Set ℕ) :
    (uniformSource s).mass E = ((s.filter (· ∈ E)).card : ℝ) / s.card := by
  classical
  simp [uniformSource, Set.indicator]

noncomputable def naturalSource (X : ℕ) : Source := uniformSource (range X)

@[simp] theorem naturalSource_mass (X : ℕ) (E : Set ℕ) :
    (naturalSource X).mass E = Terras.natCountingRatio E X := by
  classical
  simp only [naturalSource, uniformSource_mass, card_range, Terras.natCountingRatio,
    Terras.natCount, Nat.count_eq_card_filter_range]

/-- Convergence to zero in probability for a possibly source-dependent observable. -/
def Vanishes (μ : ℕ → Source) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun X => (μ X).mass {n | ε < |f X n|}) atTop (𝓝 0)

def ConvergesInDensity (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Vanishes naturalSource (fun _ n => f n - a)

/-- This is the paper's exceptional-set definition of natural-density convergence. -/
theorem convergesInDensity_iff (f : ℕ → ℝ) (a : ℝ) :
    ConvergesInDensity f a ↔
      ∀ ε : ℝ, 0 < ε → Terras.HasNatDensity {n | ε < |f n - a|} 0 := by
  simp only [ConvergesInDensity, Vanishes, naturalSource_mass, Terras.HasNatDensity]

theorem Source.mass_finite_union_le (μ : Source) {ι : Type*} (s : Finset ι)
    (E : ι → Set ℕ) : μ.mass {n | ∃ i ∈ s, n ∈ E i} ≤ ∑ i ∈ s, μ.mass (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using le_of_eq μ.empty
  | @insert i s hi ih =>
      have heq : {n | ∃ j ∈ insert i s, n ∈ E j} = E i ∪ {n | ∃ j ∈ s, n ∈ E j} := by
        ext n; simp
      rw [heq, sum_insert hi]
      exact (μ.subadd _ _).trans (add_le_add le_rfl ih)

theorem Vanishes.mono {μ : ℕ → Source} {f g : ℕ → ℕ → ℝ}
    (hg : Vanishes μ g) (hfg : ∀ X n, |f X n| ≤ |g X n|) : Vanishes μ f := by
  intro ε hε
  apply squeeze_zero (fun X => (μ X).nonneg _)
    (fun X => (μ X).mono (fun n hn => lt_of_lt_of_le hn (hfg X n))) (hg ε hε)

theorem Vanishes.add {μ : ℕ → Source} {f g : ℕ → ℕ → ℝ}
    (hf : Vanishes μ f) (hg : Vanishes μ g) :
    Vanishes μ (fun X n => f X n + g X n) := by
  intro ε hε
  have hlim := (hf (ε / 2) (by linarith)).add (hg (ε / 2) (by linarith))
  simp only [add_zero] at hlim
  apply squeeze_zero (fun X => (μ X).nonneg _) _ hlim
  intro X
  apply le_trans ((μ X).mono ?_) ((μ X).subadd _ _)
  intro n hn
  change ε / 2 < |f X n| ∨ ε / 2 < |g X n|
  by_contra h
  push Not at h
  have := abs_add_le (f X n) (g X n)
  change ε < |f X n + g X n| at hn
  linarith

theorem Vanishes.const_mul {μ : ℕ → Source} {f : ℕ → ℕ → ℝ}
    (hf : Vanishes μ f) (c : ℝ) : Vanishes μ (fun X n => c * f X n) := by
  by_cases hc : c = 0
  · subst c
    intro ε hε
    simp [not_lt.mpr hε.le, Source.empty]
  intro ε hε
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hlim := hf (ε / |c|) (div_pos hε hcpos)
  apply squeeze_zero (fun X => (μ X).nonneg _) _ hlim
  intro X
  apply (μ X).mono
  intro n hn
  change ε < |c * f X n| at hn
  change ε / |c| < |f X n|
  rw [abs_mul] at hn
  exact (div_lt_iff₀ hcpos).mpr (by nlinarith)

theorem Vanishes.finset_sum {μ : ℕ → Source} {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℕ → ℝ) (hf : ∀ i ∈ s, Vanishes μ (f i)) :
    Vanishes μ (fun X n => ∑ i ∈ s, f i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro ε hε
      simp [not_lt.mpr hε.le, Source.empty]
  | @insert i s hi ih =>
      simpa [sum_insert hi] using
        (hf i (by simp)).add (ih (fun j hj => hf j (by simp [hj])))

/-- Deterministic part of the stopped-window proposition. -/
theorem stopped_window_bound {ι : Type*} (s : Finset ι) (A weight : ι → ℝ)
    {total bottom ε C L κ K : ℝ}
    (hsplit : total = (∑ i ∈ s, A i) + bottom)
    (hwin : ∀ i ∈ s, |A i| ≤ ε * weight i)
    (hε : 0 ≤ ε) (hbudget : ∑ i ∈ s, weight i ≤ C * L)
    (hκ : 0 < κ) (hL : 0 < L) (hK : κ * L ≤ K) :
    |total / K| ≤ ε * C / κ + |bottom| / (κ * L) := by
  have hden : 0 < κ * L := mul_pos hκ hL
  have hKpos : 0 < K := hden.trans_le hK
  have hnum : |total| ≤ ε * (C * L) + |bottom| := by
    rw [hsplit]
    apply (abs_add_le _ _).trans
    apply add_le_add _ le_rfl
    calc
      |∑ i ∈ s, A i| ≤ ∑ i ∈ s, |A i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, ε * weight i := sum_le_sum hwin
      _ = ε * ∑ i ∈ s, weight i := (mul_sum ..).symm
      _ ≤ ε * (C * L) := mul_le_mul_of_nonneg_left hbudget hε
  rw [abs_div, abs_of_pos hKpos]
  calc
    |total| / K ≤ |total| / (κ * L) := div_le_div_of_nonneg_left (abs_nonneg _) hden hK
    _ ≤ (ε * (C * L) + |bottom|) / (κ * L) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = ε * C / κ + |bottom| / (κ * L) := by
      field_simp [hκ.ne', hL.ne']

/-- Two-limit transfer from window controls. The bottom is allowed to depend on
`R`; its bound is fixed before the source scale tends to infinity. The event
bound includes failed passages, bad windows, and short samples. -/
theorem stopped_window_transfer_of_controls
    (μ : ℕ → Source) (F : ℕ → ℝ) (L : ℕ → ℝ) (C κ : ℝ)
    (hC : 0 < C) (hκ : 0 < κ) (hL : Tendsto L atTop atTop)
    (tail : ℝ → ℕ → ℝ) (small : ℝ → ℕ → ℕ → ℝ)
    (bad : ℝ → ℕ → ℕ → Set ℕ) (bottom : ℕ → ℝ)
    (htail : ∀ ε, 0 < ε → Tendsto (tail ε) atTop (𝓝 0))
    (hsmall : ∀ ε, 0 < ε → ∀ R, Tendsto (small ε R) atTop (𝓝 0))
    (hbad : ∀ ε, 0 < ε → ∀ R, ∀ᶠ X in atTop,
      (μ X).mass (bad ε R X) ≤ tail ε R + small ε R X)
    (hgood : ∀ ε, 0 < ε → ∀ R, ∀ᶠ X in atTop, ∀ n ∉ bad ε R X,
      |F n| ≤ ε * C / κ + |bottom R| / (κ * L X)) :
    Vanishes μ (fun _ n => F n) := by
  intro δ hδ
  let ε := δ * κ / (4 * C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hmain : ε * C / κ = δ / 4 := by dsimp [ε]; field_simp
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun X => ha.trans_le ((μ X).nonneg _))
  · intro a ha
    obtain ⟨R, hR⟩ := ((tendsto_order.1 (htail ε hε)).2 (a / 2) (by linarith)).exists
    have hbottom : Tendsto (fun X => |bottom R| / (κ * L X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hL.const_mul_atTop hκ)
    have hbounds := (tendsto_order.1 hbottom).2 (δ / 2) (by linarith)
    have hsm := (tendsto_order.1 (hsmall ε hε R)).2 (a / 2) (by linarith)
    filter_upwards [hbad ε hε R, hgood ε hε R, hbounds, hsm] with X hb hg hbot hs
    have hsub : {n | δ < |F n|} ⊆ bad ε R X := by
      intro n hn
      by_contra hn'
      have h := hg n hn'
      rw [hmain] at h
      change δ < |F n| at hn
      linarith
    exact (((μ X).mono hsub).trans hb).trans_lt (by linarith)

/-- Unified finite-window transfer: exact additive split, the geometric weight
budget, a fixed-cutoff bottom, and a long denominator are combined on one good
event. The exceptional-event bound must be supplied from landing comparisons
and window estimates. No independence of windows is assumed. -/
theorem stopped_window_transfer
    (μ : ℕ → Source) (A K : ℕ → ℝ) (L : ℕ → ℝ) (C κ : ℝ)
    (hC : 0 < C) (hκ : 0 < κ) (hL : Tendsto L atTop atTop)
    (windows : ℕ → ℕ → ℕ → Finset ℕ)
    (piece weight : ℕ → ℕ → ℕ → ℕ → ℝ)
    (remainder : ℕ → ℕ → ℕ → ℝ) (bottom : ℕ → ℝ)
    (tail : ℝ → ℕ → ℝ) (small : ℝ → ℕ → ℕ → ℝ)
    (bad : ℝ → ℕ → ℕ → Set ℕ)
    (htail : ∀ ε, 0 < ε → Tendsto (tail ε) atTop (𝓝 0))
    (hsmall : ∀ ε, 0 < ε → ∀ R, Tendsto (small ε R) atTop (𝓝 0))
    (hbad : ∀ ε, 0 < ε → ∀ R, ∀ᶠ X in atTop,
      (μ X).mass (bad ε R X) ≤ tail ε R + small ε R X)
    (hcontrol : ∀ ε, 0 < ε → ∀ R, ∀ᶠ X in atTop, ∀ n ∉ bad ε R X,
      A n = (∑ i ∈ windows R X n, piece R X n i) + remainder R X n ∧
      (∀ i ∈ windows R X n, |piece R X n i| ≤ ε * weight R X n i) ∧
      (∑ i ∈ windows R X n, weight R X n i) ≤ C * L X ∧
      |remainder R X n| ≤ |bottom R| ∧ κ * L X ≤ K n) :
    Vanishes μ (fun _ n => A n / K n) := by
  apply stopped_window_transfer_of_controls μ (fun n => A n / K n) L C κ
    hC hκ hL tail small bad bottom htail hsmall hbad
  intro ε hε R
  filter_upwards [hcontrol ε hε R, hL.eventually (eventually_gt_atTop (0 : ℝ))]
    with X hc hLX
  intro n hn
  obtain ⟨hsplit, hwin, hbudget, hbottom, hK⟩ := hc n hn
  apply (stopped_window_bound (windows R X n) (piece R X n) (weight R X n)
    hsplit hwin hε.le hbudget hκ hLX hK).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hbottom (mul_pos hκ hLX).le)

/-- Structured input to the window transfer theorem. Every field describes a
finite window, its source probability, or a sample-size/bottom bound. -/
structure StoppedWindowEstimates (μ : ℕ → Source) (A K : ℕ → ℝ) where
  scale : ℕ → ℝ
  scale_diverges : Tendsto scale atTop atTop
  C : ℝ
  kappa : ℝ
  C_pos : 0 < C
  kappa_pos : 0 < kappa
  windows : ℕ → ℕ → ℕ → Finset ℕ
  piece : ℕ → ℕ → ℕ → ℕ → ℝ
  weight : ℕ → ℕ → ℕ → ℕ → ℝ
  remainder : ℕ → ℕ → ℕ → ℝ
  bottom : ℕ → ℝ
  tail : ℝ → ℕ → ℝ
  small : ℝ → ℕ → ℕ → ℝ
  bad : ℝ → ℕ → ℕ → Set ℕ
  tail_limit : ∀ ε, 0 < ε → Tendsto (tail ε) atTop (𝓝 0)
  small_limit : ∀ ε, 0 < ε → ∀ R, Tendsto (small ε R) atTop (𝓝 0)
  exceptional_bound : ∀ ε, 0 < ε → ∀ R, ∀ᶠ X in atTop,
    (μ X).mass (bad ε R X) ≤ tail ε R + small ε R X
  good : ∀ ε, 0 < ε → ∀ R, ∀ᶠ X in atTop, ∀ n ∉ bad ε R X,
    A n = (∑ i ∈ windows R X n, piece R X n i) + remainder R X n ∧
    (∀ i ∈ windows R X n, |piece R X n i| ≤ ε * weight R X n i) ∧
    (∑ i ∈ windows R X n, weight R X n i) ≤ C * scale X ∧
    |remainder R X n| ≤ |bottom R| ∧ kappa * scale X ≤ K n

theorem StoppedWindowEstimates.vanishes {μ : ℕ → Source} {A K : ℕ → ℝ}
    (h : StoppedWindowEstimates μ A K) : Vanishes μ (fun _ n => A n / K n) :=
  stopped_window_transfer μ A K h.scale h.C h.kappa h.C_pos h.kappa_pos h.scale_diverges
    h.windows h.piece h.weight h.remainder h.bottom h.tail h.small h.bad
    h.tail_limit h.small_limit h.exceptional_bound h.good

/-- A block test is evaluated at its start state, so its lookahead survives every
additive segment split. This is the paper's boundary convention. -/
noncomputable def segmentSum {α : Type*} (M : α → α) (test : α → ℝ) (v : α) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, test (M^[k] v)

theorem segmentSum_add {α : Type*} (M : α → α) (test : α → ℝ) (v : α) (s t : ℕ) :
    segmentSum M test v (s + t) = segmentSum M test v s + segmentSum M test (M^[s] v) t := by
  unfold segmentSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [Nat.add_comm s k, Function.iterate_add_apply]

/-- Elementary first-passage concatenation, including a zero-length continuation. -/
theorem first_passage_split (M : ℕ → ℕ) (v z z' s t : ℕ) (hzz' : z' ≤ z)
    (hs : ∀ k < s, z < M^[k] v)
    (ht : ∀ k < t, z' < M^[k] (M^[s] v))
    (hhit : M^[t] (M^[s] v) ≤ z') :
    M^[s + t] v ≤ z' ∧ ∀ k < s + t, z' < M^[k] v := by
  constructor
  · simpa only [Nat.add_comm s t, Function.iterate_add_apply] using hhit
  · intro k hk
    by_cases hks : k < s
    · exact hzz'.trans_lt (hs k hks)
    · have hsub : k - s < t := by omega
      have h := ht (k - s) hsub
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : s ≤ k)] at h
      exact h

/-- The geometric anchor ratio in the manuscript is strictly below one. -/
theorem anchor_constants :
    (1001 / 1000 : ℝ) * (1 - (15 / 100 : ℝ) / 2) = 925925 / 1000000 ∧
      (1 / (1 - (925925 / 1000000 : ℝ))) < 13.5 := by norm_num

/-- A finite geometric anchor budget; no independence is used. -/
theorem geometric_anchor_budget (l : ℕ → ℝ) (r L : ℝ) (m : ℕ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hL : 0 ≤ L)
    (hl : ∀ i < m, l i ≤ L * r ^ i) :
    ∑ i ∈ range m, l i ≤ L / (1 - r) := by
  calc
    ∑ i ∈ range m, l i ≤ ∑ i ∈ range m, L * r ^ i :=
      sum_le_sum (fun i hi => hl i (mem_range.mp hi))
    _ = L * ∑ i ∈ range m, r ^ i := (mul_sum ..).symm
    _ ≤ L * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left (by
        apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
        have h := geom_sum_mul_neg r m
        nlinarith [pow_nonneg hr m]) hL
    _ = L / (1 - r) := by ring

end Collatz.WholeDescentBenford
