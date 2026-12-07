import Langlands.JointOrbitAlgebra
import Langlands.HistoryEvents
import Langlands.Seam

/-!
# Histories and tail readouts in a congruence class

The uniform fertile-target theorem in `artifacts/residue-count-0926/proof.md`,
§1(3), is a written source, not a theorem in the imported Lean modules.  Its
exact specialization is an explicit argument below.  In particular, the
formalized root-one residue theorem alone does not supply its uniform bound.
The separate component-coverage interface needs no bound and is sufficient for
all readout results.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.CFLocalHistory

open Langlands.History Langlands.JointOrbitAlgebra

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- Integer congruence, including classes represented by negative integers. -/
def InClass (M : ℕ) (a : ℤ) (n : ℕ) : Prop := (M : ℤ) ∣ (n : ℤ) - a

/-- The reviewed uniform fertile-target supplier, specialized to the actual
positive shortcut map.  The bound depends only on the modulus, not on the
class or target.  This is an explicit external premise. -/
def UniformFertileTarget : Prop :=
  ∀ M : ℕ, 0 < M → ∃ E : ℕ, ∀ (a : ℤ) (y : ℕ),
    0 < y → ¬ 3 ∣ y → ∃ m u : ℕ,
      0 < m ∧ InClass M a m ∧ u ≤ E ∧ (shortcut^[u]) m = y

/-- Every positive component is represented in every residue class of a positive modulus.
This is the weaker interface needed for tail-invariant readouts. -/
def ComponentCoverage : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (a : ℤ) (n : ℕ), 0 < n →
    ∃ m i j : ℕ, 0 < m ∧ InClass M a m ∧
      (shortcut^[i]) n = (shortcut^[j]) m

/-- Every positive orbit has arbitrarily late positive three-unit states. -/
theorem late_three_unit (n N : ℕ) (hn : 0 < n) :
    ∃ t ≥ N, 0 < (shortcut^[t]) n ∧ ¬ 3 ∣ (shortcut^[t]) n := by
  obtain ⟨j, hj, ho⟩ := exists_odd_clock_ge n hn N
  let x := (shortcut^[j]) n
  have hx : 0 < x := shortcut_iterate_pos ⟨n, hn⟩ j
  have h3 : ¬ 3 ∣ shortcut x := by
    have hxnot : ¬ Even x := Nat.not_even_iff_odd.mpr ho
    simp only [shortcut, Collatz.shortcutStep, if_neg hxnot]
    obtain ⟨k, hk⟩ := ho
    omega
  refine ⟨j + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
    exact Collatz.shortcutStep_pos hx
  · rw [Function.iterate_succ_apply']
    exact h3

/-- The supplier meets the given orbit with a prescribed excess of forward
clock over the predecessor clock. -/
theorem bounded_meeting (h : UniformFertileTarget) (M : ℕ) (hM : 0 < M)
    (a : ℤ) (n r : ℕ) (hn : 0 < n) :
    ∃ m t u : ℕ, 0 < m ∧ InClass M a m ∧ u + r ≤ t ∧
      (shortcut^[t]) n = (shortcut^[u]) m := by
  obtain ⟨E, hE⟩ := h M hM
  obtain ⟨t, ht, hy, hy3⟩ := late_three_unit n (E + r) hn
  obtain ⟨m, u, hm, hclass, hu, he⟩ := hE a _ hy hy3
  exact ⟨m, t, u, hm, hclass, by omega, he.symm⟩

theorem componentCoverage_of_uniform (h : UniformFertileTarget) : ComponentCoverage := by
  intro M hM a n hn
  obtain ⟨m, t, u, hm, hc, _, he⟩ := bounded_meeting h M hM a n 0 hn
  exact ⟨m, t, u, hm, hc, he⟩

/-- With ordered clocks, the literal history is a polynomial head plus a
Frobenius power of the other literal history. No root extraction is used. -/
theorem history_of_ordered_meeting (n m t u : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hu : u ≤ t) (he : (shortcut^[t]) n = (shortcut^[u]) m) :
    ∃ P : F₂[X], laurentHistory shortcut n =
      algebraMap Base Laurent (P : Base) + laurentHistory shortcut m ^ (2 ^ (t - u)) := by
  let j := t - u
  have hj : u + j = t := Nat.add_sub_of_le hu
  have hnhead := actualModel.head_transport ⟨n, hn⟩ t
  have hmhead := actualModel.head_transport ⟨m, hm⟩ u
  change laurentHistory shortcut n =
    algebraMap Base Laurent (headPolynomial shortcut n t : Base) +
      laurentHistory shortcut ((shortcut^[t]) n) ^ (2 ^ t) at hnhead
  change laurentHistory shortcut m =
    algebraMap Base Laurent (headPolynomial shortcut m u : Base) +
      laurentHistory shortcut ((shortcut^[u]) m) ^ (2 ^ u) at hmhead
  have hp := congrArg (fun z : Laurent => z ^ (2 ^ j)) hmhead
  rw [add_pow_char_pow, ← pow_mul, ← pow_add, hj, ← he] at hp
  refine ⟨headPolynomial shortcut n t + (headPolynomial shortcut m u) ^ (2 ^ j), ?_⟩
  simp only [RatFunc.coePolynomial_eq_algebraMap, map_add, map_pow]
  change laurentHistory shortcut n =
    algebraMap Base Laurent (headPolynomial shortcut n t : Base) +
      (algebraMap Base Laurent (headPolynomial shortcut m u : Base)) ^ (2 ^ j) +
      laurentHistory shortcut m ^ (2 ^ j)
  rw [hnhead, hp]
  have hz : (algebraMap Base Laurent (headPolynomial shortcut m u : Base)) ^ (2 ^ j) +
      (algebraMap Base Laurent (headPolynomial shortcut m u : Base)) ^ (2 ^ j) = 0 :=
    CharTwo.add_self_eq_zero _
  calc
    _ = algebraMap Base Laurent (headPolynomial shortcut n t : Base) + 0 +
        laurentHistory shortcut ((shortcut^[t]) n) ^ (2 ^ t) := by simp
    _ = algebraMap Base Laurent (headPolynomial shortcut n t : Base) +
        ((algebraMap Base Laurent (headPolynomial shortcut m u : Base)) ^ (2 ^ j) +
         (algebraMap Base Laurent (headPolynomial shortcut m u : Base)) ^ (2 ^ j)) +
        laurentHistory shortcut ((shortcut^[t]) n) ^ (2 ^ t) := by rw [hz]
    _ = _ := by abel

/-- A source in the prescribed class generates the target history at any
requested Frobenius depth. -/
theorem history_in_class_at_depth (h : UniformFertileTarget) (M : ℕ) (hM : 0 < M)
    (a : ℤ) (n r : ℕ) (hn : 0 < n) :
    ∃ m j : ℕ, ∃ P : F₂[X], 0 < m ∧ InClass M a m ∧ r ≤ j ∧
      laurentHistory shortcut n = algebraMap Base Laurent (P : Base) +
        laurentHistory shortcut m ^ (2 ^ j) := by
  obtain ⟨m, t, u, hm, hc, hclock, he⟩ := bounded_meeting h M hM a n r hn
  have hu : u ≤ t := by omega
  obtain ⟨P, hp⟩ := history_of_ordered_meeting n m t u hn hm hu he
  exact ⟨m, t-u, P, hm, hc, by omega, hp⟩

/-- Literal Laurent histories, with the base algebra retained. -/
noncomputable def historyAlgebra (S : Set ℕ) : Subalgebra Base Laurent :=
  Algebra.adjoin Base {z | ∃ n ∈ S, z = laurentHistory shortcut n}

/-- Each positive arithmetic progression generates the entire literal
positive-source history algebra, conditional only on the displayed supplier. -/
theorem historyAlgebra_class_eq (h : UniformFertileTarget) (M : ℕ) (hM : 0 < M)
    (a : ℤ) :
    historyAlgebra {n | 0 < n ∧ InClass M a n} = historyAlgebra {n | 0 < n} := by
  apply le_antisymm
  · apply Algebra.adjoin_mono
    rintro z ⟨n, ⟨hn, _⟩, rfl⟩
    exact ⟨n, hn, rfl⟩
  · apply Algebra.adjoin_le
    rintro z ⟨n, hn, rfl⟩
    obtain ⟨m, j, P, hm, hc, _, he⟩ := history_in_class_at_depth h M hM a n 0 hn
    rw [he]
    exact (historyAlgebra {n | 0 < n ∧ InClass M a n}).add_mem
      (Subalgebra.algebraMap_mem _ _)
      ((historyAlgebra {n | 0 < n ∧ InClass M a n}).pow_mem
        (Algebra.subset_adjoin ⟨m, ⟨hm, hc⟩, rfl⟩) _)

/-- Invariance on each actual positive shortcut edge. -/
def TailInvariant {α : Type*} (F : ℕ → α) : Prop :=
  ∀ n, 0 < n → F n = F (shortcut n)

theorem tailInvariant_iter {α : Type*} {F : ℕ → α} (hF : TailInvariant F)
    (n : ℕ) (hn : 0 < n) (t : ℕ) : F n = F ((shortcut^[t]) n) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (hF n hn).trans (ih _ (Collatz.shortcutStep_pos hn))

/-- Every value on a positive orbit is attained in every class. -/
theorem full_range_in_class {α : Type*} (hcover : ComponentCoverage)
    (F : ℕ → α) (hF : TailInvariant F) (M : ℕ) (hM : 0 < M)
    (a : ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ InClass M a m ∧ F m = F n := by
  obtain ⟨m, i, j, hm, hc, he⟩ := hcover M hM a n hn
  refine ⟨m, hm, hc, ?_⟩
  exact (tailInvariant_iter hF m hm j).trans
    ((congrArg F he.symm).trans (tailInvariant_iter hF n hn i).symm)

/-- Continuity at a positive source for the congruence topology, expressed
explicitly by a modulus rather than introducing a global topology instance. -/
def CongruenceContinuousAt {α : Type*} [MetricSpace α] (F : ℕ → α) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ,
    0 < m → InClass M (n : ℤ) m → dist (F m) (F n) < ε

/-- Under component coverage, continuity at even one positive source forces a
tail-invariant metric-valued readout to be constant on all positive sources. -/
theorem continuousAt_iff_constant {α : Type*} [MetricSpace α]
    (hcover : ComponentCoverage) (F : ℕ → α) (hF : TailInvariant F)
    (n : ℕ) (_hn : 0 < n) :
    CongruenceContinuousAt F n ↔ ∀ x, 0 < x → F x = F n := by
  constructor
  · intro hcont x hx
    by_contra hne
    have hd : 0 < dist (F x) (F n) := dist_pos.mpr hne
    obtain ⟨M, hM, hsmall⟩ := hcont _ hd
    obtain ⟨m, hm, hc, hv⟩ := full_range_in_class hcover F hF M hM (n : ℤ) x hx
    have hlt := hsmall m hm hc
    rw [hv] at hlt
    exact (lt_irrefl _) hlt
  · intro hconst ε hε
    refine ⟨1, by decide, ?_⟩
    intro m hm _
    rw [hconst m hm, dist_self]
    exact hε

/-- The unit value propagates to every source reaching 1. -/
theorem readout_eq_unit_of_reachesOne {α : Type*} (F : ℕ → α)
    (hF : TailInvariant F) (n : ℕ) (hn : 0 < n) (hunit : ReachesOne n) :
    F n = F 1 := by
  obtain ⟨t, ht⟩ := hunit
  simpa only [ht] using tailInvariant_iter hF n hn t

/-- If an exceptional component has a specified distance from the unit value,
every class contains two sources separated by at least that distance. -/
theorem oscillation_in_every_class {α : Type*} [MetricSpace α]
    (hcover : ComponentCoverage) (F : ℕ → α) (hF : TailInvariant F)
    (δ : ℝ) (n : ℕ) (hn : 0 < n) (hgap : δ ≤ dist (F n) (F 1))
    (M : ℕ) (hM : 0 < M) (a : ℤ) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ InClass M a x ∧ InClass M a y ∧
      δ ≤ dist (F x) (F y) := by
  obtain ⟨x, hx, hxc, hxe⟩ := full_range_in_class hcover F hF M hM a n hn
  obtain ⟨y, hy, hyc, hye⟩ := full_range_in_class hcover F hF M hM a 1 (by decide)
  exact ⟨x, y, hx, hy, hxc, hyc, by simpa [hxe, hye] using hgap⟩

/-- Either every positive source reaches 1, or every congruence class
contains two readout values separated by the stated unit/exception gap. -/
theorem all_reachOne_or_oscillation {α : Type*} [MetricSpace α]
    (hcover : ComponentCoverage) (F : ℕ → α) (hF : TailInvariant F)
    (δ : ℝ)
    (hgap : ∀ n, 0 < n → ¬ ReachesOne n → δ ≤ dist (F n) (F 1)) :
    (∀ n, 0 < n → ReachesOne n) ∨
      ∀ M : ℕ, 0 < M → ∀ a : ℤ, ∃ x y : ℕ,
        0 < x ∧ 0 < y ∧ InClass M a x ∧ InClass M a y ∧
          δ ≤ dist (F x) (F y) := by
  classical
  by_cases hall : ∀ n, 0 < n → ReachesOne n
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨n, hn, hbad⟩ := hall
    exact Or.inr fun M hM a =>
      oscillation_in_every_class hcover F hF δ n hn (hgap n hn hbad) M hM a

/-- Any positive separation of every nonterminating component from the unit
value turns continuity at one positive source into the Collatz assertion. -/
theorem continuousAt_iff_all_reachOne {α : Type*} [MetricSpace α]
    (hcover : ComponentCoverage) (F : ℕ → α) (hF : TailInvariant F)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ n, 0 < n → ¬ ReachesOne n → δ ≤ dist (F n) (F 1))
    (n : ℕ) (hn : 0 < n) :
    CongruenceContinuousAt F n ↔ ∀ x, 0 < x → ReachesOne x := by
  constructor
  · intro hcont x hx
    by_contra hbad
    have hconst := (continuousAt_iff_constant hcover F hF n hn).mp hcont
    have he : F x = F 1 := (hconst x hx).trans (hconst 1 (by decide)).symm
    have hg := hgap x hx hbad
    rw [he, dist_self] at hg
    exact (not_le_of_gt hδ) hg
  · intro hall
    apply (continuousAt_iff_constant hcover F hF n hn).mpr
    intro x hx
    exact (readout_eq_unit_of_reachesOne F hF x hx (hall x hx)).trans
      (readout_eq_unit_of_reachesOne F hF n hn (hall n hn)).symm

end Langlands.CFLocalHistory
