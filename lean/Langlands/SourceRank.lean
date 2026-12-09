import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import Collatz.FirstReturn
import Collatz.FullBlock

/-!
# Source rank and chronological source arithmetic

The rank in `results/source-rank-and-descent.md` is the rational rank of
prime-valuation DIFFERENCES of the positive six-free shifted cores.  The
anchor is retained.  In particular it is unrelated to a prime count, a
modulo-three rank, or the number of observed ascents.

The definitions below use all natural prime coordinates.  The coordinates at
two, three, and nonprimes vanish for `shiftedCore`, so this is exactly the
prime-at-least-five valuation model of the written argument.  Infinite rank
is expressed by failure of `Module.Finite`, never by the natural-valued
`Module.finrank` of an infinite-dimensional space.
-/

namespace Langlands.SourceRank

noncomputable section

open scoped Nat

/-- The rational prime-valuation space, before restricting to a finite span. -/
abbrev ValuationSpace := ℕ → ℚ

/-- Integral prime valuations, included into their rational vector space. -/
def valuation (s : ℕ) : ValuationSpace := fun p => (s.factorization p : ℚ)

@[simp] theorem valuation_one : valuation 1 = 0 := by
  ext p
  simp [valuation]

theorem valuation_mul {s t : ℕ} (hs : s ≠ 0) (ht : t ≠ 0) :
    valuation (s * t) = valuation s + valuation t := by
  ext p
  simp [valuation, Nat.factorization_mul hs ht]

theorem valuation_pow (s e : ℕ) : valuation (s ^ e) = (e : ℚ) • valuation s := by
  ext p
  simp [valuation, Nat.factorization_pow]

/-- Remove the complete two- and three-parts of the actual shifted integer. -/
def shiftedCore (x : ℕ) : ℕ := ordCompl[3] (ordCompl[2] (x + 1))

theorem shiftedCore_pos (x : ℕ) : 0 < shiftedCore x := by
  apply Nat.ordCompl_pos 3
  exact (Nat.ordCompl_pos 2 (Nat.succ_ne_zero x)).ne'

theorem shiftedCore_factorization (x : ℕ) :
    (shiftedCore x).factorization = ((x + 1).factorization.erase 2).erase 3 := by
  rw [shiftedCore, Nat.factorization_ordCompl, Nat.factorization_ordCompl]

@[simp] theorem shiftedCore_factorization_two (x : ℕ) :
    (shiftedCore x).factorization 2 = 0 := by
  rw [shiftedCore_factorization]
  simp

@[simp] theorem shiftedCore_factorization_three (x : ℕ) :
    (shiftedCore x).factorization 3 = 0 := by
  rw [shiftedCore_factorization]
  simp

theorem shiftedCore_factorization_of_ne (x p : ℕ) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (shiftedCore x).factorization p = (x + 1).factorization p := by
  rw [shiftedCore_factorization, Finsupp.erase_ne hp3, Finsupp.erase_ne hp2]

/-- The source's literal two-part, three-part and retained six-free core. -/
theorem shiftedCore_decomposition (x : ℕ) :
    x + 1 = 2 ^ (x + 1).factorization 2 * 3 ^ (x + 1).factorization 3 * shiftedCore x := by
  have h2 := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
  have h3 := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] (x + 1)) 3
  have hv : (ordCompl[2] (x + 1)).factorization 3 = (x + 1).factorization 3 := by
    rw [Nat.factorization_ordCompl]
    simp
  rw [hv] at h3
  have h := (congrArg (fun z => 2 ^ (x + 1).factorization 2 * z) h3).trans h2
  simpa only [shiftedCore, hv, Nat.mul_assoc] using h.symm

theorem valuation_injective_on_positive {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : valuation s = valuation t) : s = t := by
  apply Nat.eq_of_factorization_eq hs.ne' ht.ne'
  intro p
  have hp := congrFun h p
  change (s.factorization p : ℚ) = (t.factorization p : ℚ) at hp
  exact_mod_cast hp

/-- The relative lattice's rational span, with the original anchor visible. -/
def relativeSpan {ι : Type*} (s : ι → ℕ) (anchor : ℕ) :
    Submodule ℚ ValuationSpace :=
  Submodule.span ℚ (Set.range fun i => valuation (s i) - valuation anchor)

theorem valuation_sub_mem_relativeSpan {ι : Type*} (s : ι → ℕ) (anchor : ℕ) (i : ι) :
    valuation (s i) - valuation anchor ∈ relativeSpan s anchor :=
  Submodule.subset_span ⟨i, rfl⟩

theorem relativeSpan_mono {ι κ : Type*} {s : ι → ℕ} {t : κ → ℕ} (anchor : ℕ)
    (h : Set.range s ⊆ Set.range t) : relativeSpan s anchor ≤ relativeSpan t anchor := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := h ⟨i, rfl⟩
  change valuation (s i) - valuation anchor ∈ relativeSpan t anchor
  rw [← hj]
  exact valuation_sub_mem_relativeSpan t anchor j

theorem relativeSpan_change_anchor_le {ι : Type*} (s : ι → ℕ) (a b : ℕ)
    (hb : b ∈ Set.range s) : relativeSpan s b ≤ relativeSpan s a := by
  obtain ⟨j, rfl⟩ := hb
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h := (relativeSpan s a).sub_mem
    (valuation_sub_mem_relativeSpan s a i) (valuation_sub_mem_relativeSpan s a j)
  change valuation (s i) - valuation (s j) ∈ relativeSpan s a
  have heq : valuation (s i) - valuation (s j) =
      (valuation (s i) - valuation a) - (valuation (s j) - valuation a) := by abel
  rw [heq]
  exact h

/-- Moving the anchor to another supplied core preserves the literal span. -/
theorem relativeSpan_anchor_eq {ι : Type*} (s : ι → ℕ) {a b : ℕ}
    (ha : a ∈ Set.range s) (hb : b ∈ Set.range s) :
    relativeSpan s a = relativeSpan s b :=
  le_antisymm (relativeSpan_change_anchor_le s b a ha)
    (relativeSpan_change_anchor_le s a b hb)

theorem relativeSpan_eq_bot_iff {ι : Type*} (s : ι → ℕ) (anchor : ℕ) :
    relativeSpan s anchor = ⊥ ↔ ∀ i, valuation (s i) = valuation anchor := by
  simp only [relativeSpan, Submodule.span_eq_bot, Set.forall_mem_range, sub_eq_zero]

theorem relativeSpan_eq_bot_iff_eq {ι : Type*} (s : ι → ℕ) (anchor : ℕ)
    (hs : ∀ i, 0 < s i) (ha : 0 < anchor) :
    relativeSpan s anchor = ⊥ ↔ ∀ i, s i = anchor := by
  rw [relativeSpan_eq_bot_iff]
  constructor
  · intro h i
    exact valuation_injective_on_positive (hs i) ha (h i)
  · intro h i
    rw [h i]

instance relativeSpan_finite {ι : Type*} [Finite ι] (s : ι → ℕ) (anchor : ℕ) :
    Module.Finite ℚ (relativeSpan s anchor) :=
  Module.Finite.span_of_finite ℚ (Set.finite_range _)

/-- Natural-valued rank is used only for a finite observed family. -/
def relativeRank {ι : Type*} [Finite ι] (s : ι → ℕ) (anchor : ℕ) : ℕ :=
  Module.finrank ℚ (relativeSpan s anchor)

theorem relativeRank_eq_zero_iff {ι : Type*} [Finite ι] (s : ι → ℕ) (anchor : ℕ)
    (hs : ∀ i, 0 < s i) (ha : 0 < anchor) :
    relativeRank s anchor = 0 ↔ ∀ i, s i = anchor := by
  rw [relativeRank, Submodule.finrank_eq_zero, relativeSpan_eq_bot_iff_eq s anchor hs ha]

theorem relativeRank_mono {ι κ : Type*} [Finite ι] [Finite κ]
    {s : ι → ℕ} {t : κ → ℕ} (anchor : ℕ) (h : Set.range s ⊆ Set.range t) :
    relativeRank s anchor ≤ relativeRank t anchor :=
  Submodule.finrank_mono (relativeSpan_mono anchor h)

/-- Finite WHOLE-family rank, allowing infinitely many observations. -/
def FiniteCoreRank (s : ℕ → ℕ) : Prop :=
  Module.Finite ℚ (relativeSpan s (s 0))

/-- Whole-family shifted-core rank of a supplied actual state sequence. -/
def FiniteShiftedCoreRank (x : ℕ → ℕ) : Prop :=
  FiniteCoreRank (fun i => shiftedCore (x i))

theorem finiteCoreRank_of_finite_range (s : ℕ → ℕ) (hs : (Set.range s).Finite) :
    FiniteCoreRank s := by
  apply Module.Finite.span_of_finite ℚ
  apply (hs.image (fun a => valuation a - valuation (s 0))).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨s i, ⟨i, rfl⟩, rfl⟩

theorem finiteShiftedCoreRank_of_finite_range (x : ℕ → ℕ)
    (hx : (Set.range x).Finite) : FiniteShiftedCoreRank x := by
  apply finiteCoreRank_of_finite_range
  apply (hx.image shiftedCore).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, ⟨i, rfl⟩, rfl⟩

theorem relativeSpan_subsequence_le (s : ℕ → ℕ) (f : ℕ → ℕ) :
    relativeSpan (s ∘ f) (s (f 0)) ≤ relativeSpan s (s 0) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h := (relativeSpan s (s 0)).sub_mem
    (valuation_sub_mem_relativeSpan s (s 0) (f i))
    (valuation_sub_mem_relativeSpan s (s 0) (f 0))
  change valuation (s (f i)) - valuation (s (f 0)) ∈ relativeSpan s (s 0)
  have heq : valuation (s (f i)) - valuation (s (f 0)) =
      (valuation (s (f i)) - valuation (s 0)) -
        (valuation (s (f 0)) - valuation (s 0)) := by abel
  rw [heq]
  exact h

theorem finiteCoreRank_subsequence (s : ℕ → ℕ) (hs : FiniteCoreRank s) (f : ℕ → ℕ) :
    FiniteCoreRank (s ∘ f) := by
  have : Module.Finite ℚ (relativeSpan s (s 0)) := hs
  exact Submodule.finiteDimensional_of_le (relativeSpan_subsequence_le s f)

/-- Coordinate support of an individual valuation difference is finite. -/
theorem valuation_sub_support_finite (s t : ℕ) :
    (Function.support (valuation s - valuation t)).Finite := by
  apply (s.factorization.support ∪ t.factorization.support).finite_toSet.subset
  intro p hp
  have h : s.factorization p ≠ 0 ∨ t.factorization p ≠ 0 := by
    by_contra h
    have hs : s.factorization p = 0 := not_not.mp (not_or.mp h).1
    have ht : t.factorization p = 0 := not_not.mp (not_or.mp h).2
    simp [Function.mem_support, valuation, hs, ht] at hp
  simpa only [Finset.mem_coe, Finset.mem_union, Finsupp.mem_support_iff] using h

/-- Functions supported in a fixed coordinate set form a rational subspace. -/
def supportedOn (p : Set ℕ) : Submodule ℚ ValuationSpace where
  carrier := {v | ∀ q, q ∉ p → v q = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw q hq
    simp [hv q hq, hw q hq]
  smul_mem' := by
    intro a v hv q hq
    simp [hv q hq]

/-- Finite relative rank supplies one finite support for ALL ratio valuations.
The proof extracts actual supplied differences, not arbitrarily supported
vectors from an enlarged ambient space. -/
theorem finiteCoreRank_relative_support (s : ℕ → ℕ) (hs : FiniteCoreRank s) :
    ∃ p : Set ℕ, p.Finite ∧
      ∀ i q, q ∉ p → (s i).factorization q = (s 0).factorization q := by
  have hfg : (relativeSpan s (s 0)).FG := Module.Finite.iff_fg.mp hs
  obtain ⟨b, hb, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  let p : Set ℕ := ⋃ v ∈ (b : Set ValuationSpace), Function.support v
  have hp : p.Finite := by
    apply b.finite_toSet.biUnion
    intro v hv
    obtain ⟨i, rfl⟩ := hb hv
    exact valuation_sub_support_finite (s i) (s 0)
  have hle : relativeSpan s (s 0) ≤ supportedOn p := by
    change Submodule.span ℚ _ ≤ supportedOn p
    rw [hspan]
    apply Submodule.span_le.mpr
    intro v hv q hq
    by_contra hne
    exact hq (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, hne⟩⟩)
  refine ⟨p, hp, ?_⟩
  intro i q hq
  have hz := hle (valuation_sub_mem_relativeSpan s (s 0) i) q hq
  have hcast : ((s i).factorization q : ℚ) = ((s 0).factorization q : ℚ) := by
    simpa only [valuation, Pi.sub_apply, sub_eq_zero] using hz
  exact_mod_cast hcast

/-- Finite relative rank plus the retained anchor supplies a finite rational
prime palette for every actual core. This is the support input needed by an
S-unit equation; no S-unit finiteness theorem is asserted here. -/
theorem finiteCoreRank_prime_support (s : ℕ → ℕ) (hs : FiniteCoreRank s) :
    ∃ p : Finset ℕ, (∀ q ∈ p, q.Prime) ∧
      ∀ i q, (s i).factorization q ≠ 0 → q ∈ p := by
  classical
  obtain ⟨p, hp, hsupport⟩ := finiteCoreRank_relative_support s hs
  let q := (hp.toFinset ∪ (s 0).factorization.support).filter Nat.Prime
  refine ⟨q, ?_, ?_⟩
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro i r hr
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_union.mpr
      by_cases hrp : r ∈ p
      · exact Or.inl (hp.mem_toFinset.mpr hrp)
      · exact Or.inr (Finsupp.mem_support_iff.mpr (by rwa [← hsupport i r hrp]))
    · by_contra hprime
      exact hr (Nat.factorization_eq_zero_of_not_prime _ hprime)

/-- Add precisely the original anchor and the two base-prime directions to
the relative source space. Its dimension bill is at most three. -/
def sUnitFrame (s : ℕ → ℕ) : Submodule ℚ ValuationSpace :=
  relativeSpan s (s 0) ⊔
    Submodule.span ℚ (Set.range ![valuation (s 0), valuation 2, valuation 3])

theorem sUnitFrame_finite (s : ℕ → ℕ) (hs : FiniteCoreRank s) :
    Module.Finite ℚ (sUnitFrame s) := by
  apply Module.Finite.iff_fg.mpr
  exact (Module.Finite.iff_fg.mp hs).sup (Submodule.fg_span (Set.finite_range _))

theorem sUnitFrame_finrank_le (s : ℕ → ℕ) (hs : FiniteCoreRank s) :
    Module.finrank ℚ (sUnitFrame s) ≤
      Module.finrank ℚ (relativeSpan s (s 0)) + 3 := by
  have : Module.Finite ℚ (relativeSpan s (s 0)) := hs
  have : Module.Finite ℚ (Submodule.span ℚ
      (Set.range ![valuation (s 0), valuation 2, valuation 3])) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hthree : Module.finrank ℚ (Submodule.span ℚ
      (Set.range ![valuation (s 0), valuation 2, valuation 3])) ≤ 3 := by
    simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ℚ)
      ![valuation (s 0), valuation 2, valuation 3])
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hthree _)

theorem sUnitFrame_valuation_mem (s : ℕ → ℕ) (i : ℕ) : valuation (s i) ∈ sUnitFrame s := by
  have hdiff : valuation (s i) - valuation (s 0) ∈ sUnitFrame s :=
    Submodule.mem_sup_left (valuation_sub_mem_relativeSpan s (s 0) i)
  have hanchor : valuation (s 0) ∈ sUnitFrame s := by
    apply Submodule.mem_sup_right
    exact Submodule.subset_span ⟨0, by simp⟩
  have heq : valuation (s i) =
      (valuation (s i) - valuation (s 0)) + valuation (s 0) := by abel
  rw [heq]
  exact (sUnitFrame s).add_mem hdiff hanchor

theorem sUnitFrame_two_mem (s : ℕ → ℕ) : valuation 2 ∈ sUnitFrame s := by
  apply Submodule.mem_sup_right
  exact Submodule.subset_span ⟨1, by simp⟩

theorem sUnitFrame_three_mem (s : ℕ → ℕ) : valuation 3 ∈ sUnitFrame s := by
  apply Submodule.mem_sup_right
  exact Submodule.subset_span ⟨2, by simp⟩

theorem valuation_shifted_succ (x : ℕ) :
    valuation (x + 1) = ((x + 1).factorization 2 : ℚ) • valuation 2 +
      ((x + 1).factorization 3 : ℚ) • valuation 3 + valuation (shiftedCore x) := by
  calc
    valuation (x + 1) = valuation
        (2 ^ (x + 1).factorization 2 * 3 ^ (x + 1).factorization 3 * shiftedCore x) :=
      congrArg valuation (shiftedCore_decomposition x)
    _ = _ := by
      rw [valuation_mul (by positivity) (shiftedCore_pos x).ne',
        valuation_mul (by positivity) (by positivity), valuation_pow, valuation_pow]

/-- The original shifted source, including its two- and three-parts, lies
in the same paid frame used by the whole-orbit S-unit argument. -/
theorem valuation_shifted_succ_mem_frame (x : ℕ → ℕ) (i : ℕ) :
    valuation (x i + 1) ∈ sUnitFrame (fun j => shiftedCore (x j)) := by
  rw [valuation_shifted_succ]
  exact (sUnitFrame _).add_mem
    ((sUnitFrame _).add_mem
      ((sUnitFrame _).smul_mem _ (sUnitFrame_two_mem _))
      ((sUnitFrame _).smul_mem _ (sUnitFrame_three_mem _)))
    (sUnitFrame_valuation_mem _ i)

/-- Two coprime nonunit integral cores have independent valuation vectors. -/
theorem coprime_valuations_independent (p q : ℕ) (hp : 1 < p) (hq : 1 < q)
    (hcop : p.Coprime q) : LinearIndependent ℚ ![valuation p, valuation q] := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_prime_and_dvd (by omega : p ≠ 1)
  have hpr : p.factorization r ≠ 0 :=
    (hr.factorization_pos_of_dvd (by omega) hrp).ne'
  have hrq : q.factorization r = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd hrp (dvd_refl q) hcop)
  apply linearIndependent_fin2.mpr
  constructor
  · intro hzero
    have heq : valuation q = valuation 1 := by simpa [valuation] using hzero
    have heq' := valuation_injective_on_positive (by omega : 0 < q) (by decide) heq
    omega
  · intro a ha
    have heval := congrFun ha r
    have hz : (p.factorization r : ℚ) = 0 := by
      simpa [valuation, hrq] using heval.symm
    exact hpr (Nat.cast_eq_zero.mp hz)

/-- A supplied unit core converts relative rank to absolute rank. Together
with two coprime nonunit cores it forces rank at least two, with the original
anchor retained. This is the elementary independence consumer in the
unit-terminal return gates. -/
theorem relativeRank_two_of_unit_coprime {ι : Type*} [Finite ι]
    (s : ι → ℕ) (anchor p q : ℕ) (ha : anchor ∈ Set.range s)
    (hunit : 1 ∈ Set.range s) (hpmem : p ∈ Set.range s) (hqmem : q ∈ Set.range s)
    (hp : 1 < p) (hq : 1 < q) (hcop : p.Coprime q) :
    2 ≤ relativeRank s anchor := by
  have hli := coprime_valuations_independent p q hp hq hcop
  have hpm : valuation p ∈ relativeSpan s 1 := by
    obtain ⟨i, rfl⟩ := hpmem
    simpa [valuation] using valuation_sub_mem_relativeSpan s 1 i
  have hqm : valuation q ∈ relativeSpan s 1 := by
    obtain ⟨i, rfl⟩ := hqmem
    simpa [valuation] using valuation_sub_mem_relativeSpan s 1 i
  have hle : Submodule.span ℚ (Set.range ![valuation p, valuation q]) ≤ relativeSpan s 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hpm
    · exact hqm
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at hdim
  rw [relativeRank, relativeSpan_anchor_eq s ha hunit]
  simpa using hdim

/-! ## Actual coefficient FIRST -/

open Collatz Collatz.FirstReturn

@[simp] theorem parityWord_length (n k : ℕ) : (parityWord n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [parityWord_succ, ih]

theorem actual_affine (n k : ℕ) :
    shortcutStep^[k] n * 2 ^ k =
      3 ^ ones (parityWord n k) * n + cocycle (parityWord n k) := by
  have hmem : InCylinder (parityWord n k) n := by simp [InCylinder]
  simpa only [parityWord_length] using affine (parityWord n k) n hmem

theorem cocycle_pos_of_true_mem (w : List Bool) (hw : true ∈ w) : 0 < cocycle w := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · have hw' : true ∈ w := by simpa using hw
      rw [cocycle_cons_false]
      exact Nat.mul_pos (by decide) (ih hw')
    · rw [cocycle_cons_true]
      positivity

theorem actual_cocycle_pos {n k : ℕ} (hn : Odd n) (hk : 0 < k) :
    0 < cocycle (parityWord n k) := by
  apply cocycle_pos_of_true_mem
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [parityWord_succ, hn]

/-- The first positive shortcut clock at which its actual coefficient
contracts. Existence for arbitrary sources is NOT part of this definition. -/
def IsCoefficientFirst (n k : ℕ) : Prop :=
  0 < k ∧ 3 ^ ones (parityWord n k) < 2 ^ k ∧
    ∀ j, 0 < j → j < k → 2 ^ j ≤ 3 ^ ones (parityWord n j)

/-- Equality belongs to FIRST failure, exactly as in the written source. -/
def FirstFailure (n k : ℕ) : Prop :=
  2 ≤ n ∧ IsCoefficientFirst n k ∧ n ≤ shortcutStep^[k] n

theorem coefficientFirst_unique {n k l : ℕ}
    (hk : IsCoefficientFirst n k) (hl : IsCoefficientFirst n l) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · have := hl.2.2 k hk.1 h
    exact False.elim (not_lt_of_ge this hk.2.1)
  · exact h
  · have := hk.2.2 l hl.1 h
    exact False.elim (not_lt_of_ge this hl.2.1)

/-- Every proper positive-time state of an odd FIRST source is strictly
above the SAME source. The positive actual carry pays the strictness. -/
theorem proper_state_gt_source {n k j : ℕ} (hn : Odd n)
    (hk : IsCoefficientFirst n k) (hj : 0 < j) (hjk : j < k) :
    n < shortcutStep^[j] n := by
  have ha := actual_affine n j
  have hc := actual_cocycle_pos hn hj
  have hm := Nat.mul_le_mul_right n (hk.2.2 j hj hjk)
  apply (Nat.mul_lt_mul_right (Nat.two_pow_pos j)).mp
  rw [ha]
  nlinarith

/-- A contracting actual cut supplies a FIRST clock no later than that cut.
This is a bounded existence theorem, not universal FIRST finiteness. -/
theorem exists_coefficientFirst_of_contracting_cut (n l : ℕ) (hl : 0 < l)
    (hc : 3 ^ ones (parityWord n l) < 2 ^ l) :
    ∃ k, k ≤ l ∧ IsCoefficientFirst n k := by
  have hex : ∃ j : ℕ, 0 < j ∧ 3 ^ ones (parityWord n j) < 2 ^ j := ⟨l, hl, hc⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨hl, hc⟩, (Nat.find_spec hex).1,
    (Nat.find_spec hex).2, ?_⟩
  intro j hj hjk
  by_contra h
  have hc' : 3 ^ ones (parityWord n j) < 2 ^ j := by omega
  exact Nat.find_min hex hjk ⟨hj, hc'⟩

/-- A positive odd return has a contracting coefficient, by its actual
positive affine carry. -/
theorem return_coefficient_contracts {n l : ℕ} (hn : Odd n) (hl : 0 < l)
    (hreturn : shortcutStep^[l] n = n) :
    3 ^ ones (parityWord n l) < 2 ^ l := by
  have ha := actual_affine n l
  have hc := actual_cocycle_pos hn hl
  have hnpos : 0 < n := hn.pos
  rw [hreturn] at ha
  apply (Nat.mul_lt_mul_right hnpos).mp
  nlinarith

/-- A return marked at its minimum supplies a failing FIRST PREFIX. Its
clock is not identified with the return clock. -/
theorem minimum_return_supplies_firstFailure {n l : ℕ} (hn : Odd n) (hn2 : 2 ≤ n)
    (hl : 0 < l) (hreturn : shortcutStep^[l] n = n)
    (hminimum : ∀ j, j ≤ l → n ≤ shortcutStep^[j] n) :
    ∃ k, k ≤ l ∧ FirstFailure n k := by
  obtain ⟨k, hkl, hk⟩ := exists_coefficientFirst_of_contracting_cut n l hl
    (return_coefficient_contracts hn hl hreturn)
  exact ⟨k, hkl, hn2, hk, hminimum k hkl⟩

theorem coefficientFirst_one_of_even (n : ℕ) (hn : Even n) : IsCoefficientFirst n 1 := by
  have hno : ¬Odd n := Nat.not_odd_iff_even.mpr hn
  refine ⟨by decide, ?_, ?_⟩
  · simp [parityWord, ones, hno]
  · intro j hj hj1
    omega

theorem firstFailure_odd {n k : ℕ} (h : FirstFailure n k) : Odd n := by
  by_contra hno
  have he := Nat.not_odd_iff_even.mp hno
  have hk := coefficientFirst_unique h.2.1 (coefficientFirst_one_of_even n he)
  have hend := h.2.2
  rw [hk, Function.iterate_one, shortcutStep_of_even he] at hend
  have hn := h.1
  omega

theorem coefficientFirst_two_of_mod_four_one (n : ℕ) (hn : n % 4 = 1) :
    IsCoefficientFirst n 2 := by
  have ho : Odd n := by
    rw [Nat.odd_iff]
    omega
  have ht : shortcutStep n = 6 * (n / 4) + 2 := by
    rw [shortcutStep_of_odd ho]
    omega
  have hte : Even (shortcutStep n) := ⟨3 * (n / 4) + 1, by omega⟩
  have hto : ¬Odd (shortcutStep n) := Nat.not_odd_iff_even.mpr hte
  have hw : parityWord n 2 = [true, false] := by
    change decide (Odd n) :: decide (Odd (shortcutStep n)) :: [] = [true, false]
    rw [decide_eq_true ho, decide_eq_false hto]
  refine ⟨by decide, ?_, ?_⟩
  · rw [hw]
    decide
  · intro j hj hj2
    have hj1 : j = 1 := by omega
    subst hj1
    simp [parityWord, ones, ho]

/-- Every ordinary finite-FIRST failure begins at `3 mod 4`, including
an equality at FIRST. The excluded `1 mod 4` cylinder is the actual word 10. -/
theorem firstFailure_mod_four {n k : ℕ} (h : FirstFailure n k) : n % 4 = 3 := by
  have ho := firstFailure_odd h
  have hodd := Nat.odd_iff.mp ho
  by_contra hmod
  have hn : n % 4 = 1 := by omega
  have hk := coefficientFirst_unique h.2.1 (coefficientFirst_two_of_mod_four_one n hn)
  have ht : shortcutStep n = 6 * (n / 4) + 2 := by
    rw [shortcutStep_of_odd ho]
    omega
  have hte : Even (6 * (n / 4) + 2) := ⟨3 * (n / 4) + 1, by omega⟩
  have hend := h.2.2
  rw [hk] at hend
  change n ≤ shortcutStep (shortcutStep n) at hend
  rw [ht, shortcutStep_of_even hte] at hend
  have hn2 := h.1
  omega

theorem firstFailure_two_depth {n k : ℕ} (h : FirstFailure n k) :
    2 ≤ (n + 1).factorization 2 := by
  have hm := firstFailure_mod_four h
  have hd : 2 ^ 2 ∣ n + 1 := by norm_num; omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hd

/-- The actual preterminal departure vector. An odd endpoint without a
departure is excluded by the clock's strict inequality. -/
def observedVector (n j : ℕ) : ValuationSpace :=
  if Odd (shortcutStep^[j] n) then
    valuation (shiftedCore (shortcutStep^[j] n)) - valuation (shiftedCore n)
  else 0

def observedSpan (n k : ℕ) : Submodule ℚ ValuationSpace :=
  Submodule.span ℚ (Set.range fun i : Fin k => observedVector n i)

instance observedSpan_finite (n k : ℕ) : Module.Finite ℚ (observedSpan n k) :=
  Module.Finite.span_of_finite ℚ (Set.finite_range _)

/-- Rank of the observed seeds at an actual shortcut cut. -/
def observedRank (n k : ℕ) : ℕ := Module.finrank ℚ (observedSpan n k)

/-- Exactly the odd departures before the selected cut. -/
abbrev ObservedDeparture (n k : ℕ) := {i : Fin k // Odd (shortcutStep^[i.val] n)}

def observedCoreFamily (n k : ℕ) (i : ObservedDeparture n k) : ℕ :=
  shiftedCore (shortcutStep^[i.val.val] n)

theorem core_mem_observedFamily {n k j : ℕ} (hj : j < k) (ho : Odd (shortcutStep^[j] n)) :
    shiftedCore (shortcutStep^[j] n) ∈ Set.range (observedCoreFamily n k) :=
  ⟨⟨⟨j, hj⟩, ho⟩, rfl⟩

/-- The zero placeholders for even departures do not enlarge the literal
relative span of the observed core family. -/
theorem observedSpan_eq_relativeSpan (n k : ℕ) :
    observedSpan n k = relativeSpan (observedCoreFamily n k) (shiftedCore n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change observedVector n i.val ∈ relativeSpan (observedCoreFamily n k) (shiftedCore n)
    by_cases ho : Odd (shortcutStep^[i.val] n)
    · simpa only [observedVector, if_pos ho, observedCoreFamily] using
        valuation_sub_mem_relativeSpan (observedCoreFamily n k) (shiftedCore n) ⟨i, ho⟩
    · simp only [observedVector, if_neg ho]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change valuation (observedCoreFamily n k i) - valuation (shiftedCore n) ∈ observedSpan n k
    have h : observedVector n i.val.val ∈ observedSpan n k :=
      Submodule.subset_span ⟨i.val, rfl⟩
    simpa only [observedVector, if_pos i.property, observedCoreFamily] using h

theorem observedRank_eq_relativeRank (n k : ℕ) :
    observedRank n k = relativeRank (observedCoreFamily n k) (shiftedCore n) := by
  rw [observedRank, relativeRank, observedSpan_eq_relativeSpan]

theorem observedSpan_mono (n : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    observedSpan n k ≤ observedSpan n l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨i, lt_of_lt_of_le i.isLt hkl⟩, rfl⟩

/-- The FIRST prefix and the full return use the SAME source anchor. -/
theorem observedRank_mono (n : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    observedRank n k ≤ observedRank n l :=
  Submodule.finrank_mono (observedSpan_mono n hkl)

theorem observedRank_eq_zero_iff (n k : ℕ) : observedRank n k = 0 ↔
    ∀ j, j < k → Odd (shortcutStep^[j] n) →
      shiftedCore (shortcutStep^[j] n) = shiftedCore n := by
  rw [observedRank, Submodule.finrank_eq_zero]
  simp only [observedSpan, Submodule.span_eq_bot, Set.forall_mem_range]
  constructor
  · intro h j hj ho
    have hz := h ⟨j, hj⟩
    simp only [observedVector, ho, if_pos, sub_eq_zero] at hz
    exact valuation_injective_on_positive (shiftedCore_pos _) (shiftedCore_pos _) hz
  · intro h i
    by_cases ho : Odd (shortcutStep^[i.val] n)
    · simp [observedVector, ho, h i i.isLt ho]
    · simp [observedVector, ho]

theorem shortcutStep_shifted_identity {n : ℕ} (hn : Odd n) :
    2 * (shortcutStep n + 1) = 3 * (n + 1) := by
  rw [shortcutStep_of_odd hn]
  obtain ⟨j, hj⟩ := hn
  omega

/-- All odd departures within a maximal ascent have the same six-free
shifted core. Thus observing all odd departures gives the maximal-ascent
seed rank, without adding the undeparated endpoint. -/
theorem shiftedCore_odd_step {n : ℕ} (hn : Odd n) :
    shiftedCore (shortcutStep n) = shiftedCore n := by
  apply Nat.eq_of_factorization_eq (shiftedCore_pos _).ne' (shiftedCore_pos _).ne'
  intro p
  by_cases hp2 : p = 2
  · subst hp2
    simp
  by_cases hp3 : p = 3
  · subst hp3
    simp
  rw [shiftedCore_factorization_of_ne _ p hp2 hp3,
    shiftedCore_factorization_of_ne _ p hp2 hp3]
  have heq := congrArg (fun a : ℕ => a.factorization p) (shortcutStep_shifted_identity hn)
  rw [Nat.factorization_mul (by decide) (by omega),
    Nat.factorization_mul (by decide) (by omega)] at heq
  simpa [Nat.prime_two.factorization, Nat.prime_three.factorization, hp2, hp3] using heq

/-! ## Actual full coasts and closing source equations -/

theorem fullBlock_a_eq_oddPart (x : ℕ) : FullBlock.a x = ordCompl[2] (x + 1) := by
  rw [FullBlock.a, TargetPredecessorSeed.oddPart_eq_division,
    Nat.factorization_def (x + 1) Nat.prime_two, Nat.padicValNat_def]

/-- Ternary depth retained separately from the exact odd-ascent clock. -/
def fullBlockThreeDepth (x : ℕ) : ℕ := (FullBlock.a x).factorization 3

def fullBlockDepth (x : ℕ) : ℕ := FullBlock.k x + fullBlockThreeDepth x

theorem fullBlock_three_factorization (x : ℕ) :
    3 ^ fullBlockThreeDepth x * shiftedCore x = FullBlock.a x := by
  have h := Nat.ordProj_mul_ordCompl_eq_self (FullBlock.a x) 3
  simpa only [fullBlockThreeDepth, shiftedCore, fullBlock_a_eq_oddPart] using h

theorem valuation_fullBlock_a_mem_frame (x : ℕ → ℕ) (i : ℕ) :
    valuation (FullBlock.a (x i)) ∈ sUnitFrame (fun j => shiftedCore (x j)) := by
  rw [← fullBlock_three_factorization (x i),
    valuation_mul (by positivity) (shiftedCore_pos (x i)).ne', valuation_pow]
  exact (sUnitFrame _).add_mem
    ((sUnitFrame _).smul_mem _ (sUnitFrame_three_mem _))
    (sUnitFrame_valuation_mem _ i)

theorem fullBlock_core_input (x : ℕ) :
    x + 1 = 2 ^ FullBlock.k x * 3 ^ fullBlockThreeDepth x * shiftedCore x := by
  rw [Nat.mul_assoc, fullBlock_three_factorization]
  exact FullBlock.input_factorization x

theorem fullBlock_core_output (x : ℕ) :
    3 ^ fullBlockDepth x * shiftedCore x =
      2 ^ FullBlock.ell x * FullBlock.step x + 1 := by
  rw [fullBlockDepth, pow_add, Nat.mul_assoc, fullBlock_three_factorization]
  exact FullBlock.output_factorization x

/-- Adjacent actual blocks give the integer equation behind the core-gcd
gate, before any restriction on the coast length or rank. -/
theorem fullBlock_adjacent_core_identity (x : ℕ) :
    2 ^ (FullBlock.ell x + FullBlock.k (FullBlock.step x)) *
        3 ^ fullBlockThreeDepth (FullBlock.step x) * shiftedCore (FullBlock.step x) =
      3 ^ fullBlockDepth x * shiftedCore x + (2 ^ FullBlock.ell x - 1) := by
  simpa only [fullBlockDepth, pow_add, Nat.mul_assoc, fullBlock_three_factorization]
    using FullBlock.adjacent_identity x

/-- Positive-core cancellation: a common core factor must divide the
small full-coast carry. No height, FIRST or rank hypothesis is used. -/
theorem fullBlock_core_gcd_dvd (x : ℕ) :
    Nat.gcd (shiftedCore x) (shiftedCore (FullBlock.step x)) ∣ 2 ^ FullBlock.ell x - 1 := by
  let d := Nat.gcd (shiftedCore x) (shiftedCore (FullBlock.step x))
  have hp : d ∣ 3 ^ fullBlockDepth x * shiftedCore x :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hq : d ∣ 2 ^ (FullBlock.ell x + FullBlock.k (FullBlock.step x)) *
      3 ^ fullBlockThreeDepth (FullBlock.step x) * shiftedCore (FullBlock.step x) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  rw [fullBlock_adjacent_core_identity] at hq
  simpa using Nat.dvd_sub hq hp

theorem fullBlock_coast_one_coprime (x : ℕ) (hcoast : FullBlock.ell x = 1) :
    (shiftedCore x).Coprime (shiftedCore (FullBlock.step x)) := by
  have h := fullBlock_core_gcd_dvd x
  rw [hcoast] at h
  norm_num at h
  exact h

theorem fullBlock_coast_two_coprime (x : ℕ) (hcoast : FullBlock.ell x = 2) :
    (shiftedCore x).Coprime (shiftedCore (FullBlock.step x)) := by
  have h := fullBlock_core_gcd_dvd x
  rw [hcoast] at h
  norm_num at h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h with h | h
  · exact h
  · have hd : 3 ∣ shiftedCore x := by
      rw [← h]
      exact Nat.gcd_dvd_left _ _
    have hp := Nat.prime_three.factorization_pos_of_dvd (shiftedCore_pos x).ne' hd
    simp at hp

theorem fullBlock_coast_three_gcd (x : ℕ) (hcoast : FullBlock.ell x = 3) :
    Nat.gcd (shiftedCore x) (shiftedCore (FullBlock.step x)) = 1 ∨
      Nat.gcd (shiftedCore x) (shiftedCore (FullBlock.step x)) = 7 := by
  have h := fullBlock_core_gcd_dvd x
  rw [hcoast] at h
  norm_num at h
  exact (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h

theorem shortcutStep_odd_mod_three {n : ℕ} (hn : Odd n) : shortcutStep n % 3 = 2 := by
  have h := shortcutStep_shifted_identity hn
  omega

theorem shortcutStep_preserves_threefree {n : ℕ} (hn : ¬3 ∣ n) : ¬3 ∣ shortcutStep n := by
  by_cases ho : Odd n
  · have h := shortcutStep_odd_mod_three ho
    omega
  · have he := Nat.not_odd_iff_even.mp ho
    rw [shortcutStep_of_even he]
    obtain ⟨j, hj⟩ := he
    omega

theorem iterate_preserves_threefree {n : ℕ} (hn : ¬3 ∣ n) (j : ℕ) :
    ¬3 ∣ shortcutStep^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact shortcutStep_preserves_threefree ih

theorem positive_suffix_threefree {n j : ℕ} (hn : Odd n) (hj : 0 < j) :
    ¬3 ∣ shortcutStep^[j] n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Function.iterate_succ_apply]
  apply iterate_preserves_threefree
  have h := shortcutStep_odd_mod_three hn
  omega

/-- Every state of an actual odd return is three-free, including its
marked source. This pays the last-odd-input guard in the equality argument. -/
theorem return_source_threefree {n l : ℕ} (hn : Odd n) (hl : 0 < l)
    (hreturn : shortcutStep^[l] n = n) : ¬3 ∣ n := by
  have h := positive_suffix_threefree hn hl
  rwa [hreturn] at h

/-- The last odd input of a full block satisfies the exact closing-coast
equation. This is derived from actual iteration and exact full coasts. -/
theorem fullBlock_last_odd_equation {x : ℕ} (hx : Odd x) :
    3 * shortcutStep^[FullBlock.k x - 1] x + 1 =
      2 ^ (FullBlock.ell x + 1) * FullBlock.step x := by
  have hk := FullBlock.k_pos hx
  have ho : Odd (shortcutStep^[FullBlock.k x - 1] x) := FullBlock.odd_before_peak (by omega)
  have hstep : shortcutStep (shortcutStep^[FullBlock.k x - 1] x) = FullBlock.peak x := by
    rw [← Function.iterate_succ_apply' shortcutStep, Nat.succ_eq_add_one, Nat.sub_add_cancel hk,
      FullBlock.iterate_odd_run]
  have h := shortcutStep_shifted_identity ho
  rw [hstep, FullBlock.peak_factorization] at h
  rw [pow_succ]
  nlinarith

theorem closing_coast_one_residue {x : ℕ} (hx : Odd x) (hthree : ¬3 ∣ x)
    (hcoast : FullBlock.ell x = 1) :
    FullBlock.step x % 9 = 1 ∨ FullBlock.step x % 9 = 4 := by
  have heq := fullBlock_last_odd_equation hx
  have hunit := iterate_preserves_threefree hthree (FullBlock.k x - 1)
  rw [hcoast] at heq
  norm_num at heq
  omega

theorem closing_coast_two_residue {x : ℕ} (hx : Odd x) (hthree : ¬3 ∣ x)
    (hcoast : FullBlock.ell x = 2) :
    FullBlock.step x % 9 = 2 ∨ FullBlock.step x % 9 = 5 := by
  have heq := fullBlock_last_odd_equation hx
  have hunit := iterate_preserves_threefree hthree (FullBlock.k x - 1)
  rw [hcoast] at heq
  norm_num at heq
  omega

theorem closing_coast_one_three_depth {x : ℕ} (hx : Odd x) (hthree : ¬3 ∣ x)
    (hcoast : FullBlock.ell x = 1) : (FullBlock.step x + 1).factorization 3 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  have h := closing_coast_one_residue hx hthree hcoast
  omega

theorem closing_coast_two_three_depth {x : ℕ} (hx : Odd x) (hthree : ¬3 ∣ x)
    (hcoast : FullBlock.ell x = 2) : (FullBlock.step x + 1).factorization 3 = 1 := by
  have h := closing_coast_two_residue hx hthree hcoast
  have hdiv : 3 ∣ FullBlock.step x + 1 := by omega
  have hnot : ¬3 ^ 2 ∣ FullBlock.step x + 1 := by norm_num; omega
  have hpos : 1 ≤ (FullBlock.step x + 1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization
      (Nat.succ_ne_zero (FullBlock.step x))).mp hdiv
  have hlt : (FullBlock.step x + 1).factorization 3 < 2 := by
    by_contra hge
    apply hnot
    have hf : 2 ≤ (FullBlock.step x + 1).factorization 3 := by omega
    exact (Nat.prime_three.pow_dvd_iff_le_factorization
      (Nat.succ_ne_zero (FullBlock.step x))).mpr hf
  omega

/-- Literal source and endpoint equations give the exact closing carry.
This keeps the original source; no source or clock transfer is performed. -/
theorem closing_source_equation {n a c p d q b : ℕ}
    (hsource : n + 1 = 2 ^ a * 3 ^ c * p)
    (hpeak : 3 ^ d * q = 2 ^ b * n + 1) :
    2 ^ (a + b) * 3 ^ c * p = 3 ^ d * q + (2 ^ b - 1) := by
  calc
    2 ^ (a + b) * 3 ^ c * p = 2 ^ b * (2 ^ a * 3 ^ c * p) := by
      rw [pow_add]
      ring
    _ = 2 ^ b * (n + 1) := by rw [← hsource]
    _ = 3 ^ d * q + (2 ^ b - 1) := by
      rw [Nat.mul_add, Nat.mul_one, hpeak]
      have hb : 0 < 2 ^ b := by positivity
      omega

/-- When the closing carry is the source's exact three-part, cancellation
gives the opposite-sign endpoint equation. -/
theorem closing_normal_form {n a c p d q b : ℕ}
    (hsource : n + 1 = 2 ^ a * 3 ^ c * p)
    (hpeak : 3 ^ d * q = 2 ^ b * n + 1)
    (hcarry : 2 ^ b - 1 = 3 ^ c) (hcd : c ≤ d) :
    2 ^ (a + b) * p = 3 ^ (d - c) * q + 1 := by
  have h := closing_source_equation hsource hpeak
  rw [hcarry] at h
  have hpow : 3 ^ c * 3 ^ (d - c) = 3 ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hcd]
  have heq : 3 ^ c * (2 ^ (a + b) * p) =
      3 ^ c * (3 ^ (d - c) * q + 1) := by
    calc
      3 ^ c * (2 ^ (a + b) * p) = 2 ^ (a + b) * 3 ^ c * p := by ring
      _ = 3 ^ d * q + 3 ^ c := h
      _ = 3 ^ c * (3 ^ (d - c) * q + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, hpow]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) heq

/-- The equality/return coast-one--two normalization (E2) is supplied by
actual full blocks and the paid three-free last-input guard. -/
theorem closing_coast_one_two_normal_form {x : ℕ} (hx : Odd x) (hthree : ¬3 ∣ x)
    (hcoast : FullBlock.ell x = 1 ∨ FullBlock.ell x = 2) :
    (FullBlock.step x + 1).factorization 3 = FullBlock.ell x - 1 ∧
      2 ^ ((FullBlock.step x + 1).factorization 2 + FullBlock.ell x) *
          shiftedCore (FullBlock.step x) =
        3 ^ (fullBlockDepth x - (FullBlock.step x + 1).factorization 3) * shiftedCore x + 1 := by
  have hc : (FullBlock.step x + 1).factorization 3 = FullBlock.ell x - 1 := by
    rcases hcoast with h | h
    · rw [closing_coast_one_three_depth hx hthree h, h]
    · rw [closing_coast_two_three_depth hx hthree h, h]
  refine ⟨hc, closing_normal_form (shiftedCore_decomposition _) (fullBlock_core_output x) ?_ ?_⟩
  · rw [hc]
    rcases hcoast with h | h <;> rw [h] <;> norm_num
  · have hk := FullBlock.k_pos hx
    dsimp only [fullBlockDepth]
    rw [hc]
    rcases hcoast with h | h <;> rw [h] <;> omega

/-- Coast three gives the gap-seven equation and its exact gcd alternatives.
The source guard for the last run remains separate. -/
theorem closing_coast_three_equation {x : ℕ} (hx : Odd x)
    (hcoast : FullBlock.ell x = 3) :
    (FullBlock.step x + 1).factorization 3 = 0 ∧
      2 ^ ((FullBlock.step x + 1).factorization 2 + 3) * shiftedCore (FullBlock.step x) =
        3 ^ fullBlockDepth x * shiftedCore x + 7 := by
  have hpeak := fullBlock_core_output x
  have hk := FullBlock.k_pos hx
  have hd : 0 < fullBlockDepth x := by dsimp [fullBlockDepth]; omega
  have hdiv : 3 ∣ 3 ^ fullBlockDepth x * shiftedCore x :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 hd.ne') _
  rw [hpeak, hcoast] at hdiv
  norm_num at hdiv
  have hc : (FullBlock.step x + 1).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  have heq := closing_source_equation (shiftedCore_decomposition (FullBlock.step x)) hpeak
  rw [hc, hcoast] at heq
  norm_num at heq
  rw [Nat.factorization_def (FullBlock.step x + 1) Nat.prime_two]
  exact ⟨hc, heq⟩

/-- The depth-one last-source guard required by the admitted gap-seven
arithmetic comes from the actual three-free odd input. -/
theorem fullBlock_depth_one_core_guard {x : ℕ} (hx : Odd x) (hthree : ¬3 ∣ x)
    (hdepth : fullBlockDepth x = 1) : shiftedCore x % 3 ≠ 2 := by
  have hk := FullBlock.k_pos hx
  have ha : FullBlock.k x = 1 := by dsimp [fullBlockDepth] at hdepth; omega
  have hc : fullBlockThreeDepth x = 0 := by dsimp [fullBlockDepth] at hdepth; omega
  have heq := fullBlock_core_input x
  rw [ha, hc] at heq
  norm_num at heq
  omega

/-- Elementary unit-return rank consumer at the first full coast one or
two. The actual supplied unit and both nonunit cores are material. -/
theorem fullBlock_unit_rank_two {ι : Type*} [Finite ι] (s : ι → ℕ) (anchor x : ℕ)
    (ha : anchor ∈ Set.range s) (hunit : 1 ∈ Set.range s)
    (hxmem : shiftedCore x ∈ Set.range s)
    (hymem : shiftedCore (FullBlock.step x) ∈ Set.range s)
    (hx : 1 < shiftedCore x) (hy : 1 < shiftedCore (FullBlock.step x))
    (hcoast : FullBlock.ell x = 1 ∨ FullBlock.ell x = 2) :
    2 ≤ relativeRank s anchor := by
  apply relativeRank_two_of_unit_coprime s anchor _ _ ha hunit hxmem hymem hx hy
  rcases hcoast with h | h
  · exact fullBlock_coast_one_coprime x h
  · exact fullBlock_coast_two_coprime x h

/-- An actual cut containing the first complete block and a departed unit
core has rank at least two when its first two cores are nonunit and its
first full coast is one or two. This is a direct consumer on the original
observed rank; no unobserved source or endpoint is counted as a seed. -/
theorem observed_unit_rank_two {n k : ℕ} (hn : Odd n)
    (hblock : FullBlock.k n + FullBlock.ell n < k)
    (hunit : 1 ∈ Set.range (observedCoreFamily n k))
    (hp : 1 < shiftedCore n) (hq : 1 < shiftedCore (FullBlock.step n))
    (hcoast : FullBlock.ell n = 1 ∨ FullBlock.ell n = 2) :
    2 ≤ observedRank n k := by
  have hk : 0 < k := by omega
  have ha : shiftedCore n ∈ Set.range (observedCoreFamily n k) := by
    simpa using core_mem_observedFamily (n := n) hk hn
  have hqmem : shiftedCore (FullBlock.step n) ∈ Set.range (observedCoreFamily n k) := by
    have ho : Odd (shortcutStep^[FullBlock.k n + FullBlock.ell n] n) := by
      rw [FullBlock.iterate_full_block]
      exact FullBlock.step_odd hn
    have h := core_mem_observedFamily hblock ho
    rwa [FullBlock.iterate_full_block] at h
  rw [observedRank_eq_relativeRank]
  exact fullBlock_unit_rank_two (observedCoreFamily n k) (shiftedCore n) n
    ha hunit ha hqmem hp hq hcoast

/-! ## Consequences of the source's explicit rank-height estimate

The Diophantine estimate itself is an explicit proposition parameter. Its
proof requires the logarithmic-form and lattice arguments of
`results/source-rank-and-descent.md` §§2--3, which are not re-proved here.
The deductions below use the exact actual-FIRST predicates and valuation
rank above. In particular the resulting clock bound is existential; it is
not the source's explicit effective ALL-CLOCK bound.
-/

def sourceHeight (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1) / Real.log 2

def rankBarrier (r : ℕ) : ℕ := 2 ^ 50 * (r + 1) ^ 2 * 3 ^ r

/-- The reviewed written base-three rank barrier, retained as a disclosed
input rather than introduced as an axiom or silently treated as proved. -/
def RankHeightEstimate : Prop :=
  ∀ n k, FirstFailure n k → sourceHeight n < (rankBarrier (observedRank n k) : ℝ)

theorem rankBarrier_mono {r s : ℕ} (h : r ≤ s) : rankBarrier r ≤ rankBarrier s := by
  have hsq : (r + 1) ^ 2 ≤ (s + 1) ^ 2 := by nlinarith
  have hthree : 3 ^ r ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) h
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hthree

theorem source_lt_two_pow_of_height {n b : ℕ} (h : sourceHeight n < (b : ℝ)) :
    n < 2 ^ b := by
  have htwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (div_lt_iff₀ htwo).mp h
  have hlog : Real.log ((n : ℝ) + 1) < Real.log ((2 : ℝ) ^ b) := by
    rw [Real.log_pow]
    exact hdiv
  have hnum : (n : ℝ) + 1 < (2 : ℝ) ^ b :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  have hnat : n + 1 < 2 ^ b := by exact_mod_cast hnum
  omega

theorem bounded_rank_firstFailure_source_bound (hestimate : RankHeightEstimate)
    {n k r : ℕ} (hfailure : FirstFailure n k) (hr : observedRank n k ≤ r) :
    n < 2 ^ rankBarrier r := by
  apply source_lt_two_pow_of_height
  exact (hestimate n k hfailure).trans_le (by exact_mod_cast rankBarrier_mono hr)

theorem bounded_rank_firstFailure_sources_finite (hestimate : RankHeightEstimate) (r : ℕ) :
    {n : ℕ | ∃ k, FirstFailure n k ∧ observedRank n k ≤ r}.Finite := by
  apply (Set.finite_Iio (2 ^ rankBarrier r)).subset
  rintro n ⟨k, hfailure, hr⟩
  exact bounded_rank_firstFailure_source_bound hestimate hfailure hr

/-- Actual FIRST uniqueness upgrades source finiteness to finiteness of
the original source-clock PAIRS; no clock is imported from another source. -/
theorem bounded_rank_firstFailure_pairs_finite (hestimate : RankHeightEstimate) (r : ℕ) :
    {p : ℕ × ℕ | FirstFailure p.1 p.2 ∧ observedRank p.1 p.2 ≤ r}.Finite := by
  have hs := bounded_rank_firstFailure_sources_finite hestimate r
  apply Set.Finite.of_finite_image (f := Prod.fst) (hs.subset ?_) ?_
  · rintro n ⟨p, hp, rfl⟩
    exact ⟨p.2, hp⟩
  · intro p hp q hq hpq
    apply Prod.ext hpq
    have hfirst := hp.1.2.1
    rw [hpq] at hfirst
    exact coefficientFirst_unique hfirst hq.1.2.1

/-- Existential ALL-CLOCK consequence of the disclosed height estimate.
This statement supplies no algorithm or numerical value for the bound. -/
theorem bounded_rank_firstFailure_clock_bounded (hestimate : RankHeightEstimate) (r : ℕ) :
    ∃ c : ℕ, ∀ n k, FirstFailure n k → observedRank n k ≤ r → k ≤ c := by
  have hs := (bounded_rank_firstFailure_pairs_finite hestimate r).image Prod.snd
  obtain ⟨c, hc⟩ := hs.bddAbove
  refine ⟨c, ?_⟩
  intro n k hfailure hr
  exact hc ⟨(n, k), ⟨hfailure, hr⟩, rfl⟩

theorem unbounded_failure_sources_force_unbounded_rank (hestimate : RankHeightEstimate)
    (hsources : ∀ m : ℕ, ∃ n k, FirstFailure n k ∧ m ≤ n) :
    ∀ r : ℕ, ∃ n k, FirstFailure n k ∧ r < observedRank n k := by
  intro r
  obtain ⟨n, k, hfailure, hn⟩ := hsources (2 ^ rankBarrier r)
  refine ⟨n, k, hfailure, ?_⟩
  by_contra hr
  have hbound := bounded_rank_firstFailure_source_bound hestimate (r := r) hfailure (by omega)
  omega

/-! ## The exact finite clock budget (fixed-clock reduction F2--F3) -/

/-- Total odd-to-odd clock cost of the first `n` departures. -/
def clockTotal (k : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, k i

/-- Starts whose consecutive clocks are `(1,1)` or `(1,2)`. -/
def goodClockCount (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if k i = 1 ∧ k (i + 1) ≤ 2 then 1 else 0

private theorem clock_local_budget (a b : ℕ) (ha : 1 ≤ a) :
    2 + (if 3 ≤ a then 1 else 0) ≤
      a + (if a = 1 ∧ b ≤ 2 then 1 else 0) + (if 3 ≤ b then 1 else 0) := by
  split_ifs <;> omega

/-- The terminal long-clock indicator is the sole boundary error in F2.
This holds for every positive integer clock sequence, with no ergodic or
probabilistic premise. -/
theorem fixedClock_boundary_budget (k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (n : ℕ) :
    2 * n + (if 3 ≤ k 0 then 1 else 0) ≤
      clockTotal k n + goodClockCount k n + (if 3 ≤ k n then 1 else 0) := by
  induction n with
  | zero => simp [clockTotal, goodClockCount]
  | succ n ih =>
    have hl := clock_local_budget (k n) (k (n + 1)) (hk n)
    simp only [clockTotal, goodClockCount, Finset.sum_range_succ] at ih ⊢
    omega

/-- Finite F2: a mean-clock upper bound forces many starts on the two
fixed carriers, allowing an error of one at the cut. -/
theorem fixedClock_finite_budget (k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (n : ℕ) :
    2 * n ≤ clockTotal k n + goodClockCount k n + 1 := by
  have h := fixedClock_boundary_budget k hk n
  split_ifs at h <;> omega

theorem fixedClock_good_density (k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (n : ℕ)
    (hn : 0 < n) (c : ℝ) (hmean : (clockTotal k n : ℝ) ≤ c * n) :
    2 - c - 1 / (n : ℝ) ≤ (goodClockCount k n : ℝ) / n := by
  have hb : (2 : ℝ) * n ≤ (clockTotal k n : ℝ) + goodClockCount k n + 1 := by
    exact_mod_cast fixedClock_finite_budget k hk n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ hnR).mpr
  have hid : (1 / (n : ℝ)) * n = 1 := div_mul_cancel₀ _ hnR.ne'
  nlinarith

/-- The rational parameter of the actual two-clock common carrier. -/
def carrierLambda (k l : ℕ) : ℚ :=
  3 * 2 ^ l / ((2 ^ k + 3) * (2 ^ l + 3))

@[simp] theorem carrierLambda_one_one : carrierLambda 1 1 = 6 / 25 := by
  norm_num [carrierLambda]

@[simp] theorem carrierLambda_one_two : carrierLambda 1 2 = 12 / 35 := by
  norm_num [carrierLambda]

theorem goodClock_two_carriers {k l : ℕ} (hk : k = 1) (hl : 1 ≤ l) (hl2 : l ≤ 2) :
    carrierLambda k l = 6 / 25 ∨ carrierLambda k l = 12 / 35 := by
  have h : l = 1 ∨ l = 2 := by omega
  rcases h with rfl | rfl <;> simp [hk]

end

end Langlands.SourceRank
