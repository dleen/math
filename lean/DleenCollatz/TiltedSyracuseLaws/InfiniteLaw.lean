import DleenCollatz.TiltedSyracuseLaws.CylinderLaw
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The infinite projective Syracuse law

Kolmogorov extension of the actual cylinder PMFs, for every positive-gap PMF.
The coordinate process lives on `∀ n, ZMod (3^n)`; adjacent coordinates agree
under reduction almost surely, so the measure is supported on the 3-adic
inverse limit. No entropy or moment hypothesis is needed for existence.
-/
noncomputable section
open Classical MeasureTheory
open scoped ENNReal
namespace Collatz.TiltedSyracuseLaws.InfiniteLaw
open Arithmetic CylinderLaw

instance residueMeasurableSpace (n : ℕ) : MeasurableSpace (Residue n) := ⊤
instance residueBorelSpace (n : ℕ) : BorelSpace (Residue n) :=
  ⟨borel_eq_top_of_discrete.symm⟩
instance residueMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (Residue n) :=
  ⟨fun _ => trivial⟩

/-- Reduction between arbitrary conductors. -/
def reduce (m n : ℕ) (h : m ≤ n) : Residue n →+* Residue m :=
  ZMod.castHom (pow_dvd_pow 3 h) _

@[simp] theorem reduce_self (n : ℕ) (x : Residue n) : reduce n n le_rfl x = x := by
  simp [reduce]

@[simp] theorem reduce_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (x : Residue n) :
    reduce l m hlm (reduce m n hmn x) = reduce l n (hlm.trans hmn) x := by
  exact congrArg (fun f : Residue n →+* Residue l => f x)
    (Subsingleton.elim ((reduce l m hlm).comp (reduce m n hmn)) _)

theorem law_reduce (p : PMF ℕ+) {m n : ℕ} (h : m ≤ n) :
    (law p n).map (reduce m n h) = law p m := by
  induction n, h using Nat.le_induction with
  | base =>
      have he : (reduce m m le_rfl : Residue m → Residue m) = id := by
        funext x
        exact reduce_self m x
      rw [he, PMF.map_id]
  | succ n h ih =>
      have he : (reduce m (n + 1) (Nat.le_succ_of_le h) : Residue (n + 1) → Residue m) =
          reduce m n h ∘ reduceResidue n := by
        funext x
        exact (congrArg (fun f : Residue (n + 1) →+* Residue m => f x)
          (Subsingleton.elim (reduce m (n + 1) _) ((reduce m n h).comp (reduceHom n))))
      rw [he, ← PMF.map_comp, law_projective, ih]

/-- Joint observation at a finite set of conductors. -/
def observe (J : Finset ℕ) (x : Residue (J.sup id)) (j : J) : Residue j :=
  reduce j (J.sup id) (Finset.le_sup (f := id) j.property) x

def finiteLaw (p : PMF ℕ+) (J : Finset ℕ) : PMF (∀ j : J, Residue j) :=
  (law p (J.sup id)).map (observe J)

theorem finiteLaw_projective (p : PMF ℕ+) :
    IsProjectiveMeasureFamily (fun J => (finiteLaw p J).toMeasure) := by
  intro I J hJI
  change (finiteLaw p J).toMeasure = (finiteLaw p I).toMeasure.map _
  rw [PMF.toMeasure_map (Finset.restrict₂ hJI) (finiteLaw p I) (by fun_prop)]
  congr 1
  unfold finiteLaw
  rw [PMF.map_comp]
  have hsup : J.sup id ≤ I.sup id := Finset.sup_mono hJI
  rw [← law_reduce p hsup, PMF.map_comp]
  congr 1
  funext x j
  exact reduce_comp (Finset.le_sup (f := id) j.property) hsup x

/-- The infinite law with the prescribed Syracuse cylinder distributions. -/
def pathLaw (p : PMF ℕ+) : Measure (∀ n, Residue n) :=
  MeasureTheory.projectiveLimit (fun J => (finiteLaw p J).toMeasure)
    (finiteLaw_projective p)

instance pathLaw_probability (p : PMF ℕ+) : IsProbabilityMeasure (pathLaw p) :=
  MeasureTheory.isProbabilityMeasure_projectiveLimit (finiteLaw_projective p)

theorem pathLaw_projective (p : PMF ℕ+) :
    IsProjectiveLimit (pathLaw p) (fun J => (finiteLaw p J).toMeasure) :=
  isProjectiveLimit_projectiveLimit (finiteLaw_projective p)

/-- Every coordinate has exactly the previously constructed cylinder PMF. -/
theorem pathLaw_marginal (p : PMF ℕ+) (n : ℕ) :
    (pathLaw p).map (fun x => x n) = (law p n).toMeasure := by
  let J : Finset ℕ := {n}
  let e : (∀ j : J, Residue j) → Residue n := fun x => x ⟨n, by simp [J]⟩
  have he : (fun x : ∀ n, Residue n => x n) = e ∘ J.restrict := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), pathLaw_projective]
  change ((finiteLaw p J).toMeasure).map e = _
  rw [PMF.toMeasure_map e _ (by fun_prop)]
  unfold finiteLaw
  rw [PMF.map_comp]
  change (((law p (J.sup id)).map
    (reduce n (J.sup id) (Finset.le_sup (f := id) (by simp [J])))).toMeasure) = _
  rw [law_reduce]

/-- The closed inverse-limit compatibility condition. -/
def Compatible (x : ∀ n, Residue n) : Prop :=
  ∀ n, reduceResidue n (x (n + 1)) = x n

theorem pathLaw_compatible (p : PMF ℕ+) : ∀ᵐ x ∂pathLaw p, Compatible x := by
  simp only [Compatible, ae_all_iff]
  intro n
  let J : Finset ℕ := {n, n + 1}
  let a : J := ⟨n, by simp [J]⟩
  let b : J := ⟨n + 1, by simp [J]⟩
  have hj : ∀ y : Residue (J.sup id),
      reduceResidue n (observe J y b) = observe J y a := by
    intro y
    exact congrArg (fun f : Residue (J.sup id) →+* Residue n => f y)
      (Subsingleton.elim ((reduceHom n).comp (reduce _ _ (Finset.le_sup (f := id) b.property))) _)
  have hfinite : ∀ᵐ x ∂(finiteLaw p J).toMeasure, reduceResidue n (x b) = x a := by
    unfold finiteLaw
    rw [← PMF.toMeasure_map (observe J) _ (by fun_prop)]
    exact (ae_map_iff (by fun_prop) (by measurability)).mpr (ae_of_all _ hj)
  have he := pathLaw_projective p J
  change (pathLaw p).map J.restrict = (finiteLaw p J).toMeasure at he
  rw [← he] at hfinite
  exact ae_of_ae_map (by fun_prop) hfinite

end Collatz.TiltedSyracuseLaws.InfiniteLaw
