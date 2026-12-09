import Langlands.History
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# Arithmetic history-field and Cartier-tower adapters

This file checks parts of `results/history-fields.md`, §§"The exact Cartier
tower" and "The arithmetic subfield lattice".  The geometric cycle-degree
theorem, normal-closure identification, and the claim that the actual
successor union is the relative purely inseparable closure remain separate
inputs; none is assumed by the unconditional finite-series identities below.
-/

open scoped BigOperators Polynomial LaurentSeries RatFunc

namespace Langlands.HistoryLattice

open Langlands.History

section ArtinSchreier

variable {R : Type*} [CommRing R] [CharP R 2]

/-- The characteristic-two Artin--Schreier operator as an additive map. -/
def wp : R →+ R where
  toFun x := x ^ 2 + x
  map_zero' := by simp
  map_add' x y := by rw [CharTwo.add_sq]; abel

@[simp] theorem wp_apply (x : R) : wp x = x ^ 2 + x := rfl

/-- The finite Frobenius trace, without any algebraicity assumption. -/
def tracePrefix (d : ℕ) (x : R) : R := ∑ i ∈ Finset.range d, x ^ (2 ^ i)

omit [CharP R 2] in
@[simp] theorem tracePrefix_zero (x : R) : tracePrefix 0 x = 0 := by simp [tracePrefix]

omit [CharP R 2] in
theorem tracePrefix_succ (d : ℕ) (x : R) :
    tracePrefix (d + 1) x = tracePrefix d x + x ^ (2 ^ d) := by
  simp [tracePrefix, Finset.sum_range_succ]

/-- The trace telescopes to the full `2^d`-Artin--Schreier difference. -/
theorem wp_tracePrefix (d : ℕ) (x : R) :
    wp (tracePrefix d x) = x ^ (2 ^ d) + x := by
  induction d with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ d ih =>
      rw [tracePrefix_succ, wp_apply, CharTwo.add_sq]
      calc
        (tracePrefix d x) ^ 2 + (x ^ (2 ^ d)) ^ 2 +
            (tracePrefix d x + x ^ (2 ^ d)) =
            wp (tracePrefix d x) + ((x ^ (2 ^ d)) ^ 2 + x ^ (2 ^ d)) := by
              simp only [wp_apply]; abel
        _ = (x ^ (2 ^ d) + x) + ((x ^ (2 ^ d)) ^ 2 + x ^ (2 ^ d)) := by rw [ih]
        _ = (x ^ (2 ^ d)) ^ 2 + x := by
          calc
            _ = (x ^ (2 ^ d) + x ^ (2 ^ d)) + ((x ^ (2 ^ d)) ^ 2 + x) := by abel
            _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
        _ = x ^ (2 ^ (d + 1)) + x := by rw [← pow_mul, pow_succ]

end ArtinSchreier

section Closure

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP K 2]

/-- An Artin--Schreier root over a characteristic-two base is separable. -/
theorem wp_root_separable (x : L) (a : K) (h : x ^ 2 + x = algebraMap K L a) :
    IsSeparable K x := by
  have hsep : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C a : K[X]).Separable := by
    have h' := Polynomial.separable_C_mul_X_pow_add_C_mul_X_add_C'
      2 2 (1 : K) 1 (-a) (dvd_refl 2) (isUnit_one : IsUnit (1 : K))
    simpa [sub_eq_add_neg] using h'
  apply hsep.of_dvd
  apply minpoly.dvd
  simp [h]

/-- Purely inseparable extensions cannot introduce an Artin--Schreier root. -/
theorem wp_root_iff_of_purelyInseparable [IsPurelyInseparable K L] (a : K) :
    (∃ x : L, x ^ 2 + x = algebraMap K L a) ↔ ∃ x : K, x ^ 2 + x = a := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb⟩ := IsPurelyInseparable.inseparable K x (wp_root_separable x a hx)
    refine ⟨b, ?_⟩
    apply (algebraMap K L).injective
    simpa [hb] using hx
  · rintro ⟨x, hx⟩
    refine ⟨algebraMap K L x, ?_⟩
    simp only [← map_pow, ← map_add, hx]

/-- In the relative radical closure, no new Artin--Schreier root appears.
This is independent of whether the ambient field is perfect. -/
theorem wp_root_iff_relativeClosure (a : K) :
    (∃ x : perfectClosure K L,
      x ^ 2 + x = algebraMap K (perfectClosure K L) a) ↔
      ∃ x : K, x ^ 2 + x = a :=
  wp_root_iff_of_purelyInseparable a

end Closure

section SemidirectLattice

variable {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)

/-- Translation subgroups preserved by the complement's action. -/
abbrev actionStableSubgroups :=
  { U : Subgroup N // ∀ g n, n ∈ U → φ g n ∈ U }

/-- A stable translation subgroup extends to a subgroup containing the whole
complement. -/
def extendStableSubgroup (U : actionStableSubgroups φ) : Subgroup (N ⋊[φ] G) where
  carrier := { x | x.left ∈ U.1 }
  one_mem' := U.1.one_mem
  mul_mem' := by
    intro x y hx hy
    change x.left * φ x.right y.left ∈ U.1
    exact U.1.mul_mem hx (U.2 x.right y.left hy)
  inv_mem' := by
    intro x hx
    change φ x.right⁻¹ x.left⁻¹ ∈ U.1
    exact U.2 x.right⁻¹ x.left⁻¹ (U.1.inv_mem hx)

/-- A subgroup containing the complement contains an element exactly when
it contains that element's translation component. -/
theorem semidirect_mem_iff_left (H : Subgroup (N ⋊[φ] G))
    (hG : (SemidirectProduct.inr : G →* N ⋊[φ] G).range ≤ H) (x : N ⋊[φ] G) :
    SemidirectProduct.inl x.left ∈ H ↔ x ∈ H := by
  have hr : (SemidirectProduct.inr x.right : N ⋊[φ] G) ∈ H := hG ⟨x.right, rfl⟩
  constructor
  · intro h
    simpa using H.mul_mem h hr
  · intro h
    have hh := H.mul_mem h (H.inv_mem hr)
    have heq : x * (SemidirectProduct.inr x.right : N ⋊[φ] G)⁻¹ =
        SemidirectProduct.inl x.left := by
      rw [← SemidirectProduct.inl_left_mul_inr_right x, mul_assoc]
      simp
    rwa [heq] at hh

/-- The subgroup-theoretic part of L1: subgroups of the semidirect product
containing the complement are exactly action-stable translation subgroups. -/
def semidirectSubgroupLattice :
    Set.Ici ((SemidirectProduct.inr : G →* N ⋊[φ] G).range) ≃o actionStableSubgroups φ where
  toFun H := ⟨H.1.comap SemidirectProduct.inl, by
    intro g n hn
    change (SemidirectProduct.inl (φ g n) : N ⋊[φ] G) ∈ H.1
    rw [SemidirectProduct.inl_aut]
    exact H.1.mul_mem (H.1.mul_mem (H.2 ⟨g, rfl⟩) hn) (H.2 ⟨g⁻¹, rfl⟩)⟩
  invFun U := ⟨extendStableSubgroup φ U, by
    rintro _ ⟨g, rfl⟩
    exact U.1.one_mem⟩
  left_inv H := by
    apply Subtype.ext
    apply Subgroup.ext
    intro x
    change SemidirectProduct.inl x.left ∈ H.1 ↔ x ∈ H.1
    exact semidirect_mem_iff_left φ H.1 H.2 x
  right_inv U := by
    apply Subtype.ext
    apply Subgroup.ext
    intro n
    rfl
  map_rel_iff' := by
    intro H J
    constructor
    · intro h x hx
      apply (semidirect_mem_iff_left φ J.1 J.2 x).mp
      apply h
      exact (semidirect_mem_iff_left φ H.1 H.2 x).mpr hx
    · intro h n hn
      exact h hn

end SemidirectLattice

section FiniteFrobenius

variable (L : Type*) [Field L] [Finite L] [Algebra F₂ L]

/-- Squaring as the actual `F₂`-linear Frobenius automorphism of a finite
field. -/
noncomputable def finiteFrobenius : L ≃ₐ[F₂] L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F₂ L

@[simp] theorem finiteFrobenius_apply (x : L) : finiteFrobenius L x = x ^ 2 := by
  simp [finiteFrobenius, FiniteField.frobeniusAlgEquivOfAlgebraic_apply]

/-- A chosen normal element; its Frobenius orbit is a basis over `F₂`. -/
noncomputable def normalElement : L := (IsGalois.normalBasis F₂ L) 1

theorem invariant_functional_on_frobenius_pow (m : L →ₗ[F₂] F₂)
    (hm : ∀ x, m (x ^ 2) = m x) (i : ℕ) (x : L) :
    m ((finiteFrobenius L ^ i) x) = m x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, AlgEquiv.mul_apply, ih, finiteFrobenius_apply, hm]

/-- A Frobenius-invariant functional is determined by its value at one
normal element. -/
theorem invariant_functional_ext (m₁ m₂ : L →ₗ[F₂] F₂)
    (h₁ : ∀ x, m₁ (x ^ 2) = m₁ x) (h₂ : ∀ x, m₂ (x ^ 2) = m₂ x)
    (h : m₁ (normalElement L) = m₂ (normalElement L)) : m₁ = m₂ := by
  apply (IsGalois.normalBasis F₂ L).ext
  intro σ
  rw [IsGalois.normalBasis_apply]
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F₂ L).2 σ
  rw [← hi]
  change m₁ ((finiteFrobenius L ^ i.val) (normalElement L)) =
    m₂ ((finiteFrobenius L ^ i.val) (normalElement L))
  rw [invariant_functional_on_frobenius_pow L m₁ h₁,
    invariant_functional_on_frobenius_pow L m₂ h₂, h]

theorem finiteTrace_frobenius_invariant (x : L) :
    Algebra.trace F₂ L (x ^ 2) = Algebra.trace F₂ L x := by
  simpa only [finiteFrobenius_apply] using
    (Algebra.trace_eq_of_algEquiv (finiteFrobenius L) x)

/-- The abstract field trace is the explicit Frobenius sum used in Q1. -/
theorem tracePrefix_eq_finiteTrace (x : L) :
    tracePrefix (Module.finrank F₂ L) x = algebraMap F₂ L (Algebra.trace F₂ L x) := by
  have h := FiniteField.algebraMap_trace_eq_sum_pow F₂ L x
  simpa [tracePrefix, Nat.card_eq_fintype_card] using h.symm

/-- A normal element has trace one over the two-element field, including
the case of even extension degree. -/
theorem trace_normalElement : Algebra.trace F₂ L (normalElement L) = 1 := by
  have hne : Algebra.trace F₂ L (normalElement L) ≠ 0 := by
    intro h
    have hz : Algebra.trace F₂ L = 0 :=
      invariant_functional_ext L (Algebra.trace F₂ L) 0
        (finiteTrace_frobenius_invariant L) (by intro x; simp) (by simpa using h)
    exact Algebra.trace_ne_zero F₂ L hz
  have htwo : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  exact (htwo _).resolve_left hne

/-- The only Frobenius-invariant `F₂`-linear functionals on a finite field
are zero and the actual field trace. -/
theorem invariant_functional_zero_or_trace (m : L →ₗ[F₂] F₂)
    (hm : ∀ x, m (x ^ 2) = m x) : m = 0 ∨ m = Algebra.trace F₂ L := by
  have htwo : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  rcases htwo (m (normalElement L)) with hzero | hone
  · left
    exact invariant_functional_ext L m 0 hm (by intro x; simp) (by simpa using hzero)
  · right
    apply invariant_functional_ext L m (Algebra.trace F₂ L) hm (finiteTrace_frobenius_invariant L)
    simpa [trace_normalElement] using hone

/-- Every Frobenius-stable codimension-one subspace of a finite field over
`F₂` is the kernel of the field trace. -/
theorem finiteFrobenius_unique_hyperplane (U : Submodule F₂ L)
    (hU : ∀ x ∈ U, x ^ 2 ∈ U) (hdim : Module.finrank F₂ (L ⧸ U) = 1) :
    U = LinearMap.ker (Algebra.trace F₂ L) := by
  let s : L →ₗ[F₂] L := (finiteFrobenius L).toLinearMap
  have hs : U ≤ U.comap s := by
    intro x hx
    change finiteFrobenius L x ∈ U
    rw [finiteFrobenius_apply]
    exact hU x hx
  let q : (L ⧸ U) →ₗ[F₂] (L ⧸ U) := U.mapQ U s hs
  have hq_mk (x : L) : q (U.mkQ x) = U.mkQ (finiteFrobenius L x) := by
    rfl
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := U.mkQ_surjective y
    obtain ⟨z, hz⟩ := (finiteFrobenius L).surjective x
    refine ⟨U.mkQ z, ?_⟩
    rw [hq_mk, hz, hx]
  let e : F₂ ≃ₗ[F₂] (L ⧸ U) :=
    Classical.choice (Module.nonempty_linearEquiv_of_finrank_eq_one hdim)
  have he1 : e 1 ≠ 0 := by
    intro h
    have he0 : e (1 : F₂) = e 0 := by rw [map_zero]; exact h
    have hzero : (1 : F₂) = 0 := e.injective he0
    exact one_ne_zero hzero
  have hq_ne : q ≠ 0 := by
    intro hq0
    obtain ⟨x, hx⟩ := hq_surj (e 1)
    apply he1
    simpa [hq0] using hx.symm
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim q
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hq_ne
    simpa [hc0] using hc
  have htwo : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  have hc1 : c = 1 := (htwo c).resolve_left hc_ne
  have hq_id : q = LinearMap.id := by simpa [hc1] using hc
  let m : L →ₗ[F₂] F₂ := e.symm.toLinearMap.comp U.mkQ
  have hm_surj : Function.Surjective m := e.symm.surjective.comp U.mkQ_surjective
  have hm_ne : m ≠ 0 := by
    intro hm0
    obtain ⟨x, hx⟩ := hm_surj 1
    simp [hm0] at hx
  have hm_inv : ∀ x, m (x ^ 2) = m x := by
    intro x
    have hx := LinearMap.congr_fun hq_id (U.mkQ x)
    rw [hq_mk] at hx
    change U.mkQ (finiteFrobenius L x) = U.mkQ x at hx
    change e.symm (U.mkQ (x ^ 2)) = e.symm (U.mkQ x)
    rw [← finiteFrobenius_apply L x, hx]
  have hm_trace : m = Algebra.trace F₂ L :=
    (invariant_functional_zero_or_trace L m hm_inv).resolve_left hm_ne
  have hker : LinearMap.ker m = U := by
    ext x
    change e.symm (U.mkQ x) = 0 ↔ x ∈ U
    rw [e.symm.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  simpa [hm_trace] using hker.symm

/-- The trace kernel is Frobenius stable and has codimension one. -/
theorem trace_kernel_is_frobenius_hyperplane :
    (∀ x ∈ LinearMap.ker (Algebra.trace F₂ L), x ^ 2 ∈ LinearMap.ker (Algebra.trace F₂ L)) ∧
      Module.finrank F₂ (L ⧸ LinearMap.ker (Algebra.trace F₂ L)) = 1 := by
  constructor
  · intro x hx
    change Algebra.trace F₂ L (x ^ 2) = 0
    rw [finiteTrace_frobenius_invariant]
    exact hx
  · have e := (Algebra.trace F₂ L).quotKerEquivOfSurjective (Algebra.trace_surjective F₂ L)
    simpa using e.finrank_eq

/-- There is exactly one Frobenius-stable hyperplane in a finite field over
`F₂`. -/
theorem existsUnique_frobenius_hyperplane :
    ∃! U : Submodule F₂ L,
      (∀ x ∈ U, x ^ 2 ∈ U) ∧ Module.finrank F₂ (L ⧸ U) = 1 := by
  refine ⟨LinearMap.ker (Algebra.trace F₂ L), trace_kernel_is_frobenius_hyperplane L, ?_⟩
  intro U hU
  exact finiteFrobenius_unique_hyperplane L U hU.1 hU.2

/-- Squaring as an endomorphism of the `F₂` vector space. -/
noncomputable def frobeniusEnd : Module.End F₂ L :=
  (FiniteField.frobeniusAlgHom F₂ L).toLinearMap

omit [Finite L] in
@[simp] theorem frobeniusEnd_apply (x : L) : frobeniusEnd L x = x ^ 2 := by
  simp [frobeniusEnd, FiniteField.frobeniusAlgHom_apply]

/-- Evaluation of polynomial functions of Frobenius at a normal element. -/
noncomputable def frobeniusPolynomialMap :
    F₂[X] →ₗ[F₂[X]] Module.AEval' (frobeniusEnd L) :=
  LinearMap.toSpanSingleton F₂[X] _
    ((Module.AEval'.of (frobeniusEnd L)) (normalElement L))

/-- The normal basis makes the Frobenius polynomial module cyclic. -/
theorem frobeniusPolynomialMap_surjective : Function.Surjective (frobeniusPolynomialMap L) := by
  apply LinearMap.range_eq_top.mp
  apply (Submodule.restrictScalars_eq_top_iff F₂ F₂[X] _).mp
  apply top_unique
  rw [← ((IsGalois.normalBasis F₂ L).map (Module.AEval'.of (frobeniusEnd L))).span_eq]
  apply Submodule.span_le.mpr
  rintro y ⟨σ, rfl⟩
  change ((IsGalois.normalBasis F₂ L).map (Module.AEval'.of (frobeniusEnd L))) σ ∈
    LinearMap.range (frobeniusPolynomialMap L)
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F₂ L).2 σ
  refine ⟨Polynomial.X ^ i.val, ?_⟩
  dsimp only [frobeniusPolynomialMap]
  rw [LinearMap.toSpanSingleton_apply, Module.AEval'.X_pow_smul_of,
    Module.Basis.map_apply, IsGalois.normalBasis_apply, ← hi]
  change (Module.AEval'.of (frobeniusEnd L)) ((frobeniusEnd L ^ i.val) • normalElement L) =
    (Module.AEval'.of (frobeniusEnd L)) ((finiteFrobenius L ^ i.val) (normalElement L))
  apply congrArg (Module.AEval'.of (frobeniusEnd L))
  have hbase : ⇑(frobeniusEnd L) = ⇑(finiteFrobenius L) := by
    funext x
    simp
  simp only [Module.End.smul_def, Module.End.coe_pow, AlgEquiv.coe_pow, hbase]

/-- The annihilator of that cyclic module is `X^d - 1`, including its
repeated factors when `d` is even. -/
theorem frobeniusPolynomialMap_ker :
    LinearMap.ker (frobeniusPolynomialMap L) =
      Ideal.span {Polynomial.X ^ Module.finrank F₂ L - 1} := by
  have hk : LinearMap.ker (frobeniusPolynomialMap L) =
      Module.annihilator F₂[X] (Module.AEval' (frobeniusEnd L)) := by
    ext p
    rw [LinearMap.mem_ker, Module.mem_annihilator]
    change p • (Module.AEval'.of (frobeniusEnd L) (normalElement L)) = 0 ↔ _
    constructor
    · intro hp y
      obtain ⟨q, rfl⟩ := frobeniusPolynomialMap_surjective L y
      change p • (q • (Module.AEval'.of (frobeniusEnd L) (normalElement L))) = 0
      rw [smul_comm, hp, smul_zero]
    · intro h
      exact h _
  rw [hk, ← Polynomial.span_minpoly_eq_annihilator]
  change Ideal.span {minpoly F₂ (FiniteField.frobeniusAlgHom F₂ L).toLinearMap} = _
  rw [FiniteField.minpoly_frobeniusAlgHom]

/-- Frobenius-stable subspaces are in order-preserving bijection with
polynomial ideals containing `(X^d - 1)`. -/
noncomputable def frobeniusInvariantLattice :
    (frobeniusEnd L).invtSubmodule ≃o
      Set.Ici (Ideal.span {Polynomial.X ^ Module.finrank F₂ L - 1} : Ideal F₂[X]) := by
  have hls : (Algebra.lsmul F₂ F₂ L (frobeniusEnd L)) = frobeniusEnd L := by
    ext x
    rfl
  let a : (frobeniusEnd L).invtSubmodule ≃o
      Submodule F₂[X] (Module.AEval' (frobeniusEnd L)) := by
    have h := Module.AEval.mapSubmodule F₂ L (frobeniusEnd L)
    rw [hls] at h
    exact h
  let e := (frobeniusPolynomialMap L).quotKerEquivOfSurjective (frobeniusPolynomialMap_surjective L)
  let b := Submodule.orderIsoMapComap e.symm
  let c := Submodule.comapMkQRelIso (LinearMap.ker (frobeniusPolynomialMap L))
  have res : (frobeniusEnd L).invtSubmodule ≃o
      Set.Ici (LinearMap.ker (frobeniusPolynomialMap L)) := a.trans (b.trans c)
  rw [frobeniusPolynomialMap_ker] at res
  exact res

/-- Each Frobenius-stable subspace has a unique monic divisor label.
The label is the image-ideal convention coming from the chosen normal
element; the complementary divisor labels the kernel convention in L2. -/
theorem frobeniusInvariant_monic_divisor (U : (frobeniusEnd L).invtSubmodule) :
    ∃! P : F₂[X], P.Monic ∧ P ∣ Polynomial.X ^ Module.finrank F₂ L - 1 ∧
      (frobeniusInvariantLattice L U).1 = Ideal.span {P} := by
  let I : Ideal F₂[X] := (frobeniusInvariantLattice L U).1
  have hIcontains : Ideal.span {Polynomial.X ^ Module.finrank F₂ L - 1} ≤ I :=
    (frobeniusInvariantLattice L U).2
  have hpoly : (Polynomial.X ^ Module.finrank F₂ L - 1 : F₂[X]) ≠ 0 := by
    simpa using (Polynomial.X_pow_sub_C_ne_zero (R := F₂) Module.finrank_pos (1 : F₂))
  have hI : I ≠ ⊥ := by
    intro h
    have hmem : Polynomial.X ^ Module.finrank F₂ L - 1 ∈ I :=
      hIcontains (Ideal.subset_span (by simp))
    rw [h, Submodule.mem_bot] at hmem
    exact hpoly hmem
  obtain ⟨P, hPmonic, hP⟩ := Polynomial.exists_monic_span I hI
  have hPdiv : P ∣ Polynomial.X ^ Module.finrank F₂ L - 1 := by
    apply Ideal.mem_span_singleton.mp
    rw [← hP]
    exact hIcontains (Ideal.subset_span (by simp))
  refine ⟨P, ⟨hPmonic, hPdiv, hP⟩, ?_⟩
  intro Q ⟨hQmonic, _, hQ⟩
  apply Polynomial.eq_of_monic_of_associated hQmonic hPmonic
  apply Ideal.span_singleton_eq_span_singleton.mp
  exact hQ.symm.trans hP

/-- Every divisor occurs, and determines exactly one invariant subspace;
the preceding uniqueness theorem uses the monic representative. -/
theorem divisor_frobeniusInvariant (P : F₂[X])
    (hPdiv : P ∣ Polynomial.X ^ Module.finrank F₂ L - 1) :
    ∃! U : (frobeniusEnd L).invtSubmodule,
      (frobeniusInvariantLattice L U).1 = Ideal.span {P} := by
  have hle : Ideal.span {Polynomial.X ^ Module.finrank F₂ L - 1} ≤ Ideal.span {P} :=
    Ideal.span_singleton_le_span_singleton.mpr hPdiv
  let I : Set.Ici (Ideal.span {Polynomial.X ^ Module.finrank F₂ L - 1} : Ideal F₂[X]) :=
    ⟨Ideal.span {P}, hle⟩
  refine ⟨(frobeniusInvariantLattice L).symm I, ?_, ?_⟩
  · simp [I]
  · intro U hU
    apply (frobeniusInvariantLattice L).injective
    apply Subtype.ext
    simpa [I] using hU

/-- The written modulus `X^d+1` equals the minimal-polynomial modulus in
characteristic two. -/
theorem frobenius_modulus (d : ℕ) :
    (Polynomial.X ^ d - 1 : F₂[X]) = Polynomial.X ^ d + 1 := by
  exact CharTwo.sub_eq_add _ _

/-- In characteristic two the power-of-two modulus retains the repeated
linear factor `(X-1)^(2^k)`. -/
theorem frobenius_modulus_power_two (k : ℕ) :
    (Polynomial.X ^ (2 ^ k) - 1 : F₂[X]) = (Polynomial.X - 1) ^ (2 ^ k) := by
  have h := add_pow_char_pow (Polynomial.X : F₂[X]) (-1) 2 k
  simpa [sub_eq_add_neg, CharTwo.neg_eq] using h.symm

/-- If the finite-field degree is a power of two, its Frobenius-stable
subspaces form a chain, including all multiplicities of `X+1`. -/
theorem frobeniusInvariant_chain_of_power_two (k : ℕ)
    (hd : Module.finrank F₂ L = 2 ^ k)
    (U V : (frobeniusEnd L).invtSubmodule) : U ≤ V ∨ V ≤ U := by
  obtain ⟨P, ⟨_, hPdiv, hPI⟩, _⟩ := frobeniusInvariant_monic_divisor L U
  obtain ⟨Q, ⟨_, hQdiv, hQI⟩, _⟩ := frobeniusInvariant_monic_divisor L V
  rw [hd, frobenius_modulus_power_two] at hPdiv hQdiv
  have hp : Prime (Polynomial.X - 1 : F₂[X]) := by
    simpa using Polynomial.prime_X_sub_C (1 : F₂)
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp (2 ^ k)).mp hPdiv
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow hp (2 ^ k)).mp hQdiv
  rcases le_total i j with hij | hji
  · right
    have hPQ : P ∣ Q := hi.dvd.trans ((pow_dvd_pow _ hij).trans hj.symm.dvd)
    apply (frobeniusInvariantLattice L).le_iff_le.mp
    change (frobeniusInvariantLattice L V).1 ≤ (frobeniusInvariantLattice L U).1
    rw [hQI, hPI, Ideal.span_singleton_le_span_singleton]
    exact hPQ
  · left
    have hQP : Q ∣ P := hj.dvd.trans ((pow_dvd_pow _ hji).trans hi.symm.dvd)
    apply (frobeniusInvariantLattice L).le_iff_le.mp
    change (frobeniusInvariantLattice L U).1 ≤ (frobeniusInvariantLattice L V).1
    rw [hPI, hQI, Ideal.span_singleton_le_span_singleton]
    exact hQP

/-- The finite constant Galois group acts on the additive translation
group through its actual field automorphisms. -/
noncomputable def finiteAffineAction : Gal(L/F₂) →* MulAut (Multiplicative L) where
  toFun g := g.toAddEquiv.toMultiplicative
  map_one' := by ext x; rfl
  map_mul' := by intro g h; ext x; rfl

omit [Finite L] in
@[simp] theorem finiteAffineAction_apply (g : Gal(L/F₂)) (x : L) :
    finiteAffineAction L g (Multiplicative.ofAdd x) = Multiplicative.ofAdd (g x) := rfl

/-- Stability under squaring is equivalent to stability under the whole
finite constant Galois group. -/
theorem frobenius_stable_under_galois (U : Submodule F₂ L)
    (hU : ∀ x ∈ U, x ^ 2 ∈ U) (g : Gal(L/F₂)) (x : L) (hx : x ∈ U) : g x ∈ U := by
  have hp : ∀ i : ℕ, ∀ y ∈ U, (finiteFrobenius L ^ i) y ∈ U := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        intro y hy
        rw [pow_succ, AlgEquiv.mul_apply]
        apply ih
        rw [finiteFrobenius_apply]
        exact hU y hy
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F₂ L).2 g
  rw [← hi]
  exact hp i.val x hx

/-- Stable translation subgroups of the finite affine group are precisely
the squaring-stable `F₂`-subspaces. -/
noncomputable def finiteAffineStableSubgroups :
    actionStableSubgroups (finiteAffineAction L) ≃o (frobeniusEnd L).invtSubmodule where
  toFun U := ⟨AddSubgroup.toZModSubmodule 2 (AddSubgroup.toSubgroup.symm U.1), by
    intro x hx
    change x ^ 2 ∈ AddSubgroup.toZModSubmodule 2 (AddSubgroup.toSubgroup.symm U.1)
    change Multiplicative.ofAdd (x ^ 2) ∈ U.1
    change Multiplicative.ofAdd x ∈ U.1 at hx
    have h := U.2 (finiteFrobenius L) (Multiplicative.ofAdd x) hx
    simpa using h⟩
  invFun U := ⟨AddSubgroup.toSubgroup U.1.toAddSubgroup, by
    intro g x hx
    change g (Multiplicative.toAdd x) ∈ U.1
    apply frobenius_stable_under_galois L U.1
    · intro y hy
      have h := U.2 hy
      simpa using h
    · change Multiplicative.toAdd x ∈ U.1 at hx
      exact hx⟩
  left_inv U := by
    apply Subtype.ext
    apply Subgroup.ext
    intro x
    rfl
  right_inv U := by
    apply Subtype.ext
    apply Submodule.ext
    intro x
    rfl
  map_rel_iff' := Iff.rfl

/-- For the actual finite affine semidirect group, subgroups containing
the constant-field complement have the divisor-ideal lattice from L2. -/
noncomputable def finiteAffineSubgroupLattice :
    Set.Ici ((SemidirectProduct.inr : Gal(L/F₂) →*
      Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)).range) ≃o
      Set.Ici (Ideal.span {Polynomial.X ^ Module.finrank F₂ L - 1} : Ideal F₂[X]) :=
  (semidirectSubgroupLattice (finiteAffineAction L)).trans
    ((finiteAffineStableSubgroups L).trans (frobeniusInvariantLattice L))

/-- Lower intervals in the dual order are upper intervals in the original
order, with the interval order itself reversed. -/
def iicDualIci {α : Type*} [PartialOrder α] (a : α) :
    Set.Iic (OrderDual.toDual a) ≃o (Set.Ici a)ᵒᵈ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The arithmetic intermediate-field lattice, conditional only on the
stated identification of the actual Galois group with the finite affine
group and on the subgroup fixing the chosen field. -/
noncomputable def arithmeticLatticeOfGaloisModel
    {K M : Type*} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (E : IntermediateField K M)
    (e : Gal(M/K) ≃* (Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)))
    (hfix : e.comapSubgroup.symm E.fixingSubgroup =
      (SemidirectProduct.inr : Gal(L/F₂) →*
        Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)).range) :
    Set.Iic E ≃o
      (Set.Ici (Ideal.span {Polynomial.X ^ Module.finrank F₂ L - 1} : Ideal F₂[X]))ᵒᵈ := by
  let galois := IsGalois.intermediateFieldEquivSubgroup.Iic E
  let intervals := iicDualIci E.fixingSubgroup
  let subgroupMap : Set.Ici E.fixingSubgroup ≃o
      Set.Ici ((SemidirectProduct.inr : Gal(L/F₂) →*
        Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)).range) := by
    have h := e.comapSubgroup.symm.Ici E.fixingSubgroup
    rw [hfix] at h
    exact h
  exact galois.trans (intervals.trans (subgroupMap.dual.trans (finiteAffineSubgroupLattice L).dual))

/-- In the supplied Galois model, every field below `E` has a unique monic
divisor label.  This label uses the image-ideal convention, complementary to
the kernel convention in the written statement. -/
theorem arithmeticLattice_monic_divisor
    {K M : Type*} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (E : IntermediateField K M)
    (e : Gal(M/K) ≃* (Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)))
    (hfix : e.comapSubgroup.symm E.fixingSubgroup =
      (SemidirectProduct.inr : Gal(L/F₂) →*
        Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)).range)
    (F : Set.Iic E) :
    ∃! P : F₂[X], P.Monic ∧ P ∣ Polynomial.X ^ Module.finrank F₂ L - 1 ∧
      (OrderDual.ofDual (arithmeticLatticeOfGaloisModel L E e hfix F)).1 = Ideal.span {P} := by
  let I := OrderDual.ofDual (arithmeticLatticeOfGaloisModel L E e hfix F)
  let U := (frobeniusInvariantLattice L).symm I
  have h := frobeniusInvariant_monic_divisor L U
  simpa only [U, OrderIso.apply_symm_apply, I] using h

/-- Under the same Galois model, a power-of-two constant degree makes the
intermediate-field lattice a chain. -/
theorem arithmeticLattice_chain_of_power_two
    {K M : Type*} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (E : IntermediateField K M)
    (e : Gal(M/K) ≃* (Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)))
    (hfix : e.comapSubgroup.symm E.fixingSubgroup =
      (SemidirectProduct.inr : Gal(L/F₂) →*
        Multiplicative L ⋊[finiteAffineAction L] Gal(L/F₂)).range)
    (k : ℕ) (hd : Module.finrank F₂ L = 2 ^ k) (F G : Set.Iic E) : F ≤ G ∨ G ≤ F := by
  let A := arithmeticLatticeOfGaloisModel L E e hfix
  let C := A.trans (frobeniusInvariantLattice L).dual.symm
  let U := OrderDual.ofDual (C F)
  let V := OrderDual.ofDual (C G)
  rcases frobeniusInvariant_chain_of_power_two L k hd U V with hUV | hVU
  · right
    apply C.le_iff_le.mp
    exact hUV
  · left
    apply C.le_iff_le.mp
    exact hVU

end FiniteFrobenius

section History

/-- The reduced odd-vertex polynomial, viewed as a power series. -/
noncomputable def oddVertexSeries (f : ℕ → ℕ) (n d : ℕ) : Series :=
  ∑ j ∈ Finset.range d,
    if Odd ((f^[j]) n) then (PowerSeries.X : Series) ^ ((f^[j]) n) else 0

/-- The explicit finite correction `h_C` from the arithmetic lattice. -/
noncomputable def oddVertexCorrection (f : ℕ → ℕ) (n d : ℕ) : Series :=
  ∑ j ∈ Finset.range d,
    if Odd ((f^[j]) n) then tracePrefix j ((PowerSeries.X : Series) ^ ((f^[j]) n)) else 0

/-- The same correction as an actual polynomial over `F₂`. -/
noncomputable def oddVertexCorrectionPolynomial (f : ℕ → ℕ) (n d : ℕ) : F₂[X] :=
  ∑ j ∈ Finset.range d,
    if Odd ((f^[j]) n) then
      ∑ s ∈ Finset.range j, Polynomial.X ^ (2 ^ s * ((f^[j]) n)) else 0

theorem coe_oddVertexCorrectionPolynomial (f : ℕ → ℕ) (n d : ℕ) :
    (oddVertexCorrectionPolynomial f n d : Series) = oddVertexCorrection f n d := by
  classical
  apply PowerSeries.ext
  intro k
  simp only [Polynomial.coeff_coe, oddVertexCorrectionPolynomial, oddVertexCorrection,
    Polynomial.finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : Odd ((f^[j]) n)
  · simp only [hj, if_true, Polynomial.finsetSum_coeff, tracePrefix, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [← pow_mul, Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow, Nat.mul_comm]
  · simp [hj]

theorem wp_oddVertexCorrection (f : ℕ → ℕ) (n d : ℕ) :
    wp (oddVertexCorrection f n d) = head f n d + oddVertexSeries f n d := by
  classical
  rw [oddVertexCorrection, map_sum, head, oddVertexSeries, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : Odd ((f^[j]) n)
  · simpa only [hj, if_true, term, pow_mul, Nat.mul_comm] using
      (wp_tracePrefix j ((PowerSeries.X : Series) ^ ((f^[j]) n)))
  · simp [hj, term]

/-- The explicit quadratic fingerprint in the actual cycle history series. -/
noncomputable def cycleFingerprint (f : ℕ → ℕ) (n d : ℕ) : Series :=
  tracePrefix d (history f n) + oddVertexCorrection f n d

/-- For every actual periodic history, the fingerprint satisfies Q1 with its
literal reduced odd-vertex right-hand side. -/
theorem cycleFingerprint_equation (f : ℕ → ℕ) (n d : ℕ) (hcycle : (f^[d]) n = n) :
    wp (cycleFingerprint f n d) = oddVertexSeries f n d := by
  rw [cycleFingerprint, map_add, wp_tracePrefix, periodic_equation f n d hcycle,
    wp_oddVertexCorrection]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The constructed fingerprint belongs to the literal embedded history
field, not merely to an abstract extension. -/
theorem cycleFingerprint_mem_historyField (f : ℕ → ℕ) (n d : ℕ) :
    (cycleFingerprint f n d : Laurent) ∈ historyField f n := by
  have hw : laurentHistory f n ∈ historyField f n :=
    IntermediateField.subset_adjoin Base _ (Set.mem_singleton _)
  have hc : algebraMap Base Laurent (oddVertexCorrectionPolynomial f n d : Base) =
      (oddVertexCorrection f n d : Laurent) := by
    rw [← RatFunc.coe_coe, coe_oddVertexCorrectionPolynomial]
  have hcorr : (oddVertexCorrection f n d : Laurent) ∈ historyField f n := by
    rw [← hc]
    exact (historyField f n).algebraMap_mem _
  have htrace : ((tracePrefix d (history f n) : Series) : Laurent) =
      ∑ j ∈ Finset.range d, (laurentHistory f n) ^ (2 ^ j) := by
    change HahnSeries.ofPowerSeries ℤ F₂ (tracePrefix d (history f n)) = _
    simp [tracePrefix, laurentHistory]
  have htr : ((tracePrefix d (history f n) : Series) : Laurent) ∈ historyField f n := by
    rw [htrace]
    apply (historyField f n).toSubring.sum_mem
    intro j _
    exact (historyField f n).toSubring.pow_mem hw _
  change ((tracePrefix d (history f n) + oddVertexCorrection f n d : Series) : Laurent) ∈ _
  simpa only [map_add] using (historyField f n).add_mem htr hcorr

/-- A cycle fingerprint in a periodic tail already lies in the source field. -/
theorem cycleFingerprint_mem_of_eventuallyPeriodic (f : ℕ → ℕ) (n t d : ℕ) (hd : 0 < d)
    (hcycle : (f^[d]) ((f^[t]) n) = (f^[t]) n) :
    (cycleFingerprint f ((f^[t]) n) d : Laurent) ∈ historyField f n := by
  rw [historyField_eq_periodic_future f n t d hd hcycle]
  exact cycleFingerprint_mem_historyField f ((f^[t]) n) d

/-- The largest purely inseparable subfield of `F₂((z))` over the actual
history field, restricted to the original rational base. -/
noncomputable def historyRelativeClosure (f : ℕ → ℕ) (n : ℕ) : IntermediateField Base Laurent :=
  letI : Algebra Base (historyField f n) := (historyField f n).toSubalgebra.algebra
  (perfectClosure (historyField f n) Laurent).restrictScalars Base

/-- Membership in the relative closure is exactly the Frobenius-root
criterion appearing on the right side of C3. -/
theorem historyRelativeClosure_mem_iff (f : ℕ → ℕ) (n : ℕ) (x : Laurent) :
    x ∈ historyRelativeClosure f n ↔ ∃ t : ℕ, x ^ (2 ^ t) ∈ historyField f n := by
  change x ∈ perfectClosure (historyField f n) Laurent ↔ _
  rw [mem_perfectClosure_iff_pow_mem 2]
  constructor
  · rintro ⟨t, y, hy⟩
    exact ⟨t, hy ▸ y.property⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, ⟨x ^ (2 ^ t), ht⟩, rfl⟩

/-- The actual relative closure adds no root of an Artin--Schreier equation
with rational right-hand side.  This does not identify that closure with the
union of successor fields. -/
theorem historyRelativeClosure_wp_root_iff (f : ℕ → ℕ) (n : ℕ) (a : Base) :
    (∃ x : Laurent, x ∈ historyRelativeClosure f n ∧
      x ^ 2 + x = algebraMap Base Laurent a) ↔
    ∃ x : Laurent, x ∈ historyField f n ∧ x ^ 2 + x = algebraMap Base Laurent a := by
  constructor
  · rintro ⟨x, hx, heq⟩
    let K := historyField f n
    let : CharP Laurent 2 := charP_of_injective_ringHom
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F₂)) 2
    let : CharP K 2 := IntermediateField.charP' K 2
    let aK : K := ⟨algebraMap Base Laurent a, K.algebraMap_mem a⟩
    have hx' : x ∈ perfectClosure K Laurent := hx
    let xC : perfectClosure K Laurent := ⟨x, hx'⟩
    have hroot : xC ^ 2 + xC = algebraMap K (perfectClosure K Laurent) aK := by
      apply Subtype.ext
      exact heq
    obtain ⟨b, hb⟩ := (wp_root_iff_relativeClosure aK).mp ⟨xC, hroot⟩
    refine ⟨b, b.property, ?_⟩
    exact congrArg Subtype.val hb
  · rintro ⟨x, hx, heq⟩
    refine ⟨x, ?_, heq⟩
    apply (historyRelativeClosure_mem_iff f n x).mpr
    exact ⟨0, by simpa using hx⟩

end History

end Langlands.HistoryLattice
