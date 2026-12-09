import Langlands.EisensteinIntegralBasis
import Langlands.EisensteinThetaCoefficients
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! At a split rational prime, evaluating the Eisenstein generator at a
nontrivial cube root in the residue field gives an ideal of norm p. The
literal PID gives a lattice point generating it. The two distinct roots
prove that the conjugate prime is not associated to the original one. -/
noncomputable section
namespace Langlands.EisensteinSplitGenerator
open EisensteinThetaSeries EisensteinIntegralBasis EisensteinThetaCoefficients

theorem coords_add (u v : ℤ×ℤ) : integerPoint (u+v) = integerPoint u + integerPoint v := by
  simp [integerPoint]; ring

def evalCoords {p : ℕ} (t : ZMod p) (z : ℤ×ℤ) : ZMod p :=
  (z.1:ZMod p) + z.2*t

def evaluate {p : ℕ} (t : ZMod p) (ht : t^2+t+1=0) : EisensteinInteger →+* ZMod p where
  toFun s := evalCoords t (coordinates s)
  map_zero' := by
    have e : (0:EisensteinInteger)=integerPoint (0,0) := by simp [integerPoint]
    rw [e,coordinates_integerPoint]; simp [evalCoords]
  map_one' := by
    have e : (1:EisensteinInteger)=integerPoint (1,0) := by simp [integerPoint]
    rw [e,coordinates_integerPoint]; simp [evalCoords]
  map_add' x y := by
    obtain ⟨a,rfl⟩ := pointEquiv.surjective x
    obtain ⟨b,rfl⟩ := pointEquiv.surjective y
    change evalCoords t (coordinates (integerPoint a+integerPoint b)) = _
    rw [←coords_add,coordinates_integerPoint]
    change _ = evalCoords t (coordinates (integerPoint a)) + evalCoords t (coordinates (integerPoint b))
    rw [coordinates_integerPoint,coordinates_integerPoint]
    simp [evalCoords]; ring
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := pointEquiv.surjective x
    obtain ⟨b,rfl⟩ := pointEquiv.surjective y
    change evalCoords t (coordinates (integerPoint a*integerPoint b)) = _
    rw [←integerPoint_mul,coordinates_integerPoint]
    change _ = evalCoords t (coordinates (integerPoint a)) * evalCoords t (coordinates (integerPoint b))
    rw [coordinates_integerPoint,coordinates_integerPoint]
    simp [evalCoords,coordinateMul]
    linear_combination -(a.2:ZMod p)*(b.2:ZMod p)*ht

theorem evaluate_point {p : ℕ} (t : ZMod p) (ht : t^2+t+1=0) (z : ℤ×ℤ) :
    evaluate t ht (integerPoint z) = evalCoords t z := by
  change evalCoords t (coordinates (integerPoint z))=_
  rw [coordinates_integerPoint]

theorem exists_root {p : ℕ} [Fact p.Prime] (hp : p%3=1) :
    ∃ t : ZMod p, t^2+t+1=0 ∧ t^2≠t := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 hpd
  let t : ZMod p := g
  have hor : orderOf t = 3 := (orderOf_units).trans hg
  have ht : t^3=1 := by rw [←hor,pow_orderOf_eq_one]
  have h1 : t≠1 := by intro h; rw [h,orderOf_one] at hor; contradiction
  have h0 : t≠0 := g.ne_zero
  refine ⟨t,?_,?_⟩
  · apply (mul_eq_zero.mp (show (t-1)*(t^2+t+1)=0 by linear_combination ht)).resolve_left
    exact sub_ne_zero.mpr h1
  · intro h
    exact h1 (mul_left_cancel₀ h0 (show t*t=t*1 by simpa [pow_two] using h))

def conjugate (v : ℤ×ℤ) : ℤ×ℤ := (v.1-v.2,-v.2)

theorem norm_conjugate (v : ℤ×ℤ) : binaryNorm (conjugate v)=binaryNorm v := by
  simp [binaryNorm,conjugate]; ring

theorem ideal_norm (u : ℤ×ℤ) :
    Ideal.absNorm (Ideal.span {integerPoint u}) = normIndex u := by
  rw [Ideal.absNorm_span_singleton,integerPoint_norm]
  exact Int.toNat_of_nonneg (binaryNorm_nonneg u) ▸ by
    simp [normIndex,Int.natAbs_eq_iff, binaryNorm_nonneg]

/-- The generator and its conjugate are distinct primes of norm p in the
actual number ring. No choice of Frobenius element is assumed. -/
theorem exists_split_generator {p : ℕ} [Fact p.Prime] (hp : p%3=1) :
    ∃ u : ℤ×ℤ, binaryNorm u = (p:ℤ) ∧ Prime (integerPoint u) ∧
      Prime (integerPoint (conjugate u)) ∧
      ¬ Associated (integerPoint u) (integerPoint (conjugate u)) := by
  obtain ⟨t,ht,hdiff⟩ := exists_root hp
  let f := evaluate t ht
  let P := RingHom.ker f
  let : IsPrincipalIdealRing EisensteinInteger := eisenstein_integerRing_pid
  let g := Submodule.IsPrincipal.generator P
  let u := coordinates g
  have eg : integerPoint u = g := integerPoint_coordinates g
  have span : Ideal.span {integerPoint u} = P := eg ▸ Ideal.span_singleton_generator P
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective z
    exact ⟨(n:EisensteinInteger), (map_intCast f n).trans hn⟩
  have normP : Ideal.absNorm P=p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective surj).toEquiv).trans
      (by rw [Nat.card_eq_fintype_card,ZMod.card])
  have hu : normIndex u=p := by rw [←ideal_norm,span,normP]
  have hNorm : binaryNorm u = (p:ℤ) := by rw [←normIndex_cast,hu]
  have pr (v : ℤ×ℤ) (h : binaryNorm v=(p:ℤ)) : Prime (integerPoint v) := by
    have hv : integerPoint v ≠ 0 := by
      intro he
      have hz := integerPoint_norm v
      rw [he,Algebra.norm_zero,h] at hz
      exact (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero) hz.symm
    apply Ideal.prime_of_irreducible_absNorm_span
    have e : normIndex v=p := by exact_mod_cast (normIndex_cast v).trans h
    rw [ideal_norm,e]
    exact (Nat.prime_iff.mp (Fact.out : p.Prime)).irreducible
  have ht' : (t^2)^2+t^2+1=0 := by linear_combination (t^2-t+1)*ht
  let f' := evaluate (t^2) ht'
  refine ⟨u,hNorm,pr _ hNorm,pr _ ((norm_conjugate _).trans hNorm),?_⟩
  intro assoc
  have mem : integerPoint (conjugate u) ∈ P := span ▸ (Ideal.mem_span_singleton.mpr assoc.dvd)
  have et : f (integerPoint (conjugate u))=0 := mem
  have et' : f' (integerPoint u)=0 := by
    change evaluate (t^2) ht' _ = _
    change evaluate t ht _ = _ at et
    rw [evaluate_point] at et ⊢
    simp [conjugate,evalCoords] at et ⊢
    linear_combination et + (u.2 : ZMod p)*ht
  have leker : P ≤ RingHom.ker f' := by rw [←span,Ideal.span_singleton_le_iff_mem]; exact et'
  let z : ℤ×ℤ := (-(t.val:ℤ),1)
  have hz : integerPoint z ∈ P := by
    change evaluate t ht _ = _
    simp [evaluate_point,z,evalCoords]
  have h0 := leker hz
  change evaluate (t^2) ht' _ = 0 at h0
  simp [evaluate_point,z,evalCoords] at h0
  exact hdiff (by linear_combination h0)

end Langlands.EisensteinSplitGenerator
