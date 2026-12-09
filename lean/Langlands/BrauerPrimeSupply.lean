import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Rational primes admitting a prescribed number field

The main prime-supply statement is an embedding of a fixed finite extension
of `ℚ` into `ℚ_[p]` for arbitrarily large rational primes `p`.  Its elementary
proof uses prime divisors of polynomial values, a nonzero resultant, Hensel's
lemma, and a power basis.  No density theorem is required.
-/

namespace Langlands.BrauerPrimeSupply

noncomputable section

open Polynomial Filter

/-- The elementary prime-divisor theorem of Schur, in the precise form needed
for lifting a simple polynomial root.  A zero value is permitted. -/
theorem exists_large_prime_dvd_eval (f : ℤ[X]) (hf : f.natDegree ≠ 0) (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ ∃ a : ℤ, (p : ℤ) ∣ f.eval a := by
  classical
  by_cases hc : f.eval 0 = 0
  · obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (bound + 1)
    exact ⟨p, hp, by omega, 0, by simp [hc]⟩
  let c : ℤ := f.eval 0
  let m : ℤ := (bound.factorial : ℤ)
  have hm : m ≠ 0 := by
    dsimp [m]
    exact_mod_cast Nat.factorial_ne_zero bound
  have hcm : c * m ≠ 0 := mul_ne_zero hc hm
  have hinj : Function.Injective (fun n : ℤ => c * m * n) := by
    intro a b h
    exact mul_left_cancel₀ hcm h
  have ht : Tendsto (fun n : ℤ => f.eval (c * m * n)) cofinite cofinite :=
    (f.tendstoCofinite_of_natDegree_ne_zero hf).1.comp hinj.tendsto_cofinite
  obtain ⟨n, hn, hn'⟩ :=
    ((ht.eventually (eventually_cofinite_ne c)).and
      (ht.eventually (eventually_cofinite_ne (-c)))).exists
  obtain ⟨k, hk⟩ : c * m * n ∣ f.eval (c * m * n) - c := by
    simpa only [sub_zero] using f.sub_dvd_eval_sub (c * m * n) 0
  let q : ℤ := 1 + m * n * k
  have heval : f.eval (c * m * n) = c * q := by
    dsimp [q]
    linear_combination hk
  have hq : q.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.mp h with h | h
    · exact hn (heval.trans (by simp [h]))
    · exact hn' (heval.trans (by simp [h]))
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq
  have hpq' : (p : ℤ) ∣ q := Int.natCast_dvd.mpr hpq
  refine ⟨p, hp, ?_, c * m * n, heval ▸ dvd_mul_of_dvd_right hpq' c⟩
  by_contra! hle
  have hpm : (p : ℤ) ∣ m := by
    dsimp [m]
    exact_mod_cast Nat.dvd_factorial hp.pos hle
  have hpone : (p : ℤ) ∣ 1 := by
    have hd := dvd_sub hpq' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpm n) k)
    simpa [q] using hd
  exact hp.not_dvd_one (by exact_mod_cast hpone)

/-- Excluding the finitely many prime divisors of the resultant turns Schur's
root into a simple root.  Separability is required over `ℚ`, rather than over
`ℤ`, so this applies after clearing denominators of a minimal polynomial. -/
theorem exists_large_prime_simple_root (f : ℤ[X]) (hf : f.natDegree ≠ 0)
    (hsep : (f.map (algebraMap ℤ ℚ)).Separable) (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ ∃ a : ℤ,
      (p : ℤ) ∣ f.eval a ∧ ¬ (p : ℤ) ∣ f.derivative.eval a := by
  let r : ℤ := f.resultant f.derivative
  have hr : r ≠ 0 := by
    have hcop : IsCoprime (f.map (algebraMap ℤ ℚ))
        (f.derivative.map (algebraMap ℤ ℚ)) :=
      derivative_map f (algebraMap ℤ ℚ) ▸ hsep
    have hrQ := resultant_ne_zero _ _ hcop
    have hmap : (f.map (algebraMap ℤ ℚ)).resultant
        (f.derivative.map (algebraMap ℤ ℚ)) = (algebraMap ℤ ℚ) r := by
      rw [natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective,
        natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective]
      exact resultant_map_map f f.derivative f.natDegree f.derivative.natDegree
        (algebraMap ℤ ℚ)
    intro h
    exact hrQ (hmap.trans (by simp [h]))
  obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl hf)
  obtain ⟨p, hp, hbound, a, hpa⟩ :=
    exists_large_prime_dvd_eval f hf (max bound r.natAbs)
  refine ⟨p, hp, lt_of_le_of_lt (le_max_left _ _) hbound, a, hpa, ?_⟩
  intro hpd
  have hpr : (p : ℤ) ∣ r := by
    have h : (p : ℤ) ∣ (f * u + f.derivative * v).eval a := by
      simpa only [eval_add, eval_mul] using
        dvd_add (dvd_mul_of_dvd_left hpa (u.eval a))
          (dvd_mul_of_dvd_left hpd (v.eval a))
    simpa only [huv, eval_C] using h
  have hle : p ≤ r.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero hpr hr
  exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hbound)) hle

/-- Hensel's lemma supplies an actual `p`-adic root from the two integer
divisibility tests.  No root-lifting interface is assumed. -/
theorem padic_root_of_simple_root (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (a : ℤ)
    (hf : (p : ℤ) ∣ f.eval a) (hd : ¬ (p : ℤ) ∣ f.derivative.eval a) :
    ∃ z : ℚ_[p], f.aeval z = 0 := by
  have hev (g : ℤ[X]) : g.aeval (a : ℤ_[p]) = ((g.eval a : ℤ) : ℤ_[p]) := by
    simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℤ_[p]) a g
  have hnf : ‖f.aeval (a : ℤ_[p])‖ < 1 := by
    rwa [hev, PadicInt.norm_intCast_lt_one_iff]
  have hnd : ‖f.derivative.aeval (a : ℤ_[p])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    apply le_of_not_gt
    simpa only [hev, PadicInt.norm_intCast_lt_one_iff] using hd
  obtain ⟨z, hz, _⟩ := hensels_lemma (F := f) (a := (a : ℤ_[p]))
    (by simpa only [hnd, one_pow] using hnf)
  refine ⟨(z : ℚ_[p]), ?_⟩
  exact (aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]) z f).trans
    (by simp only [hz, map_zero])

/-- Every nonconstant separable rational polynomial has a root in `ℚ_[p]`
for arbitrarily large rational primes `p`. -/
theorem exists_large_prime_padic_root (f : ℚ[X]) (hf : f.natDegree ≠ 0)
    (hsep : f.Separable) (bound : ℕ) :
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      bound < p ∧ ∃ z : ℚ_[p], f.aeval z = 0 := by
  let g : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  obtain ⟨c, hc, hmap⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  change g.map (algebraMap ℤ ℚ) = c • f at hmap
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hgdeg : g.natDegree = f.natDegree := by
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective g,
      hmap, natDegree_smul f hc0]
  have hmap' : g.map (algebraMap ℤ ℚ) = C (c : ℚ) * f := by
    simpa only [← smul_eq_C_mul, Int.cast_smul_eq_zsmul] using hmap
  have hgsep : (g.map (algebraMap ℤ ℚ)).Separable := by
    rw [hmap']
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcQ)) hsep
  obtain ⟨p, hp, hbound, a, hga, hda⟩ :=
    exists_large_prime_simple_root g (hgdeg ▸ hf) hgsep bound
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := padic_root_of_simple_root p g a hga hda
  refine ⟨p, hp, hbound, z, ?_⟩
  have hz' : (g.map (algebraMap ℤ ℚ)).aeval z = 0 := by
    rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℚ_[p]).symm]
    exact hz
  rw [hmap', map_mul, aeval_C] at hz'
  exact (mul_eq_zero.mp hz').resolve_left
    ((_root_.map_ne_zero (algebraMap ℚ ℚ_[p])).mpr hcQ)

/-- The prime supply needed for local Brauer tests: every finite extension of
`ℚ` embeds as a `ℚ`-algebra into `ℚ_[p]` for arbitrarily large primes `p`.
This includes arbitrary number fields, without a Galois hypothesis. -/
theorem exists_large_prime_embedding (L : Type*) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (bound : ℕ) :
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      bound < p ∧ Nonempty (L →ₐ[ℚ] ℚ_[p]) := by
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ L
  obtain ⟨p, hp, hbound, z, hz⟩ := exists_large_prime_padic_root
    (minpoly ℚ pb.gen) (ne_of_gt (minpoly.natDegree_pos pb.isIntegral_gen))
    (minpoly.irreducible pb.isIntegral_gen).separable bound
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, hbound, ⟨pb.lift z hz⟩⟩

/-- A finite panel of bad rational primes can be excluded before choosing
the local embedding. -/
theorem exists_prime_embedding_avoiding (L : Type*) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (excluded : Finset ℕ) :
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      p ∉ excluded ∧ Nonempty (L →ₐ[ℚ] ℚ_[p]) := by
  obtain ⟨p, hp, hbound, hemb⟩ := exists_large_prime_embedding L (excluded.sup id)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_, hemb⟩
  intro hmem
  exact (not_le_of_gt hbound) (Finset.le_sup (f := id) hmem)

/-- Away from residue characteristic three, a primitive cube root in `ℚ_[p]`
reduces to a nontrivial cube root in `ZMod p`. -/
theorem prime_mod_three_eq_one_of_padic_primitive_cube_root
    (p : ℕ) [Fact p.Prime] (hp : 3 < p) (ζ : ℚ_[p]) (hζ : IsPrimitiveRoot ζ 3) :
    p % 3 = 1 := by
  have hζpoly : ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination hζ.pow_eq_one
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  let η : ℤ_[p] := ⟨ζ, ((hζ.isOfFinOrder (by decide)).norm_eq_one).le⟩
  have hηpoly : η ^ 2 + η + 1 = 0 := by
    apply PadicInt.ext
    exact hζpoly
  let ξ : ZMod p := PadicInt.toZMod η
  have hξpoly : ξ ^ 2 + ξ + 1 = 0 := by
    have h := congrArg (PadicInt.toZMod (p := p)) hηpoly
    simpa only [map_add, map_pow, map_one, map_zero] using h
  have hξne0 : ξ ≠ 0 := by
    intro h
    simp [h] at hξpoly
  have hξne1 : ξ ≠ 1 := by
    intro h
    have h3 : (3 : ZMod p) = 0 := by
      calc
        (3 : ZMod p) = ξ ^ 2 + ξ + 1 := by rw [h]; ring
        _ = 0 := hξpoly
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  have hξpow : ξ ^ 3 = 1 := by
    linear_combination (ξ - 1) * hξpoly
  have hord : orderOf ξ = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hξpow) with h | h
    · exact False.elim (hξne1 (orderOf_eq_one_iff.mp h))
    · exact h
  have hd : 3 ∣ p - 1 := by
    simpa only [hord] using ZMod.orderOf_dvd_card_sub_one hξne0
  have hm := Nat.mod_eq_zero_of_dvd hd
  omega

/-- A local embedding carries a primitive cube root in the original field
to one in `ℚ_[p]`, forcing the required rational prime congruence. -/
theorem prime_mod_three_eq_one_of_embedding (L : Type*) [Field L] [Algebra ℚ L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ 3) (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (e : L →ₐ[ℚ] ℚ_[p]) : p % 3 = 1 :=
  prime_mod_three_eq_one_of_padic_primitive_cube_root p hp (e ζ)
    (hζ.map_of_injective e.injective)

/-- A whole finite panel of distinct good rational primes, with the actual
local embeddings retained.  The empty panel is included. -/
theorem exists_prime_panel (L : Type*) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (ζ : L) (hζ : IsPrimitiveRoot ζ 3) (r : ℕ) :
    ∃ (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime),
      Function.Injective p ∧ ∀ i, 29 < p i ∧ p i % 3 = 1 ∧
        (letI : Fact (p i).Prime := ⟨hp i⟩
         Nonempty (L →ₐ[ℚ] ℚ_[p i])) := by
  classical
  let P : Set ℕ := {p | ∃ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    29 < p ∧ p % 3 = 1 ∧ Nonempty (L →ₐ[ℚ] ℚ_[p])}
  have hP : P.Infinite := Set.infinite_of_forall_exists_gt fun bound => by
    obtain ⟨p, hp, hbound, ⟨e⟩⟩ := exists_large_prime_embedding L (max 29 bound)
    let : Fact p.Prime := ⟨hp⟩
    have hp29 : 29 < p := lt_of_le_of_lt (le_max_left _ _) hbound
    refine ⟨p, ⟨hp, hp29, ?_, ⟨e⟩⟩, lt_of_le_of_lt (le_max_right _ _) hbound⟩
    exact prime_mod_three_eq_one_of_embedding L ζ hζ p (by omega) e
  let f : ℕ ↪ P := Set.Infinite.natEmbedding P hP
  let p : Fin r → ℕ := fun i => (f i.val).val
  have hmem : ∀ i : Fin r, ∃ hp : (p i).Prime,
      letI : Fact (p i).Prime := ⟨hp⟩
      29 < p i ∧ p i % 3 = 1 ∧ Nonempty (L →ₐ[ℚ] ℚ_[p i]) :=
    fun i => (f i.val).property
  choose hp hgood using hmem
  refine ⟨p, hp, ?_, hgood⟩
  intro i j hij
  exact Fin.ext (f.injective (Subtype.ext hij))

end

end Langlands.BrauerPrimeSupply
