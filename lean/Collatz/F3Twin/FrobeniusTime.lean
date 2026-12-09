import Mathlib
import Collatz.F3Twin.Avoidance

/-!
# Frobenius in time: the non-climb operator `1 + σ` has 3-power order

Source: `artifacts/race-ck-1021/invent-r3/twin-proof/ARGUMENT.md` §3 ("`L` is linear and
unipotent: `(1+σ)^{3^J} = 1 + σ^{3^J}`") and `ARGUMENT-2.md` §1, step 1 of Lemma A.

Over `F₃[y]` let `σ = divX` (`σδ = (δ − δ₀)/y`) and `L = 1 + σ`, `Lδ = δ + σδ`.

* `one_add_sigma_pow_three_pow`: `(1 + σ)^{3^J} = 1 + σ^{3^J}` in `Module.End`, from
  `(1 + x)³ = 1 + x³` in any ring with `3 = 0`.
* `L_iterate_three_pow_of_natDegree_lt`: `L^{3^J} δ = δ` when `deg δ < 3^J`.
* `g_periodic`: hence `g_δ(n) = [y⁰] Lⁿ δ` is `3^J`-periodic.
* `exists_climb_eq_two_of_g`: combined with Lemma A (`Collatz.F3Twin.Avoidance`), for every
  `δ` with `g_δ(0) = 2` the sequence `n ↦ ∑_{i=1}^{n+1} (g_δ(i) − 1)` takes the value `2`.

This is the abstract half of ARGUMENT-2 Lemma A.  That this sequence is the `g`-sequence of
`R(δ)` after a climb (the g-picture of ARGUMENT.md §3) is not formalized here.

Kernel-checked proofs using the standard logical foundations.
-/

namespace Collatz.F3Twin

open Polynomial

private theorem three_eq_zero_poly : (3 : (ZMod 3)[X]) = 0 := by
  have h := CharP.cast_eq_zero (ZMod 3)[X] 3
  rwa [Nat.cast_ofNat] at h

/-- `(1 + x)^{3^J} = 1 + x^{3^J}` in any (not necessarily commutative) ring with `3 = 0`. -/
theorem one_add_pow_three_pow {A : Type*} [Ring A] (h3 : (3 : A) = 0) (x : A) (J : ℕ) :
    (1 + x) ^ 3 ^ J = 1 + x ^ 3 ^ J := by
  have cube : ∀ y : A, (1 + y) ^ 3 = 1 + y ^ 3 := by
    intro y
    have e : (1 + y) ^ 3 = 1 + y ^ 3 + 3 * (y + y ^ 2) := by noncomm_ring
    rw [e, h3, zero_mul, add_zero]
  induction J with
  | zero => simp
  | succ J ih => rw [pow_succ (3 : ℕ) J, pow_mul (1 + x), ih, cube, ← pow_mul]

/-- The shift `σ = divX` as an `F₃`-linear endomorphism of `F₃[y]`. -/
noncomputable def sigma : Module.End (ZMod 3) (ZMod 3)[X] where
  toFun := divX
  map_add' _ _ := divX_add
  map_smul' c p := by
    simp only [smul_eq_C_mul, divX_C_mul, RingHom.id_apply]

theorem coe_sigma : ⇑sigma = divX := rfl

/-- The non-climb operator `L = 1 + σ`. -/
noncomputable def L (δ : (ZMod 3)[X]) : (ZMod 3)[X] := δ + divX δ

/-- `g_δ(n) = [y⁰] Lⁿ δ`. -/
noncomputable def g (δ : (ZMod 3)[X]) (n : ℕ) : ZMod 3 := (L^[n] δ).coeff 0

theorem three_eq_zero_end : (3 : Module.End (ZMod 3) (ZMod 3)[X]) = 0 := by
  refine LinearMap.ext fun p => ?_
  rw [Module.End.ofNat_apply, LinearMap.zero_apply, nsmul_eq_mul, Nat.cast_ofNat,
    three_eq_zero_poly, zero_mul]

/-- Frobenius in time: `(1 + σ)^{3^J} = 1 + σ^{3^J}`. -/
theorem one_add_sigma_pow_three_pow (J : ℕ) : (1 + sigma) ^ 3 ^ J = 1 + sigma ^ 3 ^ J :=
  one_add_pow_three_pow three_eq_zero_end sigma J

theorem coe_one_add_sigma : ⇑(1 + sigma) = L := rfl

theorem L_iterate (n : ℕ) (δ : (ZMod 3)[X]) : L^[n] δ = ((1 + sigma) ^ n) δ := by
  rw [pow_apply_eq_iterate, coe_one_add_sigma]

theorem coeff_divX_iterate (k : ℕ) :
    ∀ (δ : (ZMod 3)[X]) (n : ℕ), (divX^[k] δ).coeff n = δ.coeff (n + k) := by
  induction k with
  | zero => intro δ n; rfl
  | succ k ih =>
      intro δ n
      change (divX^[k] (divX δ)).coeff n = δ.coeff (n + (k + 1))
      rw [ih, coeff_divX, Nat.add_assoc]

theorem divX_iterate_eq_zero {δ : (ZMod 3)[X]} {k : ℕ} (h : δ.natDegree < k) :
    divX^[k] δ = 0 := by
  ext n
  rw [coeff_divX_iterate, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem L_iterate_three_pow (J : ℕ) (δ : (ZMod 3)[X]) : L^[3 ^ J] δ = δ + divX^[3 ^ J] δ := by
  rw [L_iterate, one_add_sigma_pow_three_pow, LinearMap.add_apply, one_apply_eq_self,
    pow_apply_eq_iterate, coe_sigma]

/-- `L^{3^J} δ = δ` when `deg δ < 3^J`. -/
theorem L_iterate_three_pow_of_natDegree_lt (J : ℕ) (δ : (ZMod 3)[X])
    (h : δ.natDegree < 3 ^ J) : L^[3 ^ J] δ = δ := by
  rw [L_iterate_three_pow, divX_iterate_eq_zero h, add_zero]

/-- `g_δ` is `3^J`-periodic when `deg δ < 3^J`. -/
theorem g_periodic (J : ℕ) (δ : (ZMod 3)[X]) (h : δ.natDegree < 3 ^ J) (n : ℕ) :
    g δ (n + 3 ^ J) = g δ n := by
  unfold g
  rw [Function.iterate_add_apply, L_iterate_three_pow_of_natDegree_lt J δ h]

/-- Lemma A applied to `g_δ`: if `g_δ(0) = 2`, then `n ↦ ∑_{i=1}^{n+1} (g_δ(i) − 1)` takes the
value `2`. -/
theorem exists_climb_eq_two_of_g (δ : (ZMod 3)[X]) (h0 : g δ 0 = 2) :
    ∃ n, ∑ i ∈ Finset.Icc 1 (n + 1), (g δ i - 1) = 2 :=
  exists_climb_eq_two (g δ) (3 ^ δ.natDegree) (Nat.one_le_pow _ _ (by norm_num))
    (g_periodic δ.natDegree δ (Nat.lt_pow_self (by norm_num))) h0


end Collatz.F3Twin
