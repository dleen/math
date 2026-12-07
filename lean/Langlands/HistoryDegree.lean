import Langlands.History
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.Finite.Basic

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.HistoryDegree

open Langlands.History

/-- An element algebraic over the finite constant field has Laurent order zero. -/
theorem integral_constant_order {K : Type*} [Field K] [Fintype K]
    (x : LaurentSeries K) (hx : IsIntegral K x) : x.order = 0 := by
  classical
  let E := IntermediateField.adjoin K {x}
  have hmem : x ∈ E := IntermediateField.subset_adjoin K _ (Set.mem_singleton x)
  let y : E := ⟨x, hmem⟩
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx
  let : Module.Free K E := Module.Free.of_divisionRing K E
  let : Finite E := Finite.of_injective (Module.finBasis K E).repr
    (Module.finBasis K E).repr.injective
  let : Fintype E := Fintype.ofFinite E
  have hpow : x ^ Fintype.card E = x := by
    exact congrArg (fun a : E => (a : LaurentSeries K)) (FiniteField.pow_card y)
  have hord := congrArg HahnSeries.order hpow
  rw [HahnSeries.order_pow] at hord
  have hc : 1 < Fintype.card E := Fintype.one_lt_card
  simp only [nsmul_eq_mul] at hord
  have hc' : (1 : ℤ) < Fintype.card E := by exact_mod_cast hc
  nlinarith

/-- No new algebraic constants occur in the Laurent series field. -/
theorem integral_constant_eq {K : Type*} [Field K] [Fintype K]
    (x : LaurentSeries K) (hx : IsIntegral K x) :
    x = algebraMap K (LaurentSeries K) (x.coeff 0) := by
  let y : LaurentSeries K := x - algebraMap K (LaurentSeries K) (x.coeff 0)
  have hy : IsIntegral K y := hx.sub (isIntegral_algebraMap)
  have hord : y.order = 0 := integral_constant_order y hy
  have hc : y.coeff 0 = 0 := by
    simp [y, LaurentSeries.algebraMap_apply]
  have hz : y = 0 := HahnSeries.coeff_order_eq_zero.mp (hord ▸ hc)
  exact sub_eq_zero.mp hz

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := F₂)) 2

/-- Translating a cycle minimal polynomial by its Laurent root leaves only
finite-field coefficients. This uses monic divisibility, not a Galois model. -/
theorem minpoly_taylor_coeff_constant (x : Laurent) (hx : IsIntegral Base x)
    (d : ℕ) (hd : 0 < d) (a : Base)
    (heq : x ^ (2 ^ d) + x = algebraMap Base Laurent a) (k : ℕ) :
    ∃ c : F₂, (Polynomial.taylor x ((minpoly Base x).map
      (algebraMap Base Laurent))).coeff k = algebraMap F₂ Laurent c := by
  let P : Base[X] := Polynomial.X ^ (2 ^ d) + Polynomial.X - Polynomial.C a
  have hroot : Polynomial.aeval x P = 0 := by
    simpa [P] using sub_eq_zero.mpr heq
  have hdvd : minpoly Base x ∣ P := minpoly.dvd Base x hroot
  have hmap := map_dvd (Polynomial.mapRingHom (algebraMap Base Laurent)) hdvd
  have ht := map_dvd (Polynomial.taylorAlgHom x).toRingHom hmap
  have htranslate : Polynomial.taylor x (P.map (algebraMap Base Laurent)) =
      (Polynomial.X ^ (2 ^ d) + Polynomial.X : Laurent[X]) := by
    simp only [P, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_sub, map_add, Polynomial.taylor_pow,
      Polynomial.taylor_X, Polynomial.taylor_C]
    rw [add_pow_char_pow, ← Polynomial.C_pow]
    have hc : Polynomial.C (x ^ (2 ^ d)) + Polynomial.C x =
        Polynomial.C (algebraMap Base Laurent a) := by rw [← map_add, heq]
    linear_combination hc
  change Polynomial.taylor x ((minpoly Base x).map (algebraMap Base Laurent)) ∣
    Polynomial.taylor x (P.map (algebraMap Base Laurent)) at ht
  rw [htranslate] at ht
  let Q : F₂[X] := Polynomial.X ^ (2 ^ d) + Polynomial.X
  have hq : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
  have hmon : Q.Monic := by
    apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_X]
    exact_mod_cast hq
  have hmonm : (Polynomial.taylor x ((minpoly Base x).map
      (algebraMap Base Laurent))).Monic := by
    exact ((minpoly.monic hx).map _).comp_X_add_C x
  have hint : IsIntegral F₂ ((Polynomial.taylor x ((minpoly Base x).map
      (algebraMap Base Laurent))).coeff k) :=
    Polynomial.isIntegral_coeff_of_dvd Q _ hmon hmonm (by simpa [Q] using ht) k
  exact ⟨_, integral_constant_eq _ hint⟩

/-- Every positive Hasse derivative of a cycle minimal polynomial is constant. -/
theorem minpoly_hasseDeriv_eq_C_constant (x : Laurent) (hx : IsIntegral Base x)
    (d : ℕ) (hd : 0 < d) (a : Base)
    (heq : x ^ (2 ^ d) + x = algebraMap Base Laurent a) :
    ∀ k : ℕ, 0 < k → ∃ c : F₂,
      Polynomial.hasseDeriv k (minpoly Base x) =
        Polynomial.C (algebraMap F₂ Base c) := by
  intro k hk
  obtain ⟨c, hc⟩ := minpoly_taylor_coeff_constant x hx d hd a heq k
  let cB : Base := algebraMap F₂ Base c
  have hscalar : algebraMap Base Laurent cB = algebraMap F₂ Laurent c := by
    have hm : (algebraMap Base Laurent).comp (algebraMap F₂ Base) =
        algebraMap F₂ Laurent := Subsingleton.elim _ _
    exact congrArg (fun f : F₂ →+* Laurent => f c) hm
  have hmap : (Polynomial.hasseDeriv k (minpoly Base x)).map
      (algebraMap Base Laurent) = Polynomial.hasseDeriv k
        ((minpoly Base x).map (algebraMap Base Laurent)) := by
    ext i
    simp [Polynomial.hasseDeriv_coeff]
  have heval : Polynomial.aeval x (Polynomial.hasseDeriv k (minpoly Base x)) =
      algebraMap Base Laurent cB := by
    rw [← Polynomial.eval_map_algebraMap, hmap, ← Polynomial.taylor_coeff, hc, hscalar]
  let R : Base[X] := Polynomial.hasseDeriv k (minpoly Base x) - Polynomial.C cB
  have hR : Polynomial.aeval x R = 0 := by
    simpa [R] using sub_eq_zero.mpr heval
  have hz : R = 0 := by
    by_contra hne
    have hmin := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero Base x hne hR)
    have hdeg := Polynomial.natDegree_sub_le (Polynomial.hasseDeriv k (minpoly Base x))
      (Polynomial.C cB)
    have hder := Polynomial.natDegree_hasseDeriv_le (minpoly Base x) k
    have hpos := minpoly.natDegree_pos hx
    simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)] at hdeg
    change (minpoly Base x).natDegree ≤ R.natDegree at hmin
    change R.natDegree ≤ _ at hdeg
    omega
  exact ⟨c, sub_eq_zero.mp hz⟩

/-- The base-field formulation used by the additive-support theorem. -/
theorem minpoly_hasseDeriv_eq_C (x : Laurent) (hx : IsIntegral Base x)
    (d : ℕ) (hd : 0 < d) (a : Base)
    (heq : x ^ (2 ^ d) + x = algebraMap Base Laurent a) :
    ∀ k : ℕ, 0 < k → ∃ c : Base,
      Polynomial.hasseDeriv k (minpoly Base x) = Polynomial.C c := by
  intro k hk
  obtain ⟨c, hc⟩ := minpoly_hasseDeriv_eq_C_constant x hx d hd a heq k hk
  exact ⟨algebraMap F₂ Base c, hc⟩

/-- Every positive-degree coefficient of a cycle minimal polynomial lies in F₂. -/
theorem minpoly_coeff_constant (x : Laurent) (hx : IsIntegral Base x)
    (d : ℕ) (hd : 0 < d) (a : Base)
    (heq : x ^ (2 ^ d) + x = algebraMap Base Laurent a)
    (k : ℕ) (hk : 0 < k) :
    ∃ c : F₂, (minpoly Base x).coeff k = algebraMap F₂ Base c := by
  obtain ⟨c, hc⟩ := minpoly_hasseDeriv_eq_C_constant x hx d hd a heq k hk
  refine ⟨c, ?_⟩
  have h := congrArg (fun P : Base[X] => P.coeff 0) hc
  simpa [Polynomial.hasseDeriv_coeff] using h

end Langlands.HistoryDegree
