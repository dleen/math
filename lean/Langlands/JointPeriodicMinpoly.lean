import Langlands.HistoryDegree
import Langlands.AdditiveSupport

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.JointPeriodicMinpoly
open Langlands.History

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

variable {K : Type*} [Field K] [Algebra K Laurent] [Algebra F₂ K]

omit [Algebra F₂ K] in
/-- Translating a cycle minimal polynomial by its Laurent root leaves only
finite-field coefficients. This uses monic divisibility, not a Galois model. -/
theorem minpoly_taylor_coeff_constant (x : Laurent) (hx : IsIntegral K x)
    (d : ℕ) (hd : 0 < d) (a : K)
    (heq : x ^ (2 ^ d) + x = algebraMap K Laurent a) (k : ℕ) :
    ∃ c : F₂, (Polynomial.taylor x ((minpoly K x).map
      (algebraMap K Laurent))).coeff k = algebraMap F₂ Laurent c := by
  let P : K[X] := Polynomial.X ^ (2 ^ d) + Polynomial.X - Polynomial.C a
  have hroot : Polynomial.aeval x P = 0 := by
    simpa [P] using sub_eq_zero.mpr heq
  have hdvd : minpoly K x ∣ P := minpoly.dvd K x hroot
  have hmap := map_dvd (Polynomial.mapRingHom (algebraMap K Laurent)) hdvd
  have ht := map_dvd (Polynomial.taylorAlgHom x).toRingHom hmap
  have htranslate : Polynomial.taylor x (P.map (algebraMap K Laurent)) =
      (Polynomial.X ^ (2 ^ d) + Polynomial.X : Laurent[X]) := by
    simp only [P, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_sub, map_add, Polynomial.taylor_pow,
      Polynomial.taylor_X, Polynomial.taylor_C]
    rw [add_pow_char_pow, ← Polynomial.C_pow]
    have hc : Polynomial.C (x ^ (2 ^ d)) + Polynomial.C x =
        Polynomial.C (algebraMap K Laurent a) := by rw [← map_add, heq]
    linear_combination hc
  change Polynomial.taylor x ((minpoly K x).map (algebraMap K Laurent)) ∣
    Polynomial.taylor x (P.map (algebraMap K Laurent)) at ht
  rw [htranslate] at ht
  let Q : F₂[X] := Polynomial.X ^ (2 ^ d) + Polynomial.X
  have hq : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
  have hmon : Q.Monic := by
    apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_X]
    exact_mod_cast hq
  have hmonm : (Polynomial.taylor x ((minpoly K x).map
      (algebraMap K Laurent))).Monic := by
    exact ((minpoly.monic hx).map _).comp_X_add_C x
  have hint : IsIntegral F₂ ((Polynomial.taylor x ((minpoly K x).map
      (algebraMap K Laurent))).coeff k) :=
    Polynomial.isIntegral_coeff_of_dvd Q _ hmon hmonm (by simpa [Q] using ht) k
  exact ⟨_, HistoryDegree.integral_constant_eq _ hint⟩

/-- Every positive Hasse derivative of a cycle minimal polynomial is constant. -/
theorem minpoly_hasseDeriv_eq_C_constant (x : Laurent) (hx : IsIntegral K x)
    (d : ℕ) (hd : 0 < d) (a : K)
    (heq : x ^ (2 ^ d) + x = algebraMap K Laurent a) :
    ∀ k : ℕ, 0 < k → ∃ c : F₂,
      Polynomial.hasseDeriv k (minpoly K x) =
        Polynomial.C (algebraMap F₂ K c) := by
  intro k hk
  obtain ⟨c, hc⟩ := minpoly_taylor_coeff_constant x hx d hd a heq k
  let cB : K := algebraMap F₂ K c
  have hscalar : algebraMap K Laurent cB = algebraMap F₂ Laurent c := by
    have hm : (algebraMap K Laurent).comp (algebraMap F₂ K) =
        algebraMap F₂ Laurent := Subsingleton.elim _ _
    exact congrArg (fun f : F₂ →+* Laurent => f c) hm
  have hmap : (Polynomial.hasseDeriv k (minpoly K x)).map
      (algebraMap K Laurent) = Polynomial.hasseDeriv k
        ((minpoly K x).map (algebraMap K Laurent)) := by
    ext i
    simp [Polynomial.hasseDeriv_coeff]
  have heval : Polynomial.aeval x (Polynomial.hasseDeriv k (minpoly K x)) =
      algebraMap K Laurent cB := by
    rw [← Polynomial.eval_map_algebraMap, hmap, ← Polynomial.taylor_coeff, hc, hscalar]
  let R : K[X] := Polynomial.hasseDeriv k (minpoly K x) - Polynomial.C cB
  have hR : Polynomial.aeval x R = 0 := by
    simpa [R] using sub_eq_zero.mpr heval
  have hz : R = 0 := by
    by_contra hne
    have hmin := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K x hne hR)
    have hdeg := Polynomial.natDegree_sub_le (Polynomial.hasseDeriv k (minpoly K x))
      (Polynomial.C cB)
    have hder := Polynomial.natDegree_hasseDeriv_le (minpoly K x) k
    have hpos := minpoly.natDegree_pos hx
    simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)] at hdeg
    change (minpoly K x).natDegree ≤ R.natDegree at hmin
    change R.natDegree ≤ _ at hdeg
    omega
  exact ⟨c, sub_eq_zero.mp hz⟩

/-- The base-field formulation used by the additive-support theorem. -/
theorem minpoly_hasseDeriv_eq_C (x : Laurent) (hx : IsIntegral K x)
    (d : ℕ) (hd : 0 < d) (a : K)
    (heq : x ^ (2 ^ d) + x = algebraMap K Laurent a) :
    ∀ k : ℕ, 0 < k → ∃ c : K,
      Polynomial.hasseDeriv k (minpoly K x) = Polynomial.C c := by
  intro k hk
  obtain ⟨c, hc⟩ := minpoly_hasseDeriv_eq_C_constant x hx d hd a heq k hk
  exact ⟨algebraMap F₂ K c, hc⟩

/-- Every positive-degree coefficient of a cycle minimal polynomial lies in F₂. -/
theorem minpoly_coeff_constant (x : Laurent) (hx : IsIntegral K x)
    (d : ℕ) (hd : 0 < d) (a : K)
    (heq : x ^ (2 ^ d) + x = algebraMap K Laurent a)
    (k : ℕ) (hk : 0 < k) :
    ∃ c : F₂, (minpoly K x).coeff k = algebraMap F₂ K c := by
  obtain ⟨c, hc⟩ := minpoly_hasseDeriv_eq_C_constant x hx d hd a heq k hk
  refine ⟨c, ?_⟩
  have h := congrArg (fun P : K[X] => P.coeff 0) hc
  simpa [Polynomial.hasseDeriv_coeff] using h


end Langlands.JointPeriodicMinpoly
