import Langlands.HistoryASCoordinates
import Langlands.AdditiveSupport
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

open scoped Polynomial

namespace Langlands.JointPeriodicCoordinates

/-- Iterating a fixed Frobenius power needs no perfection assumption. -/
theorem pow_two_mul_fixed {R : Type*} [Monoid R] {x : R} {d : ℕ}
    (hx : x ^ (2 ^ d) = x) (r : ℕ) : x ^ (2 ^ (d * r)) = x := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

/-- A polynomial of degree below `q`, fixed by a positive Frobenius power modulo `T^q-T`, has
coefficients fixed by a common iterate of both Frobenius powers. -/
theorem coeff_frobenius_fixed_of_frobenius_dvd {R : Type*} [Field R] [CharP R 2]
    (d r : ℕ) (hd : 0 < d) (D : R[X]) (hdeg : D.natDegree < 2 ^ d)
    (hdiv : (Polynomial.X ^ (2 ^ d) - Polynomial.X : R[X]) ∣ D ^ (2 ^ r) - D)
    (i : ℕ) : D.coeff i ^ (2 ^ (d * r)) = D.coeff i := by
  let H : R[X] := Polynomial.X ^ (2 ^ d) - Polynomial.X
  let t : AdjoinRoot H := AdjoinRoot.root H
  let u : AdjoinRoot H := AdjoinRoot.mk H D
  have ht : t ^ (2 ^ d) = t := by
    have h := AdjoinRoot.mk_self (f := H)
    simpa only [H, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] using h
  have hu : u ^ (2 ^ r) = u := by
    have h := (AdjoinRoot.mk_eq_zero (f := H)).2 hdiv
    simpa only [map_sub, map_pow, sub_eq_zero] using h
  have htpow : t ^ (2 ^ (d * r)) = t := pow_two_mul_fixed ht r
  have hupow : u ^ (2 ^ (d * r)) = u := by
    simpa only [Nat.mul_comm r d] using pow_two_mul_fixed hu d
  have hmk : AdjoinRoot.mk H (D.map (iterateFrobenius R 2 (d * r))) = AdjoinRoot.mk H D := by
    calc
      AdjoinRoot.mk H (D.map (iterateFrobenius R 2 (d * r))) =
          AdjoinRoot.mk H (D ^ (2 ^ (d * r))) := by
        rw [← Polynomial.map_iterateFrobenius_expand 2 D (d * r), Polynomial.map_expand,
          ← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq,
          Polynomial.expand_eq_comp_X_pow, Polynomial.aeval_comp]
        simpa only [map_pow, Polynomial.aeval_X] using
          congrArg (fun z : AdjoinRoot H => Polynomial.aeval z
            (D.map (iterateFrobenius R 2 (d * r)))) htpow.symm
      _ = AdjoinRoot.mk H D := by
        rw [map_pow]
        exact hupow
  have hz : D.map (iterateFrobenius R 2 (d * r)) - D = 0 := by
    by_contra hne
    have hq : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
    have hmon : H.Monic := by
      apply Polynomial.monic_X_pow_sub
      rw [Polynomial.degree_X]
      exact_mod_cast hq
    have hHdeg : H.natDegree = 2 ^ d :=
      Polynomial.natDegree_X_pow_sub_X hq
    have hlt : (D.map (iterateFrobenius R 2 (d * r)) - D).natDegree < H.natDegree := by
      rw [hHdeg]
      apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      exact max_lt (Polynomial.natDegree_map_le.trans_lt hdeg) hdeg
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hmon hne hlt
      (by rw [map_sub, hmk, sub_self])
  have h := congrArg (fun P : R[X] => P.coeff i) (sub_eq_zero.mp hz)
  simpa [iterateFrobenius_def] using h

open Langlands.History
open scoped LaurentSeries RatFunc

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := F₂)) 2

/-- For a reduced coordinate with rational positive-Frobenius image, every
positive coefficient after translating by the history root is a constant. -/
theorem translated_coordinate_coeff_constant (x : Laurent)
    (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (a : Base)
    (hmin : minpoly Base x = Polynomial.X ^ (2 ^ d) + Polynomial.X + Polynomial.C a)
    (g : Base[X]) (hdeg : g.natDegree < 2 ^ d) (b : Base)
    (heq : Polynomial.aeval x g ^ (2 ^ r) + Polynomial.aeval x g = algebraMap Base Laurent b)
    (k : ℕ) (hk : 0 < k) :
    ∃ c : F₂, (Polynomial.taylor x (g.map (algebraMap Base Laurent))).coeff k =
      algebraMap F₂ Laurent c := by
  let y : Laurent := Polynomial.aeval x g
  let G : Laurent[X] := Polynomial.taylor x (g.map (algebraMap Base Laurent))
  let D : Laurent[X] := G - Polynomial.C y
  let S : Base[X] := g ^ (2 ^ r) + g - Polynomial.C b
  let H : Laurent[X] := Polynomial.X ^ (2 ^ d) - Polynomial.X
  have hxroot : x ^ (2 ^ d) + x + algebraMap Base Laurent a = 0 := by
    have hm := minpoly.aeval Base x
    rw [hmin] at hm
    simpa using hm
  have hroot : Polynomial.aeval x S = 0 := by
    simpa [S] using sub_eq_zero.mpr heq
  have hdvd : minpoly Base x ∣ S := minpoly.dvd Base x hroot
  have ht := map_dvd (Polynomial.taylorAlgHom x).toRingHom
    (map_dvd (Polynomial.mapRingHom (algebraMap Base Laurent)) hdvd)
  have hmtranslate : Polynomial.taylor x ((minpoly Base x).map
      (algebraMap Base Laurent)) = H := by
    simp only [hmin, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, map_add, Polynomial.taylor_pow, Polynomial.taylor_X,
      Polynomial.taylor_C]
    rw [add_pow_char_pow, ← Polynomial.C_pow]
    calc
      _ = (Polynomial.X ^ (2 ^ d) + Polynomial.X) +
          Polynomial.C (x ^ (2 ^ d) + x + algebraMap Base Laurent a) := by
        simp only [map_add]
        ring
      _ = H := by rw [hxroot, map_zero, add_zero]; exact (CharTwo.sub_eq_add _ _).symm
  have hStranslate : Polynomial.taylor x (S.map (algebraMap Base Laurent)) = D ^ (2 ^ r) - D := by
    simp only [S, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, map_sub, map_add, Polynomial.taylor_pow, Polynomial.taylor_C]
    change G ^ (2 ^ r) + G - Polynomial.C (algebraMap Base Laurent b) = D ^ (2 ^ r) - D
    have hy : y ^ (2 ^ r) + y = algebraMap Base Laurent b := heq
    rw [← hy]
    simp only [D, CharTwo.sub_eq_add, add_pow_char_pow, ← Polynomial.C_pow, map_add]
    ring
  change Polynomial.taylor x ((minpoly Base x).map (algebraMap Base Laurent)) ∣
    Polynomial.taylor x (S.map (algebraMap Base Laurent)) at ht
  rw [hmtranslate, hStranslate] at ht
  have hDdeg : D.natDegree < 2 ^ d := by
    apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
    rw [Polynomial.natDegree_taylor]
    exact Polynomial.natDegree_map_le.trans_lt hdeg
  have hfix := coeff_frobenius_fixed_of_frobenius_dvd d r hd D hDdeg ht k
  obtain ⟨c, hc⟩ := HistoryASCoordinates.frobenius_fixed_constant (D.coeff k) (d*r) (Nat.mul_pos hd hr) hfix
  refine ⟨c, ?_⟩
  simpa only [D, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero hk.ne', sub_zero]
    using hc

/-- Reduced coordinates with positive-Frobenius image in the base have constant
positive Hasse derivatives. The constants already lie in F₂. -/
theorem coordinate_hasseDeriv_eq_C_constant (x : Laurent)
    (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (a : Base)
    (hmin : minpoly Base x = Polynomial.X ^ (2 ^ d) + Polynomial.X + Polynomial.C a)
    (g : Base[X]) (hdeg : g.natDegree < 2 ^ d) (b : Base)
    (heq : Polynomial.aeval x g ^ (2 ^ r) + Polynomial.aeval x g = algebraMap Base Laurent b) :
    ∀ k : ℕ, 0 < k → ∃ c : F₂,
      Polynomial.hasseDeriv k g = Polynomial.C (algebraMap F₂ Base c) := by
  intro k hk
  obtain ⟨c, hc⟩ := translated_coordinate_coeff_constant x d r hd hr a hmin g hdeg b heq k hk
  let cB : Base := algebraMap F₂ Base c
  have hscalar : algebraMap Base Laurent cB = algebraMap F₂ Laurent c := by
    have hm : (algebraMap Base Laurent).comp (algebraMap F₂ Base) =
        algebraMap F₂ Laurent := Subsingleton.elim _ _
    exact congrArg (fun f : F₂ →+* Laurent => f c) hm
  have hmap : (Polynomial.hasseDeriv k g).map (algebraMap Base Laurent) =
      Polynomial.hasseDeriv k (g.map (algebraMap Base Laurent)) := by
    ext i
    simp [Polynomial.hasseDeriv_coeff]
  have heval : Polynomial.aeval x (Polynomial.hasseDeriv k g) =
      algebraMap Base Laurent cB := by
    rw [← Polynomial.eval_map_algebraMap, hmap, ← Polynomial.taylor_coeff, hc, hscalar]
  let R : Base[X] := Polynomial.hasseDeriv k g - Polynomial.C cB
  have hR : Polynomial.aeval x R = 0 := by
    simpa [R] using sub_eq_zero.mpr heval
  have hz : R = 0 := by
    by_contra hne
    have hminle := Polynomial.natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero Base x hne hR)
    have hder := Polynomial.natDegree_hasseDeriv_le g k
    have hRdeg : R.natDegree < 2 ^ d := by
      apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
      omega
    have hq : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
    have hmindeg : (minpoly Base x).natDegree = 2 ^ d := by
      rw [hmin, Polynomial.natDegree_add_C]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (R := Base) (2 ^ d)
      · simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact hq
    rw [hmindeg] at hminle
    omega
  exact ⟨c, sub_eq_zero.mp hz⟩

/-- The base-field form consumed by additive-support recognition. -/
theorem coordinate_hasseDeriv_eq_C (x : Laurent)
    (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (a : Base)
    (hmin : minpoly Base x = Polynomial.X ^ (2 ^ d) + Polynomial.X + Polynomial.C a)
    (g : Base[X]) (hdeg : g.natDegree < 2 ^ d) (b : Base)
    (heq : Polynomial.aeval x g ^ (2 ^ r) + Polynomial.aeval x g = algebraMap Base Laurent b) :
    ∀ k : ℕ, 0 < k → ∃ c : Base, Polynomial.hasseDeriv k g = Polynomial.C c := by
  intro k hk
  obtain ⟨c, hc⟩ := coordinate_hasseDeriv_eq_C_constant x d r hd hr a hmin g hdeg b heq k hk
  exact ⟨algebraMap F₂ Base c, hc⟩

/-- Every positive coefficient of such a reduced coordinate lies in F₂. -/
theorem coordinate_coeff_constant (x : Laurent)
    (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (a : Base)
    (hmin : minpoly Base x = Polynomial.X ^ (2 ^ d) + Polynomial.X + Polynomial.C a)
    (g : Base[X]) (hdeg : g.natDegree < 2 ^ d) (b : Base)
    (heq : Polynomial.aeval x g ^ (2 ^ r) + Polynomial.aeval x g = algebraMap Base Laurent b)
    (k : ℕ) (hk : 0 < k) : ∃ c : F₂, g.coeff k = algebraMap F₂ Base c := by
  obtain ⟨c, hc⟩ := coordinate_hasseDeriv_eq_C_constant x d r hd hr a hmin g hdeg b heq k hk
  refine ⟨c, ?_⟩
  have h := congrArg (fun P : Base[X] => P.coeff 0) hc
  simpa [Polynomial.hasseDeriv_coeff] using h

end Langlands.JointPeriodicCoordinates
