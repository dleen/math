import DleenMath.LatticeSkewness.CompositeGauss

/-!
# Algebra of the two local roots

The unit proof uses an explicit exponent and geometric-sum divisibility,
and is valid over arbitrary commutative rings.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

variable {S : Type*} [CommRing S]

def fourClassTransform (U V G Z : S) (s : ℕ) : S :=
  G + Z + V * U ^ s * (G + Z) + V ^ 2 * (G - Z) + V ^ 3 * U ^ s * (-G + Z)

theorem fourClassTransform_even {U V G Z : S} {s : ℕ} (hV : V ^ 2 = 1) :
    fourClassTransform U V G Z s = 2 * (G + V * U ^ s * Z) := by
  have hV₃ : V ^ 3 = V := by rw [pow_succ, hV, one_mul]
  rw [fourClassTransform, hV, hV₃]
  ring

theorem fourClassTransform_odd {U V G Z : S} {s : ℕ} (hV : V ^ 2 = -1) :
    fourClassTransform U V G Z s = 2 * (Z + V * U ^ s * G) := by
  have hV₃ : V ^ 3 = -V := by rw [pow_succ, hV, neg_one_mul]
  rw [fourClassTransform, hV, hV₃]
  ring

/-- Invertibility of the difference from one, using only the two periods,
the vanishing geometric sum and invertibility of the integer period. -/
theorem isUnit_mul_sub_one_of_geometricSum {m s : ℕ} (hs : 2 * s = m + 1)
    (U V : S) (hU : U ^ m = 1) (hV : V ^ 4 = 1)
    (hgeom : geometricSum m U = 0) (hm : IsUnit (m : S)) : IsUnit (U * V - 1) := by
  have hexp : 4 * s ^ 2 = m * (m + 2) + 1 := by nlinarith
  have hpU : U ^ (4 * s ^ 2) = U := by
    rw [hexp, pow_add, pow_mul, hU, one_pow, pow_one, one_mul]
  have hpV : V ^ (4 * s ^ 2) = 1 := by rw [pow_mul, hV, one_pow]
  have hp : (U * V) ^ (4 * s ^ 2) = U := by rw [mul_pow, hpU, hpV, mul_one]
  have hdU : U * V - 1 ∣ U - 1 := by
    refine ⟨geometricSum (4 * s ^ 2) (U * V), ?_⟩
    rw [mul_comm, geometricSum, geom_sum_mul, hp]
  have hdiff : U - 1 ∣ geometricSum m U - (m : S) := by
    have h := Polynomial.sub_dvd_eval_sub U 1 (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial S) ^ i)
    simpa [geometricSum] using h
  have hdm : U * V - 1 ∣ -(m : S) := by simpa [hgeom] using hdU.trans hdiff
  exact isUnit_of_dvd_unit (dvd_neg.mp hdm) hm

private theorem fourth_pow_eq_one {V : S} (hV : V ^ 2 = 1 ∨ V ^ 2 = -1) : V ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  rcases hV with hV | hV <;> rw [hV] <;> ring

private theorem product_period {m : ℕ} (U V : S) (hU : U ^ m = 1) (hV : V ^ 4 = 1) :
    (U * V) ^ (4 * m) = 1 := by
  have hpU : U ^ (4 * m) = 1 := by rw [Nat.mul_comm 4 m, pow_mul, hU, one_pow]
  have hpV : V ^ (4 * m) = 1 := by rw [pow_mul, hV, one_pow]
  rw [mul_pow, hpU, hpV, one_mul]

/-- The first defining ring: `U=r` and `V=-y G U^(-s)`. -/
theorem local_root_even {m s : ℕ} (hs : 2 * s = m + 1)
    (U : Sˣ) (G y : S) (hU : (U : S) ^ m = 1)
    (hG : G ^ 2 = (U : S)) (hy : y ^ 2 = 1)
    (hgeom : geometricSum m (U : S) = 0) (hm : IsUnit (m : S)) :
    ∃ V : S, V ^ 2 = 1 ∧ fourClassTransform (U : S) V G y s = 0 ∧
      ((U : S) * V) ^ (4 * m) = 1 ∧ IsUnit ((U : S) * V - 1) := by
  let V := -y * G * (↑U⁻¹ : S) ^ s
  have hUm : U ^ m = 1 := Units.ext hU
  have hUi : (↑U⁻¹ : S) ^ m = 1 := by
    exact congrArg (fun u : Sˣ => (u : S)) (show (U⁻¹) ^ m = 1 by rw [inv_pow, hUm, inv_one])
  have hV : V ^ 2 = 1 := by
    calc
      _ = (-y) ^ 2 * G ^ 2 * ((↑U⁻¹ : S) ^ s) ^ 2 := by dsimp [V]; ring
      _ = (U : S) * (↑U⁻¹ : S) ^ (2 * s) := by
        rw [neg_sq, hy, hG, ← pow_mul, Nat.mul_comm s 2, one_mul]
      _ = 1 := by rw [hs, pow_succ, hUi, one_mul]; simp
  have hcancel : (↑U⁻¹ : S) ^ s * (U : S) ^ s = 1 := by rw [← mul_pow]; simp
  have hz : G + V * (U : S) ^ s * y = 0 := by
    calc
      _ = G - y ^ 2 * G * ((↑U⁻¹ : S) ^ s * (U : S) ^ s) := by dsimp [V]; ring
      _ = 0 := by rw [hy, hcancel]; ring
  have hV₄ := fourth_pow_eq_one (Or.inl hV)
  refine ⟨V, hV, ?_, product_period _ _ hU hV₄,
    isUnit_mul_sub_one_of_geometricSum hs _ _ hU hV₄ hgeom hm⟩
  rw [fourClassTransform_even hV, hz, mul_zero]

/-- The second defining ring: `r U=-1` and `V=y G U^s`. -/
theorem local_root_odd {m s : ℕ} (hs : 2 * s = m + 1)
    (U r G y : S) (hU : U ^ m = 1) (hr : r * U = -1)
    (hG : G ^ 2 = r) (hy : y ^ 2 = 1)
    (hgeom : geometricSum m U = 0) (hm : IsUnit (m : S)) :
    ∃ V : S, V ^ 2 = -1 ∧ fourClassTransform U V G y s = 0 ∧
      (U * V) ^ (4 * m) = 1 ∧ IsUnit (U * V - 1) := by
  let V := y * G * U ^ s
  have hUs : U ^ (2 * s) = U := by rw [hs, pow_succ, hU, one_mul]
  have hV : V ^ 2 = -1 := by
    calc
      _ = y ^ 2 * G ^ 2 * (U ^ s) ^ 2 := by dsimp [V]; ring
      _ = r * U := by rw [hy, hG, ← pow_mul, Nat.mul_comm s 2, hUs, one_mul]
      _ = -1 := hr
  have hz : y + V * U ^ s * G = 0 := by
    calc
      _ = y + y * G ^ 2 * U ^ (2 * s) := by dsimp [V]; rw [two_mul, pow_add]; ring
      _ = 0 := by rw [hG, hUs, mul_assoc, hr]; ring
  have hV₄ := fourth_pow_eq_one (Or.inr hV)
  refine ⟨V, hV, ?_, product_period _ _ hU hV₄,
    isUnit_mul_sub_one_of_geometricSum hs _ _ hU hV₄ hgeom hm⟩
  rw [fourClassTransform_odd hV, hz, mul_zero]

end

end DleenMath.LatticeSkewness
