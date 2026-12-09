import Langlands.EisensteinHecke

/-!
# Split-prime norm shells in the literal Eisenstein lattice

The input is a conjugate pair of nonassociated prime elements of norm `p`.
Their product is the literal rational integer `p`.  No shell-cover or Hecke
recurrence is assumed as a field of this arithmetic input.
-/

noncomputable section
namespace Langlands.EisensteinSplitShell

open EisensteinThetaSeries EisensteinThetaCoefficients EisensteinIntegralBasis EisensteinHecke
open scoped BigOperators

def conjugatePoint (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, -z.2)

theorem conjugatePoint_involutive (z : ℤ × ℤ) : conjugatePoint (conjugatePoint z) = z := by
  rcases z with ⟨a, b⟩
  apply Prod.ext <;> simp [conjugatePoint]

theorem conjugatePoint_mul (u v : ℤ × ℤ) :
    conjugatePoint (coordinateMul u v) = coordinateMul (conjugatePoint u) (conjugatePoint v) := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  apply Prod.ext <;> simp [conjugatePoint, coordinateMul] <;> ring

theorem coordinateMul_comm (u v : ℤ × ℤ) : coordinateMul u v = coordinateMul v u := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  apply Prod.ext <;> simp [coordinateMul] <;> ring

theorem coordinateMul_assoc (u v w : ℤ × ℤ) :
    coordinateMul (coordinateMul u v) w = coordinateMul u (coordinateMul v w) := by
  apply pointEquiv.injective
  change integerPoint (coordinateMul (coordinateMul u v) w) =
    integerPoint (coordinateMul u (coordinateMul v w))
  simp only [integerPoint_mul, mul_assoc]

theorem coordinateMul_conjugate (z : ℤ × ℤ) :
    coordinateMul z (conjugatePoint z) = (binaryNorm z, 0) := by
  rcases z with ⟨a, b⟩
  apply Prod.ext <;> simp [coordinateMul, conjugatePoint, binaryNorm] <;> ring

theorem binaryNorm_conjugate (z : ℤ × ℤ) : binaryNorm (conjugatePoint z) = binaryNorm z := by
  rcases z with ⟨a, b⟩
  simp [binaryNorm, conjugatePoint]
  ring

theorem normIndex_mul (u v : ℤ × ℤ) :
    normIndex (coordinateMul u v) = normIndex u * normIndex v := by
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_mul, normIndex_cast, binaryNorm_mul]

theorem normIndex_conjugate (z : ℤ × ℤ) : normIndex (conjugatePoint z) = normIndex z := by
  apply Int.ofNat_inj.mp
  simp only [normIndex_cast, binaryNorm_conjugate]

theorem integerPoint_mul_conjugate (z : ℤ × ℤ) :
    integerPoint z * integerPoint (conjugatePoint z) = (binaryNorm z : EisensteinInteger) := by
  rw [← integerPoint_mul, coordinateMul_conjugate]
  simp [integerPoint]

theorem point_mul_injective (u : ℤ × ℤ) (hu : integerPoint u ≠ 0) :
    Function.Injective (coordinateMul u) := by
  intro x y h
  apply pointEquiv.injective
  change integerPoint x = integerPoint y
  apply mul_left_cancel₀ hu
  simpa only [integerPoint_mul] using congrArg integerPoint h

theorem point_eq_mul_of_dvd (u z : ℤ × ℤ) (h : integerPoint u ∣ integerPoint z) :
    ∃ v : ℤ × ℤ, z = coordinateMul u v := by
  obtain ⟨v, hv⟩ := h
  refine ⟨coordinates v, ?_⟩
  apply pointEquiv.injective
  change integerPoint z = integerPoint (coordinateMul u (coordinates v))
  rw [integerPoint_mul, integerPoint_coordinates]
  exact hv

/-- This input records only the literal split-prime factorization; the shell
cover, intersection and weighted recurrence are derived below. -/
structure SplitPrimeData (p : ℕ) where
  point : ℤ × ℤ
  rational_prime : Nat.Prime p
  norm_point : binaryNorm point = (p : ℤ)
  point_prime : Prime (integerPoint point)
  conjugate_prime : Prime (integerPoint (conjugatePoint point))
  not_associated : ¬ Associated (integerPoint point) (integerPoint (conjugatePoint point))

namespace SplitPrimeData

variable {p : ℕ} (P : SplitPrimeData p)

theorem normIndex_point : normIndex P.point = p := by
  apply Int.ofNat_inj.mp
  rw [normIndex_cast, P.norm_point]

theorem normIndex_conjugate_point : normIndex (conjugatePoint P.point) = p := by
  rw [normIndex_conjugate, P.normIndex_point]

theorem point_product : integerPoint P.point * integerPoint (conjugatePoint P.point) =
    (p : EisensteinInteger) := by
  rw [integerPoint_mul_conjugate, P.norm_point]
  simp

theorem point_dvd_rational : integerPoint P.point ∣ (p : EisensteinInteger) :=
  ⟨integerPoint (conjugatePoint P.point), P.point_product.symm⟩

theorem point_not_dvd_conjugate : ¬ integerPoint P.point ∣ integerPoint (conjugatePoint P.point) :=
  fun h => P.not_associated ((P.point_prime.dvd_prime_iff_associated P.conjugate_prime).mp h)

/-- A norm divisible by `p` forces one of the two actual prime factors to
divide the represented Eisenstein integer. -/
theorem divides_point_or_conjugate (n : ℕ) (z : ℤ × ℤ) (hz : normIndex z = p * n) :
    integerPoint P.point ∣ integerPoint z ∨
      integerPoint (conjugatePoint P.point) ∣ integerPoint z := by
  have hnorm : integerPoint z * integerPoint (conjugatePoint z) =
      (p : EisensteinInteger) * (n : EisensteinInteger) := by
    rw [integerPoint_mul_conjugate, ← normIndex_cast z, hz]
    push_cast
    rfl
  have hdiv : integerPoint P.point ∣ integerPoint z * integerPoint (conjugatePoint z) := by
    rw [hnorm]
    exact dvd_mul_of_dvd_left P.point_dvd_rational _
  rcases P.point_prime.dvd_or_dvd hdiv with h | h
  · exact Or.inl h
  · obtain ⟨v, hv⟩ := point_eq_mul_of_dvd P.point (conjugatePoint z) h
    have hv' := congrArg conjugatePoint hv
    rw [conjugatePoint_involutive, conjugatePoint_mul] at hv'
    refine Or.inr ⟨integerPoint (conjugatePoint v), ?_⟩
    rw [hv', integerPoint_mul]

include P in
theorem factor_in_shell (n : ℕ) (u z : ℤ × ℤ)
    (hu : normIndex u = p) (hz : z ∈ shell (p * n))
    (hdiv : integerPoint u ∣ integerPoint z) :
    ∃ v ∈ shell n, coordinateMul u v = z := by
  obtain ⟨v, hv⟩ := point_eq_mul_of_dvd u z hdiv
  have hn := mem_shell.mp hz
  rw [hv, normIndex_mul, hu] at hn
  have hvn : normIndex v = n := mul_left_cancel₀ P.rational_prime.ne_zero hn
  exact ⟨v, mem_shell.mpr hvn, hv.symm⟩

theorem mul_mem_shell (n : ℕ) (u v : ℤ × ℤ)
    (hu : normIndex u = p) (hv : v ∈ shell n) : coordinateMul u v ∈ shell (p * n) := by
  apply mem_shell.mpr
  rw [normIndex_mul, hu, mem_shell.mp hv]

theorem shell_union (n : ℕ) :
    shell (p * n) = (shell n).image (coordinateMul P.point) ∪
      (shell n).image (coordinateMul (conjugatePoint P.point)) := by
  classical
  ext z
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hz
    rcases P.divides_point_or_conjugate n z (mem_shell.mp hz) with h | h
    · exact Or.inl (P.factor_in_shell n P.point z P.normIndex_point hz h)
    · exact Or.inr (P.factor_in_shell n (conjugatePoint P.point) z
        P.normIndex_conjugate_point hz h)
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact mul_mem_shell n P.point v P.normIndex_point hv
    · exact mul_mem_shell n (conjugatePoint P.point) v P.normIndex_conjugate_point hv

/-- The two distinct prime factors both divide `z` exactly as needed to make
their product, the rational prime `p`, divide `z`. -/
theorem common_factors_dvd (z : ℤ × ℤ)
    (hπ : integerPoint P.point ∣ integerPoint z)
    (hbar : integerPoint (conjugatePoint P.point) ∣ integerPoint z) :
    (p : EisensteinInteger) ∣ integerPoint z := by
  obtain ⟨v, hv⟩ := hbar
  have hpv : integerPoint P.point ∣ v := by
    have hh : integerPoint P.point ∣ integerPoint (conjugatePoint P.point) * v := by
      rw [← hv]
      exact hπ
    exact (P.point_prime.dvd_or_dvd hh).resolve_left P.point_not_dvd_conjugate
  obtain ⟨u, hu⟩ := hpv
  refine ⟨u, ?_⟩
  calc
    integerPoint z = integerPoint (conjugatePoint P.point) * v := hv
    _ = integerPoint (conjugatePoint P.point) * (integerPoint P.point * u) := by rw [hu]
    _ = (integerPoint P.point * integerPoint (conjugatePoint P.point)) * u := by ring
    _ = (p : EisensteinInteger) * u := by rw [P.point_product]

theorem common_division (n : ℕ) (z : ℤ × ℤ) (hz : z ∈ shell (p * n))
    (hπ : integerPoint P.point ∣ integerPoint z)
    (hbar : integerPoint (conjugatePoint P.point) ∣ integerPoint z) :
    ∃ v : ℤ × ℤ, z = scalePoint p v ∧ p * normIndex v = n := by
  have hdiv : integerPoint ((p : ℤ), 0) ∣ integerPoint z := by
    simpa [integerPoint] using P.common_factors_dvd z hπ hbar
  obtain ⟨v, hv⟩ := point_eq_mul_of_dvd ((p : ℤ), 0) z hdiv
  have hscale : coordinateMul ((p : ℤ), 0) v = scalePoint p v := by
    simp [coordinateMul, scalePoint]
  rw [hscale] at hv
  refine ⟨v, hv, ?_⟩
  have H : binaryNorm z = (p : ℤ) * n := by
    rw [← normIndex_cast, mem_shell.mp hz, Nat.cast_mul]
  rw [hv, norm_scale, ← normIndex_cast] at H
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast P.rational_prime.ne_zero
  have e : (p : ℤ) * (p * normIndex v) = p * n := by linear_combination H
  exact_mod_cast mul_left_cancel₀ hn e

theorem point_mul_conjugate_mul (v : ℤ × ℤ) :
    coordinateMul P.point (coordinateMul (conjugatePoint P.point) v) = scalePoint p v := by
  rw [← coordinateMul_assoc, coordinateMul_conjugate, P.norm_point]
  simp [coordinateMul, scalePoint]

theorem conjugate_mul_point_mul (v : ℤ × ℤ) :
    coordinateMul (conjugatePoint P.point) (coordinateMul P.point v) = scalePoint p v := by
  rw [← coordinateMul_assoc, coordinateMul_comm (conjugatePoint P.point) P.point,
    coordinateMul_conjugate, P.norm_point]
  simp [coordinateMul, scalePoint]

theorem common_shell_division (n : ℕ) (z : ℤ × ℤ)
    (hπ : z ∈ (shell n).image (coordinateMul P.point))
    (hbar : z ∈ (shell n).image (coordinateMul (conjugatePoint P.point))) :
    ∃ v : ℤ × ℤ, z = scalePoint p v ∧ p * normIndex v = n := by
  classical
  obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hπ
  obtain ⟨v, hv, hvz⟩ := Finset.mem_image.mp hbar
  have hz : z ∈ shell (p * n) := by
    rw [P.shell_union]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨u, hu, huz⟩))
  have hπdiv : integerPoint P.point ∣ integerPoint z := by
    rw [← huz, integerPoint_mul]
    exact dvd_mul_right _ _
  have hbardiv : integerPoint (conjugatePoint P.point) ∣ integerPoint z := by
    rw [← hvz, integerPoint_mul]
    exact dvd_mul_right _ _
  exact P.common_division n z hz hπdiv hbardiv

/-- The overlap of the two prime images is precisely the `p`-scaled smaller
shell, including the zero shell. -/
theorem shell_inter (n : ℕ) :
    (shell n).image (coordinateMul P.point) ∩
      (shell n).image (coordinateMul (conjugatePoint P.point)) =
        if p ∣ n then (shell (n / p)).image (scalePoint p) else ∅ := by
  classical
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    ext z
    constructor
    · intro hz
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hz
      obtain ⟨v, hv, hn⟩ := P.common_shell_division n z ha hb
      apply Finset.mem_image.mpr
      refine ⟨v, mem_shell.mpr ?_, hv.symm⟩
      rw [← hn, mul_comm, Nat.mul_div_cancel _ P.rational_prime.pos]
    · intro hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      have hvn : p * normIndex v = n := by
        rw [mem_shell.mp hv, Nat.mul_div_cancel' hd]
      have hbar : coordinateMul (conjugatePoint P.point) v ∈ shell n := by
        apply mem_shell.mpr
        rw [normIndex_mul, P.normIndex_conjugate_point, hvn]
      have hπ : coordinateMul P.point v ∈ shell n := by
        apply mem_shell.mpr
        rw [normIndex_mul, P.normIndex_point, hvn]
      apply Finset.mem_inter.mpr
      exact ⟨Finset.mem_image.mpr ⟨_, hbar, P.point_mul_conjugate_mul v⟩,
        Finset.mem_image.mpr ⟨_, hπ, P.conjugate_mul_point_mul v⟩⟩
  · rw [if_neg hd]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hz
    obtain ⟨v, _, hn⟩ := P.common_shell_division n z ha hb
    exact hd ⟨normIndex v, hn.symm⟩

theorem sum_mul_image (w : ℤ × ℤ → ℂ) (u : ℤ × ℤ) (hu : integerPoint u ≠ 0)
    (hmul : ∀ x y, w (coordinateMul x y) = w x * w y) (n : ℕ) :
    (∑ z ∈ (shell n).image (coordinateMul u), w z) = w u * shellSum w n := by
  classical
  unfold shellSum
  rw [Finset.sum_image (fun _ _ _ _ h => point_mul_injective u hu h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  exact hmul u z

include P in
theorem sum_scale_image (w : ℤ × ℤ → ℂ)
    (hmul : ∀ x y, w (coordinateMul x y) = w x * w y) (n : ℕ) :
    (∑ z ∈ (shell n).image (scalePoint p), w z) = w ((p : ℤ), 0) * shellSum w n := by
  classical
  unfold shellSum
  rw [Finset.sum_image (fun _ _ _ _ h => scale_injective P.rational_prime.ne_zero h),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have h : scalePoint p z = coordinateMul ((p : ℤ), 0) z := by
    simp [scalePoint, coordinateMul]
  rw [h]
  exact hmul _ _

/-- Inclusion-exclusion on the two explicit shell images, for any
multiplicative complex weight. -/
theorem shellSum_split (w : ℤ × ℤ → ℂ)
    (hmul : ∀ x y, w (coordinateMul x y) = w x * w y) (n : ℕ) :
    shellSum w (p * n) +
        (if p ∣ n then w ((p : ℤ), 0) * shellSum w (n / p) else 0) =
      (w P.point + w (conjugatePoint P.point)) * shellSum w n := by
  classical
  let A := (shell n).image (coordinateMul P.point)
  let B := (shell n).image (coordinateMul (conjugatePoint P.point))
  have hA : (∑ z ∈ A, w z) = w P.point * shellSum w n :=
    sum_mul_image w P.point P.point_prime.ne_zero hmul n
  have hB : (∑ z ∈ B, w z) = w (conjugatePoint P.point) * shellSum w n :=
    sum_mul_image w (conjugatePoint P.point) P.conjugate_prime.ne_zero hmul n
  have hU : (∑ z ∈ A ∪ B, w z) = shellSum w (p * n) := by
    change (∑ z ∈ (shell n).image (coordinateMul P.point) ∪
      (shell n).image (coordinateMul (conjugatePoint P.point)), w z) = _
    rw [← P.shell_union]
    rfl
  have hI : (∑ z ∈ A ∩ B, w z) =
      if p ∣ n then w ((p : ℤ), 0) * shellSum w (n / p) else 0 := by
    change (∑ z ∈ (shell n).image (coordinateMul P.point) ∩
      (shell n).image (coordinateMul (conjugatePoint P.point)), w z) = _
    rw [P.shell_inter]
    split_ifs
    · exact P.sum_scale_image w hmul _
    · simp
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  rw [hU, hI, hA, hB] at h
  linear_combination h

theorem weighted_shell_recurrence {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq)
    (hwp : D.liftedWeight ((p : ℤ), 0) = 1) (n : ℕ) :
    shellSum D.liftedWeight (p * n) +
        (if p ∣ n then shellSum D.liftedWeight (n / p) else 0) =
      (D.liftedWeight P.point + D.liftedWeight (conjugatePoint P.point)) *
        shellSum D.liftedWeight n := by
  have h := P.shellSum_split D.liftedWeight (fun x y => D.weight_mul x y) n
  simpa only [hwp, one_mul] using h

/-- The normalized coefficient at the split prime is the sum of the two
literal prime-element weights. -/
theorem split_qcoeff {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq) :
    (UpperHalfPlane.qExpansion 1 D.normalizedTheta).coeff p =
      D.liftedWeight P.point + D.liftedWeight (conjugatePoint P.point) := by
  have hp1 : ¬ p ∣ 1 := by
    intro h
    exact P.rational_prime.ne_one (Nat.dvd_one.mp h)
  have h := P.shellSum_split D.liftedWeight (fun x y => D.weight_mul x y) 1
  simp only [mul_one, if_neg hp1, add_zero] at h
  have hfirst := normalizedTheta_first D
  rw [normalizedTheta_qcoeff] at hfirst
  rw [normalizedTheta_qcoeff D p, h]
  calc
    _ = (D.liftedWeight P.point + D.liftedWeight (conjugatePoint P.point)) *
        ((6 : ℂ)⁻¹ * shellSum D.liftedWeight 1) := by ring
    _ = _ := by rw [hfirst, mul_one]

include P in
/-- The complete split-prime Hecke recurrence for the actual analytic
q-expansion, conditional only on the displayed local weight at `p`. -/
theorem split_qcoeff_recurrence {q : ℚ} {hq : q ≠ 0} (D : CubicResidueDatum q hq)
    (hwp : D.liftedWeight ((p : ℤ), 0) = 1) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 D.normalizedTheta).coeff (p * n) +
        (if p ∣ n then (UpperHalfPlane.qExpansion 1 D.normalizedTheta).coeff (n / p) else 0) =
      (UpperHalfPlane.qExpansion 1 D.normalizedTheta).coeff p *
        (UpperHalfPlane.qExpansion 1 D.normalizedTheta).coeff n := by
  have h := P.weighted_shell_recurrence D hwp n
  rw [normalizedTheta_qcoeff D (p * n), normalizedTheta_qcoeff D (n / p),
    normalizedTheta_qcoeff D n, P.split_qcoeff D]
  by_cases hd : p ∣ n
  · simp only [hd, if_true] at h ⊢
    linear_combination (6 : ℂ)⁻¹ * h
  · simp only [hd, if_false] at h ⊢
    linear_combination (6 : ℂ)⁻¹ * h

end SplitPrimeData

end Langlands.EisensteinSplitShell
