import Langlands.AllRankSpinAcceptability.Spin27Bridge
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Stability columns and the existence table

The rank assembly is separated from local class field theory, orthogonal
representation realization, and comparison to actual Spin conjugacy.

The table is about the concrete predicate `HasWitness Γ G n`.  It holds when there is a
`WitnessModel`, an actual morphism `Γ →* G n` with finite centralizer equal to the center
and a locally conjugate partner outside its global class (Paper 27's
`Discrete`, `Stable`, `Unacceptable`).  The intended target is `CompactSpin n`.  The base
field is a `LocalFieldKind`, so the archimedean / odd / dyadic cases and the oddness of
`q` at odd residue characteristic are proved, not assumed.
-/

namespace AllRankSpinAcceptability.Existence

abbrev Column := Bit × Bit × Bit

/-- The three coordinates are parity, determinant character χ, and the
independent witness character λ. -/
def orientedColumn (line block : Bit) : Column := (line, line + block, 0)

def extendedColumn (line block trivial : Bit) : Column :=
  (line + trivial, line + block, 0)

def splitColumn (left right : Bit) : Column := (0, left + right, 0)

def witness : Column := (0, 0, 1)

theorem odd_stability_columns :
    (∀ a b, orientedColumn a b = 0 ↔ a = 0 ∧ b = 0) ∧
    (∀ a b, orientedColumn a b ≠ witness) := by decide +kernel

theorem one_line_extension_columns :
    (∀ a b c, extendedColumn a b c = 0 ↔ a = b ∧ b = c) ∧
    (∀ a b c, extendedColumn a b c ≠ witness) := by decide +kernel

theorem spin8_split_stability_columns :
    (∀ a b, splitColumn a b = 0 ↔ a = b) ∧
    (∀ a b, splitColumn a b ≠ witness) := by decide +kernel

theorem spin8_irreducible_stability_columns :
    (∀ a : Bit, (fun _ : Bit => (0 : Column)) a = 0) ∧ (0 : Column) ≠ witness := by
  decide +kernel

/-- The dyadic ranks are obtained from an induced odd block or from a
block of dimension a multiple of four. The last summand is optional. -/
theorem dyadic_rank_coverage (n : ℕ) (hn : 7 ≤ n) :
    (∃ d, 3 ≤ d ∧ Odd d ∧ (n = 2*d+1 ∨ n = 2*d+2)) ∨
    (∃ d, 8 ≤ d ∧ 4 ∣ d ∧ (n = d+1 ∨ n = d+2)) := by
  let d := (n-1)/2
  have shape : n = 2*d+1 ∨ n = 2*d+2 := by dsimp [d]; omega
  by_cases ho : Odd d
  · exact Or.inl ⟨d, by dsimp [d]; omega, ho, shape⟩
  · right
    have he : 2 ∣ d := (Nat.not_odd_iff_even.mp ho).two_dvd
    obtain ⟨k, hk⟩ := he
    exact ⟨2*d, by dsimp [d] at *; omega, ⟨k, by omega⟩, shape⟩

/-- A cyclic tame inertia subgroup of exponent dividing D is central
when q ≡ 1 mod D. The cyclic quotient then makes the whole group
abelian, written in the paper's normal form tʲfᵏ. -/
theorem tame_cyclic_abelian {G : Type*} [Group G] (t f : G)
    (D k : ℕ) (ord : t ^ D = 1)
    (rel : f * t * f⁻¹ = t ^ (1 + D*k))
    (normalForm : ∀ g : G, ∃ i j : ℤ, g = t ^ i * f ^ j) (x y : G) :
    Commute x y := by
  have commute : Commute f t := by
    rw [pow_add, pow_mul, ord, one_pow, mul_one, pow_one] at rel
    change f * t = t * f
    have h := congrArg (· * f) rel
    simpa [mul_assoc] using h
  obtain ⟨i, j, rfl⟩ := normalForm x
  obtain ⟨a, b, rfl⟩ := normalForm y
  exact ((((Commute.zpow_zpow_self t i a).mul_right
      (commute.symm.zpow_zpow i b))).mul_left
      (((commute.zpow_zpow j a).mul_right (Commute.zpow_zpow_self f j b))))

/-- The last step of the congruence-one exclusion. A volume lift that
is negated by a conjugation cannot belong to this abelian subgroup. -/
theorem negated_volume_obstruction {G : Type*} [Group G] (t f h b z : G)
    (D k : ℕ) (ord : t ^ D = 1) (rel : f * t * f⁻¹ = t ^ (1 + D*k))
    (normalForm : ∀ g : G, ∃ i j : ℤ, g = t ^ i * f ^ j)
    (volume : h * b * h⁻¹ = z * b) : z = 1 := by
  rw [(tame_cyclic_abelian t f D k ord rel normalForm h b).eq, mul_assoc,
    mul_inv_cancel, mul_one] at volume
  exact mul_right_cancel (volume.symm.trans (one_mul b).symm)

/-- If the vector image has order dividing e, an order-two scalar
kernel gives a lift of order dividing 2e. -/
theorem lift_double_power {G H : Type*} [Group G] [Group H]
    (π : G →* H) (kernel : ∀ x, π x = 1 → x ^ 2 = 1)
    (x : G) (e : ℕ) (h : (π x) ^ e = 1) : x ^ (e * 2) = 1 := by
  rw [pow_mul]
  apply kernel
  rwa [map_pow]

/-- Spin's full-cycle turn sum is even when D/2 is divisible by four.
This removes the possible extra factor of two in the order of a lift
of the determinant-corrected D-cycle. -/
theorem full_cycle_turn_sign (half : ℕ) (h : 4 ∣ half) :
    (-1 : ℤ) ^ (∑ i ∈ Finset.range (half+1), i) = 1 := by
  apply Even.neg_one_pow
  rw [Finset.sum_range_id, Nat.add_sub_cancel]
  obtain ⟨k, rfl⟩ := h
  rw [show (4*k+1) * (4*k) = 2 * (2 * (k * (4*k+1))) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact even_two_mul _

/-- The Sylow reduction of a hypothetical parameter, including the
bound on the order of the lift of tame inertia. -/
structure TameVolumeData (D q : ℕ) where
  G : Type
  group : Group G
  inertia : G
  frobenius : G
  rotation : G
  volumeLift : G
  negative : G
  orderBound : letI := group; inertia ^ D = 1
  relation : letI := group; frobenius * inertia * frobenius⁻¹ = inertia ^ q
  normalForm : letI := group; ∀ g : G, ∃ i j : ℤ, g = inertia ^ i * frobenius ^ j
  volumeNegated : letI := group; rotation * volumeLift * rotation⁻¹ = negative * volumeLift
  nontrivialNegative : letI := group; negative ≠ 1

theorem tame_volume_exclusion (D q : ℕ) (hq : q % D = 1) :
    ¬ Nonempty (TameVolumeData D q) := by
  rintro ⟨M⟩
  let _ := M.group
  have h : 1 + D * (q / D) = q := by simpa [hq] using Nat.mod_add_div q D
  exact M.nontrivialNegative
    (negated_volume_obstruction M.inertia M.frobenius M.rotation M.volumeLift M.negative
      D (q / D) M.orderBound (h.symm ▸ M.relation) M.normalForm M.volumeNegated)

/-! ### Concrete witnesses and the field inputs -/

open DyadicSpinAcceptability

/-- Compact `Spin(n)`: the spin group of the definite form `∑ xᵢ²` on `ℝⁿ`.  This is the
intended target family of the existence table. -/
abbrev CompactSpin (n : ℕ) : Type :=
  spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝ)))

/-- **A witness in rank `n`.**  A stable discrete unacceptable parameter `Γ →* G n`: its
centralizer is finite (`Discrete`) and equals the center (`Stable`), and some elementwise
conjugate partner is not globally conjugate (`Unacceptable`).  These are the definitions of
Paper 27 (`DyadicSpinAcceptability.Structure`).  By `Spin27Bridge.unacceptable_iff_fiber`,
unacceptability is a nontrivial fiber of global over local classes, the object of
Theorem A of Paper 34.  For `Γ = W_F` the continuity of `parameter` is supplied externally,
as in Paper 27. -/
structure WitnessModel (Γ : Type*) [Group Γ] (G : ℕ → Type*) [∀ n, Group (G n)] (n : ℕ) where
  parameter : Γ →* G n
  discrete : Structure.Discrete parameter
  stable : Structure.Stable parameter
  unacceptable : Structure.Unacceptable parameter

/-- Existence of a stable discrete unacceptable parameter in rank `n`. -/
def HasWitness (Γ : Type*) [Group Γ] (G : ℕ → Type*) [∀ n, Group (G n)] (n : ℕ) : Prop :=
  Nonempty (WitnessModel Γ G n)

/-- The witness has a locally conjugate partner in a different global class. -/
theorem WitnessModel.fiber_nontrivial {Γ : Type*} [Group Γ] {G : ℕ → Type*}
    [∀ n, Group (G n)] {n : ℕ} (w : WitnessModel Γ G n) :
    ∃ x : {x : Spin8.GlobalClasses Γ (G n) //
        Spin8.forgetGlobal x = Spin8.forgetGlobal (Quotient.mk _ w.parameter)},
      x.val ≠ Quotient.mk _ w.parameter :=
  (Spin27Bridge.unacceptable_iff_fiber w.parameter).1 w.unacceptable

/-- External realization and exclusion inputs, for parameters `Γ →* G n` of a local field
of kind `F` (Paper 27's `LocalFieldKind`; `q = F.residueCard`).  The existence predicate is
the concrete `HasWitness`, not a free predicate.  The field cases are the genuine residue
trichotomy of `F`.  The odd-residue rows need `F.HasOddResidue`, and `q` is then provably
odd.  The power-of-two converse uses the actual tame inertia order in Spin. The abstract
group calculation above verifies the contradiction once that bound and the volume are
obtained. -/
structure LocalFieldInputs (Γ : Type*) [Group Γ] (G : ℕ → Type*) [∀ n, Group (G n)]
    (F : Structure.LocalFieldKind) : Prop where
  lowRank : ∀ n, 3 ≤ n → n ≤ 6 → ¬HasWitness Γ G n
  archBound : F.IsArchimedean → ∀ n, HasWitness Γ G n → n ≤ 6
  oddSeven : F.HasOddResidue → ¬HasWitness Γ G 7
  dyadicOddBlock : F.IsDyadic → ∀ d, 3 ≤ d → Odd d → HasWitness Γ G (2*d+1)
  dyadicCodeBlock : F.IsDyadic → ∀ d, 8 ≤ d → 4 ∣ d → HasWitness Γ G (d+1)
  extendDyadic : F.IsDyadic → ∀ n, Odd n → HasWitness Γ G n → HasWitness Γ G (n+1)
  spinEightQuaternion : F.HasOddResidue → F.residueCard % 4 = 3 → HasWitness Γ G 8
  spinEightSplit : F.HasOddResidue → F.residueCard % 4 = 1 → HasWitness Γ G 8
  affineRealization : F.HasOddResidue → ∀ a m, 3 ≤ a → Odd m →
    F.residueCard % 2^a ≠ 1 → F.residueCard % 2^a ≠ 2^a - 1 →
      HasWitness Γ G (2^a*m+1) ∧ HasWitness Γ G (2^a*m+2)
  alternateRealization : F.HasOddResidue → ∀ a m, 3 ≤ a → Odd m →
    F.residueCard % 2^a = 2^a - 1 → HasWitness Γ G (2^a*m+1) ∧ HasWitness Γ G (2^a*m+2)
  powerOfTwoSylow : F.HasOddResidue → ∀ a, 3 ≤ a →
    F.residueCard % 2^a = 1 → HasWitness Γ G (2^a+1) →
      Nonempty (TameVolumeData (2^a) F.residueCard)

/-- Every row of the master table, leaving its field inputs explicit. -/
theorem master_existence_table {Γ : Type*} [Group Γ] {G : ℕ → Type*} [∀ n, Group (G n)]
    {F : Structure.LocalFieldKind} (L : LocalFieldInputs Γ G F) :
    (∀ n, 3 ≤ n → n ≤ 6 → ¬HasWitness Γ G n) ∧
    (F.IsArchimedean → ∀ n, 3 ≤ n → ¬HasWitness Γ G n) ∧
    (F.IsDyadic → ∀ n, 7 ≤ n → HasWitness Γ G n) ∧
    (F.HasOddResidue → ¬HasWitness Γ G 7) ∧
    (¬F.IsArchimedean → HasWitness Γ G 8) ∧
    (F.HasOddResidue → ∀ a, 3 ≤ a →
      (HasWitness Γ G (2^a+1) ↔ F.residueCard % 2^a ≠ 1)) ∧
    (F.HasOddResidue → ∀ a m, 3 ≤ a → Odd m → 1 < m → F.residueCard % 2^a ≠ 1 →
      HasWitness Γ G (2^a*m+1)) ∧
    (F.HasOddResidue → ∀ a m, 3 ≤ a → Odd m → F.residueCard % 2^a ≠ 1 →
      HasWitness Γ G (2^a*m+2)) := by
  have monomial (hO : F.HasOddResidue) (a m : ℕ) (ha : 3 ≤ a) (hm : Odd m)
      (hc : F.residueCard % 2^a ≠ 1) :
      HasWitness Γ G (2^a*m+1) ∧ HasWitness Γ G (2^a*m+2) := by
    by_cases h : F.residueCard % 2^a = 2^a - 1
    · exact L.alternateRealization hO a m ha hm h
    · exact L.affineRealization hO a m ha hm hc h
  refine ⟨L.lowRank, ?_, ?_, L.oddSeven, ?_, ?_, ?_, ?_⟩
  · intro h n hn hp
    exact L.lowRank n hn (L.archBound h n hp) hp
  · intro h n hn
    rcases dyadic_rank_coverage n hn with ⟨d, hd, ho, rfl | rfl⟩ | ⟨d, hd, hf, rfl | rfl⟩
    · exact L.dyadicOddBlock h d hd ho
    · exact L.extendDyadic h _ ⟨d, rfl⟩ (L.dyadicOddBlock h d hd ho)
    · exact L.dyadicCodeBlock h d hd hf
    · exact L.extendDyadic h _ (by obtain ⟨k, rfl⟩ := hf; exact ⟨2*k, by omega⟩)
        (L.dyadicCodeBlock h d hd hf)
  · intro h
    by_cases dy : F.IsDyadic
    · exact L.extendDyadic dy 7 (by decide) (L.dyadicOddBlock dy 3 (by decide) (by decide))
    · have hO := F.hasOddResidue_of h dy
      by_cases hc : F.residueCard % 4 = 1
      · exact L.spinEightSplit hO hc
      · obtain ⟨k, hk⟩ := F.odd_residueCard hO
        exact L.spinEightQuaternion hO (by omega)
  · intro hO a ha
    exact ⟨fun hp hc => tame_volume_exclusion _ _ hc (L.powerOfTwoSylow hO a ha hc hp),
      fun hc => by simpa using (monomial hO a 1 ha (by decide) hc).1⟩
  · exact fun hO a m ha hm _ hc => (monomial hO a m ha hm hc).1
  · exact fun hO a m ha hm hc => (monomial hO a m ha hm hc).2

/-- The existence table for compact `Spin(n)` targets. -/
theorem master_existence_table_compactSpin {Γ : Type*} [Group Γ]
    {F : Structure.LocalFieldKind} (L : LocalFieldInputs Γ CompactSpin F) :
    (F.IsDyadic → ∀ n, 7 ≤ n → HasWitness Γ CompactSpin n) ∧
    (¬F.IsArchimedean → HasWitness Γ CompactSpin 8) ∧
    (F.IsArchimedean → ∀ n, 3 ≤ n → ¬HasWitness Γ CompactSpin n) :=
  let h := master_existence_table L
  ⟨h.2.2.1, h.2.2.2.2.1, h.2.1⟩

end AllRankSpinAcceptability.Existence
