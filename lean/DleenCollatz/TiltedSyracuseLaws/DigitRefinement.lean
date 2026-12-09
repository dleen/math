import DleenCollatz.TiltedSyracuseLaws.Arithmetic
import DleenCollatz.TiltedSyracuseLaws.Ternary
import DleenCollatz.TiltedSyracuseLaws.DataProcessing

/-!
# Carry-aware digit information (P12, Lemma `lem:product`)

The coarse residue and next digit are an explicit equivalence. Conditional
convolution retains the actual lower-digit carry and all posterior masses.
This bounded, distribution-independent block is adapted from the author's
`N03PrefixContraction`, without the stationary-law dependency chain.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace Collatz.TiltedSyracuseLaws.DigitRefinement
open Arithmetic DigitChiSquare DataProcessing

private theorem finEquiv_val (N : ℕ) [NeZero N] (i : Fin N) :
    (ZMod.finEquiv N i).val = i.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => rfl

private theorem finEquiv_apply_nat (N : ℕ) [NeZero N] (i : Fin N) :
    ZMod.finEquiv N i = (i.val : ZMod N) := by
  rw [← finEquiv_val N i, ZMod.natCast_zmod_val]

private theorem finEquiv_symm_val (N : ℕ) [NeZero N] (x : ZMod N) :
    ((ZMod.finEquiv N).symm x).val = x.val := by
  rw [← finEquiv_val N ((ZMod.finEquiv N).symm x)]
  simp

/-- Exact coarse residue / next ternary digit decomposition. -/
def cellEquiv (n : ℕ) : (Residue n × Fin 3) ≃ Residue (n + 1) :=
  (Equiv.prodComm (Residue n) (Fin 3)).trans
    (((Equiv.refl (Fin 3)).prodCongr (ZMod.finEquiv (3 ^ n)).toEquiv.symm).trans
      ((finProdFinEquiv : Fin 3 × Fin (3 ^ n) ≃ Fin (3 * 3 ^ n)).trans
        ((finCongr (by rw [pow_succ'] : 3 * 3 ^ n = 3 ^ (n + 1))).trans
          (ZMod.finEquiv (3 ^ (n + 1))).toEquiv)))

theorem cellEquiv_apply (n : ℕ) (z : Residue n) (i : Fin 3) :
    cellEquiv n (z, i) = ((z.val + 3 ^ n * i.val : ℕ) : Residue (n + 1)) := by
  change ZMod.finEquiv (3 ^ (n + 1))
    (finCongr _ (finProdFinEquiv (i, (ZMod.finEquiv (3 ^ n)).symm z))) = _
  rw [finEquiv_apply_nat]
  change (((((ZMod.finEquiv (3 ^ n)).symm z).val + 3 ^ n * i.val : ℕ)) : Residue (n + 1)) = _
  rw [finEquiv_symm_val]

theorem reduceResidue_cellEquiv (n : ℕ) (z : Residue n) (i : Fin 3) :
    reduceResidue n (cellEquiv n (z, i)) = z := by
  rw [cellEquiv_apply, reduceResidue_natCast]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

/-- The literal lower-residue carry. It is retained for each input pair. -/
def lowerCarry (n : ℕ) (z w : Residue n) : ℕ := (z.val + w.val) / 3 ^ n

/-- Addition of actual finite residues is ternary digit convolution with the
known lower carry. The formula includes conductor zero. -/
theorem cellEquiv_add (n : ℕ) (z w : Residue n) (i j : Fin 3) :
    cellEquiv n (z, i) + cellEquiv n (w, j) =
      cellEquiv n (z + w, Fin.ofNat 3 (i.val + j.val + lowerCarry n z w)) := by
  let A : ℕ := z.val + w.val
  let N : ℕ := 3 ^ n
  let D : ℕ := i.val + j.val + A / N
  have hA : ((A % N : ℕ) : Residue (n + 1)) +
      (N : Residue (n + 1)) * (A / N : ℕ) = (A : Residue (n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun t : ℕ => (t : Residue (n + 1))) (Nat.mod_add_div A N)
  have hD : ((D % 3 : ℕ) : Residue (n + 1)) +
      (3 : Residue (n + 1)) * (D / 3 : ℕ) = (D : Residue (n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : Residue (n + 1))) (Nat.mod_add_div D 3)
  have hN3 : (N : Residue (n + 1)) * 3 = 0 := by
    change ((3 ^ n : ℕ) : Residue (n + 1)) * 3 = 0
    calc
      ((3 ^ n : ℕ) : Residue (n + 1)) * 3 = ((3 ^ (n + 1) : ℕ) : Residue (n + 1)) := by
        simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      _ = 0 := ZMod.natCast_self _
  have hscale : (N : Residue (n + 1)) * ((D % 3 : ℕ) : Residue (n + 1)) =
      (N : Residue (n + 1)) * (D : Residue (n + 1)) := by
    calc
      _ = (N : Residue (n + 1)) *
          (((D % 3 : ℕ) : Residue (n + 1)) + 3 * (D / 3 : ℕ)) := by
        simp only [mul_add, ← mul_assoc, hN3, zero_mul, add_zero]
      _ = _ := by rw [hD]
  rw [cellEquiv_apply, cellEquiv_apply, cellEquiv_apply, ZMod.val_add, Fin.val_ofNat]
  change ((z.val + N * i.val : ℕ) : Residue (n + 1)) +
      ((w.val + N * j.val : ℕ) : Residue (n + 1)) =
      ((A % N + N * (D % 3) : ℕ) : Residue (n + 1))
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hscale]
  have hDcast : (D : Residue (n + 1)) =
      (i.val : Residue (n + 1)) + j.val + (A / N : ℕ) := by
    simp only [D, Nat.cast_add]
  rw [hDcast]
  have hAcast : (A : Residue (n + 1)) =
      (z.val : Residue (n + 1)) + w.val := by simp only [A, Nat.cast_add]
  rw [hAcast] at hA
  linear_combination -hA

/-- The explicit convolution definition is the exact digit-pair pushforward. -/
theorem convolution_eq_digit_sum (p q : Ternary) (d : Fin 3) :
    convolution p q d = ∑ i : Fin 3, ∑ j : Fin 3,
      if i + j = d then p i * q j else 0 := by
  fin_cases d <;> simp [convolution, Fin.sum_univ_succ, Fin.ext_iff, Fin.val_add] <;> ring

/-- A known ternary carry is only a permutation of the output convolution.
This finite identity does not assert independence after observing the sum. -/
theorem convolution_carry_eq_digit_sum (p q : Ternary) (c d : Fin 3) :
    convolution p q (d - c) = ∑ i : Fin 3, ∑ j : Fin 3,
      if i + j + c = d then p i * q j else 0 := by
  fin_cases c <;> fin_cases d <;>
    simp [convolution, Fin.sum_univ_succ, Fin.ext_iff, Fin.val_add] <;> ring

theorem chiSquare_carry_digit_sum (p q : Ternary) (c : Fin 3)
    (hp : (∑ i, p i) = 1) (hq : (∑ i, q i) = 1) :
    chiSquare (fun d => ∑ i : Fin 3, ∑ j : Fin 3,
      if i + j + c = d then p i * q j else 0) = chiSquare p * chiSquare q / 2 := by
  have he : (fun d => ∑ i : Fin 3, ∑ j : Fin 3,
      if i + j + c = d then p i * q j else 0) =
      fun d => convolution p q (d - c) := by
    funext d
    exact (convolution_carry_eq_digit_sum p q c d).symm
  rw [he]
  have hperm := chiSquare_permute (convolution p q) (Equiv.addRight (-c))
  have hc : chiSquare (fun d => convolution p q (d - c)) = chiSquare (convolution p q) := by
    change chiSquare (fun d => convolution p q (d + -c)) = chiSquare (convolution p q) at hperm
    simpa only [sub_eq_add_neg] using hperm
  rw [hc, chiSquare_convolution p q hp hq]

def coarseMassOf (n : ℕ) (p : Residue (n + 1) → ℝ) (z : Residue n) : ℝ :=
  ∑ i : Fin 3, p (cellEquiv n (z, i))

def digitVectorOf (n : ℕ) (p : Residue (n + 1) → ℝ) (z : Residue n) : Ternary :=
  if coarseMassOf n p z = 0 then uniform
  else fun i => p (cellEquiv n (z, i)) / coarseMassOf n p z

def finiteInformationOf (n : ℕ) (p : Residue (n + 1) → ℝ) : ℝ :=
  ∑ z, coarseMassOf n p z * chiSquare (digitVectorOf n p z)

def additionMass (n : ℕ) (p q : Residue (n + 1) → ℝ) : Residue (n + 1) → ℝ :=
  fun v => ∑ a, ∑ b, if a + b = v then p a * q b else 0

theorem coarseMassOf_nonneg (n : ℕ) (p : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (z : Residue n) : 0 ≤ coarseMassOf n p z :=
  Finset.sum_nonneg fun _i _ => hp _

theorem zero_coarseMassOf_child (n : ℕ) (p : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (z : Residue n) (hz : coarseMassOf n p z = 0) (i : Fin 3) :
    p (cellEquiv n (z, i)) = 0 := by
  have hi : p (cellEquiv n (z, i)) ≤ coarseMassOf n p z :=
    Finset.single_le_sum (f := fun j => p (cellEquiv n (z, j)))
      (fun j _ => hp (cellEquiv n (z, j))) (Finset.mem_univ i)
  exact le_antisymm (hi.trans_eq hz) (hp _)

theorem digitVectorOf_isProbability (n : ℕ) (p : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (z : Residue n) : IsProbability (digitVectorOf n p z) := by
  by_cases hz : coarseMassOf n p z = 0
  · simp only [digitVectorOf, hz, ite_true]
    exact uniform_isProbability
  · have hpos : 0 < coarseMassOf n p z :=
      lt_of_le_of_ne (coarseMassOf_nonneg n p hp z) (Ne.symm hz)
    simp only [digitVectorOf, hz, ite_false]
    constructor
    · intro i
      exact div_nonneg (hp _) hpos.le
    · rw [← Finset.sum_div]
      exact div_self hz

theorem child_factorOf (n : ℕ) (p : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (z : Residue n) (i : Fin 3) :
    p (cellEquiv n (z, i)) = coarseMassOf n p z * digitVectorOf n p z i := by
  by_cases hz : coarseMassOf n p z = 0
  · rw [zero_coarseMassOf_child n p hp z hz i, hz, zero_mul]
  · simp only [digitVectorOf, hz, ite_false]
    field_simp [hz]

theorem additionMass_nonneg (n : ℕ) (p q : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) : ∀ v, 0 ≤ additionMass n p q v := by
  intro v
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact mul_nonneg (hp a) (hq b)
    · exact le_rfl

private theorem sum_pair_cells (n : ℕ) (f : Residue (n + 1) → Residue (n + 1) → ℝ) :
    (∑ a, ∑ b, f a b) = ∑ x : Residue n, ∑ y : Residue n,
      ∑ i : Fin 3, ∑ j : Fin 3, f (cellEquiv n (x, i)) (cellEquiv n (y, j)) := by
  calc
    _ = ∑ xi : Residue n × Fin 3, ∑ b : Residue (n + 1), f (cellEquiv n xi) b :=
      (Equiv.sum_comp (cellEquiv n) (fun a => ∑ b, f a b)).symm
    _ = ∑ xi : Residue n × Fin 3, ∑ yj : Residue n × Fin 3,
        f (cellEquiv n xi) (cellEquiv n yj) := by
      apply Finset.sum_congr rfl
      intro xi _
      exact (Equiv.sum_comp (cellEquiv n) (f (cellEquiv n xi))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]

theorem cell_sum_eq_iff (n : ℕ) (x y z : Residue n) (i j d : Fin 3) :
    cellEquiv n (x, i) + cellEquiv n (y, j) = cellEquiv n (z, d) ↔
      x + y = z ∧ i + j + Fin.ofNat 3 (lowerCarry n x y) = d := by
  rw [cellEquiv_add, (cellEquiv n).injective.eq_iff]
  have hc : Fin.ofNat 3 (i.val + j.val + lowerCarry n x y) =
      i + j + Fin.ofNat 3 (lowerCarry n x y) := by
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_add]
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [hc]
  simp only [Prod.mk.injEq]

def pairDigitVector (n : ℕ) (p q : Residue (n + 1) → ℝ) (xy : Residue n × Residue n) :
    Ternary := fun d => convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
      (d - Fin.ofNat 3 (lowerCarry n xy.1 xy.2))

def additionJoint (n : ℕ) (p q : Residue (n + 1) → ℝ) (z : Residue n)
    (xy : Residue n × Residue n) : ℝ :=
  if xy.1 + xy.2 = z then coarseMassOf n p xy.1 * coarseMassOf n q xy.2 else 0

theorem pairDigitVector_isProbability (n : ℕ) (p q : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (xy : Residue n × Residue n) :
    IsProbability (pairDigitVector n p q xy) := by
  have hconv := convolution_isProbability (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
    (digitVectorOf_isProbability n p hp xy.1) (digitVectorOf_isProbability n q hq xy.2)
  constructor
  · intro d
    exact hconv.1 _
  · have he := Equiv.sum_comp (Equiv.addRight (-Fin.ofNat 3 (lowerCarry n xy.1 xy.2)))
      (convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2))
    change (∑ d, convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
      (d - Fin.ofNat 3 (lowerCarry n xy.1 xy.2))) = 1
    change (∑ d, convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
      (d + -Fin.ofNat 3 (lowerCarry n xy.1 xy.2))) =
      ∑ d, convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2) d at he
    simpa only [sub_eq_add_neg, hconv.2] using he

theorem additionMass_child_eq (n : ℕ) (p q : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (z : Residue n) (d : Fin 3) :
    additionMass n p q (cellEquiv n (z, d)) =
      ∑ xy : Residue n × Residue n, additionJoint n p q z xy * pairDigitVector n p q xy d := by
  unfold additionMass
  rw [sum_pair_cells, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : x + y = z
  · simp only [additionJoint, pairDigitVector, hxy, ite_true,
      convolution_carry_eq_digit_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [cell_sum_eq_iff n x y z i j d, hxy, true_and]
    split_ifs
    · rw [child_factorOf n p hp, child_factorOf n q hq]
      ring
    · simp
  · simp only [additionJoint, hxy, ite_false, zero_mul]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hne : cellEquiv n (x, i) + cellEquiv n (y, j) ≠ cellEquiv n (z, d) := by
      intro he
      exact hxy ((cell_sum_eq_iff n x y z i j d).mp he).1
    rw [ite_eq_right hne]

theorem addition_coarse_eq_rowMass (n : ℕ) (p q : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (z : Residue n) :
    coarseMassOf n (additionMass n p q) z = rowMass (additionJoint n p q z) := by
  unfold coarseMassOf rowMass
  simp_rw [additionMass_child_eq n p q hp hq z]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro xy _
  rw [← Finset.mul_sum, (pairDigitVector_isProbability n p q hp hq xy).2, mul_one]

theorem addition_digit_eq_posterior (n : ℕ) (p q : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (z : Residue n) :
    digitVectorOf n (additionMass n p q) z =
      posterior (additionJoint n p q z) (pairDigitVector n p q) := by
  unfold digitVectorOf posterior
  rw [addition_coarse_eq_rowMass n p q hp hq z]
  by_cases hz : rowMass (additionJoint n p q z) = 0
  · simp only [hz, ite_true]
  · simp only [hz, ite_false]
    funext d
    rw [additionMass_child_eq n p q hp hq z d]
    simp only [mixture, Finset.sum_div, div_mul_eq_mul_div]

/-- Exact finite-cylinder E5.1 for arbitrary nonnegative arrays. Total mass
normalization is unnecessary for this homogeneous perspective inequality.
Every law and lower-residue carry is explicit on the actual residue ring. -/
theorem finiteInformationOf_addition_le (n : ℕ) (p q : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    finiteInformationOf n (additionMass n p q) ≤
      finiteInformationOf n p * finiteInformationOf n q / 2 := by
  unfold finiteInformationOf
  simp_rw [addition_coarse_eq_rowMass n p q hp hq, addition_digit_eq_posterior n p q hp hq]
  have h := finite_conditional_convolution_le (additionJoint n p q)
    (coarseMassOf n p) (coarseMassOf n q) (digitVectorOf n p) (digitVectorOf n q)
    (fun xy => Equiv.addRight (-Fin.ofNat 3 (lowerCarry n xy.1 xy.2)))
    (fun z xy => by
      unfold additionJoint
      split_ifs
      · exact mul_nonneg (coarseMassOf_nonneg n p hp _) (coarseMassOf_nonneg n q hq _)
      · exact le_rfl)
    (fun x => (digitVectorOf_isProbability n p hp x).2)
    (fun y => (digitVectorOf_isProbability n q hq y).2)
    (fun x y => by simp [additionJoint])
  change (∑ z, rowMass (additionJoint n p q z) * chiSquare
    (posterior (additionJoint n p q z) (fun xy d =>
      convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
        (d + -Fin.ofNat 3 (lowerCarry n xy.1 xy.2))))) ≤ _ at h
  have hv : (fun (xy : Residue n × Residue n) (d : Fin 3) =>
      convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
      (d + -Fin.ofNat 3 (lowerCarry n xy.1 xy.2))) = pairDigitVector n p q := by
    funext xy d
    change convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
      (d + -Fin.ofNat 3 (lowerCarry n xy.1 xy.2)) =
      convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2)
        (d - Fin.ofNat 3 (lowerCarry n xy.1 xy.2))
    exact congrArg (convolution (digitVectorOf n p xy.1) (digitVectorOf n q xy.2))
      (sub_eq_add_neg d (Fin.ofNat 3 (lowerCarry n xy.1 xy.2))).symm
  rw [hv] at h
  exact h

def referenceOf (n : ℕ) (p : Residue (n + 1) → ℝ) (v : Residue (n + 1)) : ℝ :=
  coarseMassOf n p (reduceResidue n v) / 3

theorem coarseMassOf_eq_fiber (n : ℕ) (p : Residue (n + 1) → ℝ) (z : Residue n) :
    coarseMassOf n p z = ∑ v : Residue (n + 1), if reduceResidue n v = z then p v else 0 := by
  rw [← Equiv.sum_comp (cellEquiv n), Fintype.sum_prod_type]
  simp only [reduceResidue_cellEquiv]
  simp [coarseMassOf, Finset.sum_ite_irrel]

theorem finiteInformationOf_eq_relativeEnergy (n : ℕ) (p : Residue (n + 1) → ℝ)
    (_hp : ∀ x, 0 ≤ p x) : finiteInformationOf n p = relativeEnergy p (referenceOf n p) := by
  unfold finiteInformationOf relativeEnergy
  rw [← Equiv.sum_comp (cellEquiv n), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  have href (i : Fin 3) : referenceOf n p (cellEquiv n (z, i)) = coarseMassOf n p z / 3 := by
    rw [referenceOf, reduceResidue_cellEquiv]
  simp only [href]
  by_cases hz : coarseMassOf n p z = 0
  · simp only [hz, zero_mul, zero_div, div_zero, Finset.sum_const_zero]
  · simp only [digitVectorOf, hz, ite_false, chiSquare]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hz]

theorem sum_coarseMassOf (n : ℕ) (p : Residue (n + 1) → ℝ) :
    (∑ z, coarseMassOf n p z) = ∑ v, p v := by
  unfold coarseMassOf
  have h := Equiv.sum_comp (cellEquiv n) p
  simpa only [Fintype.sum_prod_type] using h

theorem finiteInformationOf_nonneg (n : ℕ) (p : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) : 0 ≤ finiteInformationOf n p :=
  Finset.sum_nonneg fun z _ => mul_nonneg (coarseMassOf_nonneg n p hp z) (chiSquare_nonneg _)

theorem finiteInformationOf_le_two (n : ℕ) (p : Residue (n + 1) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : (∑ x, p x) = 1) : finiteInformationOf n p ≤ 2 := by
  unfold finiteInformationOf
  calc
    _ ≤ ∑ z, coarseMassOf n p z * 2 := Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (chiSquare_le_two _ (digitVectorOf_isProbability n p hp z))
        (coarseMassOf_nonneg n p hp z)
    _ = 2 := by rw [← Finset.sum_mul, sum_coarseMassOf, hm, one_mul]


end Collatz.TiltedSyracuseLaws.DigitRefinement
