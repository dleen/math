import DleenCollatz.FibreEquidistribution.Words
import DleenCollatz.FibreEquidistribution.FiniteDiscrepancy

/-!
# Paper 24: the actual finite word-weighted discrepancy

The averaging is over every fair word, so a type receives its word mass,
not one unit of mass per nonempty type. This defines the D_k(q) in the paper.
-/

namespace Collatz.FibreEquidistribution

noncomputable section
open Finset FirstReturn

abbrev Word (k : ℕ) := Fin k → Bool

def wordList {k : ℕ} (w : Word k) : List Bool := List.ofFn w

def typeFibre (k : ℕ) (τ : ℕ × ℕ) : Finset (Word k) :=
  univ.filter fun w => wordType (wordList w) = τ

def quotientLaw (k q : ℕ) (τ : ℕ × ℕ) (x : Fin q) : ℝ :=
  (∑ w ∈ typeFibre k τ, if quotient (wordList w) % q = x.val then (1:ℝ) else 0) /
    (typeFibre k τ).card

def uniformResidue (q : ℕ) : Fin q → ℝ := fun _ => 1/q

def discrepancy (k q : ℕ) : ℝ :=
  (∑ w : Word k, l1 (quotientLaw k q (wordType (wordList w))) (uniformResidue q)) / 2^k

theorem word_count (k : ℕ) : Fintype.card (Word k) = 2^k := by
  simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem own_type_nonempty {k : ℕ} (w : Word k) :
    (typeFibre k (wordType (wordList w))).Nonempty := by
  exact ⟨w, by simp [typeFibre]⟩

theorem quotientLaw_nonneg (k q : ℕ) (τ : ℕ × ℕ) (x : Fin q) :
    0 ≤ quotientLaw k q τ x := by
  unfold quotientLaw
  positivity

theorem quotientLaw_sum (k q : ℕ) (hq : 0 < q) (τ : ℕ × ℕ)
    (hτ : (typeFibre k τ).Nonempty) : ∑ x, quotientLaw k q τ x = 1 := by
  have hc : ((typeFibre k τ).card : ℝ) ≠ 0 := by exact_mod_cast hτ.card_pos.ne'
  unfold quotientLaw
  rw [← sum_div, sum_comm]
  have hs : (∑ w ∈ typeFibre k τ, ∑ x : Fin q,
      if quotient (wordList w) % q = x.val then (1:ℝ) else 0) = (typeFibre k τ).card := by
    calc
      _ = ∑ _w ∈ typeFibre k τ, (1:ℝ) := by
        apply sum_congr rfl
        intro w _
        have hmod : quotient (wordList w) % q < q := Nat.mod_lt _ hq
        have he : ∀ x : Fin q, quotient (wordList w) % q = x.val ↔ x = ⟨_,hmod⟩ := by
          intro x
          constructor
          · intro h; exact Fin.ext h.symm
          · intro h; exact (congrArg Fin.val h).symm
        simp only [he, sum_ite_eq', mem_univ, ite_true]
      _ = _ := by simp
  rw [hs, div_self hc]

theorem uniformResidue_sum {q : ℕ} (hq : 0 < q) : ∑ x, uniformResidue q x = 1 := by
  unfold uniformResidue
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hq.ne' : (q:ℝ) ≠ 0)

/-- Full L1 discrepancy between two probability arrays is at most two. -/
theorem l1_le_two {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) : l1 p q ≤ 2 := by
  calc
    _ ≤ ∑ x, (p x + q x) := by
      apply sum_le_sum
      intro x _
      exact (abs_sub (p x) (q x)).trans_eq (by rw [abs_of_nonneg (hp0 x), abs_of_nonneg (hq0 x)])
    _ = 2 := by rw [sum_add_distrib,hp,hq]; norm_num

theorem discrepancy_nonneg (k q : ℕ) : 0 ≤ discrepancy k q := by
  unfold discrepancy
  exact div_nonneg (sum_nonneg fun _ _ => l1_nonneg _ _) (by positivity)

theorem discrepancy_le_two (k q : ℕ) (hq : 0 < q) : discrepancy k q ≤ 2 := by
  unfold discrepancy
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
  calc
    _ ≤ ∑ _w : Word k, (2:ℝ) := by
      apply sum_le_sum
      intro w _
      exact l1_le_two _ _ (quotientLaw_nonneg _ _ _) (fun _ => by unfold uniformResidue; positivity)
        (quotientLaw_sum k q hq _ (own_type_nonempty w)) (uniformResidue_sum hq)
    _ = _ := by simp; ring

/-- The trivial modulus has exactly zero discrepancy, at every horizon. -/
theorem discrepancy_one (k : ℕ) : discrepancy k 1 = 0 := by
  have he : ∀ w : Word k, quotientLaw k 1 (wordType (wordList w)) = uniformResidue 1 := by
    intro w
    funext x
    have hs := quotientLaw_sum k 1 (by decide) _ (own_type_nonempty w)
    simpa [Fin.sum_univ_succ, uniformResidue, Subsingleton.elim x 0] using hs
  unfold discrepancy
  simp only [he, l1, sub_self, abs_zero, sum_const_zero, zero_div]

/-- Fibre quotients are distinct for this actual finite-word definition. -/
theorem quotient_injOn_fibre (k : ℕ) (τ : ℕ × ℕ) :
    Set.InjOn (fun w : Word k => quotient (wordList w)) (typeFibre k τ) := by
  intro w hw v hv he
  have ht : wordType (wordList w) = wordType (wordList v) :=
    (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
  have hl := quotient_injective_on_type (by simp [wordList]) ht he
  exact List.ofFn_injective hl

/-- T-invariant events are determined by the landing, as required by the
finite-octave observable. -/
theorem invariant_iff_landing (S : Set ℕ) (hS : ∀ n, n ∈ S ↔ shortcutStep n ∈ S)
    (n k : ℕ) : n ∈ S ↔ (observable k n).2 ∈ S := by
  change n ∈ S ↔ shortcutStep^[k] n ∈ S
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (hS n).trans (ih (shortcutStep n))

end
end Collatz.FibreEquidistribution
