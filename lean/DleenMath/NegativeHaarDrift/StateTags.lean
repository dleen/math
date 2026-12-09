import DleenMath.NegativeHaarDrift.TaggedHistory
import DleenMath.NegativeHaarDrift.GeneralExact

/-! # The actual base-`p` polynomial-state tags of Paper 22 -/
namespace DleenMath.NegativeHaarDrift.StateTags
open Polynomial
open scoped Classical LaurentSeries RatFunc
variable (p : ℕ) [Fact p.Prime]

/-- A finite coefficient list in ascending degree order. -/
noncomputable def digits (N : ℕ) (g : (ZMod p)[X]) : List ℕ :=
  (List.range N).map fun i => (g.coeff i).val
noncomputable def encodingN (N : ℕ) (g : (ZMod p)[X]) : ℕ := Nat.ofDigits p (digits p N g)
/-- The manuscript's base-`p` coefficient encoding `c(g)`. -/
noncomputable def encoding (g : (ZMod p)[X]) : ℕ := encodingN p (g.natDegree + 1) g
noncomputable def tag (g : (ZMod p)[X]) : ℕ := 1 + p * encoding p g

theorem encodingN_stable (g : (ZMod p)[X]) (N : ℕ) (hN : g.natDegree < N) :
    encodingN p N g = encoding p g := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show g.natDegree + 1 ≤ N by omega)
  rw [hm]
  clear hm hN
  induction m with
  | zero => simp [encoding]
  | succ m ih =>
    have hc : (g.coeff (g.natDegree + 1 + m)).val = 0 := by
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    change Nat.ofDigits p ((List.range (g.natDegree + 1 + (m + 1))).map _) = _
    rw [show g.natDegree + 1 + (m + 1) = (g.natDegree + 1 + m) + 1 by omega,
      List.range_succ, List.map_append, List.map_singleton, hc, Nat.ofDigits_append_zero]
    exact ih

theorem encoding_injective : Function.Injective (encoding p) := by
  intro g h he
  let N := max g.natDegree h.natDegree + 1
  have hgN : g.natDegree < N := by dsimp [N]; omega
  have hhN : h.natDegree < N := by dsimp [N]; omega
  have hn : encodingN p N g = encodingN p N h := by
    rw [encodingN_stable p g N hgN, encodingN_stable p h N hhN, he]
  have hbound (f : (ZMod p)[X]) : ∀ a ∈ digits p N f, a < p := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt _
  have hl : digits p N g = digits p N h :=
    Nat.ofDigits_inj_of_len_eq (Fact.out : Nat.Prime p).one_lt (by simp [digits])
      (hbound g) (hbound h) hn
  ext i
  by_cases hi : i < N
  · have hv := congrArg (fun l : List ℕ => l[i]?) hl
    simp [digits, List.getElem?_range, hi] at hv
    exact ZMod.val_injective _ hv
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem tag_injective : Function.Injective (tag p) := by
  intro g h he
  apply encoding_injective p
  unfold tag at he
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : Nat.Prime p).pos (Nat.add_left_cancel he)

theorem tag_prime_to_p (g : (ZMod p)[X]) : ¬ p ∣ tag p g := by
  intro hd
  have hh : p ∣ p * encoding p g := dvd_mul_right p _
  have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hh).mpr hd
  exact (Fact.out : Nat.Prime p).ne_one (Nat.dvd_one.mp h1)

theorem orbit_injective : Function.Injective (fun n => (ExactRaw.auxiliary p)^[n] (1 : (ZMod p)[X])) := by
  intro n m he
  have hd := congrArg natDegree he
  rw [(ExactRaw.auxiliary_iterate_degree p n).1, (ExactRaw.auxiliary_iterate_degree p m).1] at hd
  exact Nat.eq_of_mul_eq_mul_left (by have := (Fact.out : Nat.Prime p).two_le; omega) hd

/-- Proposition `tagged`, for the literal base-`p` encoding of the complete
polynomial states of the exceptional orbit. -/
theorem state_tagged_transcendental {k : Type*} [Field k] [CharP k p] :
    ¬ IsAlgebraic (RatFunc k) ((FrobeniusHistory.tagged p
      (fun n => tag p ((ExactRaw.auxiliary p)^[n] (1 : (ZMod p)[X]))) : PowerSeries k) : LaurentSeries k) := by
  apply FrobeniusHistory.tagged_transcendental p
  · exact (tag_injective p).comp (orbit_injective p)
  · intro n
    exact tag_prime_to_p p _

/-- Equation `degree-tag`, for every positive divisor exponent. -/
theorem degree_tagged_transcendental {k : Type*} [Field k] [CharP k p] (b : ℕ) (hb : 0 < b) :
    ¬ IsAlgebraic (RatFunc k) ((FrobeniusHistory.tagged p
      (fun n => 1 + p * (b * (p - 1) * n)) : PowerSeries k) : LaurentSeries k) := by
  have hc : 0 < b * (p - 1) := Nat.mul_pos hb (by have := (Fact.out : Nat.Prime p).two_le; omega)
  have hh := FrobeniusHistory.linear_degree_tag_transcendental (k := k) p (b * (p - 1)) hc
  convert hh using 1 <;> simp only [Nat.mul_assoc]

end DleenMath.NegativeHaarDrift.StateTags
