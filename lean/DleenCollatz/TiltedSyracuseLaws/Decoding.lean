import Mathlib

/-!
# Exact prefix decoding (P12, Lemma `lem:decode`)

`numerator` is the denominator-cleared Syracuse offset. Its append recurrence
recovers the final gap from a power of two times an odd integer. The first gap
is then recovered from the total. The empty word is permitted by `decode`, but
the positivity and oddness statements require a nonempty word.

The elementary decoding argument is adapted from
`Langlands.SyracuseMeasureBook.Words`; no stationary-law closure is imported.
-/

namespace Collatz.TiltedSyracuseLaws.Decoding

abbrev total (w : List ℕ) : ℕ := w.sum

def numerator : List ℕ → ℕ
  | [] => 0
  | _ :: u => 2 ^ total u + 3 * numerator u

def Positive (w : List ℕ) : Prop := ∀ e ∈ w, 0 < e

/-- Concatenation in the affine semigroup, with both denominators cleared. -/
theorem numerator_append (u v : List ℕ) :
    numerator (u ++ v) = 2 ^ total v * numerator u + 3 ^ u.length * numerator v := by
  induction u with
  | nil => simp [numerator]
  | cons e u ih => simp [numerator, total, ih, pow_add, pow_succ]; ring

theorem numerator_odd {w : List ℕ} (hw : Positive w) (hne : w ≠ []) : Odd (numerator w) := by
  induction w with
  | nil => contradiction
  | cons a u ih =>
    cases u with
    | nil => exact ⟨0, rfl⟩
    | cons b v =>
      have hb : 0 < b := hw b (by simp)
      obtain ⟨d, hd⟩ := ih (fun e he => hw e (.tail _ he)) (by simp)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [numerator, hd]
      simp only [total, List.sum_cons, Nat.succ_add, pow_succ]
      exact ⟨2 ^ (b + v.sum) + 3 * d + 1, by omega⟩

private lemma peel {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have val {c : ℕ} (hc : Odd c) (n : ℕ) : padicValNat 2 (2 ^ n * c) = n := by
    have hc0 : c ≠ 0 := by obtain ⟨d, rfl⟩ := hc; omega
    have hnd : ¬ (2 ∣ c) := by obtain ⟨d, rfl⟩ := hc; omega
    rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) hc0 n,
      multiplicity_eq_zero_of_not_dvd hnd, Nat.zero_add]
  have he := congrArg (padicValNat 2) h
  rw [val hu, val hv] at he
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

private lemma decode_last {u v : List ℕ} {e f : ℕ} (hu : Positive u) (hv : Positive v)
    (hl : u.length = v.length) (hc : total u+e = total v+f)
    (hn : numerator (u++[e]) = numerator (v++[f])) : e=f ∧ numerator u=numerator v := by
  rw [numerator_append, numerator_append, hl] at hn
  simp only [total, List.sum_singleton, numerator, List.sum_nil, pow_zero,
    mul_zero, add_zero, mul_one, Nat.add_left_inj] at hn
  by_cases h : u=[]
  · subst u
    have := List.length_eq_zero_iff.mp hl.symm
    simp_all
  · exact peel (numerator_odd hu h) (numerator_odd hv (by grind)) hn

/-- At fixed length and clock the integer numerator identifies the whole positive word. -/
theorem decode {u v : List ℕ} (hu : Positive u) (hv : Positive v)
    (hl : u.length = v.length) (hc : total u = total v) (hn : numerator u = numerator v) :
    u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa using hl.symm
  | append_singleton u e ih =>
    induction v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v f _ =>
      have hp : Positive u := fun a ha => hu a (List.mem_append_left _ ha)
      have hq : Positive v := fun a ha => hv a (List.mem_append_left _ ha)
      obtain ⟨rfl,he⟩ := decode_last hp hq (by simpa using hl) (by simpa [total] using hc) hn
      rw [ih hp hq (by simpa using hl) (by simpa [total] using hc) he]


/-- The positive integer in P12, including the necessary nonempty hypothesis. -/
theorem numerator_pos {w : List ℕ} (hw : Positive w) (hne : w ≠ []) :
    0 < numerator w := by
  obtain ⟨k, hk⟩ := numerator_odd hw hne
  omega

/-- The exact last-gap recurrence used by the decoding algorithm. -/
theorem numerator_append_singleton (w : List ℕ) (e : ℕ) :
    numerator (w ++ [e]) = 2 ^ e * numerator w + 3 ^ w.length := by
  simpa [total, numerator] using numerator_append w [e]

/-- The last gap is literally the 2-adic valuation specified in the paper. -/
theorem decode_last_gap {w : List ℕ} (hw : Positive w) (hne : w ≠ []) (e : ℕ) :
    padicValNat 2 (numerator (w ++ [e]) - 3 ^ w.length) = e := by
  rw [numerator_append_singleton, Nat.add_sub_cancel]
  have ho := numerator_odd hw hne
  have hn : numerator w ≠ 0 := (numerator_pos hw hne).ne'
  have hd : ¬ 2 ∣ numerator w := by
    obtain ⟨k, hk⟩ := ho
    omega
  rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) hn e,
    multiplicity_eq_zero_of_not_dvd hd, Nat.zero_add]

/-- The rational offset before denominator clearing. -/
def offset : List ℕ → ℚ
  | [] => 0
  | e :: w => (1 + 3 * offset w) / 2 ^ e

/-- The offset is literally the finite Syracuse sum from P12. -/
theorem offset_eq_sum (w : List ℕ) :
    offset w = ∑ j : Fin w.length,
      (3 : ℚ) ^ j.val / 2 ^ (w.take (j.val + 1)).sum := by
  induction w with
  | nil => simp [offset]
  | cons e w ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, List.take_succ_cons,
      List.take_zero, List.sum_cons, List.sum_nil, add_zero]
    have ht (j : Fin w.length) :
        (3 : ℚ) ^ (j.val + 1) / 2 ^ (e + (w.take (j.val + 1)).sum) =
        (3 / 2 ^ e) * ((3 : ℚ) ^ j.val / 2 ^ (w.take (j.val + 1)).sum) := by
      rw [pow_succ, pow_add]
      field_simp
    simp_rw [ht]
    rw [← Finset.mul_sum, ← ih, offset]
    ring

/-- The recursive numerator is exactly `2^L` times the rational Syracuse sum. -/
theorem clear_denominator (w : List ℕ) :
    (2 : ℚ) ^ total w * offset w = numerator w := by
  induction w with
  | nil => simp [offset, numerator, total]
  | cons e w ih =>
    simp only [total, List.sum_cons, offset, numerator, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_add]
    have hp : (2 : ℚ) ^ e ≠ 0 := by positivity
    field_simp
    linear_combination 3 * ih

/-- Exact identification of P12's displayed `B` with the integer decoded here. -/
theorem displayed_numerator (w : List ℕ) :
    (2 : ℚ) ^ total w * (∑ j : Fin w.length,
      (3 : ℚ) ^ j.val / 2 ^ (w.take (j.val + 1)).sum) = numerator w := by
  rw [← offset_eq_sum, clear_denominator]

/-- The triple `(r,L,B)` determines the word, without any positivity
assumption on the first recovered numerator beyond positive gaps. -/
theorem triple_injective : Function.Injective
    (fun w : {w : List ℕ // Positive w} => (w.val.length, total w.val, numerator w.val)) := by
  intro u v h
  apply Subtype.ext
  exact decode u.property v.property (congrArg Prod.fst h)
    (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)

end Collatz.TiltedSyracuseLaws.Decoding
