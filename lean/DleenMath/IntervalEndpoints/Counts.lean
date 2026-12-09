import DleenMath.IntervalEndpoints.Prescribed
import DleenMath.IntervalEndpoints.SparseWords

/-!
# Exact counting at the digit horizon

The Fourier estimates needed *beyond* the horizon are not assumed here.
Instead, the residue bijection gives a uniform count over every translated
integer interval of length at most `q^m`.
-/
namespace DleenMath.IntervalEndpoints

/-- Arithmetic digit history of length `m`. -/
def digitHistory (P q z : ℤ) (m : ℕ) : Fin m → ℤ :=
  fun j => ceilingDigit P q (ceilingOrbit P q z j)

/-- Distinct starts less than one residue period apart have distinct histories.
This is the injection used in `thm:sft-horizon`. -/
theorem digitHistory_injective_on_interval (P q : ℤ) (hcop : IsCoprime P q)
    (m : ℕ) (a : ℤ) (L : ℕ) (hL : (L : ℤ) ≤ q ^ m) :
    Set.InjOn (fun z => digitHistory P q z m) (Set.Ico a (a + L)) := by
  intro z hz y hy hhist
  rcases hz with ⟨hz0, hz1⟩
  rcases hy with ⟨hy0, hy1⟩
  have hd : q ^ m ∣ y - z := prescribed_residue_unique P q hcop m
    (fun j => ceilingDigit P q (ceilingOrbit P q z j)) z y
    (fun _ _ => rfl) (fun j hj => (congrFun hhist ⟨j, hj⟩).symm)
  by_contra hne
  have hn : y - z ≠ 0 := by omega
  have hb := Int.le_abs_of_dvd hn hd
  have hlt : |y - z| < q ^ m := abs_lt.mpr ⟨by omega, by omega⟩
  exact hlt.not_ge hb

/-- Every family of allowed histories bounds the number of starts in an
arbitrary interval of at most one residue period. -/
theorem count_histories_in_interval (P q : ℤ) (hcop : IsCoprime P q)
    (m : ℕ) (a : ℤ) (L : ℕ) (hL : (L : ℤ) ≤ q ^ m)
    (F : Finset (Fin m → ℤ)) :
    ((Finset.Ico a (a + L)).filter fun z => digitHistory P q z m ∈ F).card ≤ F.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun z => digitHistory P q z m)
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro z hz y hy he
    apply digitHistory_injective_on_interval P q hcop m a L hL
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1) he

/-- The same history as a list of Boolean digits in base `P/2`. -/
def binaryHistory (P z : ℤ) (m : ℕ) : List Bool :=
  List.ofFn fun j : Fin m => decide (ceilingDigit P 2 (ceilingOrbit P 2 z j) = 1)

/-- Decode a list as an integer word, padding by zero outside its length. -/
def decodeBinary (m : ℕ) (w : List Bool) : Fin m → ℤ :=
  fun j => if w[j.val]?.getD false then 1 else 0

/-- The Boolean history keeps the complete arithmetic digit history. -/
theorem decode_binaryHistory (P z : ℤ) (m : ℕ) :
    decodeBinary m (binaryHistory P z m) = digitHistory P 2 z m := by
  funext j
  have hb := ceilingDigit_bounds P 2 (ceilingOrbit P 2 z j) (by norm_num)
  simp only [decodeBinary, binaryHistory, List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some,
    decide_eq_true_eq]
  dsimp [digitHistory]
  split_ifs <;> omega

/-- A uniform sparse count at the binary digit horizon. The genuinely stronger
power saving in `thm:sparse-horizon` still requires its Fourier argument. -/
theorem sparse_count_at_digit_horizon (P : ℤ) (hcop : IsCoprime P 2)
    (K m : ℕ) (a : ℤ) (L : ℕ) (hL : (L : ℤ) ≤ 2 ^ m) :
    ((Finset.Ico a (a + L)).filter fun z =>
      binaryHistory P z m ∈ sparseWords K 0 m).card ≤ sparseWordCount K m := by
  classical
  apply Finset.card_le_card_of_injOn (fun z => binaryHistory P z m)
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro z hz y hy he
    have hh := congrArg (decodeBinary m) he
    rw [decode_binaryHistory, decode_binaryHistory] at hh
    exact digitHistory_injective_on_interval P 2 hcop m a L hL
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1) hh

end DleenMath.IntervalEndpoints
