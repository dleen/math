import Langlands.HypersurfaceConstant.Hodge
import Langlands.HypersurfaceConstant.WitnessData

namespace Langlands.HypersurfaceConstant

open Finset

/-- A structurally recursive rising factorial for kernel evaluation. -/
def rising (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => rising a k * (a + k)

private theorem rising_eq (a k : ℕ) : rising a k = a.ascFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rising, ih, Nat.ascFactorial, Nat.mul_comm]

def seed (x : ℕ) : ℕ := rising (x + 1) 924 / rising 1 924

private theorem seed_eq (x : ℕ) : seed x = (x + 924).choose 924 := by
  rw [seed, rising_eq, rising_eq, Nat.one_ascFactorial, Nat.choose_eq_asc_factorial_div_factorial]

private theorem binomial_step (x : ℕ) :
    (x + 924).choose 924 * (x + 925) / (x + 1) = (x + 1 + 924).choose 924 := by
  have h := Nat.choose_mul_succ_eq (x + 924) 924
  rw [show x + 924 + 1 - 924 = x + 1 by omega,
    show x + 924 + 1 = x + 1 + 924 by omega] at h
  rw [show x + 925 = x + 1 + 924 by omega, h, Nat.mul_div_cancel _ (Nat.succ_pos _)]

private theorem weight_step (j : ℕ) :
    (925 : ℕ).choose j * (925 - j) / (j + 1) = (925 : ℕ).choose (j + 1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

/-- A single diagonal of the inclusion–exclusion sum. Consecutive binomial
arguments on the diagonal differ by one, so both binomials can be advanced
with one exact multiply and divide each. -/
def stepDiagonal (x value j weight : ℕ) : List ℤ → List ℤ
  | [] => []
  | h :: t =>
    let z : ℤ := (↑(value * weight) : ℤ)
    (if j % 2 = 0 then h + z else h - z) ::
      stepDiagonal (x + 1) (value * (x + 925) / (x + 1))
        (j + 1) (weight * (925 - j) / (j + 1)) t

def signedBinomials (x j : ℕ) : ℤ :=
  (-1 : ℤ)^j * ((925 : ℕ).choose j : ℤ) * ((x + 924).choose 924 : ℤ)

private theorem stepDiagonal_length (x v j w : ℕ) (xs : List ℤ) :
    (stepDiagonal x v j w xs).length = xs.length := by
  induction xs generalizing x v j w with
  | nil => rfl
  | cons h t ih => simp [stepDiagonal, ih]

private theorem minus_one_pow (j : ℕ) :
    (-1 : ℤ)^j = if j % 2 = 0 then 1 else -1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, ih]
    by_cases h : j % 2 = 0
    · simp [h, show (j + 1) % 2 ≠ 0 by omega]
    · simp [h, show (j + 1) % 2 = 0 by omega]

private theorem stepDiagonal_get (xs : List ℤ) (x j i : ℕ) (hi : i < xs.length) :
    (stepDiagonal x ((x + 924).choose 924) j ((925 : ℕ).choose j) xs)[i]'(by simpa [stepDiagonal_length]) =
      xs[i] + signedBinomials (x + i) (j + i) := by
  induction xs generalizing x j i with
  | nil => simp at hi
  | cons h t ih =>
    cases i with
    | zero =>
      simp only [stepDiagonal, List.getElem_cons_zero, Nat.add_zero, signedBinomials,
        minus_one_pow, Nat.cast_mul]
      split <;> ring
    | succ i =>
      simp only [stepDiagonal, List.getElem_cons_succ, binomial_step, weight_step]
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using
        ih (x + 1) (j + 1) i (by simpa using hi)

def fastChoose (n j : ℕ) : ℕ :=
  if j ≤ n then rising (n-j+1) j / rising 1 j else 0

private theorem fastChoose_eq (n j : ℕ) : fastChoose n j = n.choose j := by
  unfold fastChoose
  split_ifs with h
  · rw [rising_eq, rising_eq, Nat.one_ascFactorial, ← Nat.choose_eq_asc_factorial_div_factorial]
    rw [Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]

/-- Start partway through the columns to bound the kernel's working memory. -/
def updateDiagonal (start q : ℕ) (xs : List ℤ) : List ℤ :=
  let skip := q - start
  let j := start - q
  let x := 949 + 1874 * q + j
  xs.take skip ++ stepDiagonal x (seed x) j (fastChoose 925 j) (xs.drop skip)

private theorem updateDiagonal_length (start q : ℕ) (xs : List ℤ) :
    (updateDiagonal start q xs).length = xs.length := by
  simp [updateDiagonal, stepDiagonal_length]
  omega

def diagonalTerm (q b : ℕ) : ℤ :=
  if q ≤ b then signedBinomials (949 + 1874 * q + (b - q)) (b - q) else 0

private theorem updateDiagonal_get (start q : ℕ) (xs : List ℤ) (b : ℕ) (hb : b < xs.length) :
    (updateDiagonal start q xs)[b]'(by simpa [updateDiagonal_length]) =
      xs[b] + diagonalTerm q (start + b) := by
  unfold updateDiagonal diagonalTerm
  dsimp
  by_cases h : q ≤ start + b
  · rw [ite_eq_left h, List.getElem_append_right (by simp; omega)]
    have hlen : (xs.take (q - start)).length = q - start :=
      List.length_take_of_le (by omega)
    simp only [hlen, seed_eq, fastChoose_eq]
    have hx : b - (q - start) < (xs.drop (q - start)).length := by simp; omega
    rw [stepDiagonal_get _ _ _ _ hx, List.getElem_drop]
    congr 1
    · congr 1
      omega
    · congr 1 <;> omega
  · rw [ite_eq_right h, List.getElem_append_left (by simp; omega), List.getElem_take, add_zero]

def batchInclusion (start count : ℕ) : List ℤ :=
  (List.range (start + count)).foldl (fun xs q => updateDiagonal start q xs)
    (List.replicate count 0)

private theorem fold_diagonals_length (start : ℕ) (qs : List ℕ) (xs : List ℤ) :
    (qs.foldl (fun xs q => updateDiagonal start q xs) xs).length = xs.length := by
  induction qs generalizing xs with
  | nil => rfl
  | cons q qs ih => simp [ih, updateDiagonal_length]

private theorem fold_diagonals_get (start : ℕ) (qs : List ℕ) (xs : List ℤ) (b : ℕ)
    (hb : b < xs.length) :
    (qs.foldl (fun xs q => updateDiagonal start q xs) xs)[b]'(by simpa [fold_diagonals_length]) =
      xs[b] + (qs.map (fun q => diagonalTerm q (start + b))).sum := by
  induction qs generalizing xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simpa [updateDiagonal_length]),
      updateDiagonal_get _ _ _ _ hb, List.map_cons, List.sum_cons, add_assoc]

theorem batchInclusion_length (start count : ℕ) :
    (batchInclusion start count).length = count := by
  simp [batchInclusion, fold_diagonals_length]

theorem batchInclusion_get (start count b : ℕ) (hb : b < count) (hc : start + count ≤ 462) :
    (batchInclusion start count)[b]'(by rwa [batchInclusion_length]) =
      inclusionCoefficient 925 1873 (949 + 1874 * (start + b)) := by
  have hd : (949 + 1874 * (start + b)) / 1873 = start + b := by omega
  unfold batchInclusion
  rw [fold_diagonals_get _ _ _ _ (by simpa), List.getElem_replicate, zero_add]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [← sum_subset (range_mono (show start + b + 1 ≤ start + count by omega))]
  · unfold inclusionCoefficient
    rw [hd, ← sum_range_reflect]
    apply sum_congr rfl
    intro q hq
    have hq' := mem_range.mp hq
    rw [diagonalTerm, ite_eq_left (by omega)]
    unfold signedBinomials
    have hreflect : start + b - (start + b - q) = q := by omega
    have hindex : 949 + 1874 * (start + b - q) + q + 924 =
        924 + (949 + 1874 * (start + b) - q * 1873) := by omega
    simp only [Nat.add_sub_cancel, hreflect, hindex]
  · intro q hq hq'
    rw [diagonalTerm, ite_eq_right (by simp at hq'; omega)]

end Langlands.HypersurfaceConstant
