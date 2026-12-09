import Langlands.PrimeProfile

/-!
# Separation of the four seam charge roots

The charges in the middle coordinate are `x+1`, `x+5`, `x+10`, and
`3x+1`, in the order `b,d,c,z` of `PrimeProfile.charge`.  A word starting
with the actual middle departures `10` cannot carry any of their four roots
to another one.  The proof uses the actual dyadic word cylinder, including
the rational root `-1/3`; it never assigns that root arbitrary branches.
-/

namespace Langlands.SeamChargeSeparation

open Collatz.SeamAffineWord

/-- Coefficients of the four unscaled charges in the seam middle. -/
def slope (i : Fin 4) : ℤ := ![1, 1, 1, 3] i
def offset (i : Fin 4) : ℤ := ![1, 5, 10, 1] i
def middleCharge (i : Fin 4) (x : ℤ) : ℤ := slope i * x + offset i

theorem slope_pos (i : Fin 4) : 0 < slope i := by
  fin_cases i <;> norm_num [slope]

theorem offset_pos (i : Fin 4) : 0 < offset i := by
  fin_cases i <;> norm_num [offset]

/-- All denominators in the affine word are powers of two, hence are
coprime to the denominator of the exceptional root `-1/3`. -/
theorem wordP_coprime_three (w : Word) : IsCoprime (wordP w) (3 : ℤ) := by
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  simpa [wordP] using (hc.pow_left (m := w.length))

theorem wordP_coprime_slope (w : Word) (i : Fin 4) :
    IsCoprime (wordP w) (slope i) := by
  fin_cases i <;> simp [slope, wordP_coprime_three, isCoprime_one_right]

/-- None of the three integral charge roots can legally begin with `10`. -/
theorem integer_roots_cannot_begin_ten (w : Word) (x : ℤ)
    (hx : x = -1 ∨ x = -5 ∨ x = -10) :
    ¬ Admissible (true :: false :: w) x := by
  rcases hx with rfl | rfl | rfl <;>
    norm_num [Admissible, shortcut, Collatz.DReflection.U, Int.even_iff, Int.odd_iff]

/-- A dyadically integral endpoint would place an integral charge root in
the actual word cylinder, which contradicts the initial `10`. -/
theorem integer_charge_not_in_cylinder (v : Word) (i : Fin 4) (hi : i ≠ 3) :
    ¬ wordP (true :: false :: v) ∣
      slope i * wordC (true :: false :: v) - wordQ (true :: false :: v) * offset i := by
  intro hd
  have hs : slope i = 1 := by
    fin_cases i <;> simp_all [slope]
  have ho : offset i = 1 ∨ offset i = 5 ∨ offset i = 10 := by
    fin_cases i <;> simp_all [offset]
  have ha : Admissible (true :: false :: v) (-offset i) := by
    apply (admissible_iff_dvd _ _).2
    convert hd using 1
    rw [hs]
    ring
  apply integer_roots_cannot_begin_ten v (-offset i) _ ha
  rcases ho with h | h | h <;> simp [h]

/-- If the dyadic cylinder carries `-1/3`, the first odd departure is zero;
the remaining admissible suffix is the actual zero orbit. -/
theorem negative_third_cylinder_zero (v : Word)
    (h : wordP (true :: v) ∣ 3 * wordC (true :: v) - wordQ (true :: v)) :
    3 * wordC (true :: v) - wordQ (true :: v) = 0 := by
  have hd : wordP v ∣ 3 * wordC v := by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    rw [wordP_cons, wordQ_cons, wordC_cons] at hk
    simp only [letterMultiplier, letterOffset, if_true] at hk
    nlinarith [hk]
  have hc : wordP v ∣ wordC v := (wordP_coprime_three v).dvd_of_dvd_mul_left hd
  have ha : Admissible v 0 := (admissible_iff_dvd v 0).2 (by simpa using hc)
  have hzero : (shortcut^[v.length]) 0 = 0 :=
    Function.iterate_fixed (Collatz.DReflection.U_zero 3 1) v.length
  have hv := integer_affine v 0 ha
  rw [hzero] at hv
  have hc0 : wordC v = 0 := by simpa using hv.symm
  rw [wordC_cons, wordQ_cons, hc0]
  norm_num [letterMultiplier, letterOffset]

/-- The resultant of the source charge and the target charge after `w`. -/
def localDet (w : Word) (i j : Fin 4) : ℤ :=
  slope i * slope j * wordC w - slope j * wordQ w * offset i +
    slope i * wordP w * offset j

/-- A word beginning with a literal `10` separates every one of the four
source roots from every one of the four target roots. -/
theorem localDet_ne_zero (v : Word) (i j : Fin 4) :
    localDet (true :: false :: v) i j ≠ 0 := by
  intro hdet
  let w : Word := true :: false :: v
  have hg : slope j * (slope i * wordC w - wordQ w * offset i) +
      slope i * wordP w * offset j = 0 := by
    dsimp [localDet, w] at hdet ⊢
    linear_combination hdet
  have hp : wordP w ∣ slope j * (slope i * wordC w - wordQ w * offset i) := by
    refine ⟨-(slope i * offset j), ?_⟩
    linear_combination hg
  have hd : wordP w ∣ slope i * wordC w - wordQ w * offset i :=
    (wordP_coprime_slope w j).dvd_of_dvd_mul_left hp
  by_cases hi : i = 3
  · subst i
    have hd' : wordP (true :: false :: v) ∣
        3 * wordC (true :: false :: v) - wordQ (true :: false :: v) := by
      simpa [w, slope, offset] using hd
    have hz := negative_third_cylinder_zero (false :: v) hd'
    have hpositive : 0 < (3 : ℤ) * wordP w * offset j := by
      have hw := wordP_pos w
      have hj := offset_pos j
      positivity
    have hs3 : slope (3 : Fin 4) = 3 := by decide
    have ho3 : offset (3 : Fin 4) = 1 := by decide
    simp only [hs3, ho3, mul_one] at hg
    have hz' : 3 * wordC w - wordQ w = 0 := by simpa [w] using hz
    have hzero : 3 * wordP w * offset j = 0 := by
      simpa only [hz', mul_zero, zero_add] using hg
    exact (ne_of_gt hpositive) hzero
  · exact integer_charge_not_in_cylinder v i hi (by simpa [w] using hd)

/-- The form whose divisibility would place a source root in the word
cylinder. -/
def zeroDet (w : Word) (i : Fin 4) : ℤ :=
  slope i * wordC w - wordQ w * offset i

/-- The three integral charge roots cannot reach zero through an actual
word beginning with `10`.  The fourth root `-1/3` is excluded on purpose. -/
theorem zeroDet_ne_zero (v : Word) (i : Fin 4) (hi : i ≠ 3) :
    zeroDet (true :: false :: v) i ≠ 0 := by
  intro h
  apply integer_charge_not_in_cylinder v i hi
  unfold zeroDet at h
  rw [h]
  exact dvd_zero _

/-- Numerator of a middle charge as a linear form in the source coordinate. -/
def initialSlope (u : Word) (i : Fin 4) : ℤ := slope i * wordQ u
def initialOffset (u : Word) (i : Fin 4) : ℤ :=
  slope i * wordC u + offset i * wordP u
def initialNumerator (u : Word) (i : Fin 4) (n : ℤ) : ℤ :=
  initialSlope u i * n + initialOffset u i

theorem initialSlope_pos (u : Word) (i : Fin 4) : 0 < initialSlope u i := by
  exact mul_pos (slope_pos i) (wordQ_pos u)

/-- The numerator really is the unscaled middle charge at the actual clock,
with its fixed positive denominator `wordP u`. -/
theorem actual_middle_charge_numerator (u : Word) (i : Fin 4) (n : ℤ)
    (hu : Admissible u n) :
    wordP u * middleCharge i ((shortcut^[u.length]) n) = initialNumerator u i n := by
  have h := integer_affine u n hu
  unfold middleCharge initialNumerator initialSlope initialOffset
  linear_combination (slope i) * h

/-- The factor relating our integral middle-coordinate forms to twice the
four `PrimeProfile` charges, in their common order `b,d,c,z`. -/
def doubleFactor (i : Fin 4) : ℤ := ![1, 1, 2, 1] i

theorem twice_charge_eq_middleCharge (i : Fin 4) (x : ℤ) (hx : Odd x) :
    2 * PrimeProfile.charge i ((x + 1) / 2) = doubleFactor i * middleCharge i x := by
  obtain ⟨k, hk⟩ := hx
  fin_cases i <;> simp [PrimeProfile.charge, doubleFactor, middleCharge, slope, offset] <;>
    omega

/-- Resultant of two source-coordinate charge numerators. -/
def initialDet (u v : Word) (i j : Fin 4) : ℤ :=
  initialSlope u i * initialOffset v j - initialSlope v j * initialOffset u i

theorem initialDet_append (u w : Word) (i j : Fin 4) :
    initialDet u (u ++ w) i j = wordQ u * wordP u * localDet w i j := by
  unfold initialDet initialSlope initialOffset localDet
  rw [wordQ_append, wordC_append, wordP_append]
  ring

theorem initialDet_same (u : Word) (i j : Fin 4) :
    initialDet u u i j =
      wordQ u * wordP u * (slope i * offset j - slope j * offset i) := by
  unfold initialDet initialSlope initialOffset
  ring

theorem same_middle_det_ne_zero (i j : Fin 4) (hij : i ≠ j) :
    slope i * offset j - slope j * offset i ≠ 0 := by
  revert i j
  decide

theorem initialDet_same_ne_zero (u : Word) (i j : Fin 4) (hij : i ≠ j) :
    initialDet u u i j ≠ 0 := by
  rw [initialDet_same]
  exact mul_ne_zero (mul_ne_zero (wordQ_pos u).ne' (wordP_pos u).ne')
    (same_middle_det_ne_zero i j hij)

theorem initialDet_append_ne_zero (u v : Word) (i j : Fin 4) :
    initialDet u (u ++ (true :: false :: v)) i j ≠ 0 := by
  rw [initialDet_append]
  exact mul_ne_zero (mul_ne_zero (wordQ_pos u).ne' (wordP_pos u).ne')
    (localDet_ne_zero v i j)

/-- The unique rational root of a source-coordinate charge numerator. -/
def initialRoot (u : Word) (i : Fin 4) : ℚ :=
  -(initialOffset u i : ℚ) / (initialSlope u i : ℚ)

theorem initialRoot_zero (u : Word) (i : Fin 4) :
    (initialSlope u i : ℚ) * initialRoot u i + initialOffset u i = 0 := by
  have h : (initialSlope u i : ℚ) ≠ 0 := by exact_mod_cast (initialSlope_pos u i).ne'
  unfold initialRoot
  field_simp
  ring

theorem initialRoot_ne_of_det_ne_zero (u v : Word) (i j : Fin 4)
    (hdet : initialDet u v i j ≠ 0) : initialRoot u i ≠ initialRoot v j := by
  intro heq
  have ha : (initialSlope u i : ℚ) ≠ 0 := by exact_mod_cast (initialSlope_pos u i).ne'
  have hb : (initialSlope v j : ℚ) ≠ 0 := by exact_mod_cast (initialSlope_pos v j).ne'
  change -(initialOffset u i : ℚ) / (initialSlope u i : ℚ) =
    -(initialOffset v j : ℚ) / (initialSlope v j : ℚ) at heq
  have hm := (div_eq_div_iff ha hb).mp heq
  apply hdet
  have hz : (initialDet u v i j : ℚ) = 0 := by
    push_cast [initialDet]
    linear_combination hm
  exact_mod_cast hz

/-- Source-root separation, for two distinct charges at one site. -/
theorem initialRoot_same_ne (u : Word) (i j : Fin 4) (hij : i ≠ j) :
    initialRoot u i ≠ initialRoot u j :=
  initialRoot_ne_of_det_ne_zero _ _ _ _ (initialDet_same_ne_zero u i j hij)

/-- Source-root separation across any two prefixes whose intervening word
starts with the actual `10` middle departures. -/
theorem initialRoot_append_ne (u v : Word) (i j : Fin 4) :
    initialRoot u i ≠ initialRoot (u ++ (true :: false :: v)) j :=
  initialRoot_ne_of_det_ne_zero _ _ _ _ (initialDet_append_ne_zero u v i j)

/-- Every prefix of an admitted word is admitted at the same source. -/
theorem admissible_append_left (u v : Word) (n : ℤ)
    (h : Admissible (u ++ v) n) : Admissible u n := by
  induction u generalizing n with
  | nil => trivial
  | cons b u ih =>
      exact ⟨h.1, ih (shortcut n) h.2⟩

/-- The charge as an affine function of the terminal coordinate of a fixed
word.  The denominator is fixed and strictly positive. -/
def terminalSlope (full u : Word) (i : Fin 4) : ℤ :=
  initialSlope u i * wordP full
def terminalOffset (full u : Word) (i : Fin 4) : ℤ :=
  initialOffset u i * wordQ full - initialSlope u i * wordC full
def terminalDenom (full u : Word) : ℤ := wordQ full * wordP u
def terminalNumerator (full u : Word) (i : Fin 4) (t : ℤ) : ℤ :=
  terminalSlope full u i * t + terminalOffset full u i

theorem terminalSlope_pos (full u : Word) (i : Fin 4) : 0 < terminalSlope full u i :=
  mul_pos (initialSlope_pos u i) (wordP_pos full)

theorem terminalDenom_pos (full u : Word) : 0 < terminalDenom full u :=
  mul_pos (wordQ_pos full) (wordP_pos u)

theorem actual_terminal_charge_numerator (u v : Word) (i : Fin 4) (n : ℤ)
    (h : Admissible (u ++ v) n) :
    terminalDenom (u ++ v) u * middleCharge i ((shortcut^[u.length]) n) =
      terminalNumerator (u ++ v) u i ((shortcut^[(u ++ v).length]) n) := by
  have hpre := actual_middle_charge_numerator u i n (admissible_append_left u v n h)
  have hfull := integer_affine (u ++ v) n h
  unfold initialNumerator at hpre
  unfold terminalDenom terminalNumerator terminalSlope terminalOffset
  linear_combination wordQ (u ++ v) * hpre - initialSlope u i * hfull

/-- The constant term in the terminal coordinate is controlled exactly by
the remaining suffix, so its nonvanishing is a true word-cylinder fact. -/
theorem terminalOffset_append (u v : Word) (i : Fin 4) :
    terminalOffset (u ++ v) u i = -(wordQ u * wordP u * zeroDet v i) := by
  unfold terminalOffset initialOffset initialSlope zeroDet
  rw [wordQ_append, wordC_append]
  ring

theorem terminalOffset_ne_zero (u v : Word) (i : Fin 4) (hi : i ≠ 3) :
    terminalOffset (u ++ (true :: false :: v)) u i ≠ 0 := by
  rw [terminalOffset_append]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (wordQ_pos u).ne' (wordP_pos u).ne')
    (zeroDet_ne_zero v i hi))

/-- A common terminal coordinate changes all pairwise resultants by the
same nonzero scaling. -/
def terminalDet (full u v : Word) (i j : Fin 4) : ℤ :=
  terminalSlope full u i * terminalOffset full v j -
    terminalSlope full v j * terminalOffset full u i

theorem terminalDet_eq (full u v : Word) (i j : Fin 4) :
    terminalDet full u v i j = wordP full * wordQ full * initialDet u v i j := by
  unfold terminalDet terminalSlope terminalOffset initialDet
  ring

theorem terminalDet_ne_zero_of_initialDet_ne_zero (full u v : Word) (i j : Fin 4)
    (h : initialDet u v i j ≠ 0) : terminalDet full u v i j ≠ 0 := by
  rw [terminalDet_eq]
  exact mul_ne_zero (mul_ne_zero (wordP_pos full).ne' (wordQ_pos full).ne') h

/-- A divisor shared by two terminal numerators divides their fixed
resultant; it need not be prime. -/
theorem terminalDet_dvd_of_shared (full u v : Word) (i j : Fin 4) (t d : ℤ)
    (hi : d ∣ terminalNumerator full u i t) (hj : d ∣ terminalNumerator full v j t) :
    d ∣ terminalDet full u v i j := by
  have heq : terminalSlope full u i * terminalNumerator full v j t -
      terminalSlope full v j * terminalNumerator full u i t = terminalDet full u v i j := by
    unfold terminalNumerator terminalDet
    ring
  rw [← heq]
  exact dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hi _)

/-- A complete `110` occurrence is indexed by the clock of its middle bit.
The option-valued indexing also requires all three bits to lie in the word. -/
def CompleteMiddle (w : Word) (t : ℕ) : Prop :=
  0 < t ∧ w[t - 1]? = some true ∧ w[t]? = some true ∧ w[t + 1]? = some false

theorem completeMiddle_lt_length (w : Word) (t : ℕ) (ht : CompleteMiddle w t) :
    t < w.length := by
  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp ht.2.2.1
  exact h

/-- The suffix at any complete middle begins with the actual `10` bits. -/
theorem completeMiddle_drop_ten (w : Word) (t : ℕ) (ht : CompleteMiddle w t) :
    w.drop t = true :: false :: w.drop (t + 2) := by
  obtain ⟨h₀, h₀eq⟩ := List.getElem?_eq_some_iff.mp ht.2.2.1
  obtain ⟨h₁, h₁eq⟩ := List.getElem?_eq_some_iff.mp ht.2.2.2
  rw [List.drop_eq_getElem_cons h₀, List.drop_eq_getElem_cons h₁, h₀eq, h₁eq]

/-- Distinct complete middles cannot be one clock apart: the first demands
an even bit where the second demands an odd bit. -/
theorem completeMiddle_gap (w : Word) (i j : ℕ)
    (hi : CompleteMiddle w i) (hj : CompleteMiddle w j) (hij : i < j) : i + 2 ≤ j := by
  by_contra h
  have heq : j = i + 1 := by omega
  have hf := hi.2.2.2
  have ht := hj.2.2.1
  rw [heq, hf] at ht
  contradiction

/-- Any two chronologically ordered complete middles have a prefix gap
whose first two bits are `10`. -/
theorem completeMiddle_prefix_split (w : Word) (i j : ℕ)
    (hi : CompleteMiddle w i) (hj : CompleteMiddle w j) (hij : i < j) :
    ∃ v : Word, w.take j = w.take i ++ (true :: false :: v) := by
  have hgap := completeMiddle_gap w i j hi hj hij
  refine ⟨(w.drop (i + 2)).take (j - (i + 2)), ?_⟩
  have hseg : (w.drop i).take (2 + (j - (i + 2))) =
      true :: false :: (w.drop (i + 2)).take (j - (i + 2)) := by
    rw [List.take_add, completeMiddle_drop_ten w i hi]
    simp
  calc
    w.take j = w.take (i + (2 + (j - (i + 2)))) := by congr 1; omega
    _ = w.take i ++ (w.drop i).take (2 + (j - (i + 2))) := List.take_add
    _ = w.take i ++ (true :: false :: (w.drop (i + 2)).take (j - (i + 2))) := by
      rw [hseg]

/-- Every pair of distinct site/charge labels has a nonzero source
resultant, including different charges at the same middle. -/
theorem completeMiddle_initialDet_ne_zero (w : Word) (i j : ℕ)
    (hi : CompleteMiddle w i) (hj : CompleteMiddle w j) (a b : Fin 4)
    (hij : (i, a) ≠ (j, b)) :
    initialDet (w.take i) (w.take j) a b ≠ 0 := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨v, hv⟩ := completeMiddle_prefix_split w i j hi hj hlt
    rw [hv]
    exact initialDet_append_ne_zero (w.take i) v a b
  · subst j
    have hab : a ≠ b := by
      intro h
      apply hij
      subst b
      rfl
    exact initialDet_same_ne_zero (w.take i) a b hab
  · obtain ⟨v, hv⟩ := completeMiddle_prefix_split w j i hj hi hgt
    have hs : initialDet (w.take i) (w.take j) a b =
        -initialDet (w.take j) (w.take i) b a := by
      unfold initialDet
      ring
    rw [hs, hv]
    exact neg_ne_zero.mpr (initialDet_append_ne_zero (w.take j) v b a)

/-- The rational zeros of all four source-coordinate forms are pairwise
distinct across every complete `110` middle in the finite word. -/
theorem completeMiddle_initialRoot_ne (w : Word) (i j : ℕ)
    (hi : CompleteMiddle w i) (hj : CompleteMiddle w j) (a b : Fin 4)
    (hij : (i, a) ≠ (j, b)) :
    initialRoot (w.take i) a ≠ initialRoot (w.take j) b :=
  initialRoot_ne_of_det_ne_zero _ _ _ _
    (completeMiddle_initialDet_ne_zero w i j hi hj a b hij)

/-- The same exact separation holds after switching every numerator to one
common terminal coordinate. -/
theorem completeMiddle_terminalDet_ne_zero (w : Word) (i j : ℕ)
    (hi : CompleteMiddle w i) (hj : CompleteMiddle w j) (a b : Fin 4)
    (hij : (i, a) ≠ (j, b)) :
    terminalDet w (w.take i) (w.take j) a b ≠ 0 :=
  terminalDet_ne_zero_of_initialDet_ne_zero w _ _ a b
    (completeMiddle_initialDet_ne_zero w i j hi hj a b hij)

/-- At any complete middle, the terminal-coordinate constant terms for the
three integral-root charges are nonzero. -/
theorem completeMiddle_terminalOffset_ne_zero (w : Word) (i : ℕ)
    (hi : CompleteMiddle w i) (a : Fin 4) (ha : a ≠ 3) :
    terminalOffset w (w.take i) a ≠ 0 := by
  have hd := completeMiddle_drop_ten w i hi
  have h := terminalOffset_ne_zero (w.take i) (w.drop (i + 2)) a ha
  rw [← hd, List.take_append_drop] at h
  exact h

/-- The source-coordinate form is the actual charge at every complete
middle of an admitted finite word. -/
theorem completeMiddle_actual_initial_numerator (w : Word) (i : ℕ)
    (hi : CompleteMiddle w i) (a : Fin 4) (n : ℤ) (hword : Admissible w n) :
    wordP (w.take i) * middleCharge a ((shortcut^[i]) n) =
      initialNumerator (w.take i) a n := by
  have hlen : (w.take i).length = i := by
    simp [List.length_take, Nat.min_eq_left (le_of_lt (completeMiddle_lt_length w i hi))]
  have hpre : Admissible (w.take i) n :=
    admissible_append_left _ _ n (by simpa using hword : Admissible (w.take i ++ w.drop i) n)
  simpa only [hlen] using actual_middle_charge_numerator (w.take i) a n hpre

/-- On the same actual trajectory, the terminal-coordinate numerator has a
fixed positive denominator and is evaluated at the literal word endpoint. -/
theorem completeMiddle_actual_terminal_numerator (w : Word) (i : ℕ)
    (hi : CompleteMiddle w i) (a : Fin 4) (n : ℤ) (hword : Admissible w n) :
    terminalDenom w (w.take i) * middleCharge a ((shortcut^[i]) n) =
      terminalNumerator w (w.take i) a ((shortcut^[w.length]) n) := by
  have hlen : (w.take i).length = i := by
    simp [List.length_take, Nat.min_eq_left (le_of_lt (completeMiddle_lt_length w i hi))]
  have hword' : Admissible (w.take i ++ w.drop i) n := by simpa using hword
  have h := actual_terminal_charge_numerator (w.take i) (w.drop i) a n hword'
  simpa only [List.take_append_drop, hlen] using h

/-- The suffix of an admitted word is admitted at the matching actual
shortcut clock. -/
theorem admissible_append_right (u v : Word) (n : ℤ)
    (h : Admissible (u ++ v) n) :
    Admissible v ((shortcut^[u.length]) n) := by
  induction u generalizing n with
  | nil => simpa using h
  | cons b u ih =>
      have ht := ih (shortcut n) h.2
      simpa only [List.length_cons, Function.iterate_succ_apply] using ht

/-- A complete middle is an odd actual state, not merely a marked formal
position in the word. -/
theorem completeMiddle_actual_odd (w : Word) (i : ℕ)
    (hi : CompleteMiddle w i) (n : ℤ) (hword : Admissible w n) :
    Odd ((shortcut^[i]) n) := by
  have hlen : (w.take i).length = i := by
    simp [List.length_take, Nat.min_eq_left (le_of_lt (completeMiddle_lt_length w i hi))]
  have hword' : Admissible (w.take i ++ w.drop i) n := by simpa using hword
  have hd := admissible_append_right (w.take i) (w.drop i) n hword'
  rw [hlen, completeMiddle_drop_ten w i hi] at hd
  exact of_decide_eq_true hd.1

theorem doubleFactor_pos (i : Fin 4) : 0 < doubleFactor i := by
  fin_cases i <;> norm_num [doubleFactor]

/-- Positive natural slope, integral intercept, and positive natural
denominator for the literal `PrimeProfile` charge in terminal coordinates. -/
def terminalChargeSlope (w : Word) (t : ℕ) (i : Fin 4) : ℕ :=
  (doubleFactor i * terminalSlope w (w.take t) i).toNat
def terminalChargeOffset (w : Word) (t : ℕ) (i : Fin 4) : ℤ :=
  doubleFactor i * terminalOffset w (w.take t) i
def terminalChargeDenom (w : Word) (t : ℕ) (_i : Fin 4) : ℕ :=
  (2 * terminalDenom w (w.take t)).toNat

theorem terminalChargeSlope_cast (w : Word) (t : ℕ) (i : Fin 4) :
    (terminalChargeSlope w t i : ℤ) = doubleFactor i * terminalSlope w (w.take t) i := by
  exact Int.toNat_of_nonneg (le_of_lt (mul_pos (doubleFactor_pos i) (terminalSlope_pos _ _ i)))

theorem terminalChargeSlope_pos (w : Word) (t : ℕ) (i : Fin 4) :
    0 < terminalChargeSlope w t i := by
  exact Int.pos_iff_toNat_pos.mp (mul_pos (doubleFactor_pos i) (terminalSlope_pos _ _ i))

theorem terminalChargeDenom_cast (w : Word) (t : ℕ) (i : Fin 4) :
    (terminalChargeDenom w t i : ℤ) = 2 * terminalDenom w (w.take t) := by
  exact Int.toNat_of_nonneg (le_of_lt (by have := terminalDenom_pos w (w.take t); positivity))

theorem terminalChargeDenom_pos (w : Word) (t : ℕ) (i : Fin 4) :
    0 < terminalChargeDenom w t i := by
  apply Int.pos_iff_toNat_pos.mp
  have := terminalDenom_pos w (w.take t)
  positivity

theorem completeMiddle_terminalChargeOffset_ne_zero (w : Word) (i : ℕ)
    (hi : CompleteMiddle w i) (a : Fin 4) (ha : a ≠ 3) :
    terminalChargeOffset w i a ≠ 0 :=
  mul_ne_zero (doubleFactor_pos a).ne' (completeMiddle_terminalOffset_ne_zero w i hi a ha)

/-- The determinant orientation here matches the private-prime supply
interface: `a_j*b_i - a_i*b_j`. -/
theorem completeMiddle_terminalChargeDet_ne_zero (w : Word) (i j : ℕ)
    (hi : CompleteMiddle w i) (hj : CompleteMiddle w j) (a b : Fin 4)
    (hij : (i, a) ≠ (j, b)) :
    (terminalChargeSlope w j b : ℤ) * terminalChargeOffset w i a -
      (terminalChargeSlope w i a : ℤ) * terminalChargeOffset w j b ≠ 0 := by
  rw [terminalChargeSlope_cast, terminalChargeSlope_cast]
  unfold terminalChargeOffset
  have hdet := completeMiddle_terminalDet_ne_zero w i j hi hj a b hij
  have hnz : doubleFactor a * doubleFactor b * terminalDet w (w.take i) (w.take j) a b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (doubleFactor_pos a).ne' (doubleFactor_pos b).ne') hdet
  have heq : doubleFactor a * doubleFactor b * terminalDet w (w.take i) (w.take j) a b =
      -((doubleFactor b * terminalSlope w (w.take j) b) *
          (doubleFactor a * terminalOffset w (w.take i) a) -
        (doubleFactor a * terminalSlope w (w.take i) a) *
          (doubleFactor b * terminalOffset w (w.take j) b)) := by
    unfold terminalDet
    ring
  intro hz
  apply hnz
  rw [heq, hz]
  rfl

/-- Exact integral identity for each literal charge, with fixed natural
slope and denominator and the literal terminal state. -/
theorem completeMiddle_actual_terminal_charge_integer (w : Word) (i : ℕ)
    (hi : CompleteMiddle w i) (a : Fin 4) (n : ℤ) (hword : Admissible w n) :
    (terminalChargeDenom w i a : ℤ) *
        PrimeProfile.charge a (((shortcut^[i]) n + 1) / 2) =
      (terminalChargeSlope w i a : ℤ) * ((shortcut^[w.length]) n) +
        terminalChargeOffset w i a := by
  have ho := completeMiddle_actual_odd w i hi n hword
  have ht := twice_charge_eq_middleCharge a ((shortcut^[i]) n) ho
  have hn := completeMiddle_actual_terminal_numerator w i hi a n hword
  unfold terminalNumerator at hn
  rw [terminalChargeDenom_cast, terminalChargeSlope_cast]
  unfold terminalChargeOffset
  linear_combination terminalDenom w (w.take i) * ht + doubleFactor a * hn

/-- The same exact charge identity as a rational affine ratio. -/
theorem completeMiddle_actual_terminal_charge_rat (w : Word) (i : ℕ)
    (hi : CompleteMiddle w i) (a : Fin 4) (n : ℤ) (hword : Admissible w n) :
    (PrimeProfile.charge a (((shortcut^[i]) n + 1) / 2) : ℚ) =
      ((terminalChargeSlope w i a : ℚ) * (((shortcut^[w.length]) n : ℤ) : ℚ) +
        (terminalChargeOffset w i a : ℚ)) / (terminalChargeDenom w i a : ℚ) := by
  have hd : (terminalChargeDenom w i a : ℚ) ≠ 0 := by
    exact_mod_cast (terminalChargeDenom_pos w i a).ne'
  apply (eq_div_iff hd).2
  have h := completeMiddle_actual_terminal_charge_integer w i hi a n hword
  have hr : (terminalChargeDenom w i a : ℚ) *
        (PrimeProfile.charge a (((shortcut^[i]) n + 1) / 2) : ℚ) =
      (terminalChargeSlope w i a : ℚ) * (((shortcut^[w.length]) n : ℤ) : ℚ) +
        (terminalChargeOffset w i a : ℚ) := by exact_mod_cast h
  simpa [mul_comm] using hr

end Langlands.SeamChargeSeparation
