import Collatz.N04RawL2
import Collatz.N04ExponentInjective

/-!
# High-level-bit arithmetic for the literal N04 raw maps

The exact one-step difference recurrence retains the actual parity selector.
Its word induction proves that sufficiently precise offset differences keep
the two selectors equal. An elementary squaring induction supplies the precise
odd quotient in the exponent difference for a power-of-two level translation.

The endpoint character-flip identity and its L2 application remain separate
obligations; this module does not assume them or assert them proved.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Collatz.ShortcutPair

def rawStep (b : Bool) (z : RawState) : RawState := if b then raw1 z else raw0 z

def rawWord : List Bool → RawState → RawState
  | [], z => z
  | b :: w, z => rawWord w (rawStep b z)

def rawMultiplier (p b : Bool) : Z2 := if p.xor b then 3 else 1

def rawConstant (p b : Bool) : Z2 := if p.xor b then 1 else 0

def injectionLevel (s : Z2) (p : Bool) : Z2 := s - if p then 1 else 0

/-- The cleared-denominator equation of the actual selected raw branch. -/
theorem two_mul_rawStep (b : Bool) (s D : Z2) :
    2 * (rawStep b (s, D)).2 =
      rawMultiplier (parityP D) b * D + rawConstant (parityP D) b -
        if b then threePow (injectionLevel s (parityP D)) else 0 := by
  cases b <;> cases hD : parityP D
  · simpa [rawStep, rawMultiplier, rawConstant, hD] using two_mul_raw0_even s D hD
  · simpa [rawStep, rawMultiplier, rawConstant, hD] using two_mul_raw0_odd s D hD
  · simpa [rawStep, rawMultiplier, rawConstant, injectionLevel, hD] using
      two_mul_raw1_even s D hD
  · simpa [rawStep, rawMultiplier, rawConstant, injectionLevel, hD] using
      two_mul_raw1_odd s D hD

/-- Equal input offset parity gives exactly equal level increments. -/
theorem rawStep_level_translation (b : Bool) (s delta D E : Z2)
    (hpar : parityP E = parityP D) :
    (rawStep b (s + delta, E)).1 = (rawStep b (s, D)).1 + delta := by
  cases b <;> cases hD : parityP D
  all_goals have hE : parityP E = _ := hpar.trans hD
  all_goals simp [rawStep, raw0, raw1, hD, hE]
  all_goals ring

/-- Exact offset-difference recurrence, including the injected exponent term. -/
theorem rawStep_offset_difference (b : Bool) (s delta D E : Z2)
    (hpar : parityP E = parityP D) :
    2 * ((rawStep b (s + delta, E)).2 - (rawStep b (s, D)).2) =
      rawMultiplier (parityP D) b * (E - D) -
        if b then threePow (injectionLevel s (parityP D)) * (threePow delta - 1)
        else 0 := by
  rw [mul_sub, two_mul_rawStep, two_mul_rawStep]
  simp only [hpar]
  have he : injectionLevel (s + delta) (parityP D) =
      injectionLevel s (parityP D) + delta := by
    unfold injectionLevel
    ring
  rw [he, threePow_add]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

lemma parityP_eq_of_two_dvd_sub {D E : Z2} (h : (2 : Z2) ∣ E - D) :
    parityP E = parityP D := by
  have hm := (two_dvd_iff_parityHom (E - D)).mp h
  rw [map_sub] at hm
  have he : parityHom E = parityHom D := sub_eq_zero.mp hm
  simp only [parityP, he]

lemma cancel_two_dyadic_dvd (k : ℕ) {x : Z2}
    (hx : (2 : Z2) ^ (k + 1) ∣ 2 * x) : (2 : Z2) ^ k ∣ x := by
  rcases hx with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  calc
    2 * x = (2 : Z2) ^ (k + 1) * a := ha
    _ = 2 * ((2 : Z2) ^ k * a) := by rw [pow_succ]; ring

/-- One literal common-bit step loses at most one dyadic digit. -/
theorem rawStep_dyadic_transport (b : Bool) (k : ℕ) (s delta D E : Z2)
    (hD : (2 : Z2) ^ (k + 1) ∣ E - D)
    (hdelta : (2 : Z2) ^ (k + 1) ∣ threePow delta - 1) :
    (rawStep b (s + delta, E)).1 = (rawStep b (s, D)).1 + delta ∧
      (2 : Z2) ^ k ∣ (rawStep b (s + delta, E)).2 - (rawStep b (s, D)).2 := by
  have hpar : parityP E = parityP D :=
    parityP_eq_of_two_dvd_sub ((dvd_pow_self (2 : Z2) (by omega)).trans hD)
  refine ⟨rawStep_level_translation b s delta D E hpar, ?_⟩
  apply cancel_two_dyadic_dvd k
  rw [rawStep_offset_difference b s delta D E hpar]
  apply dvd_sub (dvd_mul_of_dvd_right hD _)
  cases b
  · simp
  · exact dvd_mul_of_dvd_right hdelta _

@[simp] theorem parityHom_rawMultiplier (p b : Bool) : parityHom (rawMultiplier p b) = 1 := by
  cases p <;> cases b <;> norm_num [rawMultiplier, map_ofNat] <;> decide

/-- The normalized one-step quotient, before reducing its parity. -/
theorem rawStep_scaled_offset_difference (b : Bool) (k : ℕ) (s delta D E u v : Z2)
    (hD : E - D = (2 : Z2) ^ (k + 1) * u)
    (hdelta : threePow delta - 1 = (2 : Z2) ^ (k + 1) * v) :
    (rawStep b (s + delta, E)).2 - (rawStep b (s, D)).2 =
      (2 : Z2) ^ k * (rawMultiplier (parityP D) b * u -
        if b then threePow (injectionLevel s (parityP D)) * v else 0) := by
  have hpar : parityP E = parityP D :=
    parityP_eq_of_two_dvd_sub
      ((dvd_pow_self (2 : Z2) (by omega)).trans ⟨u, hD⟩)
  apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
  rw [rawStep_offset_difference b s delta D E hpar, hD, hdelta]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, pow_succ] <;> ring

lemma normalized_transport_parity (p b : Bool) (s u a : Z2) :
    parityHom (rawMultiplier p b * u -
      if b then threePow (injectionLevel s p) * (2 * a) else 0) = parityHom u := by
  have h2 : parityHom (2 : Z2) = 0 := by rw [map_ofNat]; decide
  cases b <;> simp [map_sub, map_mul, h2]

/-- Later injections do not change the normalized leading offset bit.
The exponent difference has one more digit than the initial offset difference. -/
theorem rawWord_scaled_difference (w : List Bool) (k : ℕ)
    (z z' : RawState) (delta u : Z2)
    (hlevel : z'.1 = z.1 + delta)
    (hD : z'.2 - z.2 = (2 : Z2) ^ (w.length + k) * u)
    (hdelta : (2 : Z2) ^ (w.length + k + 1) ∣ threePow delta - 1) :
    ∃ v : Z2, (rawWord w z').2 - (rawWord w z).2 = (2 : Z2) ^ k * v ∧
      parityHom v = parityHom u := by
  induction w generalizing z z' u with
  | nil => exact ⟨u, by simpa only [rawWord, List.length_nil, zero_add] using hD, rfl⟩
  | cons b w ih =>
    have hd : z'.2 - z.2 = (2 : Z2) ^ (w.length + k + 1) * u := by
      simpa only [List.length_cons, Nat.add_right_comm] using hD
    have he : (2 : Z2) ^ (w.length + k + 1 + 1) ∣ threePow delta - 1 := by
      simpa only [List.length_cons, Nat.add_right_comm] using hdelta
    rcases he with ⟨a, ha⟩
    have hexp : threePow delta - 1 = (2 : Z2) ^ (w.length + k + 1) * (2 * a) := by
      rw [ha, pow_succ (2 : Z2) (w.length + k + 1)]
      ring
    have hpar : parityP z'.2 = parityP z.2 :=
      parityP_eq_of_two_dvd_sub
        ((dvd_pow_self (2 : Z2) (by omega)).trans ⟨u, hd⟩)
    let u' : Z2 := rawMultiplier (parityP z.2) b * u -
      if b then threePow (injectionLevel z.1 (parityP z.2)) * (2 * a) else 0
    have hstep := rawStep_scaled_offset_difference b (w.length + k)
      z.1 delta z.2 z'.2 u (2 * a) hd hexp
    have hlev := rawStep_level_translation b z.1 delta z.2 z'.2 hpar
    have hz : z = (z.1, z.2) := (Prod.eta z).symm
    have hz' : z' = (z.1 + delta, z'.2) := Prod.ext hlevel rfl
    rw [← hz, ← hz'] at hstep hlev
    have hremaining : (2 : Z2) ^ (w.length + k + 1) ∣ threePow delta - 1 :=
      ⟨2 * a, hexp⟩
    rcases ih (rawStep b z) (rawStep b z') u' hlev hstep hremaining with ⟨v, hv, hp⟩
    refine ⟨v, hv, hp.trans ?_⟩
    exact normalized_transport_parity (parityP z.2) b z.1 u a

/-- For a common word, only the first bit determines the leading endpoint difference. -/
theorem rawWord_firstBit_quotient (b : Bool) (w : List Bool) (k : ℕ)
    (s delta D q : Z2) (hq : parityHom q = 1)
    (hdelta : threePow delta - 1 = (2 : Z2) ^ (w.length + k + 1) * q) :
    ∃ v : Z2,
      (rawWord (b :: w) (s + delta, D)).2 - (rawWord (b :: w) (s, D)).2 =
        (2 : Z2) ^ k * v ∧ parityHom v = if b then 1 else 0 := by
  let u : Z2 := rawMultiplier (parityP D) b * 0 -
    if b then threePow (injectionLevel s (parityP D)) * q else 0
  have hs := rawStep_scaled_offset_difference b (w.length + k) s delta D D 0 q
    (by simp) hdelta
  have hl := rawStep_level_translation b s delta D D rfl
  have he : (2 : Z2) ^ (w.length + k + 1) ∣ threePow delta - 1 := ⟨q, hdelta⟩
  rcases rawWord_scaled_difference w k (rawStep b (s, D))
    (rawStep b (s + delta, D)) delta u hl hs he with ⟨v, hv, hp⟩
  refine ⟨v, hv, hp.trans ?_⟩
  cases b <;> simp [u, map_mul, hq]

/-- Word induction on the actual maps, with enough precision for every selector. -/
theorem rawWord_dyadic_transport (w : List Bool) (k : ℕ) (z z' : RawState) (delta : Z2)
    (hlevel : z'.1 = z.1 + delta)
    (hD : (2 : Z2) ^ (w.length + k) ∣ z'.2 - z.2)
    (hdelta : (2 : Z2) ^ (w.length + k) ∣ threePow delta - 1) :
    (rawWord w z').1 = (rawWord w z).1 + delta ∧
      (2 : Z2) ^ k ∣ (rawWord w z').2 - (rawWord w z).2 := by
  induction w generalizing z z' with
  | nil => simpa only [rawWord, List.length_nil, zero_add] using And.intro hlevel hD
  | cons b w ih =>
    have heq : z' = (z.1 + delta, z'.2) := by
      apply Prod.ext
      · exact hlevel
      · rfl
    have hd : (2 : Z2) ^ (w.length + k + 1) ∣ z'.2 - z.2 := by
      simpa only [List.length_cons, Nat.add_right_comm] using hD
    have hexp : (2 : Z2) ^ (w.length + k + 1) ∣ threePow delta - 1 := by
      simpa only [List.length_cons, Nat.add_right_comm] using hdelta
    have ht := rawStep_dyadic_transport b (w.length + k) z.1 delta z.2 z'.2 hd hexp
    have hz : z = (z.1, z.2) := (Prod.eta z).symm
    rw [← heq, ← hz] at ht
    have hsmall : (2 : Z2) ^ (w.length + k) ∣ threePow delta - 1 :=
      (pow_dvd_pow (2 : Z2) (by omega)).trans hexp
    exact ih (rawStep b z) (rawStep b z') ht.1 ht.2 hsmall

theorem rawWord_same_parity (w : List Bool) (k : ℕ) (z z' : RawState) (delta : Z2)
    (hlevel : z'.1 = z.1 + delta)
    (hD : (2 : Z2) ^ (w.length + k + 1) ∣ z'.2 - z.2)
    (hdelta : (2 : Z2) ^ (w.length + k + 1) ∣ threePow delta - 1) :
    parityP (rawWord w z').2 = parityP (rawWord w z).2 := by
  have hd : (2 : Z2) ^ (w.length + (k + 1)) ∣ z'.2 - z.2 := by
    simpa only [Nat.add_assoc] using hD
  have he : (2 : Z2) ^ (w.length + (k + 1)) ∣ threePow delta - 1 := by
    simpa only [Nat.add_assoc] using hdelta
  exact parityP_eq_of_two_dvd_sub
    ((dvd_pow_self (2 : Z2) (by omega)).trans
      (rawWord_dyadic_transport w (k + 1) z z' delta hlevel hd he).2)

/-- At every nonzero high-bit scale, the exponent difference has exactly an odd quotient. -/
theorem threePow_highBit_odd_quotient (h : ℕ) :
    ∃ q : Z2, parityHom q = 1 ∧
      threePow ((2 : Z2) ^ (h + 1)) - 1 = (2 : Z2) ^ (h + 3) * q := by
  induction h with
  | zero =>
    refine ⟨1, map_one parityHom, ?_⟩
    simp only [zero_add, pow_one, mul_one]
    change threePow ((2 : ℕ) : Z2) - 1 = (2 : Z2) ^ 3
    rw [threePow_natCast]
    norm_num
  | succ h ih =>
    rcases ih with ⟨q, hq, hspec⟩
    let q' : Z2 := q * (1 + (2 : Z2) ^ (h + 2) * q)
    refine ⟨q', ?_, ?_⟩
    · have heven : parityHom ((2 : Z2) ^ (h + 2)) = 0 := by
        have hp : (2 : Z2) ∣ (2 : Z2) ^ (h + 2) := dvd_pow_self _ (by omega)
        exact (two_dvd_iff_parityHom _).mp hp
      simp only [q', map_mul, map_add, map_one, hq, heven, add_zero, mul_one]
    · have hdouble : (2 : Z2) ^ (h + 1 + 1) =
          (2 : Z2) ^ (h + 1) + (2 : Z2) ^ (h + 1) := by
        rw [pow_succ]
        ring
      have hp : threePow ((2 : Z2) ^ (h + 1 + 1)) =
          threePow ((2 : Z2) ^ (h + 1)) ^ 2 := by
        rw [hdouble, threePow_add, pow_two]
      have hvalue : threePow ((2 : Z2) ^ (h + 1)) =
          1 + (2 : Z2) ^ (h + 3) * q := by
        linear_combination hspec
      change threePow ((2 : Z2) ^ (h + 1 + 1)) - 1 =
        (2 : Z2) ^ (h + 3 + 1) * q'
      rw [hp, hvalue]
      dsimp [q']
      have hpow : (2 : Z2) ^ (h + 3) = 2 * (2 : Z2) ^ (h + 2) := by
        rw [show h + 3 = h + 2 + 1 by omega, pow_succ]
        ring
      rw [pow_succ (2 : Z2) (h + 3), hpow]
      ring

theorem threePow_highBit_divisible (h : ℕ) :
    (2 : Z2) ^ (h + 3) ∣ threePow ((2 : Z2) ^ (h + 1)) - 1 := by
  rcases threePow_highBit_odd_quotient h with ⟨q, _, hq⟩
  exact ⟨q, hq⟩

/-- The whole word retains the translated level and the promised offset precision. -/
theorem highBit_rawWord_precision (h k : ℕ) (w : List Bool)
    (hlen : w.length + k ≤ h + 3) (s D : Z2) :
    (rawWord w (s + (2 : Z2) ^ (h + 1), D)).1 =
        (rawWord w (s, D)).1 + (2 : Z2) ^ (h + 1) ∧
      (2 : Z2) ^ k ∣
        (rawWord w (s + (2 : Z2) ^ (h + 1), D)).2 - (rawWord w (s, D)).2 := by
  apply rawWord_dyadic_transport w k (s, D) (s + (2 : Z2) ^ (h + 1), D)
    ((2 : Z2) ^ (h + 1)) rfl
  · simp
  · exact (pow_dvd_pow (2 : Z2) hlen).trans (threePow_highBit_divisible h)

/-- The H1 arithmetic: the endpoint difference is `2^k` times a quotient
whose parity is the first prescribed bit. Here `k = N-1` and the translation
exponent is `h+1 = length+N-3` in the source's notation. -/
theorem highBit_rawWord_firstBit (h k : ℕ) (b : Bool) (w : List Bool)
    (hscale : h + 3 = w.length + k + 1) (s D : Z2) :
    ∃ v : Z2,
      (rawWord (b :: w) (s + (2 : Z2) ^ (h + 1), D)).2 -
        (rawWord (b :: w) (s, D)).2 = (2 : Z2) ^ k * v ∧
      parityHom v = if b then 1 else 0 := by
  rcases threePow_highBit_odd_quotient h with ⟨q, hq, hspec⟩
  rw [hscale] at hspec
  exact rawWord_firstBit_quotient b w k s ((2 : Z2) ^ (h + 1)) D q hq hspec

/-- Full pointwise arithmetic behind H1: the translated endpoints have the
same level displacement and offset residue zero or half the conductor according
to the first bit. No typical-start or parity-history hypothesis is assumed. -/
theorem highBit_rawWord_congruence (h k : ℕ) (b : Bool) (w : List Bool)
    (hscale : h + 3 = w.length + k + 1) (s D : Z2) :
    (rawWord (b :: w) (s + (2 : Z2) ^ (h + 1), D)).1 =
        (rawWord (b :: w) (s, D)).1 + (2 : Z2) ^ (h + 1) ∧
      (2 : Z2) ^ (k + 1) ∣
        ((rawWord (b :: w) (s + (2 : Z2) ^ (h + 1), D)).2 -
          (rawWord (b :: w) (s, D)).2) - if b then (2 : Z2) ^ k else 0 := by
  have hlen : (b :: w).length + k ≤ h + 3 := by simp only [List.length_cons]; omega
  refine ⟨(highBit_rawWord_precision h k (b :: w) hlen s D).1, ?_⟩
  rcases highBit_rawWord_firstBit h k b w hscale s D with ⟨v, hv, hp⟩
  cases b
  · have hp0 : parityHom v = 0 := by simpa using hp
    rcases (two_dvd_iff_parityHom v).mpr hp0 with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    rw [hv, ha, pow_succ (2 : Z2) k]
    ring
  · have hp1 : parityHom v = 1 := by simpa using hp
    have hd : (2 : Z2) ∣ v - 1 := by
      rw [two_dvd_iff_parityHom, map_sub, hp1, map_one]
      norm_num
    rcases hd with ⟨a, ha⟩
    have ha' : v = 1 + 2 * a := by linear_combination ha
    refine ⟨a, ?_⟩
    simp only [ite_true]
    rw [hv, ha', pow_succ (2 : Z2) k]
    ring

end
end Collatz.N04RawCompact
