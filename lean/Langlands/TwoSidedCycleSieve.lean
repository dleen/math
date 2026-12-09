import Collatz.RhinExplicit.ImprovedExplicit
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Two-sided cycle sieves for the signed shortcut map

Integer runs carry their actual parity itinerary. The rational model is the
affine recurrence on the shifted run starts; it is used to test which schedules
survive the recurrence before the integral conditions are imposed.
-/

namespace Langlands.TwoSidedCycleSieve

open Function Finset

/-- A nonempty odd block followed by a nonempty even block in a realization. -/
structure Run where
  a : ℕ
  b : ℕ

/-- The signed Collatz shortcut on integers. -/
def shortcut (σ x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + σ) / 2

/-- The prescribed parity itinerary is read from the literal iterates, including
the odd endpoint that begins the next run. -/
def RealizesRun (σ : ℤ) (r : Run) (x y : ℤ) : Prop :=
  0 < r.a ∧ 0 < r.b ∧
    (∀ i : Fin (r.a + r.b),
      ((shortcut σ)^[i.val] x) % 2 = if i.val < r.a then 1 else 0) ∧
    (shortcut σ)^[r.a + r.b] x = y ∧ y % 2 = 1

/-- A positive integer cycle specified by its successive run starts. -/
structure SignedCycle (σ : ℤ) (s : ℕ → Run) (q : ℕ) (x : ℕ → ℤ) : Prop where
  closes : x q = x 0
  positive : ∀ i, i ≤ q → 0 < x i
  run : ∀ i, i < q → RealizesRun σ (s i) (x i) (x (i + 1))

private theorem blocks {σ x y : ℤ} {r : Run} (hs : σ = 1 ∨ σ = -1)
    (hr : RealizesRun σ r x y) :
    (2 : ℤ) ^ r.a * ((shortcut σ)^[r.a] x + σ) = 3 ^ r.a * (x + σ) ∧
      (2 : ℤ) ^ r.b * y = (shortcut σ)^[r.a] x := by
  have ho (n : ℕ) (hn : n ≤ r.a) :
      (2 : ℤ) ^ n * ((shortcut σ)^[n] x + σ) = 3 ^ n * (x + σ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hna : n < r.a := by omega
      have hp := hr.2.2.1 ⟨n, by omega⟩
      change ((shortcut σ)^[n] x) % 2 = (if n < r.a then 1 else 0) at hp
      rw [if_pos hna] at hp
      rw [Function.iterate_succ_apply', pow_succ, pow_succ]
      have hstep : 2 * (shortcut σ ((shortcut σ)^[n] x) + σ) =
          3 * ((shortcut σ)^[n] x + σ) := by
        let z := (shortcut σ)^[n] x
        change 2 * (shortcut σ z + σ) = 3 * (z + σ)
        change z % 2 = 1 at hp
        unfold shortcut
        rw [if_neg (show z % 2 ≠ 0 by rw [hp]; decide)]
        have hmod : (3 * z + σ) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod, hp]
          rcases hs with rfl | rfl <;> decide
        have he := Int.mul_ediv_cancel_of_emod_eq_zero hmod
        omega
      calc
        _ = 2 ^ n * (2 * (shortcut σ ((shortcut σ)^[n] x) + σ)) := by ring
        _ = 3 * (2 ^ n * ((shortcut σ)^[n] x + σ)) := by rw [hstep]; ring
        _ = _ := by rw [ih (by omega)]; ring
  have he (n : ℕ) (hn : n ≤ r.b) :
      (2 : ℤ) ^ n * (shortcut σ)^[r.a + n] x = (shortcut σ)^[r.a] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := hr.2.2.1 ⟨r.a + n, by omega⟩
      change ((shortcut σ)^[r.a + n] x) % 2 = (if r.a + n < r.a then 1 else 0) at hp
      rw [if_neg (by omega)] at hp
      have hstep : 2 * shortcut σ ((shortcut σ)^[r.a + n] x) =
          (shortcut σ)^[r.a + n] x := by simp only [shortcut, hp, if_pos]; omega
      change (2 : ℤ) ^ n.succ * (shortcut σ)^[r.a + n.succ] x = _
      rw [Nat.add_succ, Function.iterate_succ_apply', pow_succ, mul_assoc, hstep]
      exact ih (by omega)
  exact ⟨ho _ le_rfl, hr.2.2.2.1 ▸ he _ le_rfl⟩

private theorem coprime_two_three (m n : ℕ) :
    IsCoprime ((2 : ℤ) ^ m) ((3 : ℤ) ^ n) := by
  have h : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact (h.pow_left).pow_right

/-- A finite odd block has an odd positive run-start cofactor. -/
theorem signed_run_cofactor {σ x y : ℤ} {r : Run} (hs : σ = 1 ∨ σ = -1)
    (hx : 0 < x) (hr : RealizesRun σ r x y) :
    ∃ u : ℤ, x + σ = 2 ^ r.a * u ∧ Odd u ∧ 0 < u := by
  have heven := hr.2.2.1 ⟨r.a, by have := hr.2.1; omega⟩
  change ((shortcut σ)^[r.a] x) % 2 = (if r.a < r.a then 1 else 0) at heven
  simp only [lt_irrefl, if_false] at heven
  have h := (blocks hs hr).1
  have hd : (2 : ℤ) ^ r.a ∣ 3 ^ r.a * (x + σ) := ⟨_, h.symm⟩
  obtain ⟨u, hu⟩ := (coprime_two_three r.a r.a).dvd_of_dvd_mul_left hd
  rw [hu, ← mul_left_comm] at h
  have hp : (2 : ℤ) ^ r.a ≠ 0 := by positivity
  have hu' := mul_left_cancel₀ hp h
  have hodd : Odd u := by
    rw [Int.odd_iff]
    rcases Int.emod_two_eq_zero_or_one u with h0 | h1
    · have hm := congrArg (· % 2) hu'
      rw [Int.mul_emod, h0, mul_zero, Int.zero_emod, Int.add_emod, heven] at hm
      rcases hs with h | h <;> norm_num [h] at hm
    · exact h1
  have hxσ : 0 ≤ x + σ := by rcases hs with rfl | rfl <;> omega
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_right (hu ▸ hxσ) (by positivity)
  exact ⟨u, hu, hodd, by have := Int.odd_iff.mp hodd; omega⟩

/-- The signed join is the result of joining the literal odd and even blocks. -/
theorem signed_run_join_eq {σ x y u v : ℤ} {r : Run} {aNext : ℕ}
    (hs : σ = 1 ∨ σ = -1) (hr : RealizesRun σ r x y)
    (hx : x + σ = 2 ^ r.a * u) (hy : y + σ = 2 ^ aNext * v) :
    (2 : ℤ) ^ (aNext + r.b) * v - 3 ^ r.a * u = σ * (2 ^ r.b - 1) := by
  obtain ⟨ho, he⟩ := blocks hs hr
  rw [hx, ← mul_left_comm] at ho
  have hpow : (2 : ℤ) ^ r.a ≠ 0 := by positivity
  have hj := mul_left_cancel₀ hpow ho
  rw [← he] at hj
  rw [pow_add]
  calc
    _ = 2 ^ r.b * (2 ^ aNext * v) - 3 ^ r.a * u := by ring
    _ = _ := by rw [← hy, ← hj]; ring

/-- The two window congruences retain the parity of the right endpoint. -/
def WindowCongruences (AL BL AR BR DLeft DRight σ u : ℤ) : Prop :=
  BL * u ≡ σ * DLeft [ZMOD AL] ∧
    AR * u ≡ BR - σ * DRight [ZMOD 2 * BR]

/-- Composed exact window joins imply both congruences at the shared cofactor. -/
theorem window_congruences_of_joins {AL BL AR BR DLeft DRight σ uLeft u uRight : ℤ}
    (hLeft : BL * u - AL * uLeft = σ * DLeft)
    (hRight : BR * uRight - AR * u = σ * DRight) (hOdd : Odd uRight) :
    WindowCongruences AL BL AR BR DLeft DRight σ u := by
  obtain ⟨t, ht⟩ := hOdd
  constructor <;> apply Int.modEq_iff_dvd.mpr
  · exact ⟨-uLeft, by linarith⟩
  · exact ⟨-t, by rw [← hRight, ht]; ring⟩

private theorem linear_congruence {a b c z m : ℤ}
    (h : a * b ≡ 1 [ZMOD m]) : a * z ≡ c [ZMOD m] ↔ z ≡ b * c [ZMOD m] := by
  constructor
  · intro hz
    have h₁ := h.mul_right z
    have h₂ := hz.mul_left b
    rw [one_mul] at h₁
    rw [← mul_assoc, mul_comm b a] at h₂
    exact h₁.symm.trans h₂
  · intro hz
    have h₁ := hz.mul_left a
    have h₂ := h.mul_right c
    rw [one_mul] at h₂
    rw [← mul_assoc] at h₁
    exact h₁.trans h₂

private theorem crt_positive {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (a b : ℤ) :
    ∃! u : ℤ, (0 < u ∧ u ≤ (m : ℤ) * n) ∧ u ≡ a [ZMOD ↑m] ∧ u ≡ b [ZMOD ↑n] := by
  let a₀ := (a % (m : ℤ)).toNat
  let b₀ := (b % (n : ℤ)).toNat
  have ha : (a₀ : ℤ) ≡ a [ZMOD ↑m] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.mod_modEq _ _
  have hb : (b₀ : ℤ) ≡ b [ZMOD ↑n] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.mod_modEq _ _
  let z := Nat.chineseRemainder hc a₀ b₀
  let M : ℤ := (m : ℤ) * n
  let u := ((z.val : ℤ) - 1) % M + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hu : u ≡ (z.val : ℤ) [ZMOD M] := by
    dsimp [u]
    simpa using (Int.mod_modEq ((z.val : ℤ) - 1) M).add (Int.ModEq.refl 1)
  have hum : u ≡ a [ZMOD ↑m] :=
    (hu.of_dvd (dvd_mul_right ..)).trans ((Int.natCast_modEq_iff.mpr z.prop.1).trans ha)
  have hun : u ≡ b [ZMOD ↑n] :=
    (hu.of_dvd (dvd_mul_left ..)).trans ((Int.natCast_modEq_iff.mpr z.prop.2).trans hb)
  have hu₀ := Int.emod_nonneg ((z.val : ℤ) - 1) hM.ne'
  have huM := Int.emod_lt_of_pos ((z.val : ℤ) - 1) hM
  refine ⟨u, ⟨⟨by dsimp [u]; omega, by change u ≤ M; dsimp [u]; omega⟩, hum, hun⟩, ?_⟩
  rintro v ⟨⟨hv₀, hvM⟩, hvm, hvn⟩
  have hv := (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)).mp
    ⟨hvm.trans hum.symm, hvn.trans hun.symm⟩
  have hd : M ∣ u - v := Int.modEq_iff_dvd.mp hv
  have he : u - v = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    change v ≤ M at hvM
    rw [← Int.ofNat_lt, Int.natAbs_of_nonneg hM.le, Int.natCast_natAbs]
    apply abs_lt.mpr
    dsimp [u]
    omega)
  omega

private theorem window_inverses (l p r t : ℕ) :
    ∃ c e : ℤ, (2 : ℤ) ^ p * c ≡ 1 [ZMOD 3 ^ l] ∧
      (3 : ℤ) ^ r * e ≡ 1 [ZMOD 2 * 2 ^ t] := by
  have hp : (2 : ℕ).Coprime 3 := by decide
  obtain ⟨c, hc⟩ := Int.mod_coprime (hp.pow p l)
  obtain ⟨e, he⟩ := Int.mod_coprime (hp.symm.pow r (t + 1))
  push_cast at hc he
  rw [pow_succ, mul_comm ((2 : ℤ) ^ t) 2] at he
  exact ⟨c, e, hc, he⟩

private theorem window_period_coprime (l t : ℕ) :
    (2 * (2 : ℤ) ^ t).natAbs.Coprime ((3 : ℤ) ^ l).natAbs := by
  have hp : (2 : ℕ).Coprime 3 := by decide
  simpa [← pow_succ'] using hp.pow (t + 1) l

private theorem power_window_class (l p r t : ℕ) (DLeft DRight σ : ℤ) :
    ∃! u : ℤ, (0 < u ∧ u ≤ 2 * (2 : ℤ) ^ t * 3 ^ l) ∧
      ∀ v : ℤ, WindowCongruences (3 ^ l) (2 ^ p) (3 ^ r) (2 ^ t) DLeft DRight σ v ↔
        v ≡ u [ZMOD 2 * (2 : ℤ) ^ t * 3 ^ l] := by
  have hp : (3 : ℕ).Coprime 2 := by decide
  obtain ⟨c, e, hc, he⟩ := window_inverses l p r t
  have hcrt := crt_positive (m := 3 ^ l) (n := 2 ^ (t + 1)) (by positivity)
    (by positivity) (hp.pow l (t + 1)) (c * (σ * DLeft)) (e * (2 ^ t - σ * DRight))
  push_cast at hcrt
  rw [pow_succ, mul_comm ((2 : ℤ) ^ t) 2, mul_comm ((3 : ℤ) ^ l)] at hcrt
  obtain ⟨u, ⟨hu, hul, hur⟩, hUnique⟩ := hcrt
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · intro v
    simp only [WindowCongruences, linear_congruence hc, linear_congruence he]
    rw [← Int.modEq_and_modEq_iff_modEq_mul (window_period_coprime l t)]
    exact ⟨fun ⟨hl, hr⟩ => ⟨hr.trans hur.symm, hl.trans hul.symm⟩,
      fun ⟨hr, hl⟩ => ⟨hl.trans hul, hr.trans hur⟩⟩
  · rintro v ⟨hv, hClass⟩
    have hv' := (hClass v).mpr Int.ModEq.rfl
    exact hUnique v ⟨hv, (linear_congruence hc).mp hv'.1, (linear_congruence he).mp hv'.2⟩

/-- Each sign determines a residue class with a unique positive representative
in the full window modulus, and the two classes sum to zero. -/
theorem complementary_sign_crt_sum_zero (l p r t : ℕ) (DLeft DRight : ℤ) :
    let Q : ℤ := 2 * 2 ^ t * 3 ^ l
    (∀ σ : ℤ, ∃! u : ℤ, (0 < u ∧ u ≤ Q) ∧
      ∀ v : ℤ, WindowCongruences (3 ^ l) (2 ^ p) (3 ^ r) (2 ^ t) DLeft DRight σ v ↔
        v ≡ u [ZMOD Q]) ∧
    ∀ u v : ℤ,
      WindowCongruences (3 ^ l) (2 ^ p) (3 ^ r) (2 ^ t) DLeft DRight 1 u →
      WindowCongruences (3 ^ l) (2 ^ p) (3 ^ r) (2 ^ t) DLeft DRight (-1) v →
      u + v ≡ 0 [ZMOD Q] := by
  dsimp only
  refine ⟨power_window_class l p r t DLeft DRight, ?_⟩
  intro u v hu hv
  obtain ⟨c, e, hc, he⟩ := window_inverses l p r t
  have hl := hu.1.add hv.1
  have hr := hu.2.add hv.2
  rw [← mul_add, show 1 * DLeft + -1 * DLeft = 0 by ring, ← mul_zero ((2 : ℤ) ^ p)] at hl
  rw [← mul_add, show 2 ^ t - 1 * DRight + (2 ^ t - -1 * DRight) =
    (2 : ℤ) * 2 ^ t by ring] at hr
  have hl' : u + v ≡ 0 [ZMOD (3 : ℤ) ^ l] := by
    simpa only [mul_zero] using (linear_congruence hc).mp hl
  have hr' : u + v ≡ 0 [ZMOD 2 * (2 : ℤ) ^ t] := by
    simpa only [mul_zero] using (linear_congruence he).mp (hr.trans Int.modulus_modEq_zero)
  exact (Int.modEq_and_modEq_iff_modEq_mul (window_period_coprime l t)).mp ⟨hr', hl'⟩

/-- Positive representatives for both signs cannot fit under the same cap
strictly below half the full modulus. -/
theorem complementary_sign_cap (l p r t : ℕ) (DLeft DRight U u v : ℤ)
    (hu : WindowCongruences (3 ^ l) (2 ^ p) (3 ^ r) (2 ^ t) DLeft DRight 1 u)
    (hv : WindowCongruences (3 ^ l) (2 ^ p) (3 ^ r) (2 ^ t) DLeft DRight (-1) v)
    (hu₀ : 0 < u) (hv₀ : 0 < v) (huU : u ≤ U) (hvU : v ≤ U) :
    2 * (2 : ℤ) ^ t * 3 ^ l ≤ 2 * U := by
  have h := (complementary_sign_crt_sum_zero l p r t DLeft DRight).2 u v hu hv
  have hd := Int.modEq_zero_iff_dvd.mp h
  have hbound := Int.le_of_dvd (by omega : 0 < u + v) hd
  omega

/-- Total odd time in the first `q` runs. -/
def oddTotal (s : ℕ → Run) (q : ℕ) : ℕ := ∑ i ∈ range q, (s i).a

/-- Total shortcut time in the first `q` runs. -/
def stepTotal (s : ℕ → Run) (q : ℕ) : ℕ := ∑ i ∈ range q, ((s i).a + (s i).b)

/-- Linear coefficient of a run on the shifted starts. -/
def runSlope (r : Run) : ℚ := 3 ^ r.a / 2 ^ (r.a + r.b)

/-- Additive coefficient of a positive-offset run on the shifted starts. -/
def runCorrection (r : Run) : ℚ := 1 - 1 / 2 ^ r.b

/-- The difference between one and the lap multiplier. -/
def cycleGap (s : ℕ → Run) (q : ℕ) : ℚ :=
  1 - 3 ^ oddTotal s q / 2 ^ stepTotal s q

private theorem slope_pos (r : Run) : 0 < runSlope r := by
  unfold runSlope
  positivity

private theorem correction_bounds (r : Run) (hb : 0 < r.b) :
    1 / 2 ≤ runCorrection r ∧ runCorrection r < 1 := by
  have h : (2 : ℚ) ≤ 2 ^ r.b := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show 1 ≤ r.b by omega))
  unfold runCorrection
  constructor
  · have h' := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h
    linarith
  · have h' : (0 : ℚ) < 1 / 2 ^ r.b := by positivity
    linarith

private theorem slope_product (s : ℕ → Run) (q : ℕ) :
    (∏ i ∈ range q, runSlope (s i)) = 3 ^ oddTotal s q / 2 ^ stepTotal s q := by
  induction q with
  | zero => simp [oddTotal, stepTotal]
  | succ q ih =>
    simp only [oddTotal, stepTotal, prod_range_succ, sum_range_succ] at ih ⊢
    rw [ih, runSlope, div_mul_div_comm, ← pow_add, ← pow_add]

private theorem integer_run_affine {r : Run} {x y : ℤ} (hr : RealizesRun 1 r x y) :
    (y : ℚ) + 1 = runSlope r * ((x : ℚ) + 1) + runCorrection r := by
  obtain ⟨ho, he⟩ := blocks (Or.inl rfl) hr
  rw [← he] at ho
  have h : (2 : ℚ) ^ r.a * (2 ^ r.b * (y : ℚ) + 1) = 3 ^ r.a * ((x : ℚ) + 1) := by
    exact_mod_cast ho
  have h2a : (2 : ℚ) ^ r.a ≠ 0 := by positivity
  have h2b : (2 : ℚ) ^ r.b ≠ 0 := by positivity
  rw [runSlope, runCorrection, pow_add]
  field_simp
  linear_combination h

private theorem affine_cycle_product {s : ℕ → Run} {q : ℕ} {v : ℕ → ℚ}
    (hv : ∀ i, i ≤ q → 0 < v i) (hClose : v q = v 0)
    (hRun : ∀ i, i < q → v (i + 1) = runSlope (s i) * v i + runCorrection (s i)) :
    1 - cycleGap s q = ∏ i ∈ range q, (1 - runCorrection (s i) / v (i + 1)) := by
  have hShift : (∏ i ∈ range q, v (i + 1)) = ∏ i ∈ range q, v i := by
    cases q with
    | zero => simp
    | succ q =>
      conv_rhs => rw [prod_range_succ' v]
      rw [prod_range_succ, hClose]
  have hPos : 0 < ∏ i ∈ range q, v i :=
    Finset.prod_pos (fun i hi => hv i (Nat.le_of_lt (mem_range.mp hi)))
  have hMul : ∀ i ∈ range q,
      (1 - runCorrection (s i) / v (i + 1)) * v (i + 1) = runSlope (s i) * v i := by
    intro i hi
    have h := mem_range.mp hi
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (hv _ (by omega)).ne']
    linarith [hRun i h]
  have hProducts := prod_congr rfl hMul
  rw [prod_mul_distrib, prod_mul_distrib, hShift, slope_product] at hProducts
  unfold cycleGap
  rw [sub_sub_cancel]
  exact (mul_right_cancel₀ hPos.ne' hProducts).symm

private theorem one_sub_product_le_sum (z : ℕ → ℚ) (n : ℕ)
    (hz : ∀ i, i < n → 0 ≤ z i ∧ z i ≤ 1) :
    1 - ∏ i ∈ range n, (1 - z i) ≤ ∑ i ∈ range n, z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (∏ i ∈ range n, (1 - z i)) ≤ 1 := by
      have h0 : ∀ i ∈ range n, 0 ≤ 1 - z i := fun i hi =>
        sub_nonneg.mpr (hz i (Nat.lt_succ_of_lt (mem_range.mp hi))).2
      have h1 : ∀ i ∈ range n, 1 - z i ≤ 1 := fun i hi =>
        sub_le_self _ (hz i (Nat.lt_succ_of_lt (mem_range.mp hi))).1
      generalize range n = S at h0 h1 ⊢
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact mul_le_one₀ (h1 a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
            (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
    have he := mul_le_mul_of_nonneg_left hp (hz n (by omega)).1
    rw [prod_range_succ, sum_range_succ]
    linarith [ih (fun i hi => hz i (by omega))]

private theorem affine_min_polarity_bounds {s : ℕ → Run} {q i : ℕ} {v : ℕ → ℚ}
    (hi : i < q) (hb : ∀ j, j < q → 0 < (s j).b)
    (hv : ∀ j, j ≤ q → 0 < v j) (hClose : v q = v 0)
    (hRun : ∀ j, j < q → v (j + 1) = runSlope (s j) * v j + runCorrection (s j))
    (hMin : ∀ j, j ≤ q → v (i + 1) ≤ v j) :
    0 < cycleGap s q ∧
      runCorrection (s i) / cycleGap s q ≤ v (i + 1) ∧
      v (i + 1) < (q : ℚ) / cycleGap s q := by
  let z : ℕ → ℚ := fun j => runCorrection (s j) / v (j + 1)
  have hz (j : ℕ) (hj : j < q) : 0 < z j ∧ z j < 1 := by
    have hc := (correction_bounds (s j) (hb j hj)).1
    have hv' := hv (j + 1) (by omega)
    have hm := mul_pos (slope_pos (s j)) (hv j (by omega))
    exact ⟨div_pos (by linarith) hv', (div_lt_one hv').mpr (by linarith [hRun j hj])⟩
  have hProd : 1 - cycleGap s q = ∏ j ∈ range q, (1 - z j) :=
    affine_cycle_product hv hClose hRun
  have hi' : i ∈ range q := mem_range.mpr hi
  have hp : ∏ j ∈ (range q).erase i, (1 - z j) ≤ 1 := by
    have h0 : ∀ j ∈ (range q).erase i, 0 ≤ 1 - z j := fun j hj =>
      sub_nonneg.mpr (hz j (mem_range.mp (mem_of_mem_erase hj))).2.le
    have h1 : ∀ j ∈ (range q).erase i, 1 - z j ≤ 1 := fun j hj =>
      sub_le_self _ (hz j (mem_range.mp (mem_of_mem_erase hj))).1.le
    generalize (range q).erase i = S at h0 h1 ⊢
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact mul_le_one₀ (h1 a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj))
          (ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
              (fun j hj => h1 j (Finset.mem_insert_of_mem hj)))
  have hLower : z i ≤ cycleGap s q := by
    have h := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (hz i hi).2.le)
    rw [prod_erase_mul _ _ hi'] at h
    linarith
  have hd : 0 < cycleGap s q := (hz i hi).1.trans_le hLower
  have hUpper : cycleGap s q ≤ ∑ j ∈ range q, z j := by
    have hh := one_sub_product_le_sum z q (fun j hj => ⟨(hz j hj).1.le, (hz j hj).2.le⟩)
    linarith
  have hStrict : ∑ j ∈ range q, z j < ∑ _j ∈ range q, (1 / v (i + 1)) := by
    apply sum_lt_sum
    · intro j hj
      have hj' := mem_range.mp hj
      have hpos := hv (j + 1) (by omega)
      exact ((div_lt_div_iff_of_pos_right hpos).2
        (correction_bounds (s j) (hb j hj')).2).le.trans
        (one_div_le_one_div_of_le (hv _ (by omega)) (hMin _ (by omega)))
    · refine ⟨i, hi', ?_⟩
      exact (div_lt_div_iff_of_pos_right (hv _ (by omega))).2
        (correction_bounds (s i) (hb i hi)).2
  rw [sum_const, card_range, nsmul_eq_mul, mul_one_div] at hStrict
  refine ⟨hd, (div_le_iff₀ hd).2 ?_, (lt_div_iff₀ hd).2 ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (hv _ (by omega))).1 hLower
  · have h := (lt_div_iff₀ (hv (i + 1) (by omega))).1 (hUpper.trans_lt hStrict)
    simpa [mul_comm] using h

private theorem shifted_pos {s : ℕ → Run} {q : ℕ} {x : ℕ → ℤ}
    (h : SignedCycle 1 s q x) {i : ℕ} (hi : i ≤ q) : 0 < (x i : ℚ) + 1 := by
  have hx : (0 : ℚ) < x i := by exact_mod_cast h.positive i hi
  linarith

/-- Multiplying the literal positive-offset run joins cancels all shifted starts. -/
theorem polarity_cycle_product {s : ℕ → Run} {q : ℕ} {x : ℕ → ℤ}
    (h : SignedCycle 1 s q x) :
    1 - cycleGap s q =
      ∏ i ∈ range q, (1 - runCorrection (s i) / ((x (i + 1) : ℚ) + 1)) :=
  affine_cycle_product (fun _ hi => shifted_pos h hi)
    (by rw [h.closes]) (fun i hi => integer_run_affine (h.run i hi))

/-- At the minimum reached by run `i`, its incoming correction supplies the
lower bound and all run corrections together give the strict upper bound.
The closing copy of the initial state can serve as the minimum. -/
theorem cycle_min_polarity_bounds {s : ℕ → Run} {q i : ℕ} {x : ℕ → ℤ}
    (h : SignedCycle 1 s q x) (hi : i < q)
    (hMin : ∀ j, j ≤ q → x (i + 1) ≤ x j) :
    0 < cycleGap s q ∧
      runCorrection (s i) / cycleGap s q ≤ (x (i + 1) : ℚ) + 1 ∧
      (x (i + 1) : ℚ) + 1 < (q : ℚ) / cycleGap s q := by
  apply affine_min_polarity_bounds hi (fun j hj => (h.run j hj).2.1)
    (v := fun j => (x j : ℚ) + 1) (fun _ hj => shifted_pos h hj)
    (by rw [h.closes]) (fun j hj => integer_run_affine (h.run j hj))
  intro j hj
  have hj' : (x (i + 1) : ℚ) ≤ (x j : ℚ) := by exact_mod_cast hMin j hj
  linarith

/-- The incoming cofactor gives a lower bound before reduction modulo a window. -/
theorem incoming_run_v_ge {v u : ℚ} {k b : ℕ}
    (hJoin : 2 ^ b * (v - 1) + 1 = 3 ^ k * u) (hu : 1 ≤ u) :
    1 + (3 ^ k - 1) / 2 ^ b ≤ v := by
  have hp : (0 : ℚ) < 2 ^ b := by positivity
  have h := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℚ) ≤ 3 ^ k)
  have h' : (3 ^ k - 1) / 2 ^ b ≤ v - 1 := (div_le_iff₀ hp).2 (by linarith)
  linarith

/-- The binary length of `3^R` supplies the shortcut clock. -/
def excludedClock (R : ℕ) : ℕ := (3 ^ R).size

/-- The specified schedule, read on the first `q` entries. -/
def excludedSchedule (R q i : ℕ) : Run :=
  if i = 0 then ⟨4, 1⟩
  else if i = 1 then ⟨3, 1⟩
  else if i + 2 < q then ⟨2, 1⟩
  else if i + 1 < q then ⟨R + 1 - 2 * q - R / 2, 2⟩
  else ⟨R / 2, excludedClock R - R - q⟩

private theorem clock_lt (R : ℕ) : 3 ^ R < 2 ^ excludedClock R :=
  Nat.lt_size_self _

private theorem pow_split_le (R q : ℕ) (hq : 2 * q ≤ R) : 2 ^ (R + q) ≤ 3 ^ R := by
  have h₁ : R + q = R - 2 * q + 3 * q := by omega
  have h₂ : R = R - 2 * q + 2 * q := by omega
  calc
    2 ^ (R + q) = 2 ^ (R - 2 * q) * 8 ^ q := by rw [h₁, pow_add, pow_mul]; rfl
    _ ≤ 3 ^ (R - 2 * q) * 9 ^ q :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ R := by
      conv_rhs => rw [h₂, pow_add, pow_mul]
      rfl

private theorem clock_gt (R q : ℕ) (hq : 2 * q ≤ R) : R + q < excludedClock R :=
  Nat.lt_size.mpr (pow_split_le R q hq)

private theorem clock_pow_lt (R : ℕ) (hR : 1 ≤ R) : 2 ^ excludedClock R < 2 * 3 ^ R := by
  have hK := clock_gt R 0 (by omega)
  have hpow : 2 ^ (excludedClock R - 1) ≤ 3 ^ R := Nat.lt_size.mp (show excludedClock R - 1 < excludedClock R by omega)
  have hneq : 2 ^ (excludedClock R - 1) ≠ 3 ^ R := by
    intro h
    have hm := congrArg (· % 2) h
    change 2 ^ (excludedClock R - 1) % 2 = 3 ^ R % 2 at hm
    rw [Nat.pow_mod, Nat.pow_mod 3] at hm
    simp [zero_pow (by omega : excludedClock R - 1 ≠ 0)] at hm
  have hlt := lt_of_le_of_ne hpow hneq
  rw [show excludedClock R = (excludedClock R - 1) + 1 by omega, pow_succ]
  omega

private theorem schedule_last {R q : ℕ} (hq : 4 ≤ q) :
    excludedSchedule R q (q - 1) = ⟨R / 2, excludedClock R - R - q⟩ := by
  simp [excludedSchedule, show q - 1 ≠ 0 by omega, show q - 1 ≠ 1 by omega,
    show ¬ q - 1 + 2 < q by omega, show ¬ q - 1 + 1 < q by omega]

private theorem schedule_penultimate {R q : ℕ} (hq : 4 ≤ q) :
    excludedSchedule R q (q - 2) = ⟨R + 1 - 2 * q - R / 2, 2⟩ := by
  simp [excludedSchedule, show q - 2 ≠ 0 by omega, show q - 2 ≠ 1 by omega,
    show ¬ q - 2 + 2 < q by omega, show q - 2 + 1 < q by omega]

private theorem schedule_sum {R q : ℕ} (hq : 4 ≤ q) (f : Run → ℕ) :
    (∑ i ∈ range q, f (excludedSchedule R q i)) =
      f ⟨4, 1⟩ + f ⟨3, 1⟩ + (q - 4) * f ⟨2, 1⟩ +
        f ⟨R + 1 - 2 * q - R / 2, 2⟩ + f ⟨R / 2, excludedClock R - R - q⟩ := by
  have hBody : (∑ i ∈ range (q - 4), f (excludedSchedule R q (i + 1 + 1))) =
      (q - 4) * f ⟨2, 1⟩ := by
    calc
      _ = ∑ _i ∈ range (q - 4), f ⟨2, 1⟩ := by
        apply sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        simp [excludedSchedule, show i + 1 + 1 + 2 < q by omega]
      _ = _ := by simp
  let g := fun i => f (excludedSchedule R q i)
  have hSplit (n : ℕ) (hn : 1 ≤ n) :
      (∑ i ∈ range n, g i) = (∑ i ∈ range (n - 1), g i) + g (n - 1) := by
    simpa only [show n - 1 + 1 = n by omega] using sum_range_succ g (n - 1)
  calc
    _ = (∑ i ∈ range (q - 2), g i) + g (q - 2) + g (q - 1) := by
      rw [hSplit q (by omega), hSplit (q - 1) (by omega),
        show q - 1 - 1 = q - 2 by omega]
    _ = _ := by
      dsimp only [g]
      rw [schedule_penultimate hq, schedule_last hq]
      rw [show q - 2 = (q - 4) + 1 + 1 by omega, sum_range_succ', sum_range_succ']
      rw [hBody]
      simp [excludedSchedule, add_comm, add_left_comm, add_assoc]

/-- The odd and shortcut totals are exactly `R` and `bitLength (3^R)`. -/
theorem excluded_schedule_totals {R q : ℕ} (hR : 4815 ≤ R) (hq : 4 ≤ q)
    (hqR : q ≤ R / 16) :
    oddTotal (excludedSchedule R q) q = R ∧
      stepTotal (excludedSchedule R q) q = excludedClock R := by
  have hK := clock_gt R q (by omega)
  unfold oddTotal stepTotal
  constructor
  · rw [schedule_sum hq Run.a]
    dsimp
    omega
  · rw [schedule_sum hq (fun r => r.a + r.b)]
    dsimp
    omega

private theorem excluded_b_pos {R q i : ℕ} (hqR : q ≤ R / 16) :
    0 < (excludedSchedule R q i).b := by
  have hK := clock_gt R q (by omega)
  unfold excludedSchedule
  split_ifs <;> dsimp <;> omega

private theorem slope_gt_one {r : Run} (ha : 4 ≤ r.a) (hb : r.b ≤ 2) :
    1 < runSlope r := by
  have h₁ : (3 / 2 : ℚ) ^ 4 ≤ (3 / 2 : ℚ) ^ r.a :=
    pow_le_pow_right₀ (by norm_num) ha
  have h₂ : (2 : ℚ) ^ r.b ≤ (2 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hb
  rw [runSlope, pow_add, ← div_div, ← div_pow]
  apply (lt_div_iff₀ (by positivity)).2
  norm_num at h₁ h₂ ⊢
  linarith

private theorem excluded_expands {R q i : ℕ} (hR : 4815 ≤ R) (hqR : q ≤ R / 16)
    (hi : i + 1 < q) : 1 < runSlope (excludedSchedule R q i) := by
  unfold excludedSchedule
  split_ifs
  · norm_num [runSlope]
  · norm_num [runSlope]
  · norm_num [runSlope]
  · exact slope_gt_one (by dsimp; omega) le_rfl

/-- Iteration of the positive-offset rational run recurrence on shifted starts. -/
def runOrbit (s : ℕ → Run) (v : ℚ) : ℕ → ℚ
  | 0 => v
  | n + 1 => runSlope (s n) * runOrbit s v n + runCorrection (s n)

private theorem orbit_affine (s : ℕ → Run) (v : ℚ) (n : ℕ) :
    runOrbit s v n = (∏ i ∈ range n, runSlope (s i)) * v + runOrbit s 0 n := by
  induction n with
  | zero => simp [runOrbit]
  | succ n ih =>
    simp only [runOrbit, ih, prod_range_succ]
    ring

private theorem orbit_nonneg {s : ℕ → Run} {v : ℚ} (hv : 0 ≤ v)
    (hb : ∀ i, 0 < (s i).b) (n : ℕ) : 0 ≤ runOrbit s v n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [runOrbit]
    have hc := (correction_bounds (s n) (hb n)).1
    have hh := mul_nonneg (slope_pos (s n)).le ih
    linarith

private theorem excluded_min {R q : ℕ} {v : ℕ → ℚ} (hR : 4815 ≤ R)
    (hqR : q ≤ R / 16) (hv : 0 < v 0)
    (hRun : ∀ i, i < q → v (i + 1) =
      runSlope (excludedSchedule R q i) * v i + runCorrection (excludedSchedule R q i)) :
    ∀ j, 0 < j → j < q → v 0 < v j := by
  intro j
  induction j with
  | zero => omega
  | succ i ih =>
    intro _ hi
    have hle : v 0 ≤ v i := by
      by_cases h : i = 0
      · simp [h]
      · exact (ih (by omega) (by omega)).le
    have hpos := hv.trans_le hle
    have hr := hRun i (by omega)
    have hm := mul_lt_mul_of_pos_right (excluded_expands hR hqR hi) hpos
    have hc := (correction_bounds _ (excluded_b_pos (i := i) hqR)).1
    have hl : v i < v (i + 1) := by linarith
    exact hle.trans_lt hl

private theorem excluded_gap {R q : ℕ} (hR : 4815 ≤ R) (hq : 4 ≤ q)
    (hqR : q ≤ R / 16) :
    0 < cycleGap (excludedSchedule R q) q ∧ cycleGap (excludedSchedule R q) q < 1 / 2 := by
  obtain ⟨hOdd, hStep⟩ := excluded_schedule_totals hR hq hqR
  rw [cycleGap, hOdd, hStep]
  have hUpper : (3 : ℚ) ^ R < 2 ^ excludedClock R := by exact_mod_cast clock_lt R
  have hLower : (2 : ℚ) ^ excludedClock R < 2 * 3 ^ R := by
    exact_mod_cast clock_pow_lt R (by omega)
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).2 hUpper)
  · have h := (lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ excludedClock R)).2
      (show (1 / 2 : ℚ) * 2 ^ excludedClock R < 3 ^ R by linarith)
    linarith

/-- There is a unique rational closing start. Its orbit has positive shifted
starts and has its strict run-start minimum at zero, above one. -/
theorem excluded_schedule_exists_pos_rat_cycle {R q : ℕ} (hR : 4815 ≤ R)
    (hq : 4 ≤ q) (hqR : q ≤ R / 16) :
    ∃! v : ℚ, runOrbit (excludedSchedule R q) v q = v ∧ 1 < v ∧
      ∀ i, 0 < i → i < q → v < runOrbit (excludedSchedule R q) v i := by
  let s := excludedSchedule R q
  let d := cycleGap s q
  let C := runOrbit s 0 q
  obtain ⟨hd₀, hd₁⟩ := excluded_gap hR hq hqR
  change 0 < d at hd₀
  change d < 1 / 2 at hd₁
  have hconst : 1 / 2 ≤ C := by
    change 1 / 2 ≤ runOrbit s 0 q
    conv_rhs => rw [show q = (q - 1) + 1 by omega, runOrbit]
    have hp := orbit_nonneg (s := s) (v := 0) le_rfl (fun _ => excluded_b_pos hqR) (q - 1)
    have hm := mul_nonneg (slope_pos (s (q - 1))).le hp
    have hc := (correction_bounds (s (q - 1)) (excluded_b_pos hqR)).1
    linarith
  have hLap (v : ℚ) : runOrbit s v q = (1 - d) * v + C := by
    rw [orbit_affine, slope_product]
    simp [d, cycleGap, C]
  have hfix (v : ℚ) : runOrbit s v q = v ↔ v = C / d := by
    rw [hLap, eq_div_iff hd₀.ne']
    constructor <;> intro h <;> linarith
  have hv : 1 < C / d := (lt_div_iff₀ hd₀).2 (by linarith)
  refine ⟨C / d, ⟨(hfix _).2 rfl, hv, ?_⟩, fun w hw => (hfix w).1 hw.1⟩
  exact excluded_min hR hqR (lt_trans (by norm_num) hv)
    (v := runOrbit s (C / d)) (fun _ _ => rfl)

private theorem dyadic_exponent_bound {j : ℕ} (hj : 13 ≤ j) :
    824 + 11 * (j + 1) < 2 ^ (j - 3) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  rw [show 13 + t - 3 = 10 + t by omega]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 10 + (t + 1) = (10 + t) + 1 by omega, pow_succ]
    omega

private theorem polynomial_lt_exponential {R q : ℕ} (hR : 8192 ≤ R) (hqR : q ≤ R) :
    2 ^ 824 * q * R ^ 10 < 2 ^ (R / 8) := by
  let j := Nat.log 2 R
  have hj : 13 ≤ j := Nat.le_log_of_pow_le (by decide) hR
  have hLo : 2 ^ j ≤ R := Nat.pow_log_le_self _ (by omega)
  have hHi : R < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) R
  have hDiv : 2 ^ (j - 3) ≤ R / 8 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    change 2 ^ (j - 3) * 2 ^ 3 ≤ R
    rwa [← pow_add, show j - 3 + 3 = j by omega]
  calc
    2 ^ 824 * q * R ^ 10 ≤ 2 ^ 824 * R ^ 11 := by
      rw [pow_succ' R 10, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqR)
    _ < 2 ^ 824 * (2 ^ (j + 1)) ^ 11 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hHi (by decide)) (by positivity)
    _ = 2 ^ (824 + 11 * (j + 1)) := by rw [← pow_mul, ← pow_add, mul_comm 11]
    _ < 2 ^ (R / 8) := Nat.pow_lt_pow_right (by decide)
      ((dyadic_exponent_bound hj).trans_le hDiv)

private theorem polynomial_lt_exponential_five {R q : ℕ} (hR : 4815 ≤ R) (hqR : q ≤ R / 16) :
    2 ^ 824 * q * R ^ 10 < 2 ^ (R / 5) := by
  by_cases h8 : 8192 ≤ R
  · exact (polynomial_lt_exponential h8 (by omega)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · have hRlt : R < 2 ^ 13 := by omega
    have hqle : q ≤ 2 ^ 9 := by omega
    have hpow : 963 ≤ R / 5 := by omega
    calc
      2 ^ 824 * q * R ^ 10 ≤ 2 ^ 824 * 2 ^ 9 * R ^ 10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqle)
      _ < 2 ^ 824 * 2 ^ 9 * (2 ^ 13) ^ 10 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hRlt (by decide)) (by positivity)
      _ = 2 ^ 963 := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (R / 5) := Nat.pow_le_pow_right (by decide) hpow

private theorem incoming_exponential {R q : ℕ} (hR : 4815 ≤ R) (hq : 4 ≤ q)
    (hqR : q ≤ R / 16) :
    (2 : ℚ) ^ (R / 5) < 3 ^ (R / 2) / 2 ^ (excludedClock R - R - q) := by
  let u := R / 10
  let s := R % 10
  let t := R / 5
  let k := R / 2
  let b := excludedClock R - R - q
  have hR' : 10 * u + s = R := Nat.div_add_mod R 10
  have hs_lt : s < 10 := Nat.mod_lt R (by decide)
  have hK := clock_gt R q (by omega)
  have ht : t = 2 * u + s / 5 := by dsimp [t, u, s]; omega
  have hk : R - k = 5 * u + (s + 1) / 2 := by dsimp [k, u, s]; omega
  have hSmall : (2 : ℚ) ^ (s / 5) * 3 ^ ((s + 1) / 2) ≤ 2 ^ (s + 2) := by
    interval_cases s <;> norm_num
  have hBlock : (3 : ℚ) ^ (5 * u) ≤ 2 ^ (8 * u) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hExp : (2 : ℚ) ^ t * 3 ^ (R - k) ≤ 2 ^ (R + 2) := calc
    2 ^ t * 3 ^ (R - k) = (2 ^ (2 * u) * 3 ^ (5 * u)) * (2 ^ (s / 5) * 3 ^ ((s + 1) / 2)) := by
      rw [ht, hk, pow_add, pow_add]; ring
    _ ≤ (2 ^ (2 * u) * 2 ^ (8 * u)) * 2 ^ (s + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBlock (by positivity)) hSmall
        (by positivity) (by positivity)
    _ = 2 ^ (R + 2) := by
      rw [← pow_add, ← pow_add, show 2 * u + 8 * u + (s + 2) = R + 2 by omega]
  have h2 : (2 : ℚ) * (2 ^ t * 3 ^ (R - k)) < 2 ^ (R + q) := calc
    (2 : ℚ) * (2 ^ t * 3 ^ (R - k)) ≤ 2 * 2 ^ (R + 2) :=
      mul_le_mul_of_nonneg_left hExp (by norm_num)
    _ = 2 ^ (R + 3) := (pow_succ' (2 : ℚ) (R + 2)).symm
    _ < 2 ^ (R + q) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hUpper : (2 : ℚ) ^ excludedClock R < 2 * 3 ^ R := by
    exact_mod_cast clock_pow_lt R (by omega)
  have hClock : b + (R + q) = excludedClock R := by dsimp [b]; omega
  change (2 : ℚ) ^ t < 3 ^ k / 2 ^ b
  apply (lt_div_iff₀ (by positivity)).mpr
  refine lt_of_mul_lt_mul_right ?_ (show (0 : ℚ) ≤ 2 ^ (R + q) by positivity)
  calc
    2 ^ t * 2 ^ b * 2 ^ (R + q) = 2 ^ t * 2 ^ excludedClock R := by
      rw [mul_assoc, ← pow_add, hClock]
    _ < 2 ^ t * (2 * 3 ^ R) := mul_lt_mul_of_pos_left hUpper (by positivity)
    _ = (2 * (2 ^ t * 3 ^ (R - k))) * 3 ^ k := by
      rw [mul_assoc (2 : ℚ), mul_assoc (2 ^ t), ← pow_add,
        show R - k + k = R by dsimp [k]; omega]
      ring
    _ < 3 ^ k * 2 ^ (R + q) := by
      rw [mul_comm (3 ^ k)]
      exact mul_lt_mul_of_pos_right h2 (by positivity)

set_option exponentiation.threshold 1024 in
private theorem rhin_height {R q : ℕ} (hR : 4815 ≤ R) (hq : 4 ≤ q)
    (hqR : q ≤ R / 16) :
    (q : ℚ) / cycleGap (excludedSchedule R q) q ≤ 2 ^ 824 * q * (R : ℚ) ^ 10 := by
  obtain ⟨hOdd, hStep⟩ := excluded_schedule_totals hR hq hqR
  have hd := (excluded_gap hR hq hqR).1
  have hRhin := Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive
    1 le_rfl R (excludedClock R) (by omega) (clock_lt R)
  have hForm : (2 : ℚ) ^ excludedClock R ≤
      2 ^ 824 * (R : ℚ) ^ 10 * (2 ^ excludedClock R - 3 ^ R) := by
    have hCast := (Nat.cast_le (α := ℚ)).mpr hRhin
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (clock_lt R).le] at hCast
    exact hCast
  have hPow : (0 : ℚ) < 2 ^ excludedClock R := by positivity
  rw [cycleGap, hOdd, hStep] at hd ⊢
  have hScale : (1 : ℚ) ≤ (2 ^ 824 * (R : ℚ) ^ 10) *
      (1 - 3 ^ R / 2 ^ excludedClock R) := by
    calc
      1 = 2 ^ excludedClock R / 2 ^ excludedClock R := (div_self hPow.ne').symm
      _ ≤ (2 ^ 824 * (R : ℚ) ^ 10) * ((2 ^ excludedClock R - 3 ^ R) / 2 ^ excludedClock R) := by
        rw [← mul_div_assoc]
        exact (div_le_div_iff_of_pos_right hPow).2 hForm
      _ = _ := by rw [sub_div, div_self hPow.ne']
  apply (div_le_iff₀ hd).2
  calc
    (q : ℚ) = q * 1 := (mul_one _).symm
    _ ≤ q * ((2 ^ 824 * (R : ℚ) ^ 10) * (1 - 3 ^ R / 2 ^ excludedClock R)) :=
      mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = _ := by ring

/-- The incoming run forces a height above the unconditional Rhin bound
for every positive integer realization of the schedule. -/
theorem excluded_schedule_no_pos_cycle {R q : ℕ} (hR : 4815 ≤ R)
    (hq : 4 ≤ q) (hqR : q ≤ R / 16) (x : ℕ → ℤ) :
    ¬ SignedCycle 1 (excludedSchedule R q) q x := by
  intro h
  let s := excludedSchedule R q
  let v : ℕ → ℚ := fun i => (x i : ℚ) + 1
  have hClose : v q = v 0 := by simp [v, h.closes]
  have hRun (i : ℕ) (hi : i < q) :
      v (i + 1) = runSlope (s i) * v i + runCorrection (s i) :=
    integer_run_affine (h.run i hi)
  have hi : q - 1 < q := by omega
  have he : q - 1 + 1 = q := by omega
  have hMin := excluded_min hR hqR (shifted_pos h (Nat.zero_le q)) hRun
  have hMin' (j : ℕ) (hj : j ≤ q) : v (q - 1 + 1) ≤ v j := by
    rw [he, hClose]
    by_cases h' : j = 0 ∨ j = q
    · rcases h' with rfl | rfl
      · exact le_rfl
      · rw [hClose]
    · exact (hMin j (by omega) (by omega)).le
  have hMinInt (j : ℕ) (hj : j ≤ q) : x (q - 1 + 1) ≤ x j := by
    have hj' := hMin' j hj
    dsimp [v] at hj'
    exact_mod_cast (le_of_add_le_add_right hj')
  have hHeight : v q < (q : ℚ) / cycleGap s q := by
    simpa only [v, he] using (cycle_min_polarity_bounds h hi hMinInt).2.2
  have hLast := h.run (q - 1) hi
  rw [schedule_last hq, he] at hLast
  obtain ⟨u, hu, _, huPos⟩ := signed_run_cofactor (Or.inl rfl)
    (h.positive (q - 1) (by omega)) hLast
  obtain ⟨hOdd, hEven⟩ := blocks (Or.inl rfl) hLast
  dsimp at hu hOdd hEven
  rw [hu, ← hEven, ← mul_left_comm] at hOdd
  have hJoin := mul_left_cancel₀ (show (2 : ℤ) ^ (R / 2) ≠ 0 by positivity) hOdd
  have hJoin' : (2 : ℚ) ^ (excludedClock R - R - q) * (v q - 1) + 1 =
      3 ^ (R / 2) * (u : ℚ) := by
    dsimp [v]
    rw [add_sub_cancel_right]
    exact_mod_cast hJoin
  have hLower := incoming_run_v_ge hJoin' (show (1 : ℚ) ≤ u by exact_mod_cast huPos)
  have hExp : (2 : ℚ) ^ (R / 5) < v q := by
    apply (incoming_exponential hR hq hqR).trans_le
    apply le_trans _ hLower
    have hDen : (0 : ℚ) < 2 ^ (excludedClock R - R - q) := by positivity
    have hDen' : (1 : ℚ) ≤ 2 ^ (excludedClock R - R - q) := one_le_pow₀ (by norm_num)
    rw [sub_div]
    have hInv := (div_le_one hDen).2 hDen'
    linarith
  have hPoly : (2 : ℚ) ^ 824 * q * (R : ℚ) ^ 10 < 2 ^ (R / 5) := by
    exact_mod_cast polynomial_lt_exponential_five hR hqR
  exact (hExp.trans (hHeight.trans_le (rhin_height hR hq hqR))).not_ge hPoly.le

/-- The literal minus cycle through five and the two complementary window
representatives modulo 144. -/
theorem minus_cycle_5_control :
    RealizesRun (-1) ⟨2, 1⟩ 5 5 ∧
    (5 : ℤ) - 1 = 2 ^ 2 * 1 ∧ Odd (1 : ℤ) ∧
    (8 : ℤ) * 1 - 9 * 1 = -1 ∧
    WindowCongruences 9 8 9 8 1 1 (-1) 1 ∧
    WindowCongruences 9 8 9 8 1 1 1 143 ∧
    (1 : ℤ) + 143 = 144 := by
  unfold RealizesRun WindowCongruences Int.ModEq
  rw [Int.odd_iff]
  decide

/-- The literal two-run minus cycle through seventeen. The shared windows
at seventeen and forty-one have moduli 864 and 20736. -/
theorem minus_cycle_17_control :
    RealizesRun (-1) ⟨4, 1⟩ 17 41 ∧ RealizesRun (-1) ⟨3, 3⟩ 41 17 ∧
    (17 : ℤ) - 1 = 2 ^ 4 * 1 ∧ (41 : ℤ) - 1 = 2 ^ 3 * 5 ∧
    Odd (1 : ℤ) ∧ Odd (5 : ℤ) ∧
    (16 : ℤ) * 5 - 81 * 1 = -1 ∧ (128 : ℤ) * 1 - 27 * 5 = -7 ∧
    WindowCongruences 27 128 81 16 7 1 (-1) 1 ∧
    WindowCongruences 27 128 81 16 7 1 1 863 ∧
    (1 : ℤ) + 863 = 864 ∧
    WindowCongruences 81 16 27 128 1 7 (-1) 5 ∧
    WindowCongruences 81 16 27 128 1 7 1 20731 ∧
    (5 : ℤ) + 20731 = 20736 := by
  unfold RealizesRun WindowCongruences Int.ModEq
  simp only [Int.odd_iff]
  decide

end Langlands.TwoSidedCycleSieve
