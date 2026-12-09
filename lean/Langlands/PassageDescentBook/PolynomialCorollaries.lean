import Langlands.PassageDescentBook.WeylAndCorollaries
import Langlands.PassageDescentBook.Ballot

/-! Asymptotic descent on polynomial images, on the literal Collatz clock. -/

namespace Langlands.PassageDescentBook

open Filter

set_option maxHeartbeats 800000

private lemma eventually_nat_power_ge (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ M : ℕ in atTop, C ≤ (M : ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

private lemma eventually_nat_log_ge (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, C ≤ Real.log (M : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

private lemma eventually_log_le_power (C K : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ M : ℕ in atTop, C * (Real.log (M : ℝ)) ^ K ≤ (M : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop K hs).const_mul_left C
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.bound (show (0 : ℝ) < 1 by norm_num))]
    with M hM
  have hh : |C * Real.log (M : ℝ) ^ K| ≤ (M : ℝ) ^ s := by
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) s)] using hM
  exact (abs_le.mp hh).2

private lemma scaled_rpow_le {x C s t : ℝ} (hx : 0 < x) (h : C ≤ x ^ (t - s)) :
    C * x ^ s ≤ x ^ t := by
  calc
    _ ≤ x ^ (t - s) * x ^ s := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

private lemma dyadic_floor {z : ℝ} (hz : 1 ≤ z) :
    let b := Nat.log 2 ⌊z⌋₊
    (2 : ℝ) ^ b ≤ z ∧ z < 2 * (2 : ℝ) ^ b := by
  let b := Nat.log 2 ⌊z⌋₊
  have hfloor : 0 < ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr hz
  refine ⟨?_, ?_⟩
  · have h : (2 : ℝ) ^ b ≤ (⌊z⌋₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hfloor.ne'
    exact h.trans (Nat.floor_le (by linarith))
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊z⌋₊
    have hh : (⌊z⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast h
    exact (Nat.lt_floor_add_one z).trans_le (by simpa [pow_succ, mul_comm] using hh)

private lemma dyadic_floor_logs {M s : ℝ} (hM : 0 < M) (hs : 1 ≤ M ^ s) :
    let b := Nat.log 2 ⌊M ^ s⌋₊
    (b : ℝ) * Real.log 2 ≤ s * Real.log M ∧
      s * Real.log M < ((b : ℝ) + 1) * Real.log 2 := by
  obtain ⟨hlo, hhi⟩ := dyadic_floor hs
  constructor
  · simpa only [Real.log_pow, Real.log_rpow hM] using Real.log_le_log (by positivity) hlo
  · simpa only [Real.log_pow, Real.log_rpow hM, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (pow_ne_zero (Nat.log 2 ⌊M ^ s⌋₊) (by norm_num : (2 : ℝ) ≠ 0)), add_mul, one_mul, add_comm] using
      (Real.log_lt_log (Real.rpow_pos_of_pos hM _) hhi)

private lemma natPower_dyadic_fraction {x s : ℝ} {b : ℕ} (hx : 0 < x)
    (hb : s * Real.log x ≤ (b : ℝ) * Real.log 2) {c : ℝ} (hc : 0 ≤ c) :
    (2 : ℝ) ^ (-c * (b : ℝ)) ≤ x ^ (-(c * s)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hb hc])

private def polynomialValue (P : Polynomial ℤ) (m : ℕ) : ℕ :=
  (P.eval (m : ℤ)).toNat

private lemma mass_one {ι : Type*} (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
    mass S (fun _ => 1) p = ((S.filter p).card : ℝ) := by
  unfold mass
  rw [Finset.filter_congr_decidable S p (fun m => Classical.propDecidable (p m))]
  simp

private lemma mass_one_mono {ι : Type*} (S : Finset ι) {p q : ι → Prop}
    (h : ∀ m ∈ S, p m → q m) :
    mass S (fun _ => 1) p ≤ mass S (fun _ => 1) q := by
  classical
  rw [mass_one, mass_one]
  exact_mod_cast Finset.card_le_card (fun m hm =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, h m (Finset.mem_filter.mp hm).1
      (Finset.mem_filter.mp hm).2⟩)

private lemma cutoff_rpow {θ g : ℝ} (hθ : θ * Real.log 3 = (1 - g) * Real.log 2)
    (r : ℕ) : (3 : ℝ) ^ (θ * r) / (2 : ℝ) ^ r = (2 : ℝ) ^ (-g * r) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
  congr 1
  linear_combination (r : ℝ) * hθ

private lemma polynomial_descent_sample (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (hlc : 0 < P.leadingCoeff) :
    ∃ (s θ σ C : ℝ) (q a D J : ℕ), 0 < s ∧ 0 < C ∧ 1 / 2 < θ ∧ θ < 1 ∧
      0 ≤ σ ∧ σ < 1 ∧ 2 ≤ q ∧ ((3 : ℝ) ^ θ / 2) ^ a ≤ 1 / 4 ∧
      ∀ᶠ M : ℕ in atTop, let b := Nat.log 2 ⌊(M : ℝ) ^ s⌋₊
        0 < (M : ℝ) ∧ 1 ≤ Real.log (M : ℝ) ∧
        (s / 2) * Real.log M ≤ (b : ℝ) * Real.log 2 ∧
        (b : ℝ) * Real.log 2 ≤ s * Real.log M ∧
        (∀ m ∈ Finset.Ico M (2 * M), (M : ℝ) ^ (1 / 2 : ℝ) ≤ ((P.eval (m : ℤ) : ℤ) : ℝ)) ∧
        ∀ ℓ, ∃ S : TwoConditionSample ℕ b ℓ q a D J σ,
          S.indices = Finset.Ico M (2 * M) ∧ S.weight = (fun _ => 1) ∧
          S.value = polynomialValue P ∧ S.scale = C * M := by
  classical
  let k := P.natDegree
  -- Leave a fixed power below the source height for the moving-phase estimate.
  let s : ℝ := k - 1 / 16
  let θ : ℝ := (7 / 8) * Real.log 2 / Real.log 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθeq : θ * Real.log 3 = (1 - (1 / 8 : ℝ)) * Real.log 2 := by
    dsimp [θ]
    field_simp
    ring
  have hθ : 1 / 2 < θ := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ (4 : ℕ))
      (by norm_num : (3 : ℝ) ^ (4 : ℕ) < 2 ^ (7 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    apply (lt_div_iff₀ hlog3).mpr
    linarith
  have hθ' : θ < 1 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    apply (div_lt_iff₀ hlog3).mpr
    linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hP
  have hs : 0 < s := by dsimp [s]; linarith
  have hshrink : ((3 : ℝ) ^ θ / 2) ^ (16 : ℕ) ≤ 1 / 4 := by
    have h := cutoff_rpow hθeq 16
    rw [div_pow, ← Real.rpow_natCast ((3 : ℝ) ^ θ) 16,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), h]
    norm_num [Real.rpow_neg]
  obtain ⟨u, hu, hresidue⟩ := poly_dyadic_startup_power_bound P hP hθ hθ'
  obtain ⟨L, U, _, M₁, hL, hU, _, hspan⟩ := polynomial_dyadic_size_and_spacing P hP hlc
  obtain ⟨C, e₀, M₂, hC, he₀, harc⟩ := polynomial_dyadic_arc_mass P hP hlc
    (κ := 1 / 32) (by norm_num)
  -- This exponent keeps the startup excision within the residue lemma’s budget.
  let δ : ℝ := 1 / (8 * u * k)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := by
    dsimp only [δ]
    apply (div_le_iff₀ (by positivity)).2
    have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
    nlinarith only [mul_le_mul huR hk (by norm_num) (by positivity)]
  let σ := (2 : ℝ) ^ (-δ / (2 * s))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ' : σ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (neg_neg_of_pos hδ) (by positivity))
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (16 * s / e₀)
  let q := max 32 q₀
  let D := 21
  let J := Nat.clog 3 ⌈4 * U / L⌉₊ + 1
  obtain ⟨ℓ₀, hℓ₀⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (4 * U)
    |> eventually_atTop.mp
  let C₀ := max ((2 : ℝ) ^ (2 * ℓ₀)) C
  have hC₀ : 1 ≤ C₀ := (one_le_pow₀ (by norm_num)).trans (le_max_left _ _)
  refine ⟨s, θ, σ, C₀, q, 16, D, J, hs, by dsimp [C₀]; positivity, hθ, hθ', hσ.le, hσ', ?_, hshrink, ?_⟩
  · exact (by decide : 2 ≤ 32).trans (le_max_left _ _)
  let v := padicValInt 2 P.derivative.leadingCoeff
  filter_upwards [eventually_ge_atTop (max 2 (max M₁ M₂)),
    eventually_nat_log_ge (max 1 (max (2 * Real.log 2 / s) (8 * u * (v + 1) * Real.log 2))),
    eventually_nat_power_ge (max (4 * U * Real.exp 1) (2 / L)) (s := 1 / 16) (by norm_num),
    eventually_nat_power_ge (1 / L) (s := 1 / 32) (by norm_num),
    eventually_nat_power_ge (4 * (k : ℝ) + 4) (s := δ / 2) (by positivity),
    eventually_log_le_power (8 / Real.log 2) 1 hs] with M hM hlog hgap hfreq hsmall hcarry
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hlog1 : 1 ≤ Real.log (M : ℝ) := (le_max_left _ _).trans hlog
  let b := Nat.log 2 ⌊(M : ℝ) ^ s⌋₊
  let r := Nat.log 2 M + 1
  let j := Nat.log 2 ⌊(M : ℝ) ^ δ⌋₊
  obtain ⟨hblo, hbhi⟩ := dyadic_floor (Real.one_le_rpow hM1 hs.le)
  obtain ⟨hbLog, hbLog'⟩ := dyadic_floor_logs hM0 (Real.one_le_rpow hM1 hs.le)
  obtain ⟨hjlo, hjhi⟩ := dyadic_floor (Real.one_le_rpow hM1 hδ.le)
  have hjLog := (dyadic_floor_logs hM0 (Real.one_le_rpow hM1 hδ.le)).1
  have hbLogLo : (s / 2) * Real.log M ≤ (b : ℝ) * Real.log 2 := by
    have h := (div_le_iff₀ hs).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hlog))
    linarith only [h, hbLog']
  have hrNat : M ≤ 2 ^ r := (Nat.lt_pow_succ_log_self (by decide) M).le
  have hrLo : (M : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hrNat
  have hrHi : (2 : ℝ) ^ r ≤ 2 * M := by
    have h : (2 : ℝ) ^ Nat.log 2 M ≤ M := by
      exact_mod_cast Nat.pow_log_le_self 2 (show M ≠ 0 by exact_mod_cast hM0.ne')
    simpa [r, pow_succ, mul_comm] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have hrLog : Real.log (M : ℝ) ≤ (r : ℝ) * Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log hM0 hrLo
  have hrLog' : (r : ℝ) * Real.log 2 ≤ Real.log M + Real.log 2 := by
    simpa only [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hM0.ne', add_comm] using
      Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ r by positivity) hrHi
  have hsize := (hspan M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))).1
  let lo := L * (M : ℝ) ^ k
  let hi := U * (M : ℝ) ^ k
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : 0 < hi := by dsimp [hi]; positivity
  have hcast (m) (hm : m ∈ Finset.Ico M (2 * M)) :
      (polynomialValue P m : ℝ) = ((P.eval (m : ℤ) : ℤ) : ℝ) := by
    have h : 0 ≤ P.eval (m : ℤ) := by exact_mod_cast (hlo.le.trans (hsize m hm).1)
    exact_mod_cast Int.toNat_of_nonneg h
  refine ⟨hM0, hlog1, hbLogLo, hbLog, ?_, ?_⟩
  · intro m hm
    refine le_trans ?_ (hsize m hm).1
    have hl := scaled_rpow_le hM0 (s := (1 / 2 : ℝ)) (t := k)
      (hfreq.trans
        (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hk]) :
          (M : ℝ) ^ (1 / 32 : ℝ) ≤ (M : ℝ) ^ ((k : ℝ) - 1 / 2)))
    rw [Real.rpow_natCast] at hl
    have hh := mul_le_mul_of_nonneg_right hl hL.le
    calc
      _ = (1 / L * (M : ℝ) ^ (1 / 2 : ℝ)) * L := by field_simp
      _ ≤ _ := by simpa only [mul_comm ((M : ℝ) ^ k) L] using hh
  intro ℓ
  refine ⟨{
    indices := Finset.Ico M (2 * M)
    weight := fun _ => 1
    value := polynomialValue P
    scale := C₀ * M
    startLength := r
    startCutoff := (3 : ℝ) ^ (θ * r) / (2 : ℝ) ^ r
    lo := lo
    hi := hi
    weight_nonneg := fun _ _ => zero_le_one
    scale_nonneg := by dsimp [C₀]; positivity
    lo_pos := hlo
    hi_pos := hhi
    span := fun m hm => by rw [hcast m hm]; exact hsize m hm
    clock_budget := ?_
    clock_ratio := ?_
    starts_above := ?_
    startup_size := ?_
    startup_mass := ?_
    arc_mass := ?_ }, rfl, rfl, rfl, rfl⟩
  · have hrb : (r : ℝ) ≤ 5 * b := by
      apply (le_of_mul_le_mul_right _ hlog2)
      have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith only [hrLog', hbLogLo, hlog1, hlog2le,
        mul_nonneg (show 0 ≤ s - 15 / 16 by dsimp [s]; linarith) (show 0 ≤ Real.log (M : ℝ) by linarith)]
    have : r ≤ 5 * b := by exact_mod_cast hrb
    dsimp only [D]
    omega
  · have he : 4 * hi / lo = 4 * U / L := by
      dsimp only [hi, lo]
      field_simp
    simp only [J, he, le_refl]
  · intro m hm
    have h := scaled_rpow_le hM0 (s := s) (t := k)
      (by simpa [s] using (le_max_right _ _).trans hgap : 2 / L ≤ (M : ℝ) ^ ((k : ℝ) - s))
    rw [Real.rpow_natCast] at h
    have hstrong : 2 * (M : ℝ) ^ s ≤ lo := by
      dsimp only [lo]
      have hh := mul_le_mul_of_nonneg_right h hL.le
      calc
        _ = (2 / L * (M : ℝ) ^ s) * L := by field_simp
        _ ≤ _ := by simpa only [mul_comm ((M : ℝ) ^ k) L] using hh
    have hh : (2 : ℝ) ^ b < (polynomialValue P m : ℝ) := by
      rw [hcast m hm]
      exact hblo.trans_lt ((show (M : ℝ) ^ s < 2 * (M : ℝ) ^ s by
        linarith only [Real.rpow_pos_of_pos hM0 s]).trans_le (hstrong.trans (hsize m hm).1))
    exact_mod_cast hh
  · intro m hm
    have hrY : (r : ℝ) ≤ 3 * (2 : ℝ) ^ b := by
      apply (le_of_mul_le_mul_right _ hlog2)
      rw [Real.rpow_one] at hcarry
      rw [div_mul_eq_mul_div] at hcarry
      have hh := (div_le_iff₀ hlog2).mp hcarry
      have hbig := mul_le_mul_of_nonneg_right hbhi.le hlog2.le
      nlinarith only [hrLog', hh, hbig, hlog1, Real.log_two_lt_d9]
    have hExp : Real.exp ((r : ℝ) / (3 * (2 : ℝ) ^ b)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hrY))
    have hcut := natPower_dyadic_fraction hM0 (s := 1) (by simpa using hrLog) (c := 1 / 8) (by norm_num)
    rw [mul_one] at hcut
    have h := scaled_rpow_le hM0 (s := k - 1 / 8) (t := s)
      (C := 4 * U * Real.exp 1)
      (by
        rw [show s - ((k : ℝ) - 1 / 8) = (1 / 16 : ℝ) by dsimp only [s]; ring]
        exact (le_max_left _ _).trans hgap)
    rw [cutoff_rpow hθeq, hcast m hm]
    calc
      _ ≤ (M : ℝ) ^ (-(1 / 8 : ℝ)) * hi * Real.exp 1 := by
        have hn := hlo.le.trans (hsize m hm).1
        exact mul_le_mul (mul_le_mul hcut (hsize m hm).2 hn (by positivity))
          hExp (by positivity) (by positivity)
      _ = (4 * U * Real.exp 1 * (M : ℝ) ^ ((k : ℝ) - 1 / 8)) / 4 := by
        dsimp only [hi]
        rw [sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_natCast]
        ring
      _ ≤ (M : ℝ) ^ s / 4 := by linarith only [h]
      _ ≤ (2 : ℝ) ^ b := by linarith only [hbhi, Real.rpow_pos_of_pos hM0 s]
  · have hkj : 4 * u * (k * j + v + 1) ≤ r := by
      apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      apply (le_of_mul_le_mul_right _ hlog2)
      have h₁ := mul_le_mul_of_nonneg_left hjLog (show 0 ≤ 8 * (u : ℝ) * k by positivity)
      have heq : 8 * (u : ℝ) * k * δ = 1 := by
        dsimp only [δ]
        field_simp
      have h₁' : 8 * (u : ℝ) * k * j * Real.log 2 ≤ Real.log M := calc
        _ ≤ (8 * (u : ℝ) * k * δ) * Real.log M := by
          change (8 * (u : ℝ) * k) * ((j : ℝ) * Real.log 2) ≤ _ at h₁
          nlinarith only [h₁]
        _ = _ := by rw [heq, one_mul]
      have h₂ := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
      nlinarith only [hrLog, h₁', h₂]
    have h := hresidue j r M M hrNat (by
      rw [show P.natDegree - 1 + 1 = k by dsimp only [k]; omega]
      exact hkj)
    have heval (m) (hm : m ∈ Finset.Ico M (2 * M)) :
        (polynomialValue P m : ZMod (2 ^ r)) = ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ r)) := by
      have h : 0 ≤ P.eval (m : ℤ) := by exact_mod_cast (hlo.le.trans (hsize m hm).1)
      simpa only [Int.cast_natCast, polynomialValue] using
        congrArg (fun z : ℤ => (z : ZMod (2 ^ r))) (Int.toNat_of_nonneg h)
    have hf : (Finset.Ico M (2 * M)).filter
        (fun m => (polynomialValue P m : ZMod (2 ^ r)) ∈ badPrefixes r ((3 : ℝ) ^ (θ * r) / 2 ^ r)) =
        (Finset.Ico M (M + M)).filter
        (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ r)) ∈ badPrefixes r ((3 : ℝ) ^ (θ * r) / 2 ^ r)) := by
      rw [two_mul]
      apply Finset.filter_congr
      intro m hm
      rw [heval m (by simpa only [two_mul] using hm)]
    refine (mass_one _ _).trans_le ((congrArg (fun S : Finset ℕ => (S.card : ℝ)) hf).trans_le (h.trans ?_))
    have hjM : (2 : ℝ) ^ j ≤ M := hjlo.trans
      ((Real.rpow_le_rpow_of_exponent_le hM1 hδ').trans_eq (Real.rpow_one _))
    have hratio : 1 ≤ (M : ℝ) / (2 : ℝ) ^ j :=
      (le_div_iff₀ (by positivity)).mpr (by simpa using hjM)
    have hdiv : (↑(M / 2 ^ (j + 1)) : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ j := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hh : M / 2 ^ (j + 1) * 2 ^ (j + 1) ≤ M := Nat.div_mul_le_self _ _
      have hh' : (↑(M / 2 ^ (j + 1)) : ℝ) * (2 : ℝ) ^ (j + 1) ≤ M := by exact_mod_cast hh
      rw [pow_succ (2 : ℝ)] at hh'
      nlinarith only [hh', show 0 ≤ (↑(M / 2 ^ (j + 1)) : ℝ) * (2 : ℝ) ^ j by positivity]
    have h₁ : (↑((P.natDegree - 1) * (M / 2 ^ (j + 1) + 1)) : ℝ) ≤
        (2 * k) * ((M : ℝ) / (2 : ℝ) ^ j) := by
      push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hh : (↑(P.natDegree - 1) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.sub_le P.natDegree 1
      calc
        _ ≤ (k : ℝ) * (2 * ((M : ℝ) / (2 : ℝ) ^ j)) := by gcongr; linarith
        _ = _ := by ring
    have h₂ : (2 : ℝ) ^ r / (2 : ℝ) ^ (2 * j) ≤ 2 * ((M : ℝ) / (2 : ℝ) ^ j) := by
      calc
        _ ≤ (2 * (M : ℝ)) / (2 : ℝ) ^ j := by
          refine (div_le_div_of_nonneg_right hrHi (by positivity)).trans ?_
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ = _ := by ring
    have h₃ : (M : ℝ) / (2 : ℝ) ^ j ≤ 2 * (M : ℝ) * (M : ℝ) ^ (-δ) := by
      rw [Real.rpow_neg hM0.le]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ (M : ℝ) * ((2 * (2 : ℝ) ^ j) / (M : ℝ) ^ δ) := by
          conv_lhs => rw [← mul_one (M : ℝ)]
          gcongr
          exact (le_div_iff₀ (by positivity)).mpr (by simpa using hjhi.le)
        _ = _ := by ring
    have h₄ := scaled_rpow_le hM0 (s := -δ) (t := -(δ / 2))
      (C := 4 * (k : ℝ) + 4) (by
        rwa [show -(δ / 2) - -δ = δ / 2 by ring])
    have h₅ : (M : ℝ) ^ (-(δ / 2)) ≤ σ ^ b := by
      change (M : ℝ) ^ (-(δ / 2)) ≤ ((2 : ℝ) ^ (-δ / (2 * s))) ^ b
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos hM0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hbLog (show 0 ≤ δ / (2 * s) by positivity)
      have he : δ / (2 * s) * s = δ / 2 := by field_simp
      have hf : δ / (2 * s) * ((b : ℝ) * Real.log 2) ≤ (δ / (2 * s) * s) * Real.log M := by
        change δ / (2 * s) * ((b : ℝ) * Real.log 2) ≤ _ at hh
        nlinarith only [hh]
      rw [he] at hf
      rw [neg_div]
      nlinarith only [hf]
    calc
      _ ≤ (2 * k + 2) * ((M : ℝ) / (2 : ℝ) ^ j) := by linarith only [h₁, h₂]
      _ ≤ (2 * k + 2) * (2 * (M : ℝ) * (M : ℝ) ^ (-δ)) := by gcongr
      _ = (M : ℝ) * ((4 * k + 4) * (M : ℝ) ^ (-δ)) := by ring
      _ ≤ (C₀ * M) * σ ^ b := by
        have hMC : (M : ℝ) ≤ C₀ * M := by simpa using mul_le_mul_of_nonneg_right hC₀ hM0.le
        exact mul_le_mul hMC (h₄.trans h₅) (by positivity) (by positivity)
  · intro e _ heb c hc t
    let z := 16 * (e / q)
    let γ := multiplier c.1 c.2
    have hzem : z * 2 ≤ e := by
      have hq32 : 32 ≤ q := le_max_left _ _
      have hh := Nat.mul_le_mul_right (e / q) hq32
      have ht := hh.trans (by simpa only [Nat.mul_comm q (e / q)] using Nat.div_mul_le_self e q)
      change 32 * (e / q) ≤ _ at ht
      dsimp only [z]
      omega
    -- At the finitely many smaller heights, the whole sample fits the arc budget.
    by_cases hℓ : 2 * ℓ₀ ≤ e
    swap
    · have hz : z ≤ 2 * ℓ₀ := by omega
      have hR : (2 : ℝ) ^ z ≤ C₀ :=
        (pow_le_pow_right₀ (by norm_num) hz).trans (le_max_left _ _)
      have hmass := mass_one_mono (Finset.Ico M (2 * M))
        (p := fun m => Arc (2 ^ z) t (γ * polynomialValue P m))
        (q := fun _ => True) (fun _ _ _ => trivial)
      rw [mass_one _ (fun _ : ℕ => True), Finset.filter_true, Nat.card_Ico] at hmass
      refine hmass.trans ?_
      rw [show 2 * M - M = M by omega, le_div_iff₀ (by positivity)]
      push_cast
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hR hM0.le
    have hclock : (2 : ℝ) ^ e / (4 * hi) ≤ γ ∧ γ ≤ (2 : ℝ) ^ e / lo := by
      unfold admissibleClocks at hc
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2
    have hγ : 0 < γ := (show 0 < (2 : ℝ) ^ e / (4 * hi) by positivity).trans_le hclock.1
    have hfrac : γ ≤ (M : ℝ) ^ (-(1 / 32 : ℝ)) := by
      have hexp32 : -(1 / 32 : ℝ) - -(1 / 16 : ℝ) = 1 / 32 := by norm_num
      have h := scaled_rpow_le hM0 (s := -(1 / 16 : ℝ)) (t := -(1 / 32 : ℝ))
        (C := 1 / L) (by rw [hexp32]; exact hfreq)
      refine (hclock.2.trans (div_le_div_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num) heb).trans hblo) hlo.le)).trans ?_
      dsimp only [lo]
      rw [show s = (k : ℝ) + -(1 / 16) by dsimp [s]; ring,
        Real.rpow_add hM0, Real.rpow_natCast]
      calc
        _ = 1 / L * (M : ℝ) ^ (-(1 / 16 : ℝ)) := by field_simp
        _ ≤ _ := h
    have hqr : (16 : ℝ) * s ≤ (q : ℝ) * e₀ := by
      have hh := (div_lt_iff₀ he₀).mp hq₀
      have hqq : (q₀ : ℝ) ≤ q := by exact_mod_cast le_max_right 32 q₀
      exact hh.le.trans (mul_le_mul_of_nonneg_right hqq he₀.le)
    have hzq : z * q ≤ 16 * e := by
      dsimp only [z]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have hres₁ : (2 : ℝ) ^ z ≤ (M : ℝ) ^ e₀ := by
      have hzqR : (z : ℝ) * q ≤ 16 * (e : ℝ) := by exact_mod_cast hzq
      have hebR : (e : ℝ) ≤ b := Nat.cast_le.mpr heb
      have hqR : (0 : ℝ) < q := by
        exact_mod_cast (show 0 < q from lt_of_lt_of_le (by decide : 0 < 32) (le_max_left _ _))
      have hh : (z : ℝ) * Real.log 2 ≤ e₀ * Real.log M := by
        apply (le_of_mul_le_mul_right _ hqR)
        calc
          _ ≤ (16 * (e : ℝ)) * Real.log 2 := by
            have h := mul_le_mul_of_nonneg_right hzqR hlog2.le
            nlinarith only [h]
          _ ≤ 16 * (s * Real.log M) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hebR hlog2.le).trans hbLog) (by norm_num)
          _ ≤ _ := by
            have hlog0 : 0 ≤ Real.log (M : ℝ) := by linarith only [hlog1]
            have hh := mul_le_mul_of_nonneg_right hqr hlog0
            nlinarith only [hh]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hM0]
      exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hh)
    have hres₂ : (2 : ℝ) ^ z ≤ γ * (M : ℝ) ^ k := by
      have he₁ : ℓ₀ ≤ e - z := by omega
      have hh : 4 * U * (2 : ℝ) ^ z ≤ (2 : ℝ) ^ e := calc
        _ ≤ (2 : ℝ) ^ (e - z) * (2 : ℝ) ^ z := mul_le_mul_of_nonneg_right (hℓ₀ _ he₁) (by positivity)
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega : z ≤ e)]
      have hh' := mul_le_mul_of_nonneg_right hclock.1
        (show 0 ≤ (M : ℝ) ^ k by positivity)
      refine le_trans ?_ hh'
      have hden : (2 : ℝ) ^ e / (4 * hi) * (M : ℝ) ^ k = (2 : ℝ) ^ e / (4 * U) := by
        dsimp only [hi]
        field_simp
      rw [hden, le_div_iff₀ (by positivity)]
      simpa only [mul_comm] using hh
    have ha := harc M ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) γ hγ hfrac
      (2 ^ z) (by positivity) (by push_cast; exact le_min hres₁ hres₂) t
    refine le_trans ?_ ((ha).trans ?_)
    · apply mass_one_mono
      intro m hm
      rw [hcast m hm]
      exact id
    · gcongr
      exact le_max_right _ _

private lemma eventually_descent_level_ge {s : ℝ} (hs : 0 < s) (B : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ b : ℕ,
      (s / 2) * Real.log (M : ℝ) ≤ (b : ℝ) * Real.log 2 → B ≤ b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_nat_log_ge ((B : ℝ) * Real.log 2 / (s / 2))] with M hM b hb
  exact_mod_cast (le_of_mul_le_mul_right
    (((div_le_iff₀ (by positivity : 0 < s / 2)).mp hM).trans (by simpa only [mul_comm] using hb)) hlog2 :
      (B : ℝ) ≤ b)

private lemma descent_time_bound {M b D : ℕ} {s : ℝ}
    (hb : (b : ℝ) * Real.log 2 ≤ s * Real.log (M : ℝ)) :
    2 * (D * b) ≤ ⌊(2 * (D : ℝ) * s / Real.log 2) * Real.log (M : ℝ)⌋₊ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Nat.le_floor
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linear_combination (2 * (D : ℝ)) * hb

private lemma bad_fraction_le {M t t' : ℕ} {x : ℕ → ℕ} {y z : ℕ → ℝ}
    (hM : 0 < (M : ℝ)) (ht : t ≤ t')
    (hy : ∀ m ∈ Finset.Ico M (2 * M), y m ≤ z m) {E : ℝ}
    (h : mass (Finset.Ico M (2 * M)) (fun _ => 1)
      (fun m => ∀ k ≤ t, y m ≤ (Collatz.step^[k] (x m) : ℝ)) ≤ E) :
    open Classical in
    (((Finset.Ico M (2 * M)).filter
      (fun m => ∀ k ≤ t', z m < (Collatz.step^[k] (x m) : ℝ))).card : ℝ) / M ≤ E / M := by
  classical
  apply div_le_div_of_nonneg_right _ hM.le
  have hh := (mass_one_mono (Finset.Ico M (2 * M))
    (fun m hm (hbad : ∀ k ≤ t', z m < (Collatz.step^[k] (x m) : ℝ)) k hk =>
      (hy m hm).trans (hbad k (hk.trans ht)).le)).trans h
  exact (mass_one _ _).symm.trans_le hh

/-- Almost every polynomial value reaches a polylogarithmic height within
a logarithmic number of literal Collatz steps. -/
theorem collatz_polynomial_polylog_descent (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (hlc : 0 < P.leadingCoeff) {A : ℝ} (_hA : 0 < A) :
    open Classical in
    ∃ (K : ℕ) (C_time C_exc : ℝ) (M₀ : ℕ), 0 < K ∧ 0 < C_time ∧ 0 < C_exc ∧
      ∀ M ≥ M₀,
        (((Finset.Ico M (2 * M)).filter (fun m : ℕ =>
          ∀ j ≤ ⌊C_time * Real.log (M : ℝ)⌋₊,
            Real.log (M : ℝ) ^ K < (Collatz.step^[j] ((P.eval (m : ℤ)).toNat) : ℝ))).card : ℝ)
          / M ≤ C_exc / Real.log (M : ℝ) ^ A := by
  classical
  obtain ⟨s, θ, σ, C, q, a, D, J, hs, hC, hθ, hθ', hσ, hσ', hq, hshrink, hsample⟩ :=
    polynomial_descent_sample P hP hlc
  let D' := max 1 D
  let N := ⌈A⌉₊
  let B := 1 + descentClockCost D J * 2 ^ (N + 3)
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B, descentClockCost]; positivity
  obtain ⟨K, b₀, hK, hdescent⟩ := collatz_twoCondition_polylog_descent (ι := ℕ)
    q a D J N hθ hθ' hσ hσ' hq hshrink
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hsample.and ((eventually_descent_level_ge hs b₀).and (eventually_nat_log_ge ((s / L) ^ (K + 1)))))
  refine ⟨K + 2, 2 * (D' : ℝ) * s / L, B * C * (2 * L / s) ^ N, M₀,
    by omega, ?_, by positivity, ?_⟩
  · have : (1 : ℝ) ≤ D' := by exact_mod_cast le_max_left 1 D
    positivity
  intro M hM
  obtain ⟨⟨hMpos, hlog, hbLo, hbHi, _, hsample⟩, hlevel, hheight⟩ := hM₀ M hM
  let b := Nat.log 2 ⌊(M : ℝ) ^ s⌋₊
  obtain ⟨S, hI, hw, hx, hscale⟩ := hsample (K * Nat.log 2 b)
  have hd := hdescent b (hlevel b hbLo) S
  rw [hI, hw, hx, hscale] at hd
  have hclock : 2 * (D * b) ≤ ⌊(2 * (D' : ℝ) * s / L) * Real.log (M : ℝ)⌋₊ :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_max_right _ _))).trans (descent_time_bound hbHi)
  have hb₁ : (b : ℝ) ≤ (s / L) * Real.log (M : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    exact hbHi
  have hb₂ : Real.log (M : ℝ) ≤ (2 * L / s) * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    nlinarith only [hbLo]
  have hbpos : (0 : ℝ) < b := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 2 * L / s by positivity)
    linarith only [this, hlog, hb₂]
  have hy : (b : ℝ) ^ (K + 1) ≤ Real.log (M : ℝ) ^ (K + 2) := calc
    _ ≤ (s / L * Real.log (M : ℝ)) ^ (K + 1) := pow_le_pow_left₀ (by positivity) hb₁ _
    _ = (s / L) ^ (K + 1) * Real.log (M : ℝ) ^ (K + 1) := by rw [mul_pow]
    _ ≤ _ := by
      calc
        _ ≤ Real.log (M : ℝ) * Real.log (M : ℝ) ^ (K + 1) :=
          mul_le_mul_of_nonneg_right hheight (by positivity)
        _ = _ := by rw [← pow_succ', show K + 1 + 1 = K + 2 by omega]
  have hh : mass (Finset.Ico M (2 * M)) (fun _ => 1)
      (fun m => ∀ j ≤ 2 * (D * b), (b : ℝ) ^ (K + 1) ≤
        (Collatz.step^[j] (polynomialValue P m) : ℝ)) ≤ B * (C * M) / (b : ℝ) ^ N := by
    refine (mass_one_mono _ (fun m _ h j hj => ?_)).trans hd
    have hcast := h j hj
    exact_mod_cast hcast
  refine (bad_fraction_le hMpos hclock (fun _ _ => hy) hh).trans ?_
  have hn : A ≤ (N : ℝ) := Nat.le_ceil A
  have hp : Real.log (M : ℝ) ^ A ≤ (2 * L / s) ^ N * (b : ℝ) ^ N := calc
    _ ≤ Real.log (M : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog hn
    _ ≤ _ := by rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hb₂ _
  calc
    _ = (B * C) / (b : ℝ) ^ N := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      calc
        _ ≤ (B * C) * ((2 * L / s) ^ N * (b : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring)

/-- The polynomial polylogarithmic descent theorem for square starting values. -/
theorem collatz_squares_polylog_descent {A : ℝ} (hA : 0 < A) :
    open Classical in
    ∃ (K : ℕ) (C_time C_exc : ℝ) (M₀ : ℕ), 0 < K ∧ 0 < C_time ∧ 0 < C_exc ∧
      ∀ M ≥ M₀,
        (((Finset.Ico M (2 * M)).filter (fun m : ℕ =>
          ∀ j ≤ ⌊C_time * Real.log (M : ℝ)⌋₊,
            Real.log (M : ℝ) ^ K < (Collatz.step^[j] (m ^ 2) : ℝ))).card : ℝ)
          / M ≤ C_exc / Real.log (M : ℝ) ^ A := by
  let P := (Polynomial.X : Polynomial ℤ) ^ 2
  have hp : 0 < P.natDegree := by simp [P, Polynomial.natDegree_pow]
  have hlc : 0 < P.leadingCoeff := by simp [P]
  have he (m : ℕ) : (P.eval (m : ℤ)).toNat = m ^ 2 := by
    rw [show P.eval (m : ℤ) = ((m ^ 2 : ℕ) : ℤ) by simp [P]]
    exact Int.toNat_natCast _
  simpa only [he] using collatz_polynomial_polylog_descent P hp hlc hA

/-- Almost every polynomial value reaches its own positive power threshold
within a logarithmic number of literal Collatz steps. -/
theorem collatz_polynomial_power_descent (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (hlc : 0 < P.leadingCoeff) {ε : ℝ} (hε : 0 < ε) :
    open Classical in
    ∃ (c C_time C_exc : ℝ) (M₀ : ℕ), 0 < c ∧ 0 < C_time ∧ 0 < C_exc ∧
      ∀ M ≥ M₀,
        (((Finset.Ico M (2 * M)).filter (fun m : ℕ =>
          ∀ j ≤ ⌊C_time * Real.log (M : ℝ)⌋₊,
            ((P.eval (m : ℤ) : ℤ) : ℝ) ^ ε <
              (Collatz.step^[j] ((P.eval (m : ℤ)).toNat) : ℝ))).card : ℝ)
          / M ≤ C_exc * (M : ℝ) ^ (-c) := by
  classical
  obtain ⟨s, θ, σ, C, q, a, D, J, hs, hC, hθ, hθ', hσ, hσ', hq, hshrink, hsample⟩ :=
    polynomial_descent_sample P hP hlc
  let D' := max 1 D
  let E := ε / (2 * s)
  let B := 1 + descentClockCost D J
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B, descentClockCost]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨R, b₀, c, hc, hdescent⟩ := collatz_twoCondition_power_descent (ι := ℕ)
    q a D J hθ hθ' hσ hσ' hE hq hshrink
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hsample.and (eventually_descent_level_ge hs b₀))
  refine ⟨c * (s / 2), 2 * (D' : ℝ) * s / Real.log 2, B * C, M₀,
    by positivity, ?_, by positivity, ?_⟩
  · have : (1 : ℝ) ≤ D' := by exact_mod_cast le_max_left 1 D
    positivity
  intro M hM
  obtain ⟨⟨hMpos, _, hbLo, hbHi, hvalue, hsample⟩, hlevel⟩ := hM₀ M hM
  let b := Nat.log 2 ⌊(M : ℝ) ^ s⌋₊
  obtain ⟨S, hI, hw, hx, hscale⟩ := hsample (2 * q * (b / R))
  have hd := hdescent b (hlevel b hbLo) S
  rw [hI, hw, hx, hscale] at hd
  have hclock : 2 * (D * b) ≤ ⌊(2 * (D' : ℝ) * s / Real.log 2) * Real.log (M : ℝ)⌋₊ :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_max_right _ _))).trans (descent_time_bound hbHi)
  have hy (m) (hm : m ∈ Finset.Ico M (2 * M)) :
      (2 : ℝ) ^ (E * (b : ℝ)) ≤ ((P.eval (m : ℤ) : ℤ) : ℝ) ^ ε := calc
    _ ≤ (M : ℝ) ^ ((1 / 2 : ℝ) * ε) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hMpos]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hbHi hE.le
      change E * ((b : ℝ) * Real.log 2) ≤ E * (s * Real.log M) at h
      have hEs : E * s = ε / 2 := by dsimp only [E]; field_simp
      have hh : E * ((b : ℝ) * Real.log 2) ≤ (E * s) * Real.log M := by nlinarith only [h]
      rw [hEs] at hh
      nlinarith only [hh]
    _ = ((M : ℝ) ^ (1 / 2 : ℝ)) ^ ε := Real.rpow_mul hMpos.le _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (hvalue m hm) hε.le
  refine (bad_fraction_le hMpos hclock hy hd).trans ?_
  calc
    _ = (B * C) * (2 : ℝ) ^ (-c * (b : ℝ)) := by dsimp only [B]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (natPower_dyadic_fraction hMpos hbLo hc.le) (by positivity)

/-- Prime parameters lose one power of the logarithm in the exception fraction. -/
theorem collatz_prime_polynomial_polylog_descent (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (hlc : 0 < P.leadingCoeff) {A : ℝ} (hA : 0 < A) :
    open Classical in
    ∃ (K : ℕ) (C_time C_exc : ℝ) (M₀ : ℕ), 0 < K ∧ 0 < C_time ∧ 0 < C_exc ∧
      ∀ M ≥ M₀,
        let primes := (Finset.Ico M (2 * M)).filter Nat.Prime
        ((primes.filter (fun p : ℕ => ∀ j ≤ ⌊C_time * Real.log (M : ℝ)⌋₊,
            Real.log (M : ℝ) ^ K < (Collatz.step^[j] ((P.eval (p : ℤ)).toNat) : ℝ))).card : ℝ)
          / primes.card ≤ C_exc / Real.log (M : ℝ) ^ A := by
  classical
  obtain ⟨K, T, C, M₀, hK, hT, hC, h⟩ := collatz_polynomial_polylog_descent P hP hlc
    (show 0 < A + 1 by positivity)
  refine ⟨K, T, (48 / Real.log 4) * C, max 1024 M₀, hK, hT, by positivity, ?_⟩
  intro M hM
  have h1024 : 1024 ≤ M := (le_max_left _ _).trans hM
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  let bad (p : ℕ) : Prop := ∀ j ≤ ⌊T * Real.log (M : ℝ)⌋₊,
    Real.log (M : ℝ) ^ K < (Collatz.step^[j] ((P.eval (p : ℤ)).toNat) : ℝ)
  let S := Finset.Ico M (2 * M)
  have hm : ((S.filter bad).card : ℝ) / M ≤ C / Real.log (M : ℝ) ^ (A + 1) :=
    h M ((le_max_right _ _).trans hM)
  change (((S.filter Nat.Prime).filter bad).card : ℝ) / (S.filter Nat.Prime).card ≤ _
  rw [@Finset.filter_congr_decidable ℕ (S.filter Nat.Prime) bad _
    (fun m => Classical.propDecidable (bad m))]
  refine (prime_restriction_exception_fraction M h1024 bad).trans ?_
  calc
    _ = (48 / Real.log 4 * Real.log (M : ℝ)) * (((S.filter bad).card : ℝ) / M) := by
      dsimp only [S]
      rw [@Finset.filter_congr_decidable ℕ (Finset.Ico M (2 * M)) bad
        (fun m => Classical.propDecidable (bad m)) _]
      ring
    _ ≤ (48 / Real.log 4 * Real.log (M : ℝ)) * (C / Real.log (M : ℝ) ^ (A + 1)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      rw [Real.rpow_add hlog, Real.rpow_one]
      field_simp

/-! ## Odd progressions in short intervals -/

private noncomputable def intervalCount (H d offset : ℕ) : ℕ :=
  ⌈((H : ℝ) - offset) / d⌉₊

private lemma intervalCount_bounds {H d offset : ℕ}
    (hd : 0 < d) (hoff : offset < d) (hHd : 2 * (d : ℝ) ≤ H) :
    (H : ℝ) / (2 * d) ≤ (intervalCount H d offset : ℝ) ∧
      (intervalCount H d offset : ℝ) ≤ 2 * (H : ℝ) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hoffR : (offset : ℝ) < d := by exact_mod_cast hoff
  have hh : 0 ≤ ((H : ℝ) - offset) / d := div_nonneg (by linarith only [hHd, hoffR, hdR]) hdR.le
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (Nat.le_ceil _)
    apply (div_le_div_iff₀ (by positivity) hdR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hHd hdR.le,
      mul_le_mul_of_nonneg_right hoffR.le hdR.le]
  · have hc := (Nat.ceil_lt_add_one hh).le
    refine hc.trans ?_
    apply (le_div_iff₀ hdR).mpr
    rw [add_mul, div_mul_cancel₀ _ hdR.ne', one_mul]
    linarith only [hHd, Nat.cast_nonneg (α := ℝ) offset]

private noncomputable def criticalDrift : ℝ :=
  1 - Real.log 3 / (2 * Real.log 2)

private lemma affine_drift_parameters {η β : ℝ} (hβ : 0 ≤ β)
    (hβ' : β < criticalDrift * η / (1 + criticalDrift)) :
    ∃ g μ θ : ℝ, 0 < g ∧ g < 1 ∧ β < μ ∧ μ < g * (η - β) ∧ μ < η ∧
      1 / 2 < θ ∧ θ < 1 ∧ θ * Real.log 3 = (1 - g) * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  have h34 := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 ^ (2 : ℕ))
  rw [Real.log_pow] at h34
  norm_num at h34
  have hcrit : 0 < criticalDrift := by
    dsimp only [criticalDrift]
    linarith only [(div_lt_iff₀ (show 0 < 2 * Real.log 2 by positivity)).mpr
      (show Real.log 3 < 1 * (2 * Real.log 2) by linarith only [h34])]
  have hcrit' : criticalDrift < 1 := by dsimp [criticalDrift]; linarith only [div_pos h3 (by positivity : 0 < 2 * Real.log 2)]
  have hgap : β < criticalDrift * (η - β) := by
    have hh := (lt_div_iff₀ (show 0 < 1 + criticalDrift by positivity)).mp hβ'
    nlinarith only [hh]
  have hηβ : 0 < η - β := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hcrit.le h
    linarith only [hgap, hh, hβ]
  let g := (β / (η - β) + criticalDrift) / 2
  have hgcrit : g < criticalDrift := by
    dsimp only [g]
    linarith only [(div_lt_iff₀ hηβ).mpr hgap]
  have hg : 0 < g := by dsimp only [g]; linarith only [div_nonneg hβ hηβ.le, hcrit]
  have hg' : g < 1 := hgcrit.trans hcrit'
  have hβg : β < g * (η - β) := by
    apply (div_lt_iff₀ hηβ).mp
    dsimp only [g]
    linarith only [(div_lt_iff₀ hηβ).mpr hgap]
  let μ := (β + g * (η - β)) / 2
  let θ := (1 - g) * Real.log 2 / Real.log 3
  have hμ : β < μ := by dsimp only [μ]; linarith
  have hμ' : μ < g * (η - β) := by dsimp only [μ]; linarith
  refine ⟨g, μ, θ, hg, hg', hμ, hμ', ?_, ?_, ?_, ?_⟩
  · exact hμ'.trans_le ((mul_le_of_le_one_left hηβ.le hg'.le).trans (by linarith))
  · apply (lt_div_iff₀ h3).mpr
    have hh := sub_lt_sub_left hgcrit 1
    change 1 - (1 - Real.log 3 / (2 * Real.log 2)) < 1 - g at hh
    rw [sub_sub_cancel] at hh
    have h := (div_lt_iff₀ (show 0 < 2 * Real.log 2 by positivity)).mp hh
    linarith only [h]
  · apply (div_lt_iff₀ h3).mpr
    nlinarith only [h23, mul_pos hg h2]
  · dsimp only [θ]
    field_simp

private lemma entropy_dyadic_tail {ρ V : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    {q a ℓ : ℕ} (hq : 0 < q) (ha : 0 < a) (hV : 0 < V)
    (hℓ : V < 2 * (2 : ℝ) ^ ℓ) :
    ρ ^ (a * (ℓ / q)) ≤
      Real.exp (-2 * Real.log ρ) * V ^ (Real.log ρ / ((q : ℝ) * Real.log 2)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hρlog := Real.log_neg hρ hρ'
  have hdivN : ℓ < (ℓ / q + 1) * q := by
    rw [← Nat.div_lt_iff_lt_mul hq]
    omega
  have hdiv : (ℓ : ℝ) < ((↑(ℓ / q) : ℝ) + 1) * q := by exact_mod_cast hdivN
  have hℓlog := Real.log_lt_log hV hℓ
  rw [Real.log_mul (by norm_num) (pow_ne_zero ℓ (by norm_num)), Real.log_pow] at hℓlog
  have hh : Real.log V / ((q : ℝ) * Real.log 2) ≤ (↑(ℓ / q) : ℝ) + 2 := by
    apply (div_le_iff₀ (mul_pos hqR h2)).mpr
    have h₁ := mul_le_mul_of_nonneg_right hdiv.le h2.le
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith only [h₁, hℓlog, mul_le_mul_of_nonneg_right hq₁ h2.le]
  refine (pow_le_pow_of_le_one hρ.le hρ'.le (Nat.le_mul_of_pos_left _ ha)).trans ?_
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hV, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp := mul_le_mul_of_nonpos_right hh hρlog.le
  calc
    _ ≤ Real.log V / ((q : ℝ) * Real.log 2) * Real.log ρ - 2 * Real.log ρ := by linarith only [hp]
    _ = _ := by ring

private lemma cutoff_base {θ g : ℝ} (hθ : θ * Real.log 3 = (1 - g) * Real.log 2) :
    (3 : ℝ) ^ θ / 2 = (2 : ℝ) ^ (-g) := by
  simpa using cutoff_rpow hθ 1

private lemma affine_shortInterval_estimate {η β : ℝ} (_hη : 0 < η) (hη' : η ≤ 1)
    (hβ : 0 ≤ β) (hβ' : β < criticalDrift * η / (1 + criticalDrift)) :
    ∃ (C T c α ν L : ℝ), 0 < C ∧ 0 < T ∧ 0 < c ∧ 0 < α ∧ 0 < ν ∧ 0 < L ∧
      ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (X : ℝ) ∧
        ∀ H d offset : ℕ, (X : ℝ) ^ η ≤ H → H ≤ X → Odd d → (d : ℝ) ≤ (X : ℝ) ^ β →
          offset < d → ∀ V : ℝ, L * Real.log (X : ℝ) ^ (2 : ℕ) ≤ V → V ≤ (X : ℝ) ^ ν →
          mass (Finset.range (intervalCount H d offset)) (fun _ => 1)
            (fun m => ∀ j ≤ ⌊T * Real.log (X : ℝ)⌋₊,
              25 * ((X : ℝ) / H) * V < (Collatz.step^[j] (X + offset + d * m) : ℝ)) ≤
            C * ((H : ℝ) / d) * ((X : ℝ) ^ (-c) + Real.log (X : ℝ) ^ (3 : ℕ) * V ^ (-α)) := by
  obtain ⟨g, μ, θ, hg, hg', hμ, hμ', hμη, hθ, hθ', hθeq⟩ :=
    affine_drift_parameters hβ hβ'
  have hμ0 : 0 < μ := hβ.trans_lt hμ
  have hgap : 0 < η - β := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ρ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ' : ρ < 1 := badPrefix_entropy_factor_lt_one hθ hθ'
  have hbase : (3 : ℝ) ^ θ / 2 < 1 := by
    rw [cutoff_base hθeq]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hg)
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hbase
  have ha₀ : 0 < a := by
    by_contra! hz
    have : a = 0 := by omega
    norm_num [this] at ha
  let q := max 2 a
  have hq : 2 ≤ q := le_max_left _ _
  have hq₀ : 0 < q := by omega
  let τ := (2 + (a : ℝ)) / Real.log 2
  let c := (-Real.log ρ / Real.log 2) * ((η - β) / 2)
  let α := -Real.log ρ / ((q : ℝ) * Real.log 2)
  let ν := (η - μ) / 2
  let L := max ((2 : ℝ) ^ (2 * q + 2)) ((8 * τ / 3) ^ (2 : ℕ))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hc : 0 < c := by
    dsimp only [c]
    exact mul_pos (div_pos (neg_pos.mpr (Real.log_neg hρ hρ')) h2) (by positivity)
  have hα : 0 < α := by
    dsimp only [α]
    exact div_pos (neg_pos.mpr (Real.log_neg hρ hρ')) (by positivity)
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hL : 0 < L := by dsimp [L]; positivity
  let C := 4 + 72 * (τ * (τ / 3 + 2) / Real.log 2) * Real.exp (-2 * Real.log ρ)
  refine ⟨C, 2 * τ, c, α, ν, L, by dsimp [C]; positivity, by positivity,
    hc, hα, hν, hL, ?_⟩
  filter_upwards [eventually_nat_log_ge (max 1 (Real.log 4)),
    eventually_ge_atTop (1 : ℕ),
    eventually_nat_power_ge 2 (s := (η - β) / 2) (by positivity),
    eventually_nat_power_ge 50 (s := μ - β) (sub_pos.mpr hμ),
    eventually_nat_power_ge (Real.exp 1 * 8 * (2 : ℝ) ^ g) (s := g * (η - β) - μ) (sub_pos.mpr hμ'),
    eventually_log_le_power (2 * τ) 1 (s := 1 - μ) (by linarith)] with X hlog hX hNgap hslope hsize hcarry
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := zero_lt_one.trans_le hX1
  have hlog1 : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog
  have hlog4 : Real.log 4 ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlog
  refine ⟨hlog1, ?_⟩
  intro H d offset hH hHX hd hdb hoff V hV hVhi
  have hd0 : 0 < d := by obtain ⟨j, hj⟩ := hd; omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hH0 : (0 : ℝ) < H := (Real.rpow_pos_of_pos hX0 _).trans_le hH
  have hHXr : (H : ℝ) ≤ X := by exact_mod_cast hHX
  have hXd : (X : ℝ) ^ (η - β) ≤ (H : ℝ) / d := by
    rw [Real.rpow_sub hX0]
    exact div_le_div_of_nonneg_left (by positivity) hdR hdb |>.trans
      (div_le_div_of_nonneg_right hH hdR.le)
  have h2d : 2 * (d : ℝ) ≤ H := by
    apply (le_div_iff₀ hdR).mp
    exact (hNgap.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))).trans hXd
  let N := intervalCount H d offset
  obtain ⟨hNlo, hNhi⟩ := intervalCount_bounds hd0 hoff h2d
  change (H : ℝ) / (2 * d) ≤ N at hNlo
  change (N : ℝ) ≤ 2 * (H : ℝ) / d at hNhi
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < (H : ℝ) / (2 * d)).trans_le hNlo
  let x := X + offset
  -- The multiplier sets the resolution from the original interval length.
  let unit := ⌈24 * ((X : ℝ) / H)⌉₊
  let Z := (H : ℝ) * (X : ℝ) ^ (-μ)
  let b := Nat.log 2 ⌊Z⌋₊
  let r := Nat.clog 2 N
  let ℓ := Nat.log 2 ⌊V⌋₊
  have hunit₁ : 24 * ((X : ℝ) / H) ≤ (unit : ℝ) := Nat.le_ceil _
  have hXH : 1 ≤ (X : ℝ) / H := (le_div_iff₀ hH0).mpr (by simpa using hHXr)
  have hunit₂ : (unit : ℝ) ≤ 25 * ((X : ℝ) / H) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * ((X : ℝ) / H))
    change (unit : ℝ) < _ at h
    linarith only [h, hXH]
  have hunit0 : 0 < unit := by
    exact_mod_cast ((by positivity : 0 < 24 * ((X : ℝ) / H)).trans_le hunit₁)
  have hZlo : (X : ℝ) ^ (η - μ) ≤ Z := by
    rw [sub_eq_add_neg, Real.rpow_add hX0]
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  have hZ1 : 1 ≤ Z :=
    (Real.one_le_rpow hX1 (by linarith)).trans hZlo
  obtain ⟨hb₁, hb₂⟩ := dyadic_floor hZ1
  change (2 : ℝ) ^ b ≤ Z at hb₁
  change Z < 2 * (2 : ℝ) ^ b at hb₂
  have hV₀ : (2 : ℝ) ^ (2 * q + 2) ≤ V := by
    refine (le_max_left _ _ : (2 : ℝ) ^ (2 * q + 2) ≤ L).trans ?_
    exact (le_mul_of_one_le_right hL.le (one_le_pow₀ hlog1)).trans hV
  have hV1 : 1 ≤ V := (one_le_pow₀ (by norm_num)).trans hV₀
  obtain ⟨hℓ₁, hℓ₂⟩ := dyadic_floor hV1
  change (2 : ℝ) ^ ℓ ≤ V at hℓ₁
  change V < 2 * (2 : ℝ) ^ ℓ at hℓ₂
  have hℓq : 2 * q ≤ ℓ := by
    by_contra! h
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show ℓ + 1 ≤ 2 * q + 2 by omega)
    rw [pow_succ, mul_comm] at hh
    exact (hℓ₂.trans_le (hh.trans hV₀)).false
  have hℓb : ℓ ≤ b := by
    by_contra! h
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show b + 1 ≤ ℓ by omega)
    rw [pow_succ, mul_comm] at hh
    have hν' : (X : ℝ) ^ ν ≤ (X : ℝ) ^ (η - μ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [ν]; linarith)
    exact (hb₂.trans_le (hh.trans (hℓ₁.trans (hVhi.trans (hν'.trans hZlo))))).false
  have hnd₁ : (H : ℝ) / 2 ≤ (d : ℝ) * N := by
    have hh := (div_le_iff₀ (show 0 < (2 : ℝ) * d by positivity)).mp hNlo
    nlinarith only [hh]
  have hxHi : ((x + d * N : ℕ) : ℝ) ≤ 3 * X := by
    have hnd : (d : ℝ) * N ≤ (H : ℝ) + d := by
      have hoffR : (offset : ℝ) ≤ d := by exact_mod_cast hoff.le
      have hnonneg : 0 ≤ ((H : ℝ) - offset) / d :=
        div_nonneg (by linarith only [h2d, hoffR, hdR]) hdR.le
      have hh := (Nat.ceil_lt_add_one hnonneg).le
      change (N : ℝ) ≤ _ at hh
      have hh' := mul_le_mul_of_nonneg_right hh hdR.le
      rw [add_mul, div_mul_cancel₀ _ hdR.ne', one_mul] at hh'
      nlinarith only [hh', Nat.cast_nonneg (α := ℝ) offset]
    dsimp only [x]
    push_cast
    have hoffR : (offset : ℝ) ≤ d := by exact_mod_cast hoff.le
    nlinarith only [hnd, hoffR, h2d, hHXr]
  have hxLo : (X : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast Nat.le_add_right X offset
  have hr₁ : N ≤ 2 ^ r := Nat.le_pow_clog (by decide) _
  have hr₂ : (2 : ℝ) ^ r ≤ 2 * N := by
    have hN : 0 < N := by exact_mod_cast hN0
    have hh : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      exact (Nat.lt_pow_succ_log_self (by decide) N).le
    rw [pow_succ, mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne') (by norm_num))
  have hNpow : (X : ℝ) ^ ((η - β) / 2) ≤ N := by
    have hh : 2 * (X : ℝ) ^ ((η - β) / 2) ≤ (X : ℝ) ^ (η - β) := by
      have heq : η - β = (η - β) / 2 + (η - β) / 2 := by ring
      conv_rhs => rw [heq, Real.rpow_add hX0]
      exact mul_le_mul_of_nonneg_right hNgap (by positivity)
    have hh' := (div_le_div_of_nonneg_right (hh.trans hXd) (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      div_div, mul_comm (d : ℝ)] at hh'
    exact hh'.trans hNlo
  have hrLogLo : ((η - β) / 2) * Real.log (X : ℝ) ≤ (r : ℝ) * Real.log 2 := by
    have hh : (X : ℝ) ^ ((η - β) / 2) ≤ (2 : ℝ) ^ r :=
      hNpow.trans (by exact_mod_cast hr₁)
    simpa only [Real.log_rpow hX0, Real.log_pow] using Real.log_le_log (by positivity) hh
  have hrLog : (r : ℝ) * Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have hN := hNhi.trans (div_le_self (by positivity) hd1)
    have hh : (2 : ℝ) ^ r ≤ 4 * (X : ℝ) := by nlinarith only [hr₂, hN, hHXr]
    have h := Real.log_le_log (by positivity) hh
    rw [Real.log_pow, Real.log_mul (by norm_num) hX0.ne'] at h
    linarith only [h, hlog4]
  have hbLog : (b : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have hZ : Z ≤ X := by
      have hh : (X : ℝ) ^ (-μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
      exact (mul_le_of_le_one_right hH0.le hh).trans hHXr
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) (hb₁.trans hZ)
  have hT : ((r + a * b : ℕ) : ℝ) ≤ τ * Real.log (X : ℝ) := by
    dsimp only [τ]
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    have hh := mul_le_mul_of_nonneg_left hbLog (Nat.cast_nonneg (α := ℝ) a)
    nlinarith only [hrLog, hh]
  have hYlo : (X : ℝ) ^ (1 - μ) ≤ (unit : ℝ) * (2 : ℝ) ^ b := by
    have hh := mul_le_mul hunit₁ hb₂.le (by positivity) (by positivity)
    have he : 24 * ((X : ℝ) / H) * Z = 24 * (X : ℝ) ^ (1 - μ) := by
      dsimp only [Z]
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
      field_simp
    rw [he] at hh
    nlinarith only [hh, show 0 ≤ (X : ℝ) ^ (1 - μ) by positivity]
  have hYhi : (unit : ℝ) * (2 : ℝ) ^ b ≤ 25 * (X : ℝ) ^ (1 - μ) := by
    refine (mul_le_mul hunit₂ hb₁ (by positivity) (by positivity)).trans_eq ?_
    dsimp only [Z]
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    field_simp
  have hstart : unit * 2 ^ b < x := by
    have h25 : (25 : ℝ) < (X : ℝ) ^ μ :=
      (by norm_num : (25 : ℝ) < 50).trans_le
        (hslope.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)))
    have hh : 25 * (X : ℝ) ^ (1 - μ) < X := by
      have h := mul_lt_mul_of_pos_right h25 (Real.rpow_pos_of_pos hX0 (1 - μ))
      rwa [← Real.rpow_add hX0, show μ + (1 - μ) = 1 by ring, Real.rpow_one] at h
    exact_mod_cast (hYhi.trans_lt (hh.trans_le hxLo))
  have hsl : unit * 2 ^ b * d ≤ x := by
    have hh := mul_le_mul hYhi hdb hdR.le (by positivity)
    have he : 25 * (X : ℝ) ^ (1 - μ) * (X : ℝ) ^ β ≤ X := by
      rw [mul_assoc, ← Real.rpow_add hX0]
      have h := scaled_rpow_le hX0 (s := 1 - μ + β) (t := 1)
        (by
          rw [show 1 - (1 - μ + β) = μ - β by ring]
          exact (by norm_num : (25 : ℝ) ≤ 50).trans hslope :
          25 ≤ (X : ℝ) ^ (1 - (1 - μ + β)))
      rwa [Real.rpow_one] at h
    exact_mod_cast (hh.trans (he.trans hxLo))
  have hres : 4 * (x + d * N) ≤ unit * d * N := by
    have hh := mul_le_mul hunit₁ hnd₁ (by positivity) (by positivity)
    have he : 24 * ((X : ℝ) / H) * ((H : ℝ) / 2) = 12 * X := by field_simp; norm_num
    rw [he] at hh
    have hh' : 4 * ((x + d * N : ℕ) : ℝ) ≤ (unit : ℝ) * d * N := by
      nlinarith only [hxHi, hh]
    exact_mod_cast hh'
  have hcarry₁ : ((r + a * b : ℕ) : ℝ) / 3 ≤ (unit : ℝ) * (2 : ℝ) ^ (ℓ / 2) / 4 := by
    have hpow : (8 * τ / 3 * Real.log (X : ℝ)) ^ (2 : ℕ) ≤ V := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_right (le_max_right _ _ : (8 * τ / 3) ^ (2 : ℕ) ≤ L)
        (by positivity)).trans hV
    have hℓN : ℓ ≤ 2 * (ℓ / 2) + 1 := by omega
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓN
    rw [pow_succ, Nat.mul_comm 2 (ℓ / 2), pow_mul] at hh
    have hbound : 8 * τ / 3 * Real.log (X : ℝ) ≤ 2 * (2 : ℝ) ^ (ℓ / 2) := by
      have hp : (8 * τ / 3 * Real.log (X : ℝ)) ^ (2 : ℕ) ≤ (2 * (2 : ℝ) ^ (ℓ / 2)) ^ (2 : ℕ) := by
        nlinarith only [hpow, hℓ₂, hh]
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hp
    have hu : (1 : ℝ) ≤ unit := by exact_mod_cast hunit0
    have hmul := mul_le_mul_of_nonneg_right hu (show 0 ≤ (2 : ℝ) ^ (ℓ / 2) by positivity)
    nlinarith only [hmul, hT, hbound]
  have hstartSize : ((3 : ℝ) ^ (θ * r) / 2 ^ r) * ((x + d * N : ℕ) : ℝ) *
      Real.exp ((r : ℝ) / (3 * ((unit : ℝ) * (2 : ℝ) ^ b))) ≤ (unit : ℝ) * (2 : ℝ) ^ b := by
    have hExp : Real.exp ((r : ℝ) / (3 * ((unit : ℝ) * (2 : ℝ) ^ b))) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ (by positivity)).mpr
      rw [Real.rpow_one] at hcarry
      have hrT : (r : ℝ) ≤ ((r + a * b : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r (a * b)
      linarith only [hcarry, hYlo, hT, hrT, mul_nonneg hτ.le (show 0 ≤ Real.log (X : ℝ) by linarith)]
    have hNlog : Real.log (N : ℝ) ≤ (r : ℝ) * Real.log 2 := by
      simpa only [Real.log_pow] using Real.log_le_log hN0
        (show (N : ℝ) ≤ (2 : ℝ) ^ r by exact_mod_cast hr₁)
    have hcut := natPower_dyadic_fraction hN0 (s := 1) (by simpa using hNlog) hg.le
    rw [mul_one] at hcut
    have hNstrong : (X : ℝ) ^ (η - β) / 2 ≤ (N : ℝ) := by
      have hh := div_le_div_of_nonneg_right hXd (show (0 : ℝ) ≤ 2 by norm_num)
      rw [div_div, mul_comm (d : ℝ)] at hh
      exact hh.trans hNlo
    have hcut' : (2 : ℝ) ^ (-g * (r : ℝ)) ≤ (2 : ℝ) ^ g * (X : ℝ) ^ (-(g * (η - β))) := by
      refine hcut.trans ?_
      calc
        _ ≤ ((X : ℝ) ^ (η - β) / 2) ^ (-g) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hNstrong (neg_nonpos.mpr hg.le)
        _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
          simp only [mul_comm, mul_neg]
    rw [cutoff_rpow hθeq]
    calc
      _ ≤ ((2 : ℝ) ^ g * (X : ℝ) ^ (-(g * (η - β)))) * (3 * (X : ℝ)) * Real.exp 1 := by
        gcongr
      _ ≤ (X : ℝ) ^ (1 - μ) := by
        have hs := scaled_rpow_le hX0 (s := 1 - g * (η - β)) (t := 1 - μ)
          (C := 3 * (2 : ℝ) ^ g * Real.exp 1) (by
            rw [show 1 - μ - (1 - g * (η - β)) = g * (η - β) - μ by ring]
            calc
              _ ≤ Real.exp 1 * 8 * (2 : ℝ) ^ g := by nlinarith only [show 0 ≤ Real.exp 1 * (2 : ℝ) ^ g by positivity]
              _ ≤ _ := hsize)
        rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one] at hs
        nlinarith only [hs]
      _ ≤ _ := hYlo
  have hx0 : 0 < x := by dsimp only [x]; omega
  obtain ⟨s, hsb, _, hfinite⟩ := collatz_affine_shortInterval_dyadic_descent
    x d N q a b ℓ r unit hθ hθ' hx0 hd hr₁ hunit0 hq (le_max_right _ _) hℓq hℓb ha.le
    hcarry₁ hstart hsl hres hstartSize
  have htime : 2 * (r + a * b) ≤ ⌊(2 * τ) * Real.log (X : ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left hT (by norm_num)
  have htarget : ((unit * 2 ^ ℓ : ℕ) : ℝ) ≤ 25 * ((X : ℝ) / H) * V := by
    push_cast
    exact mul_le_mul hunit₂ hℓ₁ (by positivity) (by positivity)
  refine (mass_one_mono _ (fun m _ h j hj => ?_)).trans (hfinite.trans ?_)
  · exact_mod_cast (htarget.trans_lt (h j (hj.trans htime)))
  · let B := Nat.clog 3 ⌈4 * ((x + d * N : ℕ) : ℝ) / (x : ℝ)⌉₊ + 1
    have hB : B ≤ 4 := by
      dsimp only [B]
      have hce : ⌈4 * ((x + d * N : ℕ) : ℝ) / (x : ℝ)⌉₊ ≤ 27 := by
        apply Nat.ceil_le.mpr
        have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
        apply (div_le_iff₀ hxR).mpr
        have hh : 4 * ((x + d * N : ℕ) : ℝ) ≤ 27 * (x : ℝ) :=
          by linarith only [hxHi, hxLo, hxR]
        exact hh
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 3)).mpr (show _ ≤ 3 ^ 3 by exact hce)
      omega
    have hBR : (B : ℝ) ≤ 4 := by exact_mod_cast hB
    have hρeq : ρ = (2 : ℝ) ^ (Real.log ρ / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * (Real.log ρ / Real.log 2) = Real.log ρ by field_simp, Real.exp_log hρ]
    have hrρ : ρ ^ r ≤ (X : ℝ) ^ (-c) := by
      have hh := natPower_dyadic_fraction hX0 hrLogLo
        (c := -Real.log ρ / Real.log 2) (div_nonneg (neg_nonneg.mpr (Real.log_neg hρ hρ').le) h2.le)
      rw [hρeq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      convert hh using 1
      congr 1
      ring
    have hℓρ : ρ ^ (a * (ℓ / q)) ≤ Real.exp (-2 * Real.log ρ) * V ^ (-α) := by
      have hh := entropy_dyadic_tail hρ hρ' hq₀ ha₀ (zero_lt_one.trans_le hV1) hℓ₂
      simpa only [α, neg_div, neg_neg] using hh
    have hsLog : (s : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
      apply (le_div_iff₀ h2).mpr
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsb) h2.le).trans hbLog
    have hT' : ((r + a * b : ℕ) : ℝ) / 3 + 2 ≤ (τ / 3 + 2) * Real.log (X : ℝ) := by
      nlinarith only [hT, hlog1]
    rw [mul_div_assoc] at hNhi
    have hstartMass : (2 : ℝ) ^ r * ρ ^ r ≤ 4 * ((H : ℝ) / d) * (X : ℝ) ^ (-c) := by
      have hh : (2 : ℝ) ^ r ≤ 4 * ((H : ℝ) / d) := by linarith only [hr₂, hNhi]
      exact mul_le_mul hh hrρ (by positivity) (by positivity)
    have hstageMass : (s : ℝ) * (((r + a * b : ℕ) : ℝ) * (B : ℝ) *
        (((r + a * b : ℕ) : ℝ) / 3 + 2) * (6 * (N : ℝ)) * ρ ^ (a * (ℓ / q))) ≤
        (72 * (τ * (τ / 3 + 2) / Real.log 2) * Real.exp (-2 * Real.log ρ)) *
          ((H : ℝ) / d) * (Real.log (X : ℝ) ^ (3 : ℕ) * V ^ (-α)) := by
      calc
        _ ≤ (Real.log (X : ℝ) / Real.log 2) * ((τ * Real.log (X : ℝ)) * 4 *
            ((τ / 3 + 2) * Real.log (X : ℝ)) * (12 * ((H : ℝ) / d)) *
            (Real.exp (-2 * Real.log ρ) * V ^ (-α))) := by
          have h6N : 6 * (N : ℝ) ≤ 12 * ((H : ℝ) / d) := by linarith only [hNhi]
          have hfirst := mul_le_mul hT hBR (by positivity : 0 ≤ (B : ℝ)) (by positivity)
          have hsecond := mul_le_mul hfirst hT' (by positivity : 0 ≤ ((r + a * b : ℕ) : ℝ) / 3 + 2)
            (by positivity)
          have hthird := mul_le_mul hsecond h6N (by positivity : 0 ≤ 6 * (N : ℝ)) (by positivity)
          have hfourth := mul_le_mul hthird hℓρ (by positivity : 0 ≤ ρ ^ (a * (ℓ / q)))
            (by positivity)
          exact mul_le_mul hsLog hfourth (by positivity) (by positivity)
        _ ≤ _ := by
          have h := show 0 ≤ (τ * (τ / 3 + 2) / Real.log 2) * Real.exp (-2 * Real.log ρ) *
              ((H : ℝ) / d) * (Real.log (X : ℝ) ^ (3 : ℕ) * V ^ (-α)) by positivity
          ring_nf at h ⊢
          linarith only [h]
    change (2 : ℝ) ^ r * ρ ^ r + (s : ℝ) * (((r + a * b : ℕ) : ℝ) * (B : ℝ) *
      (((r + a * b : ℕ) : ℝ) / 3 + 2) * (6 * (N : ℝ)) * ρ ^ (a * (ℓ / q))) ≤ _
    refine (add_le_add hstartMass hstageMass).trans ?_
    dsimp only [C]
    have h₁ := show 0 ≤ (τ * (τ / 3 + 2) / Real.log 2) * Real.exp (-2 * Real.log ρ) *
      ((H : ℝ) / d) * (X : ℝ) ^ (-c) by positivity
    have h₂ := show 0 ≤ ((H : ℝ) / d) * (Real.log (X : ℝ) ^ (3 : ℕ) * V ^ (-α)) by positivity
    ring_nf at h₁ h₂ ⊢
    linarith only [h₁, h₂]

/-- A progression with first term `X + offset` and odd stride `d`.
The ceiling is the number of its terms in `[X, X + H)`. -/
theorem collatz_affine_shortInterval_descent {η β A : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hβ : 0 ≤ β) (_hA : 0 < A)
    (hβ' : let g := 1 - Real.log 3 / (2 * Real.log 2); β < g * η / (1 + g)) :
    open Classical in
    ∃ (K C_time C_exc : ℝ) (X₀ : ℕ), 0 < K ∧ 0 < C_time ∧ 0 < C_exc ∧
      ∀ X ≥ X₀, ∀ H d offset : ℕ, (X : ℝ) ^ η ≤ H → H ≤ X → Odd d →
        (d : ℝ) ≤ (X : ℝ) ^ β → offset < d →
        (((Finset.range ⌈((H : ℝ) - offset) / d⌉₊).filter (fun m =>
          ∀ j ≤ ⌊C_time * Real.log (X : ℝ)⌋₊,
            ((X : ℝ) / H) * Real.log (X : ℝ) ^ K <
              (Collatz.step^[j] (X + offset + d * m) : ℝ))).card : ℝ) ≤
            C_exc * ((H : ℝ) / d) / Real.log (X : ℝ) ^ A := by
  classical
  obtain ⟨C, T, c, α, ν, L, hC, hT, hc, hα, hν, hL, hmain⟩ :=
    affine_shortInterval_estimate hη hη' hβ hβ'
  let K := max 3 ((A + 3) / α)
  have hK : 3 ≤ K := le_max_left _ _
  have hKA : A + 3 ≤ K * α := by
    exact (div_le_iff₀ hα).mp (le_max_right _ _)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hmain.and
    ((eventually_nat_log_ge (max 25 L)).and
      ((eventually_log_le_power 1 K hν).and (eventually_log_le_power 1 A hc))))
  refine ⟨K + 1, T, 2 * C, X₀, by linarith, hT, by positivity, ?_⟩
  intro X hX H d offset hH hHX hd hdX hoff
  obtain ⟨⟨hlog, hmain⟩, hlarge, hlo, hhi⟩ := hX₀ X hX
  let l := Real.log (X : ℝ)
  let V := l ^ K
  have hl : 0 < l := zero_lt_one.trans_le hlog
  have hVlo : L * l ^ (2 : ℕ) ≤ V := calc
    _ ≤ l * l ^ (2 : ℕ) := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlarge) (by positivity)
    _ = l ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlog hK
  have hVhi : V ≤ (X : ℝ) ^ ν := by simpa only [one_mul] using hlo
  have hcount := hmain H d offset hH hHX hd hdX hoff V hVlo hVhi
  have htarget : 25 * ((X : ℝ) / H) * V ≤ ((X : ℝ) / H) * l ^ (K + 1) := by
    rw [Real.rpow_add hl, Real.rpow_one]
    have h := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlarge)
      (show 0 ≤ (X : ℝ) / H * V by positivity)
    change 25 * ((X : ℝ) / H * V) ≤ l * ((X : ℝ) / H * V) at h
    change _ ≤ (X : ℝ) / H * (V * l)
    linarith only [h]
  have hXpos : (0 : ℝ) < X := by
    by_contra! h
    have he : (X : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg X)
    rw [he, Real.log_zero] at hlog
    norm_num at hlog
  have hstart : (X : ℝ) ^ (-c) ≤ (l ^ A)⁻¹ := by
    rw [Real.rpow_neg hXpos.le]
    apply inv_anti₀ (by positivity)
    simpa only [one_mul] using hhi
  have htail : l ^ (3 : ℕ) * V ^ (-α) ≤ (l ^ A)⁻¹ := by
    dsimp only [V]
    rw [← Real.rpow_mul hl.le, ← Real.rpow_natCast, ← Real.rpow_add hl, ← Real.rpow_neg hl.le]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    push_cast
    nlinarith only [hKA]
  refine (mass_one _ _).symm.trans_le ((mass_one_mono _
    (fun m _ h j hj => htarget.trans_lt (h j hj))).trans (hcount.trans ?_))
  have hh := mul_le_mul_of_nonneg_left (add_le_add hstart htail)
    (show 0 ≤ C * ((H : ℝ) / d) by positivity)
  simpa only [div_eq_mul_inv, show ∀ x : ℝ, C * x * ((l ^ A)⁻¹ + (l ^ A)⁻¹) =
    2 * C * x * (l ^ A)⁻¹ by intro x; ring] using hh

/-- Power-saving descent in the same short intervals, to any exponent
strictly greater than `1 - η`. -/
theorem collatz_affine_shortInterval_power_descent {η β θ : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hβ : 0 ≤ β) (hθ : 1 - η < θ)
    (hβ' : let g := 1 - Real.log 3 / (2 * Real.log 2); β < g * η / (1 + g)) :
    open Classical in
    ∃ (c C_time C_exc : ℝ) (X₀ : ℕ), 0 < c ∧ 0 < C_time ∧ 0 < C_exc ∧
      ∀ X ≥ X₀, ∀ H d offset : ℕ, (X : ℝ) ^ η ≤ H → H ≤ X → Odd d →
        (d : ℝ) ≤ (X : ℝ) ^ β → offset < d →
        (((Finset.range ⌈((H : ℝ) - offset) / d⌉₊).filter (fun m =>
          ∀ j ≤ ⌊C_time * Real.log (X : ℝ)⌋₊,
            (X : ℝ) ^ θ < (Collatz.step^[j] (X + offset + d * m) : ℝ))).card : ℝ) ≤
            C_exc * ((H : ℝ) / d) * (X : ℝ) ^ (-c) := by
  classical
  obtain ⟨C, T, c, α, ν, L, hC, hT, hc, hα, hν, hL, hmain⟩ :=
    affine_shortInterval_estimate hη hη' hβ hβ'
  let w := min ν ((θ - (1 - η)) / 2)
  let c' := min c (α * w / 2)
  have hw : 0 < w := lt_min hν (by linarith)
  have hw' : w < θ - (1 - η) := (min_le_right _ _).trans_lt (by linarith)
  have hc' : 0 < c' := lt_min hc (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hmain.and
    ((eventually_ge_atTop (1 : ℕ)).and
      ((eventually_log_le_power L 2 hw).and
        ((eventually_log_le_power 1 3 (s := α * w / 2) (by positivity)).and
          (eventually_nat_power_ge 25 (s := θ - (1 - η + w)) (by linarith))))))
  refine ⟨c', T, 2 * C, X₀, hc', hT, by positivity, ?_⟩
  intro X hX H d offset hH hHX hd hdX hoff
  obtain ⟨⟨hlog, hmain⟩, hX1, hlo, htail, hheight⟩ := hX₀ X hX
  have hX1R : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans_le hX1R
  have hHpos : (0 : ℝ) < H := (Real.rpow_pos_of_pos hXpos _).trans_le hH
  let V := (X : ℝ) ^ w
  have hVlo : L * Real.log (X : ℝ) ^ (2 : ℕ) ≤ V := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hlo
  have hVhi : V ≤ (X : ℝ) ^ ν := Real.rpow_le_rpow_of_exponent_le hX1R (min_le_left _ _)
  have hcount := hmain H d offset hH hHX hd hdX hoff V hVlo hVhi
  have htarget : 25 * ((X : ℝ) / H) * V ≤ (X : ℝ) ^ θ := calc
    _ ≤ 25 * ((X : ℝ) / (X : ℝ) ^ η) * V := by gcongr
    _ = 25 * (X : ℝ) ^ (1 - η + w) := by
      rw [Real.rpow_add hXpos, Real.rpow_sub hXpos, Real.rpow_one]
      dsimp only [V]
      ring
    _ ≤ _ := scaled_rpow_le hXpos hheight
  have hstart : (X : ℝ) ^ (-c) ≤ (X : ℝ) ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_le hX1R (neg_le_neg (min_le_left _ _))
  have hstage : Real.log (X : ℝ) ^ (3 : ℕ) * V ^ (-α) ≤ (X : ℝ) ^ (-c') := calc
    _ ≤ (X : ℝ) ^ (α * w / 2) * V ^ (-α) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat, one_mul] using htail
    _ = (X : ℝ) ^ (-(α * w / 2)) := by
      dsimp only [V]
      rw [← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1R (neg_le_neg (min_le_right _ _))
  refine (mass_one _ _).symm.trans_le ((mass_one_mono _
    (fun m _ h j hj => htarget.trans_lt (h j hj))).trans (hcount.trans ?_))
  have hh := mul_le_mul_of_nonneg_left (add_le_add hstart hstage)
    (show 0 ≤ C * ((H : ℝ) / d) by positivity)
  exact hh.trans_eq (by ring)

end Langlands.PassageDescentBook
