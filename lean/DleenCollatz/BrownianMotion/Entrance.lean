import DleenCollatz.BrownianMotion.Invariant
import DleenCollatz.BrownianMotion.Endpoint

/-! Exact finite-bottom clock comparison and the invariant-set Gaussian transfer. -/
namespace Collatz.BrownianMotion
open Function WholeDescentBenford Filter Topology
open scoped Classical
noncomputable section

/-- First shortcut entrance; assigned zero off the entering set. Events involving
this totalized clock must explicitly include `Enters R n`. -/
def entranceTime (R n : ℕ) : ℕ := if h : Enters R n then Nat.find h else 0

theorem entrance_spec {R n : ℕ} (h : Enters R n) : orbit n (entranceTime R n) ≤ R := by
  rw [entranceTime, dite_eq_left h]
  exact Nat.find_spec h

theorem entrance_le_tauStar {R n : ℕ} (h : Enters R n) : entranceTime R n ≤ tauStar n := by
  rw [entranceTime, dite_eq_left h]
  exact Nat.find_min' h (by rw [m_attained]; exact (enters_iff_m_le R n).1 h)

theorem m_orbit_before_minimum {n k : ℕ} (hk : k ≤ tauStar n) : m (orbit n k) = m n := by
  apply le_antisymm
  · have h := minimum_le (orbit n k) (tauStar n - k)
    rwa [← orbit_add, Nat.add_sub_of_le hk, m_attained] at h
  · exact minimum_mono_orbit n k

theorem tauStar_split {n k : ℕ} (hk : k ≤ tauStar n) :
    tauStar n = k + tauStar (orbit n k) := by
  have hm := m_orbit_before_minimum hk
  have hfirst : tauStar n ≤ k + tauStar (orbit n k) := by
    apply Nat.find_min' (minimum_attained n)
    rw [orbit_add, orbit_stop]
    exact hm
  have hsecond : tauStar (orbit n k) ≤ tauStar n - k := by
    apply Nat.find_min' (minimum_attained (orbit n k))
    rw [← orbit_add, Nat.add_sub_of_le hk, orbit_stop]
    exact hm.symm
  omega

def bottomTimeBound (R : ℕ) : ℕ := (Finset.range (R + 1)).sup tauStar

theorem entrance_clock_bound {R n : ℕ} (h : Enters R n) :
    tauStar n - entranceTime R n ≤ bottomTimeBound R := by
  have hsplit := tauStar_split (entrance_le_tauStar h)
  have hpoint := entrance_spec h
  have hb : tauStar (orbit n (entranceTime R n)) ≤ bottomTimeBound R :=
    Finset.le_sup (f := tauStar) (by simpa using hpoint)
  omega

def entranceZ (R n : ℕ) : ℝ :=
  ((entranceTime R n : ℝ) - mu * Real.log n) / (sigma * Real.sqrt (Real.log n))

def clockError (R n : ℕ) : ℝ := (bottomTimeBound R : ℝ) / (sigma * Real.sqrt (Real.log n))

theorem clockError_tendsto (R : ℕ) : Tendsto (clockError R) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact (hs.const_mul_atTop sigma_pos).const_div_atTop _

theorem entranceZ_error {R n : ℕ} (h : Enters R n) :
    |entranceZ R n - ZHat n 1| ≤ clockError R n := by
  by_cases hn : 0 < n
  · rw [ZHat_one hn]
    unfold entranceZ clockError
    rw [← sub_div]
    have hh : (entranceTime R n : ℝ) ≤ (tauStar n : ℝ) := by exact_mod_cast entrance_le_tauStar h
    have hb : (tauStar n : ℝ) - entranceTime R n ≤ bottomTimeBound R := by
      have hh := Nat.cast_le (α := ℝ).mpr (entrance_clock_bound h)
      rw [Nat.cast_sub (entrance_le_tauStar h)] at hh
      exact hh
    have hd : 0 ≤ sigma * Real.sqrt (Real.log n) := mul_nonneg sigma_pos.le (Real.sqrt_nonneg _)
    rw [abs_div, abs_of_nonneg hd, abs_of_nonpos (by linarith)]
    apply div_le_div_of_nonneg_right _ hd
    linarith
  · have hz : n = 0 := by omega
    subst n
    simp [entranceZ, ZHat, clockError]

/-- Fate-clock input only on the finite-entering part. It is the joint
endpoint limit with terminal invariant labels; neither density existence nor
the entrance-clock law for arbitrary invariant sets is assumed. -/
structure FateClockInput : Prop where
  endpoint : ∀ R A a, InvariantAbove R A → HasDensity (enteredPart R A) a →
    ∀ t, HasDensity {n | n ∈ enteredPart R A ∧ ZHat n 1 ≤ t} (a * Phi t)

/-- Gaussian transfer clause of `thm:invariant`, given the fate-clock limit. -/
theorem invariant_gaussian_transfer (clock : FateClockInput)
    {R : ℕ} {A : Set ℕ} {a : ℝ} (hA : InvariantAbove R A)
    (hd : HasDensity (enteredPart R A) a) (t : ℝ) :
    HasDensity {n | n ∈ A ∧ Enters R n ∧ entranceZ R n ≤ t} (a * Phi t) := by
  have h := gaussian_clock_transfer (clock.endpoint R A a hA hd) (clockError_tendsto R)
    (fun n hn => entranceZ_error hn.2) t
  convert h using 1
  ext n
  simp only [enteredPart, Set.mem_ofPred_eq]
  tauto

/-- Full invariant-set package: density existence, the `A'` decomposition,
minimum-tail gap, and the normalized shortcut entrance clock limit. -/
theorem invariant_set_theorem (landing : FiniteLandingDensityInput) (law : FateLaw)
    (clock : FateClockInput) {R : ℕ} {A : Set ℕ} (hA : InvariantAbove R A) :
    ∃ a a', HasDensity A a ∧ HasDensity (enteredPart R A) a' ∧
      InvariantAbove R (enteredPart R A) ∧
      0 ≤ a - a' ∧ a - a' ≤ ∑' k : ℕ, law.p (k + (R + 1)) ∧
      ∀ t, HasDensity {n | n ∈ A ∧ Enters R n ∧ entranceZ R n ≤ t} (a' * Phi t) := by
  obtain ⟨a, a', ha, ha', hInv, h0, hgap⟩ := invariant_density landing law hA
  exact ⟨a, a', ha, ha', hInv, h0, by simpa only [law.tail_eq_tsum] using hgap,
    invariant_gaussian_transfer clock hA ha'⟩

/-- The clock clause in the paper's unnormalized time-to-level vocabulary.
The explicit entering condition prevents the off-set totalization of the
finite clock from creating spurious events. -/
theorem invariant_gaussian_clock (clock : FateClockInput)
    {R : ℕ} {A : Set ℕ} {a : ℝ} (hA : InvariantAbove R A)
    (hd : HasDensity (enteredPart R A) a) (t : ℝ) :
    HasDensity {n | n ∈ A ∧ Enters R n ∧
      (entranceTime R n : ℝ) ≤ mu * Real.log n + t * sigma * Real.sqrt (Real.log n)}
      (a * Phi t) := by
  apply density_congr_eventually (invariant_gaussian_transfer clock hA hd t)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hden : 0 < sigma * Real.sqrt (Real.log n) :=
    mul_pos sigma_pos (Real.sqrt_pos.mpr (Real.log_pos hnreal))
  simp only [entranceZ]
  rw [div_le_iff₀ hden]
  constructor <;> rintro ⟨hA, hE, h⟩ <;> refine ⟨hA, hE, ?_⟩ <;> nlinarith

end
end Collatz.BrownianMotion
