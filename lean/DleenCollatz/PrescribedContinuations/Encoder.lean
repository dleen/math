import Mathlib

/-!
# Paper 25: inverse-gap algebra

The finite certificate in `EightGapCertificate` supplies eight positive gaps
of total cost at most 21. This file proves that the checked cleared numerator
actually gives successive integral inverse odd steps, including on every
positive lift of the tested ternary residue.
-/

namespace Collatz.PrescribedContinuations

def inverseNumerator : List ℕ → ℤ
  | [] => 0
  | _ :: gs => (2 : ℤ)^gs.sum + 3*inverseNumerator gs

def InverseChain : List ℕ → ℤ → ℤ → Prop
  | [], y, z => y = z
  | g :: gs, y, z => ∃ y' : ℤ, 3*y'+1 = (2 : ℤ)^g*y ∧ InverseChain gs y' z

/-- Cleared inverse composition; its converse proves all intermediate
integrality conditions, using the coprimality of two and three. -/
theorem inverse_chain_iff (gs : List ℕ) (y z : ℤ) :
    InverseChain gs y z ↔
      (3 : ℤ)^gs.length*z = (2 : ℤ)^gs.sum*y-inverseNumerator gs := by
  induction gs generalizing y with
  | nil => simp [InverseChain, inverseNumerator, eq_comm]
  | cons g gs ih =>
    rw [InverseChain]
    constructor
    · rintro ⟨y',hstep,hchain⟩
      have hi := (ih y').mp hchain
      simp only [List.length_cons, List.sum_cons, inverseNumerator, pow_add, pow_succ]
      linear_combination 3*hi + (2:ℤ)^gs.sum*hstep
    · intro h
      have hc : IsCoprime (3 : ℤ) ((2 : ℤ)^gs.sum) :=
        (show IsCoprime (3 : ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_right
      have hd : (3 : ℤ) ∣ (2 : ℤ)^gs.sum*((2 : ℤ)^g*y-1) := by
        refine ⟨(3 : ℤ)^gs.length*z+inverseNumerator gs, ?_⟩
        simp only [List.length_cons, List.sum_cons, inverseNumerator, pow_add, pow_succ] at h
        linear_combination -h
      obtain ⟨y',hy'⟩ := hc.dvd_of_dvd_mul_left hd
      refine ⟨y', by linarith, (ih y').mpr ?_⟩
      simp only [List.length_cons, List.sum_cons, inverseNumerator, pow_add, pow_succ] at h
      apply mul_left_cancel₀ (a := (3 : ℤ)) (by norm_num)
      linear_combination h + (2 : ℤ)^gs.sum * hy'

def PositiveUnitChain : List ℕ → ℤ → Prop
  | [], y => 0 < y ∧ y % 3 ≠ 0
  | g :: gs, y => 0 < y ∧ y % 3 ≠ 0 ∧ 0 < g ∧
      ∃ y', 3*y'+1 = (2 : ℤ)^g*y ∧ PositiveUnitChain gs y'

theorem positive_unit_chain_terminal {gs : List ℕ} {y : ℤ}
    (h : PositiveUnitChain gs y) :
    ∃ z, InverseChain gs y z ∧ 0 < z ∧ z % 3 ≠ 0 := by
  induction gs generalizing y with
  | nil => exact ⟨y,rfl,h⟩
  | cons g gs ih =>
    obtain ⟨_,_,_,y',hstep,htail⟩ := h
    obtain ⟨z,hchain,hz,hu⟩ := ih htail
    exact ⟨z,⟨y',hstep,hchain⟩,hz,hu⟩

theorem inverse_chain_append (gs hs : List ℕ) (y z : ℤ) :
    InverseChain (gs++hs) y z ↔ ∃ u, InverseChain gs y u ∧ InverseChain hs u z := by
  induction gs generalizing y with
  | nil => simp [InverseChain]
  | cons g gs ih =>
    simp only [List.cons_append, InverseChain, ih]
    constructor
    · rintro ⟨y',hstep,u,h₁,h₂⟩
      exact ⟨u,⟨y',hstep,h₁⟩,h₂⟩
    · rintro ⟨u,⟨y',hstep,h₁⟩,h₂⟩
      exact ⟨y',hstep,u,h₁,h₂⟩

/-- Positivity and the unit condition at every inverse state follow from
positive gaps, a positive initial lift, and the final unit condition. -/
theorem inverse_chain_positive_units {gs : List ℕ} {y z : ℤ}
    (hg : ∀ g ∈ gs, 0 < g) (hy : 0 < y) (hz : z % 3 ≠ 0)
    (hchain : InverseChain gs y z) : PositiveUnitChain gs y := by
  induction gs generalizing y with
  | nil => exact ⟨hy, by simpa only [InverseChain] using hchain ▸ hz⟩
  | cons g gs ih =>
    obtain ⟨y',hstep,htail⟩ := hchain
    have hg₀ := hg g (by simp)
    have hp : (2 : ℤ) ≤ (2 : ℤ)^g := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hg₀)
    have hy' : 0 < y' := by nlinarith
    have hu : y % 3 ≠ 0 := by
      intro hu
      have hd : (3 : ℤ) ∣ (2 : ℤ)^g*y :=
        (Int.dvd_iff_emod_eq_zero.mpr hu).mul_left _
      have hm := Int.dvd_iff_emod_eq_zero.mp hd
      omega
    exact ⟨hy,hu,hg₀,y',hstep,ih (fun a ha => hg a (by simp [ha])) hy' htail⟩

def decodeEightGaps (code : ℕ) : List ℕ :=
  (List.range 8).map fun i => code / 16^i % 16 + 1

theorem decodeEightGaps_length (code : ℕ) : (decodeEightGaps code).length = 8 := by
  simp [decodeEightGaps]

theorem decodeEightGaps_pos (code : ℕ) : ∀ g ∈ decodeEightGaps code, 0 < g := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  omega

/-- A small, integer-only checker. The final residue is `3^8` times a unit
modulo `3^9`, so the eightfold inverse has integral, unit endpoint. -/
def eightGapCheck (y code : ℕ) : Bool :=
  let gs := decodeEightGaps code
  let a := ((2 : ℤ)^gs.sum*(y : ℤ)-inverseNumerator gs) % 19683
  decide (gs.sum ≤ 21 ∧ (a = 6561 ∨ a = 13122))

theorem eightGapCheck_sound {y code : ℕ} (h : eightGapCheck y code = true) :
    (decodeEightGaps code).sum ≤ 21 ∧
    ∃ z : ℤ, InverseChain (decodeEightGaps code) y z ∧ z % 3 ≠ 0 := by
  have h' : (decodeEightGaps code).sum ≤ 21 ∧
      (((2 : ℤ)^(decodeEightGaps code).sum*y-inverseNumerator (decodeEightGaps code)) %
        19683 = 6561 ∨
      ((2 : ℤ)^(decodeEightGaps code).sum*y-inverseNumerator (decodeEightGaps code)) %
        19683 = 13122) := of_decide_eq_true h
  refine ⟨h'.1, ?_⟩
  let a := (2 : ℤ)^(decodeEightGaps code).sum*y-inverseNumerator (decodeEightGaps code)
  have hdiv := Int.emod_add_mul_ediv a 19683
  change a % 19683 + 19683*(a/19683) = a at hdiv
  rcases h'.2 with he | he
  · refine ⟨1+3*(a/19683), (inverse_chain_iff _ _ _).mpr ?_, ?_⟩
    · rw [decodeEightGaps_length]
      change (3 : ℤ)^8*(1+3*(a/19683)) = a
      change a % 19683 = 6561 at he
      norm_num1
      omega
    · omega
  · refine ⟨2+3*(a/19683), (inverse_chain_iff _ _ _).mpr ?_, ?_⟩
    · rw [decodeEightGaps_length]
      change (3 : ℤ)^8*(2+3*(a/19683)) = a
      change a % 19683 = 13122 at he
      norm_num1
      omega
    · omega

/-- A congruent ternary lift changes the final inverse state by a multiple
of three. This is the reason the same finite certificate works on all lifts. -/
theorem inverse_chain_lift {gs : List ℕ} {y z : ℤ} (h : InverseChain gs y z) (v : ℤ) :
    InverseChain gs (y+3^(gs.length+1)*v) (z+3*2^gs.sum*v) := by
  rw [inverse_chain_iff] at h ⊢
  rw [pow_succ]
  linear_combination h

end Collatz.PrescribedContinuations
