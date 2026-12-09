import Collatz.ShortcutPairPadicRealization

/-!
# The canonical Haar/actual balanced-absorption dictionary

The canonical symbolic state is exactly the simultaneous 2-adic shortcut pair:
at level zero, absorption is equivalent to equality of the two actual shortcut
endpoints together with equality of their odd-step counts.  This is the
pointwise finite-horizon interface used when transferring the canonical Haar
tail to the equal-parity stopping event.
-/

namespace Collatz.ShortcutPair

noncomputable section

/-- Signed level in the original (unoriented) pair coordinates. -/
def ConfigurationP.signedLevel (c : ConfigurationP) : ℤ :=
  if c.reversed then -(c.state.level : ℤ) else (c.state.level : ℤ)

/-- The odd-branch indicator of a 2-adic base. -/
def oddBitP (x : PadicInt 2) : ℕ := if parityP x then 1 else 0

/-- Number of odd branches in the first `n` 2-adic shortcut steps. -/
def oddCountP : ℕ → PadicInt 2 → ℕ
  | 0, _ => 0
  | n + 1, x => oddBitP x + oddCountP n (padicShortcut x)

private theorem parityP_affine (s : ℕ) (D : ℤ) (x : PadicInt 2) :
    parityP ((3 : PadicInt 2)^s * x + D) =
      if parityP (D : PadicInt 2) then !parityP x else parityP x := by
  have hpow : parityHom ((3 : PadicInt 2)^s) = 1 := by
    have h3 : parityHom (3 : PadicInt 2) = 1 := by
      rw [map_ofNat]
      decide
    rw [map_pow, h3]
    simp
  have hD : parityHom (D : PadicInt 2) =
      if parityP (D : PadicInt 2) then 1 else 0 := by
    cases h : parityP (D : PadicInt 2)
    · rw [parityP_false_iff] at h
      simp [h]
    · rw [parityP_true_iff] at h
      simp [h]
  have hx : parityHom x = if parityP x then 1 else 0 := by
    cases h : parityP x
    · rw [parityP_false_iff] at h
      simp [h]
    · rw [parityP_true_iff] at h
      simp [h]
  cases hD' : parityP (D : PadicInt 2) <;>
    cases hx' : parityP x <;>
    (rw [parityP, map_add, map_mul, hpow, hD, hx]; simp_all)

@[simp] theorem configurationStepP_signedLevel (c : ConfigurationP) :
    (configurationStepP c).signedLevel = c.signedLevel +
      (oddBitP c.right : ℤ) - (oddBitP c.left : ℤ) := by
  rcases c with ⟨⟨s, D⟩, x, r⟩
  have hother : parityP ((3 : PadicInt 2)^s * x + D) =
      if parityP (D : PadicInt 2) then !parityP x else parityP x :=
    parityP_affine s D x
  by_cases hD : D % 2 = 0
  · have hDp : parityP (D : PadicInt 2) = false := by
      rw [parityP_intCast]
      exact parityZ_eq_false hD
    by_cases hx : parityP x = false
    · have hxp : parityP x = false := hx
      cases r <;>
        simp [configurationStepP, ConfigurationP.signedLevel,
          ConfigurationP.left, ConfigurationP.right, ConfigurationP.other,
          oddBitP, swaps, hD, hDp, hxp, hother, advance]
    · have hxp : parityP x = true := by
        cases h : parityP x
        · exact False.elim (hx h)
        · rfl
      cases r <;>
        simp [configurationStepP, ConfigurationP.signedLevel,
          ConfigurationP.left, ConfigurationP.right, ConfigurationP.other,
          oddBitP, swaps, hD, hDp, hxp, hother, advance]
  · have hDp : parityP (D : PadicInt 2) = true := by
      rw [parityP_intCast]
      exact parityZ_eq_true hD
    by_cases hx : parityP x = false
    · have hxp : parityP x = false := hx
      cases r <;>
        simp [configurationStepP, ConfigurationP.signedLevel,
          ConfigurationP.left, ConfigurationP.right, ConfigurationP.other,
          oddBitP, swaps, hD, hDp, hxp, hother, advance] ; ring
    · have hxp : parityP x = true := by
        cases h : parityP x
        · exact False.elim (hx h)
        · rfl
      cases s with
      | zero =>
          have hother0 : parityP (x + D) = false := by
            simpa [hDp, hxp] using hother
          cases r <;>
            simp [configurationStepP, ConfigurationP.signedLevel,
              ConfigurationP.left, ConfigurationP.right, ConfigurationP.other,
              oddBitP, swaps, hD, hxp, hother0, advance]
      | succ s =>
          cases r <;>
            simp [configurationStepP, ConfigurationP.signedLevel,
              ConfigurationP.left, ConfigurationP.right, ConfigurationP.other,
              oddBitP, swaps, hD, hDp, hxp, hother, advance]

theorem signedLevelP_eq_oddCountP_difference (c : ConfigurationP) (n : ℕ) :
    (configurationStepP^[n] c).signedLevel = c.signedLevel +
      (oddCountP n c.right : ℤ) - (oddCountP n c.left : ℤ) := by
  induction n generalizing c with
  | zero => simp [oddCountP]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, configurationStepP_signedLevel,
      configurationStepP_right, configurationStepP_left]
    simp only [oddCountP, Nat.cast_add]
    ring

theorem absorbed_of_signedLevelP_zero_of_entries_eq (c : ConfigurationP)
    (hs : c.signedLevel = 0) (he : c.left = c.right) : c.state = absorbed := by
  have hlevel : c.state.level = 0 := by
    unfold ConfigurationP.signedLevel at hs
    cases hr : c.reversed <;> simp [hr] at hs <;> omega
  have hpair : c.other = c.base := by
    cases hr : c.reversed <;> simp_all [ConfigurationP.left, ConfigurationP.right]
  have hoffset : (c.state.offset : PadicInt 2) = 0 := by
    simp only [ConfigurationP.other, hlevel, pow_zero, one_mul] at hpair
    linear_combination hpair
  have hoffset' : c.state.offset = 0 := by
    exact Int.cast_injective hoffset
  rcases c with ⟨⟨s, D⟩, x, r⟩
  change s = 0 at hlevel
  change D = 0 at hoffset'
  subst s
  subst D
  rfl

theorem stateAt_absorbed_iff_balanced (D : ℤ) (x : PadicInt 2) (n : ℕ) :
    stateAt 0 D x n = absorbed ↔
      padicShortcut^[n] x = padicShortcut^[n] (x + D) ∧
        oddCountP n x = oddCountP n (x + D) := by
  constructor
  · intro ha
    refine ⟨?_, ?_⟩
    · simpa using padic_absorption_coalescence 0 D x n ha
    · have hc := signedLevelP_eq_oddCountP_difference
        (initialConfigurationP 0 D x) n
      have hs : (configurationAtP 0 D x n).signedLevel = 0 := by
        simp [ConfigurationP.signedLevel,
          show (configurationAtP 0 D x n).state = absorbed from ha, absorbed]
      change (configurationAtP 0 D x n).signedLevel = _ at hc
      rw [hs] at hc
      simp [initialConfigurationP, ConfigurationP.signedLevel,
        ConfigurationP.left, ConfigurationP.right, ConfigurationP.other] at hc
      omega
  · rintro ⟨he, ho⟩
    let c := configurationAtP 0 D x n
    have hs : c.signedLevel = 0 := by
      have h := signedLevelP_eq_oddCountP_difference
        (initialConfigurationP 0 D x) n
      change c.signedLevel = _ at h
      simp only [initialConfigurationP, ConfigurationP.signedLevel,
        ConfigurationP.left, ConfigurationP.right, ConfigurationP.other,
        Bool.false_eq_true, ite_false, pow_zero, one_mul] at h
      rw [ho] at h
      simpa [ConfigurationP.signedLevel] using h
    have hc : c.left = c.right := by
      change (configurationStepP^[n] (initialConfigurationP 0 D x)).left =
        (configurationStepP^[n] (initialConfigurationP 0 D x)).right
      rw [configurationP_iterate_left, configurationP_iterate_right]
      simpa [initialConfigurationP, ConfigurationP.left,
        ConfigurationP.right, ConfigurationP.other] using he
    exact absorbed_of_signedLevelP_zero_of_entries_eq c hs hc

theorem stateAt_zero_one_absorbed_iff_equal_parity (x : PadicInt 2) (n : ℕ) :
    stateAt 0 1 x n = absorbed ↔
      padicShortcut^[n] x = padicShortcut^[n] (x + 1) ∧
        oddCountP n x = oddCountP n (x + 1) := by
  simpa using stateAt_absorbed_iff_balanced 1 x n

end
end Collatz.ShortcutPair
