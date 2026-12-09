import Collatz.ShortcutPairKernel
import Collatz.FirstReturn

/-!
# Actual integer realization and the common ordinary clock

The canonical state is accompanied by its current base and an orientation bit.
The original left and right entries follow simultaneous shortcut iterates.
The signed level records the difference of their odd-branch counts. Thus
absorption from initial level zero gives both equality and a common ordinary
Collatz time, with no probabilistic or termination hypothesis.
-/

namespace Collatz.ShortcutPair

/-- A concrete realization. `reversed` records a swap of the original labels. -/
structure Configuration where
  state : State
  base : ℤ
  reversed : Bool
  deriving DecidableEq, Repr

/-- The second entry in the current orientation. -/
def Configuration.other (c : Configuration) : ℤ :=
  (3 : ℤ) ^ c.state.level * c.base + c.state.offset

/-- The original left entry, independent of current orientation. -/
def Configuration.left (c : Configuration) : ℤ :=
  if c.reversed then c.other else c.base

/-- The original right entry, independent of current orientation. -/
def Configuration.right (c : Configuration) : ℤ :=
  if c.reversed then c.base else c.other

/-- The actual parity-driven transition, including its orientation swap. -/
def configurationStep (c : Configuration) : Configuration :=
  ⟨advance c.state (parityZ c.base), nextBaseZ c.state c.base,
    c.reversed.xor (swaps c.state (parityZ c.base))⟩

/-- Initial realization of `x, 3^s*x + D`, with original orientation. -/
def initialConfiguration (s : ℕ) (D x : ℤ) : Configuration := ⟨⟨s, D⟩, x, false⟩

/-- Actual deterministic configuration after `n` simultaneous shortcut steps. -/
def configurationAt (s : ℕ) (D x : ℤ) (n : ℕ) : Configuration :=
  configurationStep^[n] (initialConfiguration s D x)

/-- The actual integer symbolic state; it is not an arbitrary labelled run. -/
def integerStateAt (s : ℕ) (D x : ℤ) (n : ℕ) : State :=
  (configurationAt s D x n).state

/-- Chronological labels of the actual currently oriented integer base. -/
def actualLabels : ℕ → State → ℤ → List Bool
  | 0, _, _ => []
  | n + 1, p, x => parityZ x ::
      actualLabels n (advance p (parityZ x)) (nextBaseZ p x)

@[simp] theorem actualLabels_length (n : ℕ) (p : State) (x : ℤ) :
    (actualLabels n p x).length = n := by
  induction n generalizing p x with
  | zero => rfl
  | succ n ih => simp [actualLabels, ih]

/-- Reading actual labels gives precisely the state of the concrete trajectory. -/
theorem configuration_iterate_state (c : Configuration) (n : ℕ) :
    (configurationStep^[n] c).state = run c.state (actualLabels n c.state c.base) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

/-- The finite-word kernel and the actual integer realization have the same state. -/
theorem run_actualLabels (n : ℕ) (p : State) (x : ℤ) :
    run p (actualLabels n p x) = (configurationAt p.level p.offset x n).state := by
  simpa [configurationAt, initialConfiguration] using
    (configuration_iterate_state (initialConfiguration p.level p.offset x) n).symm

/-- Integer symbolic states can be consumed directly by finite residue cylinders. -/
theorem integerStateAt_eq_run (s : ℕ) (D x : ℤ) (n : ℕ) :
    integerStateAt s D x n = run ⟨s, D⟩ (actualLabels n ⟨s, D⟩ x) :=
  (run_actualLabels n ⟨s, D⟩ x).symm

@[simp] theorem configurationStep_other (c : Configuration) :
    (configurationStep c).other = nextOtherZ c.state c.base := by
  exact (advance_realizes c.state c.base).symm

@[simp] theorem configurationStep_left (c : Configuration) :
    (configurationStep c).left = shortcutZ c.left := by
  rw [Configuration.left, configurationStep_other]
  cases hr : c.reversed <;> cases hs : swaps c.state (parityZ c.base) <;>
    simp [configurationStep, Configuration.left, Configuration.other,
      nextOtherZ, nextBaseZ, hr, hs]

@[simp] theorem configurationStep_right (c : Configuration) :
    (configurationStep c).right = shortcutZ c.right := by
  rw [Configuration.right, configurationStep_other]
  cases hr : c.reversed <;> cases hs : swaps c.state (parityZ c.base) <;>
    simp [configurationStep, Configuration.right, Configuration.other,
      nextOtherZ, nextBaseZ, hr, hs]

@[simp] theorem configuration_iterate_left (c : Configuration) (n : ℕ) :
    (configurationStep^[n] c).left = shortcutZ^[n] c.left := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', configurationStep_left, ih,
      Function.iterate_succ_apply']

@[simp] theorem configuration_iterate_right (c : Configuration) (n : ℕ) :
    (configurationStep^[n] c).right = shortcutZ^[n] c.right := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', configurationStep_right, ih,
      Function.iterate_succ_apply']

/-- The signed exponent in the original orientation. -/
def Configuration.signedLevel (c : Configuration) : ℤ :=
  if c.reversed then -(c.state.level : ℤ) else (c.state.level : ℤ)

/-- The contribution of one actual shortcut step to its odd-branch count. -/
def oddBitZ (x : ℤ) : ℕ := if parityZ x then 1 else 0

/-- Number of odd branches in the first `n` actual shortcut steps. -/
def oddCountZ : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, x => oddBitZ x + oddCountZ n (shortcutZ x)

/-- The signed level changes by right oddness minus left oddness. -/
theorem configurationStep_signedLevel (c : Configuration) :
    (configurationStep c).signedLevel = c.signedLevel +
      (oddBitZ c.right : ℤ) - (oddBitZ c.left : ℤ) := by
  rcases c with ⟨⟨s, D⟩, x, r⟩
  by_cases hD : D % 2 = 0
  · by_cases hx : x % 2 = 0
    · have hy : ((3 : ℤ)^s*x+D) % 2 = 0 := by
        rw [affine_parity, Int.add_emod, hx, hD]; norm_num
      cases r <;> simp [configurationStep, Configuration.signedLevel,
        Configuration.left, Configuration.right, Configuration.other, oddBitZ,
        parityZ_eq_false hx, parityZ_eq_false hy, swaps, hD, advance]
    · have hy : ((3 : ℤ)^s*x+D) % 2 ≠ 0 := by
        rw [affine_parity, Int.add_emod, hD]; omega
      cases r <;> simp [configurationStep, Configuration.signedLevel,
        Configuration.left, Configuration.right, Configuration.other, oddBitZ,
        parityZ_eq_true hx, parityZ_eq_true hy, swaps, hD, advance]
  · by_cases hx : x % 2 = 0
    · have hy : ((3 : ℤ)^s*x+D) % 2 ≠ 0 := by
        rw [affine_parity, Int.add_emod, hx]; omega
      cases r <;> simp [configurationStep, Configuration.signedLevel,
        Configuration.left, Configuration.right, Configuration.other, oddBitZ,
        parityZ_eq_false hx, parityZ_eq_true hy, swaps, hD, advance]
      omega
    · have hy : ((3 : ℤ)^s*x+D) % 2 = 0 := by
        rw [affine_parity, Int.add_emod]; omega
      have hpX : parityZ x = true := parityZ_eq_true hx
      have hpY : parityZ ((3 : ℤ)^s*x+D) = false := parityZ_eq_false hy
      cases s <;> cases r <;>
        simp_all [configurationStep, Configuration.signedLevel,
          Configuration.left, Configuration.right, Configuration.other, oddBitZ,
          swaps, advance]

/-- The exact integer cocycle of the two original odd-branch counts. -/
theorem signedLevel_eq_oddCount_difference (c : Configuration) (n : ℕ) :
    (configurationStep^[n] c).signedLevel = c.signedLevel +
      (oddCountZ n c.right : ℤ) - (oddCountZ n c.left : ℤ) := by
  induction n generalizing c with
  | zero => simp [oddCountZ]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, configurationStep_signedLevel,
      configurationStep_right, configurationStep_left]
    simp only [oddCountZ, Nat.cast_add]
    ring

/-- There cannot be more odd branches than shortcut steps. -/
theorem oddCountZ_le (n : ℕ) (x : ℤ) : oddCountZ n x ≤ n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have hb : oddBitZ x ≤ 1 := by unfold oddBitZ; split <;> omega
    have hi := ih (shortcutZ x)
    simp only [oddCountZ]
    omega

/-- Symbolic absorption identifies the actual original shortcut endpoints. -/
theorem absorption_shortcut_eq (s : ℕ) (D x : ℤ) (n : ℕ)
    (h : integerStateAt s D x n = absorbed) :
    shortcutZ^[n] x = shortcutZ^[n] ((3 : ℤ)^s*x+D) := by
  have heq : (configurationAt s D x n).left = (configurationAt s D x n).right := by
    have ho : (configurationAt s D x n).other = (configurationAt s D x n).base := by
      simp [Configuration.other, show (configurationAt s D x n).state = absorbed from h,
        absorbed]
    simp only [Configuration.left, Configuration.right]
    cases (configurationAt s D x n).reversed <;> simp [ho]
  change (configurationStep^[n] (initialConfiguration s D x)).left =
    (configurationStep^[n] (initialConfiguration s D x)).right at heq
  rw [configuration_iterate_left, configuration_iterate_right] at heq
  simpa [initialConfiguration, Configuration.left,
    Configuration.right, Configuration.other] using heq

/-- Absorption from level zero forces equality of the original odd counts. -/
theorem absorption_oddCount_eq (D x : ℤ) (n : ℕ)
    (h : integerStateAt 0 D x n = absorbed) :
    oddCountZ n x = oddCountZ n (x+D) := by
  have hc := signedLevel_eq_oddCount_difference (initialConfiguration 0 D x) n
  have hs : (configurationAt 0 D x n).signedLevel = 0 := by
    simp [Configuration.signedLevel,
      show (configurationAt 0 D x n).state = absorbed from h, absorbed]
  change (configurationAt 0 D x n).signedLevel = _ at hc
  rw [hs] at hc
  simp [initialConfiguration, Configuration.signedLevel, Configuration.left,
    Configuration.right, Configuration.other] at hc
  omega

/-- The ordinary full map on integers, with the same parity convention. -/
def ordinaryZ (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else 3*x+1

/-- One shortcut step costs exactly one full step plus its odd-branch bit. -/
theorem shortcutZ_eq_ordinaryZ (x : ℤ) :
    shortcutZ x = ordinaryZ^[1 + oddBitZ x] x := by
  by_cases hx : x % 2 = 0
  · simp [oddBitZ, parityZ_eq_false hx, ordinaryZ, shortcutZ, hx]
  · have hy : (3*x+1) % 2 = 0 := by omega
    simp [oddBitZ, parityZ_eq_true hx, Function.iterate_succ_apply,
      ordinaryZ, shortcutZ, hx, hy]

/-- Exact conversion of any signed shortcut orbit to its ordinary full clock. -/
theorem shortcutZ_iterate_eq_ordinaryZ (n : ℕ) (x : ℤ) :
    shortcutZ^[n] x = ordinaryZ^[n + oddCountZ n x] x := by
  induction n generalizing x with
  | zero => simp [oddCountZ]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    calc
      ordinaryZ^[n + oddCountZ n (shortcutZ x)] (shortcutZ x) =
          ordinaryZ^[n + oddCountZ n (shortcutZ x)] (ordinaryZ^[1 + oddBitZ x] x) :=
        congrArg (ordinaryZ^[n + oddCountZ n (shortcutZ x)]) (shortcutZ_eq_ordinaryZ x)
      _ = ordinaryZ^[(n + oddCountZ n (shortcutZ x)) + (1 + oddBitZ x)] x :=
        (Function.iterate_add_apply ordinaryZ _ _ x).symm
      _ = ordinaryZ^[n + 1 + oddCountZ (n + 1) x] x := by
        congr 1
        simp only [oddCountZ]
        omega

/-- On naturals, the signed ordinary map is exactly the existing full map. -/
@[simp] theorem ordinaryZ_natCast (x : ℕ) : ordinaryZ (x : ℤ) = (Collatz.step x : ℤ) := by
  have hp : ((x : ℤ) % 2 = 0) ↔ x % 2 = 0 := by
    change ((x % 2 : ℕ) : ℤ) = 0 ↔ x % 2 = 0
    exact Int.natCast_eq_zero
  simp only [ordinaryZ, Collatz.step, Nat.even_iff, hp]
  split <;> simp_all [Int.natCast_ediv]

@[simp] theorem ordinaryZ_iterate_natCast (n x : ℕ) :
    ordinaryZ^[n] (x : ℤ) = (Collatz.step^[n] x : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, ordinaryZ_natCast]

/-- On naturals, the signed shortcut map is the existing shortcut map. -/
@[simp] theorem shortcutZ_natCast (x : ℕ) : shortcutZ (x : ℤ) = (Collatz.shortcutStep x : ℤ) := by
  have hp : ((x : ℤ) % 2 = 0) ↔ x % 2 = 0 := by
    change ((x % 2 : ℕ) : ℤ) = 0 ↔ x % 2 = 0
    exact Int.natCast_eq_zero
  simp only [shortcutZ, Collatz.shortcutStep, Nat.even_iff, hp]
  split <;> simp_all [Int.natCast_ediv]

/-- Exact bridge to the repository's natural parity-word count. -/
theorem oddCountZ_natCast (n x : ℕ) :
    oddCountZ n (x : ℤ) = FirstReturn.ones (FirstReturn.parityWord x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [oddCountZ, FirstReturn.parityWord_succ, FirstReturn.ones,
      shortcutZ_natCast, ih]
    congr 1
    have hp : ((x : ℤ) % 2 = 1) ↔ x % 2 = 1 := by
      change ((x % 2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) ↔ x % 2 = 1
      exact Int.natCast_inj
    simp [oddBitZ, parityZ, Nat.odd_iff, hp]

/-- Equal odd counts yield one and the same ordinary time, bounded by `2*n`. -/
theorem absorption_ordinaryZ_same_clock (D x : ℤ) (n : ℕ)
    (h : integerStateAt 0 D x n = absorbed) :
    ∃ m : ℕ, m ≤ 2*n ∧ ordinaryZ^[m] x = ordinaryZ^[m] (x+D) := by
  refine ⟨n + oddCountZ n x, by have := oddCountZ_le n x; omega, ?_⟩
  have heq := absorption_shortcut_eq 0 D x n h
  simp only [pow_zero, one_mul] at heq
  rw [shortcutZ_iterate_eq_ordinaryZ, shortcutZ_iterate_eq_ordinaryZ,
    ← absorption_oddCount_eq D x n h] at heq
  exact heq

/-- Actual deterministic absorption gives a common full-map clock for positive integers. -/
theorem absorption_same_clock (D x : ℤ) (n : ℕ)
    (hx : 0 < x) (hy : 0 < x+D) (h : integerStateAt 0 D x n = absorbed) :
    ∃ m : ℕ, m ≤ 2*n ∧
      Collatz.step^[m] x.toNat = Collatz.step^[m] (x+D).toNat := by
  obtain ⟨m, hm, heq⟩ := absorption_ordinaryZ_same_clock D x n h
  refine ⟨m, hm, ?_⟩
  have hcx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have hcy : ((x+D).toNat : ℤ) = x+D := Int.toNat_of_nonneg (by omega)
  have hnat : (Collatz.step^[m] x.toNat : ℤ) =
      (Collatz.step^[m] (x+D).toNat : ℤ) := by
    calc
      (Collatz.step^[m] x.toNat : ℤ) = ordinaryZ^[m] x := by
        rw [← ordinaryZ_iterate_natCast, hcx]
      _ = ordinaryZ^[m] (x+D) := heq
      _ = (Collatz.step^[m] (x+D).toNat : ℤ) := by
        rw [← ordinaryZ_iterate_natCast, hcy]
  exact_mod_cast hnat

#print axioms absorption_same_clock
#print axioms signedLevel_eq_oddCount_difference
#print axioms oddCountZ_natCast

end Collatz.ShortcutPair
