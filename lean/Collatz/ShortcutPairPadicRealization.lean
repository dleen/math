import Collatz.ShortcutPairPadic
import Collatz.ShortcutPairRealization

namespace Collatz.ShortcutPair

noncomputable section

local instance : TopologicalSpace (List Bool) := ⊥
local instance : DiscreteTopology (List Bool) := ⟨rfl⟩

/-- Chronological labels of the actual currently oriented 2-adic base. -/
def actualLabelsP : ℕ → State → PadicInt 2 → List Bool
  | 0, _, _ => []
  | n + 1, p, x => parityP x ::
      actualLabelsP n (advance p (parityP x)) (nextBaseP p x)

@[simp] theorem actualLabelsP_length (n : ℕ) (p : State) (x : PadicInt 2) :
    (actualLabelsP n p x).length = n := by
  induction n generalizing p x with
  | zero => rfl
  | succ n ih => simp [actualLabelsP, ih]

@[simp] theorem actualLabelsP_intCast (n : ℕ) (p : State) (x : ℤ) :
    actualLabelsP n p (x : PadicInt 2) = actualLabels n p x := by
  induction n generalizing p x with
  | zero => rfl
  | succ n ih => simp only [actualLabelsP, actualLabels, parityP_intCast,
      nextBaseP_intCast, ih]

theorem continuous_actualLabelsP (n : ℕ) (p : State) : Continuous (actualLabelsP n p) := by
  induction n generalizing p with
  | zero => exact continuous_const
  | succ n ih =>
    have heq : actualLabelsP (n + 1) p = fun x : PadicInt 2 =>
        if parityP x then true :: actualLabelsP n (advance p true) (nextBaseP p x)
        else false :: actualLabelsP n (advance p false) (nextBaseP p x) := by
      funext x
      cases hx : parityP x <;> simp [actualLabelsP, hx]
    rw [heq]
    apply continuous_parity_if
    · exact (continuous_of_discreteTopology : Continuous (fun w : List Bool => true :: w)).comp
        ((ih (advance p true)).comp (continuous_nextBaseP p))
    · exact (continuous_of_discreteTopology : Continuous (fun w : List Bool => false :: w)).comp
        ((ih (advance p false)).comp (continuous_nextBaseP p))

/-- The actual 2-adic pair, with current affine state and orientation. -/
structure ConfigurationP where
  state : State
  base : PadicInt 2
  reversed : Bool

def ConfigurationP.other (c : ConfigurationP) : PadicInt 2 :=
  (3 : PadicInt 2)^c.state.level * c.base + c.state.offset

def ConfigurationP.left (c : ConfigurationP) : PadicInt 2 :=
  if c.reversed then c.other else c.base

def ConfigurationP.right (c : ConfigurationP) : PadicInt 2 :=
  if c.reversed then c.base else c.other

def configurationStepP (c : ConfigurationP) : ConfigurationP :=
  ⟨advance c.state (parityP c.base), nextBaseP c.state c.base,
    c.reversed.xor (swaps c.state (parityP c.base))⟩

def initialConfigurationP (s : ℕ) (D : ℤ) (x : PadicInt 2) : ConfigurationP :=
  ⟨⟨s, D⟩, x, false⟩

def configurationAtP (s : ℕ) (D : ℤ) (x : PadicInt 2) (n : ℕ) : ConfigurationP :=
  configurationStepP^[n] (initialConfigurationP s D x)

/-- Canonical symbolic state of the actual simultaneous 2-adic shortcut pair. -/
def stateAt (s : ℕ) (D : ℤ) (x : PadicInt 2) (n : ℕ) : State :=
  (configurationAtP s D x n).state

theorem configurationP_iterate_state (c : ConfigurationP) (n : ℕ) :
    (configurationStepP^[n] c).state = run c.state (actualLabelsP n c.state c.base) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem stateAt_eq_run (s : ℕ) (D : ℤ) (x : PadicInt 2) (n : ℕ) :
    stateAt s D x n = run ⟨s, D⟩ (actualLabelsP n ⟨s, D⟩ x) :=
  configurationP_iterate_state (initialConfigurationP s D x) n

@[simp] theorem stateAt_intCast (s : ℕ) (D x : ℤ) (n : ℕ) :
    stateAt s D (x : PadicInt 2) n = integerStateAt s D x n := by
  rw [stateAt_eq_run, actualLabelsP_intCast, integerStateAt_eq_run]

@[simp] theorem configurationStepP_other (c : ConfigurationP) :
    (configurationStepP c).other = nextOtherP c.state c.base :=
  (advance_realizesP c.state c.base).symm

@[simp] theorem configurationStepP_left (c : ConfigurationP) :
    (configurationStepP c).left = padicShortcut c.left := by
  rw [ConfigurationP.left, configurationStepP_other]
  cases hr : c.reversed <;> cases hs : swaps c.state (parityP c.base) <;>
    simp [configurationStepP, ConfigurationP.left, ConfigurationP.other,
      nextOtherP, nextBaseP, hr, hs]

@[simp] theorem configurationStepP_right (c : ConfigurationP) :
    (configurationStepP c).right = padicShortcut c.right := by
  rw [ConfigurationP.right, configurationStepP_other]
  cases hr : c.reversed <;> cases hs : swaps c.state (parityP c.base) <;>
    simp [configurationStepP, ConfigurationP.right, ConfigurationP.other,
      nextOtherP, nextBaseP, hr, hs]

@[simp] theorem configurationP_iterate_left (c : ConfigurationP) (n : ℕ) :
    (configurationStepP^[n] c).left = padicShortcut^[n] c.left := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', configurationStepP_left, ih,
      Function.iterate_succ_apply']

@[simp] theorem configurationP_iterate_right (c : ConfigurationP) (n : ℕ) :
    (configurationStepP^[n] c).right = padicShortcut^[n] c.right := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', configurationStepP_right, ih,
      Function.iterate_succ_apply']

theorem padic_absorption_coalescence (s : ℕ) (D : ℤ) (x : PadicInt 2) (n : ℕ)
    (h : stateAt s D x n = absorbed) :
    padicShortcut^[n] x = padicShortcut^[n] ((3 : PadicInt 2)^s*x+D) := by
  have heq : (configurationAtP s D x n).left = (configurationAtP s D x n).right := by
    have ho : (configurationAtP s D x n).other = (configurationAtP s D x n).base := by
      simp [ConfigurationP.other,
        show (configurationAtP s D x n).state = absorbed from h, absorbed]
    simp only [ConfigurationP.left, ConfigurationP.right]
    cases (configurationAtP s D x n).reversed <;> simp [ho]
  change (configurationStepP^[n] (initialConfigurationP s D x)).left =
    (configurationStepP^[n] (initialConfigurationP s D x)).right at heq
  rw [configurationP_iterate_left, configurationP_iterate_right] at heq
  simpa [initialConfigurationP, ConfigurationP.left, ConfigurationP.right,
    ConfigurationP.other] using heq

theorem stateAt_absorbed_add (s : ℕ) (D : ℤ) (x : PadicInt 2) (n m : ℕ)
    (h : stateAt s D x n = absorbed) : stateAt s D x (n + m) = absorbed := by
  have hc : ∀ (c : ConfigurationP), c.state = absorbed →
      (configurationStepP^[m] c).state = absorbed := by
    intro c hs
    rw [configurationP_iterate_state, hs, run_absorbed]
  unfold stateAt configurationAtP at h ⊢
  rw [Nat.add_comm n m, Function.iterate_add_apply]
  exact hc _ h

end
end Collatz.ShortcutPair
