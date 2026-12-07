import Mathlib

namespace Collatz

/-- One step of the Collatz map on natural numbers. -/
def step (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

example : step 1 = 4 := by simp [step]
example : step 2 = 1 := by norm_num [step, even_iff_two_dvd]

end Collatz
