/-
Terras's finite-stopping-time density-one theorem for the accelerated map.

ADOPTED, not written here.  Upstream is `lechmazur/terras_density_one` at commit
`83c436ccd727c35b7ef7b497558be9395e011b83` (Lech Mazur, 2026-07-05), pinned at
`vendor/terras-density-one/`.  Changes from upstream, all mechanical:

  * `TerrasDensity` -> `Collatz.Terras`, and module paths to match;
  * the two Lean v4.33.1 port patches in `vendor/terras-density-one/patches/`;
  * `haveI` -> `have` where Mathlib's `linter.style.haveILetI` fires, since
    `lake --wfail build` makes every warning a build failure here.

No proof was changed.  `vendor/terras-density-one/README.md` records the
provenance, the port, and the axiom replay.
-/

import Mathlib.Tactic

/-!
# Basic Collatz Step

This standalone publication bundle keeps the Collatz step definition local, so
the Terras density-one proof does not import any placeholder statement of the
Collatz conjecture.
-/

namespace Collatz.Terras

/-- The standard Collatz map. -/
def collatzStep (n : Nat) : Nat :=
  if Even n then n / 2 else 3 * n + 1

lemma collatzStep_eq_div_two_of_even {n : Nat} (hn : Even n) :
    collatzStep n = n / 2 := by
  simp [collatzStep, hn]

lemma collatzStep_eq_three_mul_add_one_of_not_even {n : Nat} (hn : ¬ Even n) :
    collatzStep n = 3 * n + 1 := by
  simp [collatzStep, hn]

end Collatz.Terras
