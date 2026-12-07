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

import Collatz.Terras.Support.CollatzStep

/-!
# Natural Division Lemmas

Facts about the natural-number division operations that occur in even Collatz
branches.
-/

namespace Collatz.Terras

lemma div_two_mul_two_of_even {n : Nat} (hn : Even n) :
    n / 2 * 2 = n :=
  Nat.div_mul_cancel (even_iff_two_dvd.mp hn)

lemma two_mul_div_two_of_even {n : Nat} (hn : Even n) :
    2 * (n / 2) = n := by
  simpa [Nat.mul_comm] using div_two_mul_two_of_even hn

end Collatz.Terras
