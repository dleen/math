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

import Collatz.Terras.Support.Division

/-!
# Powers Of Two

Small powers-of-two facts used by the Terras residue layer.
-/

namespace Collatz.Terras

lemma two_pow_pos (k : Nat) :
    0 < 2 ^ k :=
  pow_pos (by norm_num) k

lemma two_pow_ne_zero (k : Nat) :
    2 ^ k ≠ 0 :=
  ne_of_gt (two_pow_pos k)

lemma two_pow_succ_two_mul (k : Nat) :
    2 ^ (k + 1) = 2 * 2 ^ k := by
  simpa [Nat.succ_eq_add_one] using (@Nat.pow_succ' 2 k)

lemma two_dvd_two_pow_succ (k : Nat) :
    2 ∣ 2 ^ (k + 1) := by
  refine ⟨2 ^ k, ?_⟩
  exact two_pow_succ_two_mul k

end Collatz.Terras
