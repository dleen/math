import Collatz.RunBridge
import Collatz.HercherRunFromShortcut

/-!
# Hercher's `k_i = 3, ℓ_i = 1` step

`Collatz.HercherCorollary26.Corollary26Premises.chain_k3` asks, among other
things, for `(27/16)·n_i < n_{i+1}`. Hercher gets it by observing that
`k_i = 3` and `ℓ_i = 1` force `n_i = 16c + 7` and `n_{i+1} = 27c + 13`
(`vendor/hercher/hercher5.tex` lines 301-341).

Both forms, and the bound, are consequences of one identity, and this
repository already proves the input: `Collatz.RunBridge.block_exit` gives the
exact exit of a `1^a 0^b` run,

    2^b · C^(a+b)(x) = 3^a · t − 1,      x + 1 = 2^a · t,

so at `a = 3`, `b = 1` it reads `2·n_{i+1} = 27t − 1` with `n_i + 1 = 8t`. The
run being *exactly* three o-steps followed by *exactly* one e-step makes `t`
odd, and writing `t = 2c + 1` gives

    16·n_{i+1} − 27·n_i = 19,

an exact identity. The bound Hercher needs is that `19 > 0`, and his two closed
forms fall out of the same substitution.

Nothing here bears on the Collatz conjecture, on cycle exclusion, or on branch
3a.
-/

namespace Collatz.HercherChainStep

open Collatz Collatz.FirstReturn Collatz.RunBridge

/-- **The `k_i = 3, ℓ_i = 1` identity.** With `n_i + 1 = 8t`, `2 n_{i+1} = 27t − 1`
and `t = 2c + 1`, Hercher's two closed forms hold and the growth gap is exactly
`19`. -/
theorem chain_identity {ni nn t c : ℤ}
    (ht : t = 2 * c + 1)
    (hni : ni + 1 = 2 ^ 3 * t)
    (hnn : 2 * nn = 3 ^ 3 * t - 1) :
    ni = 16 * c + 7 ∧ nn = 27 * c + 13 ∧ 16 * nn = 27 * ni + 19 := by
  subst ht
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The `(27/16)·n_i < n_{i+1}` half of `Corollary26Premises.chain_k3`, from the
identity. The slack is exactly `19/16`. -/
theorem chain_k3_growth {ni nn t c : ℤ}
    (ht : t = 2 * c + 1)
    (hni : ni + 1 = 2 ^ 3 * t)
    (hnn : 2 * nn = 3 ^ 3 * t - 1) :
    (27 / 16 : ℝ) * (ni : ℝ) < (nn : ℝ) := by
  obtain ⟨-, -, hgap⟩ := chain_identity ht hni hnn
  have hcast : (16 : ℝ) * (nn : ℝ) = 27 * (ni : ℝ) + 19 := by exact_mod_cast hgap
  linarith

/-- **The same bound, from this repository's run machinery.** `x` enters a run of
exactly three o-steps and one e-step; `t` is its cofactor and is odd. -/
theorem chain_k3_growth_of_block {v : List Bool} {x : ℕ} {t c : ℤ}
    (hx : InCylinder (block 3 1 ++ v) x)
    (ht : (x : ℤ) + 1 = 2 ^ 3 * t)
    (hodd : t = 2 * c + 1) :
    (27 / 16 : ℝ) * (x : ℝ) < ((shortcutStep^[4] x : ℕ) : ℝ) := by
  have hex : (2 : ℤ) ^ 1 * ((shortcutStep^[3 + 1] x : ℕ) : ℤ) = 3 ^ 3 * t - 1 :=
    block_exit hx ht
  have hnn : 2 * ((shortcutStep^[4] x : ℕ) : ℤ) = 3 ^ 3 * t - 1 := by
    simpa using hex
  exact chain_k3_growth hodd ht hnn

end Collatz.HercherChainStep
