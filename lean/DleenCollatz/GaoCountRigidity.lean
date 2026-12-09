import DleenCollatz.GaoCountRigidity.FirstHit

/-!
# A question of Gao on neighboring Collatz trajectories

The two unconditional main results are
`Collatz.GaoCountRigidity.uniform_correction_bound` and
`Collatz.GaoCountRigidity.gao_equal_height_count_rigidity`.

The ordinary first-hit clock, odd-input count, halving count, and excluded-endpoint
product are `height`, `K`, `H`, and `P` in `Collatz.GaoCountRigidity`.
Finiteness is a hypothesis on the specified start, without universal termination.

`Core` proves the arithmetic rigidity under local product caps and the analytic
potential. `Words` and `Residual` bound finite formal word sums and residual
source mass. `Charging` and `ImageCredit` charge disjoint actual image intervals.
`Mass` closes the finite first-hit budget; `FirstHit` converts the clocks and
deduces both main theorems.
-/
