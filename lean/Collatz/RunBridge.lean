import Collatz.Prune
import Collatz.BRForward

/-!
# The word-to-run bridge for the prune knife, and the general-`i` bracket

`Collatz/Prune.lean` proves the shared prune knife of the fixed-run closures
*from the run identities onward*, and its Limits section (record
[d1d727f6-11a7-4fad-80c5-35bed1f06542]) names the two missing pieces:

1. **the word-level bridge** — that a first-return-shaped word
   `1^{r_0}0^{s_0}⋯1^{r_{m−1}}0^{s_{m−1}}` really yields run data satisfying
   `Prune.prune_knife_runs`'s hypotheses;
2. **the general-`i` bracket** — `Prune.prune_bracket_first` is the `i = 1`
   member of the published family (2) of
   [2199e6e9-d9fb-4b0d-b4f3-23ea01b9c290]; the general member is that one
   applied to *rotated* run data, and the rotation argument lived in prose.

This module supplies both.

## Part 1: words to run data

`block a b = 1^a 0^b` is one run; `runFrom r s i m` is the concatenation of
blocks `i, …, i+m−1`, and `runWord r s m = runFrom r s 0 m`.  The whole bridge
rests on one exact local identity, `block_exit`: if the state `x` entering a
block has cofactor `t` (`x + 1 = 2^a·t`, forced by `FirstReturn`'s
`two_pow_dvd_succ`), then the state `y` leaving it satisfies

  `2^b·y = 3^a·t − 1`.

Reading `y` through the *next* block's cofactor gives the record's run identity
`2^{s_j+r_{j+1}}·t_{j+1} = 3^{r_j}·t_j + (2^{s_j} − 1)` (`block_step`), and
reading it against the starting state `n` gives the closing wrap with
`G = 1 + (h−1)·2^{s_{m−1}}`, `h = U^K n − n` (`wrap_eq`).  Hence
`prune_knife_runs_of_word` and `prune_bracket_first_of_word`: from
`InCylinder (runWord r s m) n` and the single failure hypothesis
`n < U^K n`, both conclusions of `Prune` hold with the honest
`K = Σ(r_j+s_j)`, `R = Σ r_j`.

Positivity `r_j, s_j ≥ 1` is what makes the run decomposition of a word
*unique*; the identities themselves never use it, so it is not assumed.

## Part 2: the general-`i` bracket

`prune_bracket_rot` is `Prune.prune_bracket_first` applied to the run data
rotated to start at run `i`, using `sum_range_rotate` (rotation invariance of
`Σ_{j<m} f((j+i) % m)`) to recognise `K`, `R`, and therefore `D`, as
rotation-invariant.  The conclusion is `D·2^{r_i} < (m−1)·3^R` for every `i`,
under the *rotated* strictness hypothesis — which is exactly the `H(i,j)`
structure of the published derivation (`p_j < 1` for the non-wrapping factors
and the extra `p_m` factor for the wrapping ones).

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Collatz

namespace RunBridge

open Finset FirstReturn

/-! ## Cylinder surgery: prefixes and shifts -/

/-- The tail of a cylinder word governs the shifted orbit: if `n` realises
`u ++ v` then `U^{|u|} n` realises `v`. -/
theorem inCylinder_append_right {u v : List Bool} {n : ℕ}
    (h : InCylinder (u ++ v) n) : InCylinder v (shortcutStep^[u.length] n) := by
  induction u generalizing n with
  | nil => simpa using h
  | cons b u ih =>
      rw [List.cons_append] at h
      obtain ⟨_, hv⟩ := (inCylinder_cons_iff b (u ++ v) n).mp h
      rw [List.length_cons, Function.iterate_succ_apply]
      exact ih hv

/-- The head of a cylinder word governs the starting point. -/
theorem inCylinder_append_left {u v : List Bool} {n : ℕ}
    (h : InCylinder (u ++ v) n) : InCylinder u n := by
  have hd : u.length ≤ (u ++ v).length := by simp
  have h2 := inCylinder_take h hd
  have he : (u ++ v).take u.length = u := by simp
  rwa [he] at h2

/-- Dropping `d` symbols of the cylinder word corresponds to advancing the
orbit `d` steps. -/
theorem inCylinder_drop {w : List Bool} {n d : ℕ} (h : InCylinder w n)
    (hd : d ≤ w.length) : InCylinder (w.drop d) (shortcutStep^[d] n) := by
  have hsplit : InCylinder (w.take d ++ w.drop d) n := by
    rwa [List.take_append_drop]
  have h2 := inCylinder_append_right hsplit
  rwa [List.length_take, Nat.min_eq_left hd] at h2

/-! ## One run -/

/-- `block a b` is the parity word `1^a 0^b` of a single run: `a` odd steps
then `b` even steps. -/
def block (a b : ℕ) : List Bool :=
  List.replicate a true ++ List.replicate b false

@[simp] theorem length_block (a b : ℕ) : (block a b).length = a + b := by
  simp [block]

@[simp] theorem ones_block (a b : ℕ) : ones (block a b) = a := by
  rw [block, ones_append, ones_replicate_true, ones_replicate_false]
  omega

/-- `(l₁ ++ l₂).drop (|l₁| + d) = l₂.drop d`, proved directly to stay
independent of `List.drop_append`'s current shape in Mathlib. -/
private theorem drop_append_length_add (l₁ l₂ : List Bool) (d : ℕ) :
    (l₁ ++ l₂).drop (l₁.length + d) = l₂.drop d := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
      rw [List.cons_append, List.length_cons,
        show l₁.length + 1 + d = l₁.length + d + 1 from by omega,
        List.drop_succ_cons]
      exact ih

/-- The cocycle of one run: `C_{1^a 0^b} = 3^a − 2^a`, independent of `b`. -/
theorem cocycle_block (a b : ℕ) : cocycle (block a b) + 2 ^ a = 3 ^ a := by
  have h : cocycle (block a b) = cocycle (List.replicate a true) := by
    simp [block, cocycle_append, ones_replicate_false, cocycle_replicate_false]
  rw [h]
  exact cocycle_replicate_true a

/-- Every state entering a run of `a` odd steps is `≡ −1 (mod 2^a)`: the
cofactor `t` with `x = 2^a·t − 1` exists. -/
theorem two_pow_dvd_block_succ {a b : ℕ} {v : List Bool} {x : ℕ}
    (hx : InCylinder (block a b ++ v) x) : 2 ^ a ∣ x + 1 := by
  refine two_pow_dvd_succ (r := a) (v := List.replicate b false ++ v) ?_ hx
  rw [block, List.append_assoc]

/-- **The exact run exit.**  If the state `x` entering the run `1^a 0^b` has
cofactor `t` (`x + 1 = 2^a·t`), then the state `y = U^{a+b} x` leaving it
satisfies `2^b·y = 3^a·t − 1`.  Every run identity in the records is a reading
of this one line. -/
theorem block_exit {a b : ℕ} {v : List Bool} {x : ℕ} {t : ℤ}
    (hx : InCylinder (block a b ++ v) x) (ht : (x : ℤ) + 1 = 2 ^ a * t) :
    (2 : ℤ) ^ b * ((shortcutStep^[a + b] x : ℕ) : ℤ) = 3 ^ a * t - 1 := by
  have hb : InCylinder (block a b) x := inCylinder_append_left hx
  have haff := affine (block a b) x hb
  rw [length_block, ones_block] at haff
  have hcast : ((shortcutStep^[a + b] x : ℕ) : ℤ) * 2 ^ (a + b)
      = 3 ^ a * (x : ℤ) + ((cocycle (block a b) : ℕ) : ℤ) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℤ)) haff
  have hcb : ((cocycle (block a b) : ℕ) : ℤ) + 2 ^ a = 3 ^ a := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℤ)) (cocycle_block a b)
  have h2a : ((2 : ℤ) ^ a) ≠ 0 := by positivity
  refine mul_left_cancel₀ h2a ?_
  have e1 : (2 : ℤ) ^ a * (2 ^ b * ((shortcutStep^[a + b] x : ℕ) : ℤ))
      = ((shortcutStep^[a + b] x : ℕ) : ℤ) * 2 ^ (a + b) := by
    rw [pow_add]; ring
  have e2 : (2 : ℤ) ^ a * (3 ^ a * t - 1) = 3 ^ a * (2 ^ a * t) - 2 ^ a := by ring
  rw [e1, e2, ← ht, hcast]
  linear_combination hcb

/-- **The run identity.**  Reading the exit state through the next run's
cofactor gives the records' exact per-run identity
`2^{b+c}·t' = 3^a·t + (2^b − 1)`, with `b` the even-run length just finished
and `c` the odd-run length just starting. -/
theorem block_step {a b c : ℕ} {v : List Bool} {x : ℕ} {t t' : ℤ}
    (hx : InCylinder (block a b ++ v) x) (ht : (x : ℤ) + 1 = 2 ^ a * t)
    (ht' : ((shortcutStep^[a + b] x : ℕ) : ℤ) + 1 = 2 ^ c * t') :
    (2 : ℤ) ^ (b + c) * t' = 3 ^ a * t + (2 ^ b - 1) := by
  have hex := block_exit hx ht
  have e : (2 : ℤ) ^ (b + c) * t' = 2 ^ b * (2 ^ c * t') := by rw [pow_add]; ring
  rw [e, ← ht']
  linear_combination hex

/-! ## Run words -/

/-- `runFrom r s i m` is the parity word of runs `i, i+1, …, i+m−1` of the run
data `(r, s)`: `1^{r_i}0^{s_i} ⋯ 1^{r_{i+m−1}}0^{s_{i+m−1}}`. -/
def runFrom (r s : ℕ → ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, m + 1 => block (r i) (s i) ++ runFrom r s (i + 1) m

/-- The `m`-run word of the run data `(r, s)`. -/
def runWord (r s : ℕ → ℕ) (m : ℕ) : List Bool := runFrom r s 0 m

theorem runFrom_succ (r s : ℕ → ℕ) (i m : ℕ) :
    runFrom r s i (m + 1) = block (r i) (s i) ++ runFrom r s (i + 1) m := rfl

theorem length_runFrom (r s : ℕ → ℕ) (i m : ℕ) :
    (runFrom r s i m).length = ∑ k ∈ range m, (r (i + k) + s (i + k)) := by
  induction m generalizing i with
  | zero => simp [runFrom]
  | succ m ih =>
      rw [runFrom_succ, List.length_append, length_block, ih,
        sum_range_succ' (fun k => r (i + k) + s (i + k)) m]
      have hc : ∀ k ∈ range m, r (i + 1 + k) + s (i + 1 + k)
          = r (i + (k + 1)) + s (i + (k + 1)) := by
        intro k _
        rw [show i + 1 + k = i + (k + 1) by omega]
      rw [sum_congr rfl hc]
      simp only [Nat.add_zero]
      omega

theorem ones_runFrom (r s : ℕ → ℕ) (i m : ℕ) :
    ones (runFrom r s i m) = ∑ k ∈ range m, r (i + k) := by
  induction m generalizing i with
  | zero => simp [runFrom]
  | succ m ih =>
      rw [runFrom_succ, ones_append, ones_block, ih,
        sum_range_succ' (fun k => r (i + k)) m]
      have hc : ∀ k ∈ range m, r (i + 1 + k) = r (i + (k + 1)) := by
        intro k _
        rw [show i + 1 + k = i + (k + 1) by omega]
      rw [sum_congr rfl hc]
      simp only [Nat.add_zero]
      omega

@[simp] theorem length_runWord (r s : ℕ → ℕ) (m : ℕ) :
    (runWord r s m).length = ∑ k ∈ range m, (r k + s k) := by
  rw [runWord, length_runFrom]
  exact sum_congr rfl fun k _ => by rw [Nat.zero_add]

@[simp] theorem ones_runWord (r s : ℕ → ℕ) (m : ℕ) :
    ones (runWord r s m) = ∑ k ∈ range m, r k := by
  rw [runWord, ones_runFrom]
  exact sum_congr rfl fun k _ => by rw [Nat.zero_add]

/-- Dropping the first `j` runs of a run word leaves the run word of the
remaining runs. -/
theorem drop_runFrom (r s : ℕ → ℕ) (i m j : ℕ) (hj : j ≤ m) :
    (runFrom r s i m).drop (∑ k ∈ range j, (r (i + k) + s (i + k)))
      = runFrom r s (i + j) (m - j) := by
  induction j generalizing i m with
  | zero => simp
  | succ j ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hjm : j ≤ m' := by omega
      have hsum : (∑ k ∈ range (j + 1), (r (i + k) + s (i + k)))
          = (block (r i) (s i)).length
            + ∑ k ∈ range j, (r (i + 1 + k) + s (i + 1 + k)) := by
        rw [sum_range_succ' (fun k => r (i + k) + s (i + k)) j, length_block]
        have hc : ∀ k ∈ range j, r (i + (k + 1)) + s (i + (k + 1))
            = r (i + 1 + k) + s (i + 1 + k) := by
          intro k _
          rw [show i + (k + 1) = i + 1 + k by omega]
        rw [sum_congr rfl hc]
        simp only [Nat.add_zero]
        omega
      rw [runFrom_succ, hsum, drop_append_length_add, ih (i + 1) m' hjm,
        show i + 1 + j = i + (j + 1) by omega]
      congr 1
      omega

/-! ## The state and the cofactor at each run boundary

`K r s j = Σ_{k<j}(r_k + s_k)` is the number of symbols before run `j`, so the
state entering run `j` is `U^{K j} n`.  Its cofactor `t_j` is
`(U^{K j} n + 1)/2^{r_j}`, an exact division by `two_pow_dvd_block_succ`. -/

/-- The symbol count before run `j`. -/
def runLen (r s : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range j, (r k + s k)

/-- The orbit state entering run `j`. -/
def runState (r s : ℕ → ℕ) (n j : ℕ) : ℕ := shortcutStep^[runLen r s j] n

/-- The cofactor of run `j`, cyclically extended so that index `m` reads as
index `0` — the `t_m = t_0` closure `Prune.prune_knife_runs` requires. -/
def cofactor (r s : ℕ → ℕ) (m n j : ℕ) : ℤ :=
  ((runState r s n (j % m) : ℤ) + 1) / 2 ^ r (j % m)

theorem cofactor_cyclic (r s : ℕ → ℕ) (m n : ℕ) :
    cofactor r s m n m = cofactor r s m n 0 := by
  simp only [cofactor, Nat.mod_self, Nat.zero_mod]

theorem cofactor_of_lt (r s : ℕ → ℕ) (m n j : ℕ) (hj : j < m) :
    cofactor r s m n j = ((runState r s n j : ℤ) + 1) / 2 ^ r j := by
  simp only [cofactor, Nat.mod_eq_of_lt hj]

/-- The cylinder fact at run boundary `j`: the state entering run `j` realises
the word of the remaining runs, which begins with the block `1^{r_j}0^{s_j}`. -/
theorem inCylinder_runState {r s : ℕ → ℕ} {m n : ℕ}
    (hn : InCylinder (runWord r s m) n) {j : ℕ} (hj : j < m) :
    InCylinder (block (r j) (s j) ++ runFrom r s (j + 1) (m - j - 1))
      (runState r s n j) := by
  have hlen : runLen r s j ≤ (runWord r s m).length := by
    rw [length_runWord]
    simp only [runLen]
    refine sum_le_sum_of_subset ?_
    intro x hx
    simp only [mem_range] at hx ⊢
    omega
  have hdrop := inCylinder_drop hn hlen
  have heq : (runWord r s m).drop (runLen r s j)
      = block (r j) (s j) ++ runFrom r s (j + 1) (m - j - 1) := by
    have h1 : (runWord r s m).drop (runLen r s j) = runFrom r s j (m - j) := by
      simp only [runWord, runLen]
      have h2 := drop_runFrom r s 0 m j hj.le
      simpa using h2
    rw [h1]
    obtain ⟨p, hp⟩ : ∃ p, m - j = p + 1 := ⟨m - j - 1, by omega⟩
    rw [hp, runFrom_succ, Nat.add_sub_cancel]
  rwa [heq] at hdrop

/-- The cofactor really is a cofactor: `U^{K j} n + 1 = 2^{r_j}·t_j`. -/
theorem cofactor_spec {r s : ℕ → ℕ} {m n : ℕ}
    (hn : InCylinder (runWord r s m) n) {j : ℕ} (hj : j < m) :
    ((runState r s n j : ℕ) : ℤ) + 1 = 2 ^ r j * cofactor r s m n j := by
  have hdvdN : 2 ^ r j ∣ runState r s n j + 1 :=
    two_pow_dvd_block_succ (inCylinder_runState hn hj)
  have hdvd : (2 : ℤ) ^ r j ∣ ((runState r s n j : ℕ) : ℤ) + 1 := by
    have : ((2 ^ r j : ℕ) : ℤ) ∣ ((runState r s n j + 1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hdvdN
    push_cast at this
    exact this
  rw [cofactor_of_lt r s m n j hj, runState]
  exact (Int.mul_ediv_cancel' hdvd).symm

/-- Every cofactor is at least `1`: the state entering a run is a nonnegative
integer congruent to `−1` modulo `2^{r_j}`. -/
theorem one_le_cofactor {r s : ℕ → ℕ} {m n : ℕ}
    (hn : InCylinder (runWord r s m) n) {j : ℕ} (hj : j < m) :
    1 ≤ cofactor r s m n j := by
  have hspec := cofactor_spec hn hj
  have hpos : (0 : ℤ) < 2 ^ r j := by positivity
  by_contra hcon
  have hle : cofactor r s m n j ≤ 0 := by omega
  have : (2 : ℤ) ^ r j * cofactor r s m n j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos.le hle
  have hn0 : (0 : ℤ) ≤ ((runState r s n j : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

/-! ## The bridge: `Prune`'s hypotheses, discharged from the word -/

theorem runState_succ (r s : ℕ → ℕ) (n j : ℕ) :
    shortcutStep^[r j + s j] (runState r s n j) = runState r s n (j + 1) := by
  have hL : r j + s j + runLen r s j = runLen r s (j + 1) := by
    simp only [runLen, sum_range_succ]
    omega
  simp only [runState]
  rw [← Function.iterate_add_apply, hL]

@[simp] theorem runState_zero (r s : ℕ → ℕ) (n : ℕ) : runState r s n 0 = n := by
  simp [runState, runLen]

/-- **The run identity, from the word.**  This is `prune_knife_runs`'s `hstep`,
discharged from `InCylinder` facts alone. -/
theorem step_of_word {r s : ℕ → ℕ} {m n : ℕ}
    (hn : InCylinder (runWord r s m) n) {j : ℕ} (hj : j + 1 < m) :
    (2 : ℤ) ^ (s j + r (j + 1)) * cofactor r s m n (j + 1)
      = 3 ^ r j * cofactor r s m n j + (2 ^ s j - 1) := by
  have hjm : j < m := by omega
  refine block_step (inCylinder_runState hn hjm) (cofactor_spec hn hjm) ?_
  rw [runState_succ]
  exact cofactor_spec hn hj

/-- **The closing wrap, from the word.**  The last run's identity, with the
endpoint shift `h = U^K n − n` folded into `G = 1 + (h−1)·2^{s_{m−1}}` exactly
as `Prune.lean`'s setting prescribes. -/
theorem wrap_eq {r s : ℕ → ℕ} {m n : ℕ} (hm : 0 < m)
    (hn : InCylinder (runWord r s m) n) :
    3 ^ r (m - 1) * cofactor r s m n (m - 1)
        - 2 ^ (s (m - 1) + r 0) * cofactor r s m n 0
      = 1 + (((shortcutStep^[(runWord r s m).length] n : ℕ) : ℤ) - n - 1)
          * 2 ^ s (m - 1) := by
  have hlast : m - 1 < m := by omega
  have hex := block_exit (inCylinder_runState hn hlast) (cofactor_spec hn hlast)
  have hm1 : m - 1 + 1 = m := by omega
  have hend : shortcutStep^[r (m - 1) + s (m - 1)] (runState r s n (m - 1))
      = shortcutStep^[(runWord r s m).length] n := by
    rw [runState_succ, hm1, length_runWord]
    simp only [runState, runLen]
  rw [hend] at hex
  have h0 := cofactor_spec hn hm
  rw [runState_zero] at h0
  have e : (2 : ℤ) ^ (s (m - 1) + r 0) * cofactor r s m n 0
      = 2 ^ s (m - 1) * (2 ^ r 0 * cofactor r s m n 0) := by
    rw [pow_add]; ring
  rw [e, ← h0]
  linear_combination -hex

/-- **The word-level prune knife.**  From `InCylinder (runWord r s m) n` and the
single failure hypothesis `n < U^K n`, all four hypotheses of
`Prune.prune_knife_runs` hold for the cofactor data, so its conclusion — the
records' display `(*)` — holds with the honest `K = Σ(r_j+s_j)`, `R = Σ r_j`. -/
theorem prune_knife_runs_of_word {r s : ℕ → ℕ} {m n : ℕ} (hm : 0 < m)
    (hn : InCylinder (runWord r s m) n)
    (hexp : n < shortcutStep^[(runWord r s m).length] n) :
    ((2 : ℤ) ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j))
        * cofactor r s m n 0
      < ∑ j ∈ range (m - 1),
          2 ^ (∑ k ∈ range j, (s k + r (k + 1))) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
            * (2 ^ s j - 1) := by
  refine Prune.prune_knife_runs r s (cofactor r s m n)
    (3 ^ r (m - 1) * cofactor r s m n (m - 1)
      - 2 ^ (s (m - 1) + r 0) * cofactor r s m n 0) m hm
    (fun j hj => step_of_word hn hj) ?_ (cofactor_cyclic r s m n) ?_
  · rw [cofactor_cyclic r s m n]; ring
  · rw [wrap_eq hm hn]
    have hY : (n : ℤ) + 1 ≤ ((shortcutStep^[(runWord r s m).length] n : ℕ) : ℤ) := by
      exact_mod_cast hexp
    have hnn : (0 : ℤ)
        ≤ (((shortcutStep^[(runWord r s m).length] n : ℕ) : ℤ) - n - 1)
            * 2 ^ s (m - 1) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

/-- **The word-level first-index bracket.**  The same discharge fed into
`Prune.prune_bracket_first`: the `t_0 ≥ 1` hypothesis is free
(`one_le_cofactor`), so only the word-level strictness and `D ≥ 0` remain. -/
theorem prune_bracket_first_of_word {r s : ℕ → ℕ} {m n : ℕ} (hm : 0 < m)
    (hn : InCylinder (runWord r s m) n)
    (hexp : n < shortcutStep^[(runWord r s m).length] n)
    (hstrict : ∀ j, j + 1 < m →
      (2 : ℤ) ^ (∑ k ∈ range (j + 1), (r k + s k))
        < 3 ^ (∑ k ∈ range (j + 1), r k))
    (hD : (0 : ℤ) ≤ 2 ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j)) :
    ((2 : ℤ) ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j)) * 2 ^ r 0
      < ((m : ℤ) - 1) * 3 ^ (∑ j ∈ range m, r j) := by
  refine Prune.prune_bracket_first r s (cofactor r s m n)
    (3 ^ r (m - 1) * cofactor r s m n (m - 1)
      - 2 ^ (s (m - 1) + r 0) * cofactor r s m n 0) m hm
    (fun j hj => step_of_word hn hj) ?_ (cofactor_cyclic r s m n) ?_ hstrict
    (one_le_cofactor hn hm) hD
  · rw [cofactor_cyclic r s m n]; ring
  · rw [wrap_eq hm hn]
    have hY : (n : ℤ) + 1 ≤ ((shortcutStep^[(runWord r s m).length] n : ℕ) : ℤ) := by
      exact_mod_cast hexp
    have hnn : (0 : ℤ)
        ≤ (((shortcutStep^[(runWord r s m).length] n : ℕ) : ℤ) - n - 1)
            * 2 ^ s (m - 1) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

/-! ## Rotation invariance of cyclic sums

`K = Σ_{j<m}(r_j + s_j)` and `R = Σ_{j<m} r_j`, hence `D = 2^K − 3^R`, do not
change when the run data is rotated.  This is the only arithmetic the general
member of the published prune family (2) needs beyond its `i = 1` member. -/

theorem sum_range_rotate_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) {m : ℕ}
    (hm : 0 < m) : ∑ j ∈ range m, f ((j + 1) % m) = ∑ j ∈ range m, f j := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ (f := fun j => f ((j + 1) % (m' + 1))), Nat.mod_self]
  have hc : ∀ j ∈ range m', f ((j + 1) % (m' + 1)) = f (j + 1) := by
    intro j hj
    have hlt : j + 1 < m' + 1 := by
      have := mem_range.mp hj
      omega
    rw [Nat.mod_eq_of_lt hlt]
  rw [sum_congr rfl hc, ← sum_range_succ' f m']

/-- **Rotation invariance.**  Summing over one full cycle is insensitive to
where the cycle is cut. -/
theorem sum_range_rotate {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 0 < m) :
    ∀ (i : ℕ) (f : ℕ → M),
      ∑ j ∈ range m, f ((j + i) % m) = ∑ j ∈ range m, f j := by
  intro i
  induction i with
  | zero =>
      intro f
      refine sum_congr rfl fun j hj => ?_
      rw [Nat.add_zero, Nat.mod_eq_of_lt (mem_range.mp hj)]
  | succ i ih =>
      intro f
      have h1 : ∀ j ∈ range m,
          f ((j + (i + 1)) % m) = (fun x => f ((x + 1) % m)) ((j + i) % m) := by
        intro j _
        simp only
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [sum_congr rfl h1, ih (fun x => f ((x + 1) % m))]
      exact sum_range_rotate_one f hm

/-! ## The general-`i` bracket -/

/-- **The general member of the prune family (2)**
([2199e6e9] §2; `Prune.prune_bracket_first` is its `i = 1` member in the
record's 1-based numbering).  The run data is rotated to start at run `i`, so
the chain closes at run `(i − 1) mod m` — the failing run — and the conclusion
carries `2^{r_i}`:

  `D·2^{r_i} < (m − 1)·3^R`,  `D = 2^K − 3^R`.

`K`, `R` and therefore `D` are read off the *unrotated* data, by
`sum_range_rotate`.  The strictness hypothesis is the rotated one, which is
exactly the record's `H(i,j)` structure: `p_j/p_{i−1} < 1` for the
non-wrapping partial products and `p_m·p_j/p_{i−1}` for the wrapping ones.
Converting rotated strictness into the record's *displayed* bracket, using
`p_j < 1` for `j < m` together with the wraparound envelope `p_m < 2`, is a
further weakening step and is not formalised here. -/
theorem prune_bracket_rot (r s : ℕ → ℕ) (t : ℕ → ℤ) (G : ℤ) (m : ℕ) (hm : 0 < m)
    (i : ℕ) (hi : i < m)
    (hstep : ∀ l, l + 1 < m →
      (2 : ℤ) ^ (s ((l + i) % m) + r ((l + 1 + i) % m)) * t ((l + 1 + i) % m)
        = 3 ^ r ((l + i) % m) * t ((l + i) % m) + (2 ^ s ((l + i) % m) - 1))
    (hwrap : (2 : ℤ) ^ (s ((m - 1 + i) % m) + r i) * t i
      = 3 ^ r ((m - 1 + i) % m) * t ((m - 1 + i) % m) - G)
    (hG : 1 ≤ G)
    (hstrict : ∀ l, l + 1 < m →
      (2 : ℤ) ^ (∑ k ∈ range (l + 1), (r ((k + i) % m) + s ((k + i) % m)))
        < 3 ^ (∑ k ∈ range (l + 1), r ((k + i) % m)))
    (hti : 1 ≤ t i)
    (hD : (0 : ℤ) ≤ 2 ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j)) :
    ((2 : ℤ) ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j)) * 2 ^ r i
      < ((m : ℤ) - 1) * 3 ^ (∑ j ∈ range m, r j) := by
  have hi0 : (0 + i) % m = i := by rw [Nat.zero_add, Nat.mod_eq_of_lt hi]
  have him : (m + i) % m = i := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hsum1 : (∑ j ∈ range m, (r ((j + i) % m) + s ((j + i) % m)))
      = ∑ j ∈ range m, (r j + s j) := sum_range_rotate hm i (fun x => r x + s x)
  have hsum2 : (∑ j ∈ range m, r ((j + i) % m)) = ∑ j ∈ range m, r j :=
    sum_range_rotate hm i r
  have hmain := Prune.prune_bracket_first
    (fun l => r ((l + i) % m)) (fun l => s ((l + i) % m))
    (fun l => t ((l + i) % m)) G m hm
    (fun l hl => hstep l hl)
    (by simp only [hi0, him]; exact hwrap)
    (by simp only [hi0, him])
    hG
    (fun l hl => hstrict l hl)
    (by simp only [hi0]; exact hti)
    (by rw [hsum1, hsum2]; exact hD)
  rw [hsum1, hsum2, hi0] at hmain
  exact hmain

/-! ## Worked examples

The knife's failure hypothesis `n < U^K n` has no small witness — the
repository's scans found none — so, as with `BRForward.leastLift_le_BR`, the
examples pin the *components* and the constants instead.

`w = 1^2 0^2 = 1100` is the worked word of `FirstReturn` (`C_w = 5`, `x_w = 3`,
`U^4 3 = 2`); `w = (10)^2 = 1010` is the trivial cycle `1 → 2 → 1`. -/

example : block 2 2 = [true, true, false, false] := by decide

example : cocycle (block 2 2) = 5 := by decide

example : runWord (fun _ => 1) (fun _ => 1) 2 = [true, false, true, false] := by
  decide

example : InCylinder (runWord (fun _ => 1) (fun _ => 1) 2) 1 := by decide

-- `block_exit` on `1100` at `x = 3`, cofactor `t = (3+1)/2^2 = 1`:
-- `2^2 · U^4 3 = 4 · 2 = 8 = 3^2 · 1 − 1`.
example : shortcutStep^[2 + 2] 3 = 2 := by decide

example : (2 : ℤ) ^ 2 * (2 : ℤ) = 3 ^ 2 * 1 - 1 := by decide

/-- The trivial cycle `n = 1` (word `1010`, `m = 2`, `r = s = 1`): both
cofactors are `1`. -/
example : cofactor (fun _ => 1) (fun _ => 1) 2 1 0 = 1 := by
  simp [cofactor, runState, runLen]

example : cofactor (fun _ => 1) (fun _ => 1) 2 1 1 = 1 := by
  simp [cofactor, runState, runLen, shortcutStep]

/-- The word closes: the endpoint shift is `h = U^4 1 − 1 = 0`. -/
example : shortcutStep^[(runWord (fun _ => 1) (fun _ => 1) 2).length] 1 = 1 := by
  decide

/-- Hence `wrap_eq`'s constant on the trivial cycle is
`G = 3^{r_1}·t_1 − 2^{s_1+r_0}·t_0 = 3 − 4 = −1 = 1 + (h−1)·2^{s_1}` with
`h = 0` — strictly below the knife's `G ≥ 1`, as it must be for a cycle that
closes rather than fails.  (`Prune.lean`'s own trivial-cycle example records
the same `G = −1`.) -/
example : (3 : ℤ) ^ 1 * 1 - 2 ^ (1 + 1) * 1 = 1 + ((0 : ℤ) - 1) * 2 ^ 1 := by
  decide

/-- Rotation invariance, pinned: `r = (3, 1, 4)` summed from any starting
point is `8`. -/
example :
    (∑ j ∈ range 3, (fun x => if x = 0 then 3 else if x = 1 then 1 else 4)
      ((j + 2) % 3)) = 8 := by
  decide

end RunBridge

end Collatz
