import Collatz.TerminalRootShell

namespace Collatz.TerminalRoot
open scoped BigOperators

/-- The entries store positive exponents as `a + 1`. Every node is odd and
    every edge is the exact accelerated ordinary Collatz edge. -/
inductive OddPath (r : ℕ) : List ℕ → ℕ → Prop
  | nil (hr : Odd r) : OddPath r [] r
  | cons {w : List ℕ} {v u : ℕ} (a : ℕ) (hv : OddPath r w v)
      (hu : Odd u) (he : 3 * u + 1 = 2 ^ (a + 1) * v) : OddPath r (a :: w) u

/-- Ordinary starts, allowing the initial run of halvings before the odd path. -/
def DepthAtMost (r D n : ℕ) : Prop :=
  ∃ u e w, n = 2 ^ e * u ∧ OddPath r w u ∧ w.length ≤ D

theorem path_odd {r u : ℕ} {w : List ℕ} (h : OddPath r w u) : Odd u := by
  cases h with
  | nil hr => exact hr
  | cons _ _ hu _ => exact hu

theorem path_positive {r u : ℕ} {w : List ℕ} (h : OddPath r w u) : 0 < u := by
  obtain ⟨a, ha⟩ := path_odd h
  omega

theorem path_unique {r u v : ℕ} {w : List ℕ}
    (hu : OddPath r w u) (hv : OddPath r w v) : u = v := by
  induction hu generalizing v with
  | nil hr => cases hv; rfl
  | cons a h hu he ih =>
      cases hv with
      | cons _ hv _ hvEq =>
          have := ih hv
          subst_vars
          omega

theorem iterate_dyadic (e u : ℕ) : (step^[e]) (2 ^ e * u) = u := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Function.iterate_succ_apply]
      have he : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by rw [pow_succ]; ring
      rw [he, step_two_mul, ih]

/-- The word records exactly one odd step and its positive halving run per
    entry, in the actual ordinary orbit. -/
theorem path_iterate {r u : ℕ} {w : List ℕ} (h : OddPath r w u) :
    (step^[w.sum + 2 * w.length]) u = r := by
  induction h with
  | nil hr => rfl
  | @cons w v u a h hu he ih =>
      have htime : (a :: w).sum + 2 * (a :: w).length =
          (w.sum + 2 * w.length) + ((a + 1) + 1) := by
        simp only [List.sum_cons, List.length_cons]
        omega
      rw [htime, Function.iterate_add_apply, Function.iterate_succ_apply,
        step, ite_eq_right (odd_not_even hu), he, iterate_dyadic, ih]

theorem path_basin {r u : ℕ} {w : List ℕ} (h : OddPath r w u) : Basin r u :=
  ⟨w.sum + 2 * w.length, path_iterate h⟩

theorem depth_basin {r D n : ℕ} (h : DepthAtMost r D n) : Basin r n := by
  obtain ⟨u, e, w, rfl, hp, _⟩ := h
  exact basin_trans ⟨e, iterate_dyadic e u⟩ (path_basin hp)

theorem depth_zero_iff {r n : ℕ} :
    DepthAtMost r 0 n ↔ Odd r ∧ ∃ e, n = 2 ^ e * r := by
  constructor
  · rintro ⟨u, e, w, hn, hp, hl⟩
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    cases hp with
    | nil hr => exact ⟨hr, e, hn⟩
  · rintro ⟨hr, e, hn⟩
    exact ⟨r, e, [], hn, OddPath.nil hr, by simp⟩

/-- At most one dyadic multiple of a fixed positive odd ancestor lies in a shell. -/
theorem dyadic_shell_unique {u e f j : ℕ}
    (he : 2 ^ e * u ∈ shell j) (hf : 2 ^ f * u ∈ shell j) : e = f := by
  obtain ⟨he0, he1⟩ := Finset.mem_Ico.mp he
  obtain ⟨hf0, hf1⟩ := Finset.mem_Ico.mp hf
  have ht : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
  have hnot : ∀ a b : ℕ, 2 ^ a * u < 2 ^ (j + 1) → 2 ^ j ≤ 2 ^ b * u → ¬ b < a := by
    intro a b ha hb hba
    have hp : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hba
    have hm := Nat.mul_le_mul_right u hp
    rw [pow_succ] at hm
    nlinarith
  have := hnot e f he1 hf0
  have := hnot f e hf1 he0
  omega

/-- Actual ordinary shell witnesses with equal terminal root and exponent word
    give the same starting integer. -/
theorem shell_witness_injective {r n m j u v e f : ℕ} {w : List ℕ}
    (hn : n ∈ shell j) (hm : m ∈ shell j)
    (hnu : n = 2 ^ e * u) (hmv : m = 2 ^ f * v)
    (hu : OddPath r w u) (hv : OddPath r w v) : n = m := by
  have huv := path_unique hu hv
  subst v
  have hef : e = f := dyadic_shell_unique (hnu ▸ hn) (hmv ▸ hm)
  rw [hnu, hmv, hef]

/-- The geometric weight of the positive exponent word. -/
noncomputable def wordWeight (w : List ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (w.sum + w.length)

theorem wordWeight_nil : wordWeight [] = 1 := by simp [wordWeight]

theorem wordWeight_cons (a : ℕ) (w : List ℕ) :
    wordWeight (a :: w) = (2 : ℝ)⁻¹ ^ (a + 1) * wordWeight w := by
  simp only [wordWeight, List.sum_cons, List.length_cons]
  rw [← pow_add]
  congr 1
  omega

theorem path_height {r u : ℕ} {w : List ℕ} (h : OddPath r w u) :
    (r : ℝ) ≤ 6 ^ w.length * u * wordWeight w := by
  induction h with
  | nil hr => simp [wordWeight]
  | @cons w v u a h hu he ih =>
      have hu0 : (1 : ℝ) ≤ u := by obtain ⟨b, hb⟩ := hu; exact_mod_cast (show 1 ≤ u by omega)
      have he' : (3 : ℝ) * u + 1 = 2 ^ (a + 1) * v := by exact_mod_cast he
      have hp : (0 : ℝ) < 2 ^ (a + 1) := by positivity
      have hw : 0 ≤ wordWeight w := by unfold wordWeight; positivity
      have hv : (v : ℝ) ≤ 6 * u * (2 : ℝ)⁻¹ ^ (a + 1) := by
        rw [inv_pow, ← div_eq_mul_inv]
        apply (le_div_iff₀ hp).mpr
        nlinarith
      have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ (6 : ℝ) ^ w.length by positivity)
      have hm' := mul_le_mul_of_nonneg_right hm hw
      apply ih.trans
      calc
        _ ≤ 6 ^ w.length * (6 * u * (2 : ℝ)⁻¹ ^ (a + 1)) * wordWeight w := hm'
        _ = _ := by
          simp only [List.length_cons, wordWeight_cons]
          rw [pow_succ (6 : ℝ)]
          ring

theorem root_lower {k : ℕ} (hk : 1 ≤ k) : 4 ^ (k - 1) ≤ root k := by
  have he := root_equation k
  have hp : 4 ^ k = 4 ^ (k - 1) * 4 := by rw [← pow_succ]; congr 1; omega
  have hp0 : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- Every finite ordinary basin witness can be regrouped into the exact odd
    inverse word, with its initial dyadic lift. -/
theorem basin_iff_some_depth {r n : ℕ} (hr : Odd r) :
    Basin r n ↔ ∃ D, DepthAtMost r D n := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing n with
    | zero =>
        have hn : n = r := ht
        subst n
        exact ⟨0, r, 0, [], by simp, OddPath.nil hr, by simp⟩
    | succ t ih =>
        have ht' : (step^[t]) (step n) = r := by simpa [Function.iterate_succ_apply] using ht
        obtain ⟨D, u, e, w, hn, hp, hw⟩ := ih ht'
        by_cases he : Even n
        · have hn2 : n = 2 * (n / 2) := by obtain ⟨b, hb⟩ := he; omega
          have hn' : n = 2 ^ (e + 1) * u := by
            have hs : n / 2 = 2 ^ e * u := by simpa [step, he] using hn
            rw [hn2, hs, pow_succ]
            ring
          exact ⟨D, u, e + 1, w, hn', hp, hw⟩
        · have ho : Odd n := Nat.not_even_iff_odd.mp he
          have heq : 3 * n + 1 = 2 ^ e * u := by simpa [step, he] using hn
          have he0 : 1 ≤ e := by
            by_contra hc
            have hez : e = 0 := by omega
            rw [hez] at heq
            obtain ⟨b, hb⟩ := ho
            obtain ⟨c, hc⟩ := path_odd hp
            norm_num at heq
            omega
          have heq' : 3 * n + 1 = 2 ^ ((e - 1) + 1) * u := by
            have hx : e - 1 + 1 = e := by omega
            simpa only [hx] using heq
          exact ⟨D + 1, n, 0, (e - 1) :: w, by simp,
            OddPath.cons (e - 1) hp ho heq', by simpa using Nat.succ_le_succ hw⟩
  · rintro ⟨D, hD⟩
    exact depth_basin hD

theorem root_witness_first {k n t : ℕ} (hk : 2 ≤ k)
    (ht : (step^[t]) n = root k) : ∀ s < t, (step^[s]) n ≠ root k := by
  intro s hs hroot
  have hle : s ≤ t := by omega
  have hp : IsPowerOfTwo ((step^[t]) n) := by
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hroot]
    exact root_tail_power hk (by omega)
  exact root_not_power hk (ht ▸ hp)

/-- In terminal-root paths the recorded endpoint is automatically the first
    visit, so the number of entries is the source's first-entrance odd depth. -/
theorem path_first_hit {k u : ℕ} {w : List ℕ} (hk : 2 ≤ k)
    (h : OddPath (root k) w u) :
    (step^[w.sum + 2 * w.length]) u = root k ∧
      ∀ s < w.sum + 2 * w.length, (step^[s]) u ≠ root k :=
  ⟨path_iterate h, root_witness_first hk (path_iterate h)⟩

theorem depth_one_control : DepthAtMost (root 2) 1 6 := by
  refine ⟨3, 1, [0], by norm_num, ?_, by simp⟩
  apply OddPath.cons 0 (OddPath.nil (root_odd (by omega : 1 ≤ 2)))
  · norm_num
  · norm_num [root]

theorem depth_zero_excludes_three : ¬ DepthAtMost (root 2) 0 3 := by
  rw [depth_zero_iff]
  rintro ⟨_, e, he⟩
  rw [root_two] at he
  have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  nlinarith

end Collatz.TerminalRoot
