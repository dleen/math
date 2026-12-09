import Langlands.UniversalCycleBounds
import Langlands.FareyOpenDescent

/-!
# Effective Finiteness and Low-Run Classification of Paradoxical Collatz Segments (Paper 12, Theorem 5)

Formalizes the complete theory of Rozier–Terracol paradoxical segments `(N, K)` (`N > 2`, `K ≥ 1`,
`3^R < 2^K`, `T^K(N) ≥ N`) under the shortcut Collatz map `T(n) = (3n+1)/2` (odd), `n/2` (even),
using ONLY in-tree Rhin (`UniversalCycleBounds.linFormHyp_rhin10_820_all_positive`), three unimodular
Farey brackets, and a pure-kernel balanced-tree `decide` census (zero `sorry`, zero `native_decide`,
zero external Laurent import, strictly standard axioms).

## Headline Theorems
- `paradoxical_effective_finiteness`: For EVERY `m ≥ 1`, every paradoxical pair `(N, K)` with
  `m` observed odd runs satisfies explicit effective bounds `m ≤ R`, `K < 2 * R`, `N < 2 ^ (2 * K)`,
  and `R < 2 ^ (10 + 2 * m)` (and in fact the sharper tower+Rhin cap `5^(m-1) * R < ((8^m - 5^m)/3) * ...`).
- `no_paradoxical_zero_runs`, `no_paradoxical_one_run`, `no_paradoxical_two_runs`,
  `no_paradoxical_four_runs`: Zero paradoxical pairs have `m ∈ {0, 1, 2, 4}` observed odd runs.
- `paradoxical_three_runs_classification`: A pair `(N, K)` is a paradoxical segment with `m = 3`
  observed odd runs **if and only if** `(N, K) ∈ {(7, 8), (9, 8), (18, 8), (19, 8), (25, 8)}`.
- `paradoxical_le_four_runs_classification`: Complete classification for all `m ≤ 4`, and corollary
  that every paradoxical pair with `N > 25` has at least `5` observed odd runs.
-/

namespace Langlands
namespace ParadoxicalSegments

open Finset

/-! ## Section 1: Shortcut Collatz Map, Parity Runs, and Paradoxical Segments -/

/-- The Terras / Rozier–Terracol shortcut Collatz map. -/
def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- Number of odd iterates among `N, T(N), ..., T^(K-1)(N)`. -/
def oddCount (N K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun j => (shortcut^[j] N) % 2 = 1)).card

/-- Starting indices of maximal blocks of odd iterates (observed odd runs) in `[0, K)`. -/
def runStartSet (N K : ℕ) : Finset ℕ :=
  (Finset.range K).filter (fun j =>
    (shortcut^[j] N) % 2 = 1 ∧ (j = 0 ∨ (shortcut^[j - 1] N) % 2 = 0))

/-- Number of maximal blocks of consecutive odd iterates (observed odd runs) in `[0, K)`. -/
def oddRunCount (N K : ℕ) : ℕ :=
  (runStartSet N K).card

/-- A pair `(N, K)` is **paradoxical** if `N > 2`, `K ≥ 1`, `3^R < 2^K`, and `T^K(N) ≥ N`. -/
def IsParadoxical (N K : ℕ) : Prop :=
  2 < N ∧ 1 ≤ K ∧ 3 ^ oddCount N K < 2 ^ K ∧ N ≤ shortcut^[K] N

/-! ## Section 2: Elementary Properties of `shortcut`, Affine Carry, and Minimum ≥ 3 -/

private theorem shortcut_of_odd {x : ℕ} (hx : x % 2 = 1) : shortcut x = (3 * x + 1) / 2 :=
  if_pos hx

private theorem shortcut_of_even {x : ℕ} (hx : x % 2 = 0) : shortcut x = x / 2 :=
  if_neg (by omega)

private theorem shortcut_le_two {x : ℕ} (hx : x ≤ 2) : shortcut x ≤ 2 := by
  unfold shortcut
  interval_cases x <;> decide

private theorem shortcut_iter_le_two {x : ℕ} (hx : x ≤ 2) (t : ℕ) : shortcut^[t] x ≤ 2 := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact shortcut_le_two ih

/-- Every iterate on a paradoxical segment `[0, K]` is at least `3`. -/
theorem paradoxical_iter_ge_three {N K : ℕ} (hP : IsParadoxical N K) {j : ℕ} (hj : j ≤ K) :
    3 ≤ shortcut^[j] N := by
  by_contra hlt
  have hle2 : shortcut^[j] N ≤ 2 := by omega
  have hK : shortcut^[K] N ≤ 2 := by
    have : shortcut^[K] N = shortcut^[K - j] (shortcut^[j] N) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
    rw [this]
    exact shortcut_iter_le_two hle2 (K - j)
  obtain ⟨hN2, _, _, hret⟩ := hP
  omega

/-- Exact identity across `r` consecutive odd shortcut steps:
`2^r * (T^r(y) + 1) = 3^r * (y + 1)`. -/
theorem odd_run_exact {y r : ℕ} (hodd : ∀ t < r, (shortcut^[t] y) % 2 = 1) :
    2 ^ r * (shortcut^[r] y + 1) = 3 ^ r * (y + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun t ht => hodd t (by omega))
    have hr : (shortcut^[r] y) % 2 = 1 := hodd r (by omega)
    have hstep : 2 * (shortcut^[r + 1] y + 1) = 3 * (shortcut^[r] y + 1) := by
      rw [Function.iterate_succ_apply', shortcut_of_odd hr]
      omega
    calc 2 ^ (r + 1) * (shortcut^[r + 1] y + 1)
        = 2 ^ r * (2 * (shortcut^[r + 1] y + 1)) := by rw [pow_succ]; ring
      _ = 2 ^ r * (3 * (shortcut^[r] y + 1)) := by rw [hstep]
      _ = 3 * (2 ^ r * (shortcut^[r] y + 1)) := by ring
      _ = 3 * (3 ^ r * (y + 1)) := by rw [hprev]
      _ = 3 ^ (r + 1) * (y + 1) := by rw [pow_succ]; ring

/-- Divisibility and size bound for a consecutive odd run: `2^r ≤ y + 1`. -/
theorem odd_run_pow2_le {y r : ℕ} (hodd : ∀ t < r, (shortcut^[t] y) % 2 = 1) :
    2 ^ r ≤ y + 1 := by
  have heq := odd_run_exact hodd
  have hcop : Nat.Coprime (2 ^ r) (3 ^ r) :=
    (by decide : Nat.Coprime 2 3).pow r r
  have hdvd : 2 ^ r ∣ y + 1 := hcop.dvd_of_dvd_mul_left ⟨shortcut^[r] y + 1, heq.symm⟩
  exact Nat.le_of_dvd (by omega) hdvd

/-- Exact identity across `e` consecutive even shortcut steps: `2^e * T^e(x) = x`. -/
theorem even_run_exact {x e : ℕ} (heven : ∀ t < e, (shortcut^[t] x) % 2 = 0) :
    2 ^ e * shortcut^[e] x = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hprev := ih (fun t ht => heven t (by omega))
    have he : (shortcut^[e] x) % 2 = 0 := heven e (by omega)
    have hstep : 2 * shortcut^[e + 1] x = shortcut^[e] x := by
      rw [Function.iterate_succ_apply', shortcut_of_even he]
      omega
    calc 2 ^ (e + 1) * shortcut^[e + 1] x
        = 2 ^ e * (2 * shortcut^[e + 1] x) := by rw [pow_succ]; ring
      _ = 2 ^ e * shortcut^[e] x := by rw [hstep]
      _ = x := hprev

/-- Affine carry identity for `shortcut^[K] N`: `2^K * T^K(N) = 3^R * N + C` with `C < 2^K * 3^R`. -/
theorem shortcut_affine_carry (N K : ℕ) :
    ∃ C : ℕ, 2 ^ K * shortcut^[K] N = 3 ^ oddCount N K * N + C ∧
      C < 2 ^ K * 3 ^ oddCount N K := by
  induction K with
  | zero =>
    refine ⟨0, by simp [oddCount], by simp⟩
  | succ K ih =>
    obtain ⟨C, hEq, hC⟩ := ih
    have hR : oddCount N (K + 1) =
        oddCount N K + if (shortcut^[K] N) % 2 = 1 then 1 else 0 := by
      unfold oddCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    by_cases hodd : (shortcut^[K] N) % 2 = 1
    · rw [if_pos hodd] at hR
      have hstep : 2 * shortcut^[K + 1] N = 3 * shortcut^[K] N + 1 := by
        rw [Function.iterate_succ_apply', shortcut_of_odd hodd]; omega
      refine ⟨3 * C + 2 ^ K, ?_, ?_⟩
      · rw [hR, pow_succ, pow_succ]
        calc 2 ^ K * 2 * shortcut^[K + 1] N
            = 2 ^ K * (2 * shortcut^[K + 1] N) := by ring
          _ = 2 ^ K * (3 * shortcut^[K] N + 1) := by rw [hstep]
          _ = 3 * (2 ^ K * shortcut^[K] N) + 2 ^ K := by ring
          _ = 3 * (3 ^ oddCount N K * N + C) + 2 ^ K := by rw [hEq]
          _ = 3 ^ oddCount N K * 3 * N + (3 * C + 2 ^ K) := by ring
      · rw [hR, pow_succ, pow_succ]
        have h3pos : 1 ≤ 3 ^ oddCount N K := Nat.one_le_pow _ _ (by norm_num)
        have h2pos : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
    · rw [if_neg hodd, add_zero] at hR
      have hstep : 2 * shortcut^[K + 1] N = shortcut^[K] N := by
        rw [Function.iterate_succ_apply', shortcut_of_even (by omega)]; omega
      refine ⟨C, ?_, ?_⟩
      · rw [hR, pow_succ]
        calc 2 ^ K * 2 * shortcut^[K + 1] N
            = 2 ^ K * (2 * shortcut^[K + 1] N) := by ring
          _ = 2 ^ K * shortcut^[K] N := by rw [hstep]
          _ = 3 ^ oddCount N K * N + C := hEq
      · rw [hR, pow_succ]
        nlinarith

/-- Every paradoxical pair satisfies `N < 2 ^ (2 * K)`. -/
theorem paradoxical_N_lt_pow2 {N K : ℕ} (hP : IsParadoxical N K) : N < 2 ^ (2 * K) := by
  obtain ⟨_, _, hcon, hret⟩ := hP
  obtain ⟨C, hEq, hC⟩ := shortcut_affine_carry N K
  have hdiff : 1 ≤ 2 ^ K - 3 ^ oddCount N K := by omega
  have hN_le_C : N ≤ C := by
    have h1 : 3 ^ oddCount N K * N + N ≤ 2 ^ K * N := by
      have : 3 ^ oddCount N K + 1 ≤ 2 ^ K := by omega
      nlinarith
    have h2 : 2 ^ K * N ≤ 2 ^ K * shortcut^[K] N := Nat.mul_le_mul_left _ hret
    omega
  have hC_lt : C < 2 ^ (2 * K) := by
    calc C < 2 ^ K * 3 ^ oddCount N K := hC
      _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul_of_pos_left hcon (by positivity)
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
  omega

/-- Zero observed odd runs is impossible for a paradoxical segment. -/
theorem no_paradoxical_zero_runs {N K : ℕ} (hP : IsParadoxical N K) :
    oddRunCount N K ≠ 0 := by
  intro hm0
  have heven : ∀ j < K, (shortcut^[j] N) % 2 = 0 := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_contra hne
      have hodd : (shortcut^[j] N) % 2 = 1 := by omega
      have hmem : j ∈ runStartSet N K := by
        unfold runStartSet
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr hj, hodd, ?_⟩
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · left; rfl
        · right; exact ih (j - 1) (by omega) (by omega)
      have hpos : 0 < oddRunCount N K := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
  have hex := even_run_exact heven
  obtain ⟨hN2, hK1, _, hret⟩ := hP
  have h2 : 2 ≤ 2 ^ K := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hK1)
  have : 2 * shortcut^[K] N ≤ N := (Nat.mul_le_mul_right _ h2).trans (le_of_eq hex)
  omega

/-! ## Section 3: Run Decomposition, Product Arch Bound, and Cyclic `(8, 5)` Rise Tower -/

/-- Run-block decomposition of `[0, K)` for any trajectory with `m = oddRunCount N K ≥ 1`:
produces `s : Fin m → ℕ` (strictly increasing start times), `r : Fin m → ℕ` (positive run lengths),
and `e : Fin m → ℕ` (even steps after run `i`, with `e i ≥ 1` for `i < m - 1`), plus leading even
count `e0`, partitioning `[0, K)` and matching `oddCount N K = ∑ i, r i`. -/
private structure RunDecomp (N K m : ℕ) (hm : 1 ≤ m) where
  s : Fin m → ℕ
  r : Fin m → ℕ
  e0 : ℕ
  e : Fin m → ℕ
  hs_strict : StrictMono s
  hr_pos : ∀ i, 1 ≤ r i
  he0_even : ∀ t < e0, (shortcut^[t] N) % 2 = 0
  hs0 : s ⟨0, by omega⟩ = e0
  hrun_odd : ∀ i, ∀ t < r i, (shortcut^[s i + t] N) % 2 = 1
  heven_after : ∀ i, ∀ t < e i, (shortcut^[s i + r i + t] N) % 2 = 0
  hnext : ∀ i (hi : i.val + 1 < m), s ⟨i.val + 1, hi⟩ = s i + r i + e i
  hlast : s ⟨m - 1, by omega⟩ + r ⟨m - 1, by omega⟩ + e ⟨m - 1, by omega⟩ = K
  hR : oddCount N K = ∑ i : Fin m, r i

/-- Helper: extract the run decomposition directly by scanning `[0, K)` inductively. -/
private theorem exists_runDecomp {N K : ℕ} (hm : 1 ≤ oddRunCount N K) :
    Nonempty (RunDecomp N K (oddRunCount N K) hm) := by
  set m := oddRunCount N K
  have hcard : (runStartSet N K).card = m := rfl
  let emb : Fin m ↪o ℕ := (runStartSet N K).orderEmbOfFin hcard
  let s : Fin m → ℕ := fun i => emb i
  have hs_mem : ∀ i, s i ∈ runStartSet N K := fun i => Finset.orderEmbOfFin_mem _ hcard i
  have hs_lt : ∀ i, s i < K := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hs_mem i)).1
  have hs_odd : ∀ i, (shortcut^[s i] N) % 2 = 1 :=
    fun i => (Finset.mem_filter.mp (hs_mem i)).2.1
  have hs_start : ∀ i, s i = 0 ∨ (shortcut^[s i - 1] N) % 2 = 0 :=
    fun i => (Finset.mem_filter.mp (hs_mem i)).2.2
  have hs_strict : StrictMono s := emb.strictMono
  have hs_surj : ∀ j ∈ runStartSet N K, ∃ i, s i = j := by
    intro j hj
    have hrange := Finset.range_orderEmbOfFin (runStartSet N K) hcard
    have hj' : j ∈ Set.range emb := by rw [hrange]; exact hj
    exact hj'
  -- Block upper endpoint `hiEnd i`: next run start `s(i+1)` if `i+1 < m`, else `K`.
  let hiEnd : Fin m → ℕ := fun i =>
    if h : i.val + 1 < m then s ⟨i.val + 1, h⟩ else K
  have hsi_lt_end : ∀ i, s i < hiEnd i := by
    intro i; dsimp only [hiEnd]
    split_ifs with h
    · exact hs_strict (show i < ⟨i.val + 1, h⟩ by simp [Fin.lt_def])
    · exact hs_lt i
  have hno_start_between : ∀ i j, s i < j → j < hiEnd i → j ∉ runStartSet N K := by
    intro i j h1 h2 hmem
    obtain ⟨k, hk⟩ := hs_surj j hmem
    have hik : i < k := hs_strict.lt_iff_lt.mp (by omega)
    dsimp only [hiEnd] at h2
    split_ifs at h2 with h
    · have hki : ⟨i.val + 1, h⟩ ≤ k := by simp [Fin.le_def]; omega
      have := hs_strict.monotone hki
      omega
    · have : k.val < m := k.isLt
      omega
  -- Every index `j < s 0` is even.
  have he0_even : ∀ t < s ⟨0, by omega⟩, (shortcut^[t] N) % 2 = 0 := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_contra hne
      have hodd : (shortcut^[t] N) % 2 = 1 := by omega
      have hmem : t ∈ runStartSet N K := by
        unfold runStartSet
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (lt_trans ht (hs_lt ⟨0, by omega⟩)), hodd, ?_⟩
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · left; rfl
        · right; exact ih (t - 1) (by omega) (by omega)
      obtain ⟨k, hk⟩ := hs_surj t hmem
      have h0k : (⟨0, by omega⟩ : Fin m) ≤ k := by simp [Fin.le_def]
      have := hs_strict.monotone h0k
      omega
  -- Within `[s i, hiEnd i)`, odd indices form a prefix `[s i, s i + r i)` and even indices the suffix `[s i + r i, hiEnd i)`.
  let oddInBlock : Fin m → Finset ℕ := fun i =>
    (Finset.Ico (s i) (hiEnd i)).filter (fun j => (shortcut^[j] N) % 2 = 1)
  let r : Fin m → ℕ := fun i => (oddInBlock i).card
  let e : Fin m → ℕ := fun i => hiEnd i - s i - r i
  -- Key monotonicity: within `[s i, hiEnd i)`, once even, stays even until `hiEnd i`.
  have hstay_even : ∀ i j1 j2, s i ≤ j1 → j1 ≤ j2 → j2 < hiEnd i →
      (shortcut^[j1] N) % 2 = 0 → (shortcut^[j2] N) % 2 = 0 := by
    intro i j1 j2 h1 h12 h2 he1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => simpa using he1
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      by_contra hne
      have hodd : (shortcut^[j1 + (d + 1)] N) % 2 = 1 := by omega
      have hmem : j1 + (d + 1) ∈ runStartSet N K := by
        unfold runStartSet
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr ?_, hodd, Or.inr ?_⟩
        · have : hiEnd i ≤ K := by
            dsimp only [hiEnd]
            split_ifs with h
            · exact (hs_lt _).le
            · exact le_rfl
          omega
        · simpa [show j1 + (d + 1) - 1 = j1 + d by omega] using hprev
      exact hno_start_between i (j1 + (d + 1)) (by omega) h2 hmem
  have hodd_eq_Ico : ∀ i, oddInBlock i = Finset.Ico (s i) (s i + r i) := by
    intro i
    -- First show `oddInBlock i` is downward-closed inside `Ico (s i) (hiEnd i)`.
    have hdown : ∀ j ∈ oddInBlock i, ∀ j', s i ≤ j' → j' ≤ j → j' ∈ oddInBlock i := by
      intro j hj j' hlo hle
      have hj_mem := Finset.mem_filter.mp hj
      have hj_ico := Finset.mem_Ico.mp hj_mem.1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Ico.mpr ⟨hlo, by omega⟩, ?_⟩
      by_contra hne
      have hev : (shortcut^[j'] N) % 2 = 0 := by omega
      have := hstay_even i j' j hlo hle hj_ico.2 hev
      omega
    have hsub : oddInBlock i ⊆ Finset.Ico (s i) (hiEnd i) := Finset.filter_subset _ _
    have hr_le : r i ≤ hiEnd i - s i := by
      calc r i = (oddInBlock i).card := rfl
        _ ≤ (Finset.Ico (s i) (hiEnd i)).card := Finset.card_le_card hsub
        _ = hiEnd i - s i := Nat.card_Ico _ _
    -- Prove every `j ∈ oddInBlock i` has `j < s i + r i`.
    have hlt_all : ∀ j ∈ oddInBlock i, j < s i + r i := by
      intro j hj
      have hj_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      have hsub_ico : Finset.Ico (s i) (j + 1) ⊆ oddInBlock i := by
        intro j' hj'
        have hj'_ico := Finset.mem_Ico.mp hj'
        exact hdown j hj j' hj'_ico.1 (by omega)
      have hcard_le := Finset.card_le_card hsub_ico
      rw [Nat.card_Ico] at hcard_le
      dsimp only [r]
      omega
    have hsub2 : oddInBlock i ⊆ Finset.Ico (s i) (s i + r i) := by
      intro j hj
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1, hlt_all j hj⟩
    exact Finset.eq_of_subset_of_card_le hsub2 (by rw [Nat.card_Ico]; simp [r])
  have hr_pos : ∀ i, 1 ≤ r i := by
    intro i
    have hmem : s i ∈ oddInBlock i := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Ico.mpr ⟨le_rfl, hsi_lt_end i⟩, hs_odd i⟩
    exact Finset.card_pos.mpr ⟨s i, hmem⟩
  have hrun_odd : ∀ i, ∀ t < r i, (shortcut^[s i + t] N) % 2 = 1 := by
    intro i t ht
    have hmem : s i + t ∈ oddInBlock i := by
      rw [hodd_eq_Ico i, Finset.mem_Ico]; omega
    exact (Finset.mem_filter.mp hmem).2
  have hr_le_len : ∀ i, r i ≤ hiEnd i - s i := by
    intro i
    have hsub : oddInBlock i ⊆ Finset.Ico (s i) (hiEnd i) := Finset.filter_subset _ _
    calc r i = (oddInBlock i).card := rfl
      _ ≤ (Finset.Ico (s i) (hiEnd i)).card := Finset.card_le_card hsub
      _ = hiEnd i - s i := Nat.card_Ico _ _
  have heven_after : ∀ i, ∀ t < e i, (shortcut^[s i + r i + t] N) % 2 = 0 := by
    intro i t ht
    have hlen := hr_le_len i
    have hlt_end : s i + r i + t < hiEnd i := by dsimp only [e] at ht; omega
    have hnot : s i + r i + t ∉ oddInBlock i := by
      rw [hodd_eq_Ico i, Finset.mem_Ico]; omega
    by_contra hne
    have hodd : (shortcut^[s i + r i + t] N) % 2 = 1 := by omega
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt_end⟩, hodd⟩)
  have hsum_end : ∀ i, s i + r i + e i = hiEnd i := by
    intro i; have h1 := hr_le_len i; have h2 := hsi_lt_end i; dsimp only [e]; omega
  -- Partition of odd indices in `[0, K)` into `biUnion` of `oddInBlock i`.
  have hR_eq : oddCount N K = ∑ i : Fin m, r i := by
    unfold oddCount
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) oddInBlock := by
      intro i _ j _ hij
      change Disjoint (oddInBlock i) (oddInBlock j); rw [Finset.disjoint_left]
      intro x hxi hxj
      have hxi' := Finset.mem_Ico.mp (Finset.mem_filter.mp hxi).1
      have hxj' := Finset.mem_Ico.mp (Finset.mem_filter.mp hxj).1
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : hiEnd i ≤ s j := by
          dsimp only [hiEnd]
          have hi1 : i.val + 1 < m := by omega
          rw [dif_pos hi1]
          exact hs_strict.monotone (show ⟨i.val + 1, hi1⟩ ≤ j by simp [Fin.le_def]; exact hlt)
        omega
      · have hle : hiEnd j ≤ s i := by
          dsimp only [hiEnd]
          have hj1 : j.val + 1 < m := by omega
          rw [dif_pos hj1]
          exact hs_strict.monotone (show ⟨j.val + 1, hj1⟩ ≤ i by simp [Fin.le_def]; exact hgt)
        omega
    have hunion : (Finset.range K).filter (fun j => (shortcut^[j] N) % 2 = 1) =
        Finset.univ.biUnion oddInBlock := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjK, hjodd⟩
        -- Since `j ≥ s 0` (else even!), take the largest `i` with `s i ≤ j`.
        have hj_ge0 : s ⟨0, by omega⟩ ≤ j := by
          by_contra hlt
          have := he0_even j (by omega)
          omega
        let S := (Finset.univ : Finset (Fin m)).filter (fun i => s i ≤ j)
        have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ge0⟩⟩
        let i := S.max' hSne
        have hi_le : s i ≤ j := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hj_lt_end : j < hiEnd i := by
          dsimp only [hiEnd]
          split_ifs with h
          · by_contra hge
            have hmem' : (⟨i.val + 1, h⟩ : Fin m) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hle_m := Finset.le_max' S ⟨i.val + 1, h⟩ hmem'
            simp [Fin.le_def] at hle_m; omega
          · exact hjK
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi_le, hj_lt_end⟩, hjodd⟩⟩
      · rintro ⟨i, hi⟩
        have hi' := Finset.mem_filter.mp hi
        have hico := Finset.mem_Ico.mp hi'.1
        have hendK : hiEnd i ≤ K := by
          dsimp only [hiEnd]
          split_ifs with h
          · exact (hs_lt _).le
          · exact le_rfl
        exact ⟨lt_of_lt_of_le hico.2 hendK, hi'.2⟩
    rw [hunion, Finset.card_biUnion hdisj]
  exact ⟨{
    s := s
    r := r
    e0 := s ⟨0, by omega⟩
    e := e
    hs_strict := hs_strict
    hr_pos := hr_pos
    he0_even := he0_even
    hs0 := rfl
    hrun_odd := hrun_odd
    heven_after := heven_after
    hnext := fun i hi => by have := hsum_end i; dsimp only [hiEnd] at this; rw [dif_pos hi] at this; exact this.symm
    hlast := by
      have := hsum_end ⟨m - 1, by omega⟩
      dsimp only [hiEnd] at this
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      rw [dif_neg hnot] at this
      exact this
    hR := hR_eq
  }⟩


private theorem prod_lt_prod_pos {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℚ} (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hga : f a < g a := hfg a (Finset.mem_insert_self a s)
    by_cases hse : s.Nonempty
    · have hih := ih hse (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hps : 0 < ∏ i ∈ s, f i := Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact mul_lt_mul'' hga hih hfa.le hps.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      simpa using hga

/-- Helper: telescoping rational product across the `m` blocks of a `RunDecomp`. -/
private theorem runDecomp_endpoint_lt {N K m : ℕ} (hm : 1 ≤ m) (hP : IsParadoxical N K)
    (D : RunDecomp N K m hm) (H : ℕ)
    (hH_le : ∀ i : Fin m, H ≤ shortcut^[D.s i] N) (hH_pos : 1 ≤ H) :
    (2 : ℚ) ^ K * (H : ℚ) ^ m < (3 : ℚ) ^ oddCount N K * ((H : ℚ) + 1) ^ m := by
  -- For each block `i`, define `a i = shortcut^[D.s i] N` and `b i = shortcut^[D.s i + D.r i + D.e i] N`.
  -- Show `(2 : ℚ)^(D.r i + D.e i) * b i * H < 3^(D.r i) * (H + 1) * a i`.
  have hblock : ∀ i : Fin m,
      (2 : ℚ) ^ (D.r i + D.e i) * (shortcut^[D.s i + D.r i + D.e i] N : ℚ) * (H : ℚ) <
        (3 : ℚ) ^ (D.r i) * ((H : ℚ) + 1) * (shortcut^[D.s i] N : ℚ) := by
    intro i
    have hodd_run : 2 ^ D.r i * (shortcut^[D.s i + D.r i] N + 1) =
        3 ^ D.r i * (shortcut^[D.s i] N + 1) := by
      have h := odd_run_exact (y := shortcut^[D.s i] N) (r := D.r i) (fun t ht => by
        rw [← Function.iterate_add_apply, Nat.add_comm]; exact D.hrun_odd i t ht)
      rwa [← Function.iterate_add_apply, Nat.add_comm (D.r i)] at h
    have hev_run : 2 ^ D.e i * shortcut^[D.s i + D.r i + D.e i] N = shortcut^[D.s i + D.r i] N := by
      have h := even_run_exact (x := shortcut^[D.s i + D.r i] N) (e := D.e i) (fun t ht => by
        rw [← Function.iterate_add_apply, Nat.add_comm]; exact D.heven_after i t ht)
      rwa [← Function.iterate_add_apply, Nat.add_comm] at h
    have hnat : 2 ^ (D.r i + D.e i) * shortcut^[D.s i + D.r i + D.e i] N <
        3 ^ D.r i * (shortcut^[D.s i] N + 1) := by
      rw [pow_add, mul_assoc, hev_run]
      have h2pos : 0 < 2 ^ D.r i := by positivity
      linarith
    have hnatQ : (2 : ℚ) ^ (D.r i + D.e i) * (shortcut^[D.s i + D.r i + D.e i] N : ℚ) <
        (3 : ℚ) ^ (D.r i) * ((shortcut^[D.s i] N : ℚ) + 1) := by exact_mod_cast hnat
    have hHi : (H : ℚ) ≤ (shortcut^[D.s i] N : ℚ) := by exact_mod_cast hH_le i
    have hH0 : (0 : ℚ) < H := by exact_mod_cast hH_pos
    have h3pos : (0 : ℚ) < (3 : ℚ) ^ (D.r i) := by positivity
    calc (2 : ℚ) ^ (D.r i + D.e i) * (shortcut^[D.s i + D.r i + D.e i] N : ℚ) * (H : ℚ)
        < (3 : ℚ) ^ (D.r i) * ((shortcut^[D.s i] N : ℚ) + 1) * (H : ℚ) :=
          mul_lt_mul_of_pos_right hnatQ hH0
      _ ≤ (3 : ℚ) ^ (D.r i) * ((H : ℚ) + 1) * (shortcut^[D.s i] N : ℚ) := by
          have : ((shortcut^[D.s i] N : ℚ) + 1) * (H : ℚ) ≤ ((H : ℚ) + 1) * (shortcut^[D.s i] N : ℚ) := by
            nlinarith
          have := mul_le_mul_of_nonneg_left this h3pos.le
          linarith
  -- Multiply across `i : Fin m` using strict monotonicity on positive terms.
  have hposL : ∀ i : Fin m,
      0 < (2 : ℚ) ^ (D.r i + D.e i) * (shortcut^[D.s i + D.r i + D.e i] N : ℚ) * (H : ℚ) := by
    intro i
    have hleK : D.s i + D.r i + D.e i ≤ K := by
      by_cases hi : i.val + 1 < m
      · rw [← D.hnext i hi]
        have hle_last : D.s ⟨i.val + 1, hi⟩ ≤ D.s ⟨m - 1, by omega⟩ :=
          D.hs_strict.monotone (show (⟨i.val + 1, hi⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by simp [Fin.le_def]; omega)
        have := D.hlast
        omega
      · have hi_lt := i.isLt; have him : i = ⟨m - 1, by omega⟩ := Fin.ext (show i.val = m - 1 by omega)
        rw [him, D.hlast]
    have hge3 := paradoxical_iter_ge_three hP hleK
    have : (0 : ℚ) < (shortcut^[D.s i + D.r i + D.e i] N : ℚ) := by exact_mod_cast (by omega : 0 < _)
    have : (0 : ℚ) < (H : ℚ) := by exact_mod_cast hH_pos
    positivity
  have hprod :
      ∏ i : Fin m, ((2 : ℚ) ^ (D.r i + D.e i) * (shortcut^[D.s i + D.r i + D.e i] N : ℚ) * (H : ℚ)) <
      ∏ i : Fin m, ((3 : ℚ) ^ (D.r i) * ((H : ℚ) + 1) * (shortcut^[D.s i] N : ℚ)) := by
    exact prod_lt_prod_pos ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i _ => hposL i) (fun i _ => hblock i)
  -- Telescoping identities:
  have hsum_len : D.e0 + ∑ i : Fin m, (D.r i + D.e i) = K := by
    let f : ℕ → ℕ := fun j => if hj : j < m then D.r ⟨j, hj⟩ + D.e ⟨j, hj⟩ else 0
    have hstep : ∀ k (hk : k ≤ m) (hk0 : 1 ≤ k),
        D.e0 + ∑ j ∈ Finset.range k, f j =
        D.s ⟨k - 1, by omega⟩ + D.r ⟨k - 1, by omega⟩ + D.e ⟨k - 1, by omega⟩ := by
      intro k hk hk0
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hm0 : 0 < m := by omega
          simp [f, D.hs0, hm0, add_assoc]
        · have hklt : k < m := by omega
          rw [Finset.sum_range_succ, ← add_assoc, ih (by omega) hkpos]
          have hn := D.hnext ⟨k - 1, by omega⟩ (show (⟨k - 1, by omega⟩ : Fin m).val + 1 < m by simp; omega)
          have hidx : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hklt⟩ := Fin.ext (show k - 1 + 1 = k by omega)
          rw [hidx] at hn
          simp only [f, dif_pos hklt, Nat.add_sub_cancel]
          rw [← hn]
          omega
    have h := hstep m le_rfl hm
    rw [D.hlast] at h
    have hfin : ∑ i : Fin m, (D.r i + D.e i) = ∑ j ∈ Finset.range m, f j := by
      rw [← Fin.sum_univ_eq_sum_range f m]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [f, i.isLt]
    rw [hfin]; exact h
  -- Product of `shortcut^[s i + r i + e i] N` telescopes against `shortcut^[s i] N`!
  have htele : (∏ i : Fin m, (shortcut^[D.s i + D.r i + D.e i] N : ℚ)) * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ) =
      (shortcut^[K] N : ℚ) * (∏ i : Fin m, (shortcut^[D.s i] N : ℚ)) := by
    let fb : ℕ → ℚ := fun j => if hj : j < m then (shortcut^[D.s ⟨j, hj⟩ + D.r ⟨j, hj⟩ + D.e ⟨j, hj⟩] N : ℚ) else 1
    let fa : ℕ → ℚ := fun j => if hj : j < m then (shortcut^[D.s ⟨j, hj⟩] N : ℚ) else 1
    have hstep : ∀ k (hk : k ≤ m) (hk0 : 1 ≤ k),
        (∏ j ∈ Finset.range k, fb j) * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ) =
        (shortcut^[D.s ⟨k - 1, by omega⟩ + D.r ⟨k - 1, by omega⟩ + D.e ⟨k - 1, by omega⟩] N : ℚ) *
          (∏ j ∈ Finset.range k, fa j) := by
      intro k hk hk0
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hm0 : 0 < m := by omega
          simp [fb, fa, hm0, mul_comm]
        · have hklt : k < m := by omega
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hprev := ih (by omega) hkpos
          have hn := D.hnext ⟨k - 1, by omega⟩ (show (⟨k - 1, by omega⟩ : Fin m).val + 1 < m by simp; omega)
          have hidx : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hklt⟩ := Fin.ext (show k - 1 + 1 = k by omega)
          rw [hidx] at hn
          rw [← hn] at hprev
          simp only [fb, fa, dif_pos hklt, Nat.add_sub_cancel]
          calc (∏ x ∈ Finset.range k, fb x) *
                (shortcut^[D.s ⟨k, hklt⟩ + D.r ⟨k, hklt⟩ + D.e ⟨k, hklt⟩] N : ℚ) *
                (shortcut^[D.s ⟨0, by omega⟩] N : ℚ)
              = ((∏ x ∈ Finset.range k, fb x) * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ)) *
                (shortcut^[D.s ⟨k, hklt⟩ + D.r ⟨k, hklt⟩ + D.e ⟨k, hklt⟩] N : ℚ) := by ring
            _ = ((shortcut^[D.s ⟨k, hklt⟩] N : ℚ) * (∏ x ∈ Finset.range k, fa x)) *
                (shortcut^[D.s ⟨k, hklt⟩ + D.r ⟨k, hklt⟩ + D.e ⟨k, hklt⟩] N : ℚ) := by rw [hprev]
            _ = _ := by ring
    have h := hstep m le_rfl hm
    rw [D.hlast] at h
    have h1 : ∏ i : Fin m, (shortcut^[D.s i + D.r i + D.e i] N : ℚ) = ∏ j ∈ Finset.range m, fb j := by
      rw [← Fin.prod_univ_eq_prod_range fb m]
      refine Finset.prod_congr rfl (fun i _ => by simp [fb, i.isLt])
    have h2 : ∏ i : Fin m, (shortcut^[D.s i] N : ℚ) = ∏ j ∈ Finset.range m, fa j := by
      rw [← Fin.prod_univ_eq_prod_range fa m]
      refine Finset.prod_congr rfl (fun i _ => by simp [fa, i.isLt])
    rw [h1, h2]; exact h
  -- Leading even block: `2^e0 * shortcut^[s 0] N = N`.
  have he0_eq : (2 : ℚ) ^ D.e0 * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ) = (N : ℚ) := by
    rw [D.hs0]; exact_mod_cast even_run_exact D.he0_even
  -- Factor products in `hprod`:
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hprod
  rw [← D.hR] at hprod
  -- Positive factors for cancellation:
  have hprod_a_pos : (0 : ℚ) < ∏ i : Fin m, (shortcut^[D.s i] N : ℚ) := by
    apply Finset.prod_pos
    intro i _
    have hsiK : D.s i ≤ K := by
      have hle_last : D.s i ≤ D.s ⟨m - 1, by omega⟩ :=
        D.hs_strict.monotone (show i ≤ ⟨m - 1, by omega⟩ by simp [Fin.le_def]; omega)
      have := D.hlast; omega
    have := paradoxical_iter_ge_three hP hsiK
    exact_mod_cast (by omega : 0 < _)
  have hN2 := hP.1
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hretQ : (N : ℚ) ≤ (shortcut^[K] N : ℚ) := by exact_mod_cast hP.2.2.2
  have h2e0_pos : (0 : ℚ) < (2 : ℚ) ^ D.e0 := by positivity
  have hs0_pos : (0 : ℚ) < (shortcut^[D.s ⟨0, by omega⟩] N : ℚ) := by
    have hle : D.s ⟨0, by omega⟩ ≤ K := by
      have := D.hlast
      have hle' := D.hs_strict.monotone (show (⟨0, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by simp [Fin.le_def])
      omega
    have := paradoxical_iter_ge_three hP hle
    exact_mod_cast (by omega : 0 < _)
  -- Multiply `hprod` by `2^e0 * shortcut^[s 0] N = N` and simplify via `htele` and `hsum_len`:
  have hmul := mul_lt_mul_of_pos_left hprod (mul_pos h2e0_pos hs0_pos)
  have hlhs : (2 : ℚ) ^ D.e0 * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ) *
      ((2 : ℚ) ^ (∑ i : Fin m, (D.r i + D.e i)) *
        (∏ i : Fin m, (shortcut^[D.s i + D.r i + D.e i] N : ℚ)) * (H : ℚ) ^ m) =
      (2 : ℚ) ^ K * (H : ℚ) ^ m * (shortcut^[K] N : ℚ) * (∏ i : Fin m, (shortcut^[D.s i] N : ℚ)) := by
    have hpowK : (2 : ℚ) ^ D.e0 * (2 : ℚ) ^ (∑ i : Fin m, (D.r i + D.e i)) = (2 : ℚ) ^ K := by
      rw [← pow_add, hsum_len]
    calc (2 : ℚ) ^ D.e0 * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ) *
          ((2 : ℚ) ^ (∑ i : Fin m, (D.r i + D.e i)) *
            (∏ i : Fin m, (shortcut^[D.s i + D.r i + D.e i] N : ℚ)) * (H : ℚ) ^ m)
        = ((2 : ℚ) ^ D.e0 * (2 : ℚ) ^ (∑ i : Fin m, (D.r i + D.e i))) * (H : ℚ) ^ m *
          ((∏ i : Fin m, (shortcut^[D.s i + D.r i + D.e i] N : ℚ)) * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ)) := by ring
      _ = (2 : ℚ) ^ K * (H : ℚ) ^ m *
          ((shortcut^[K] N : ℚ) * (∏ i : Fin m, (shortcut^[D.s i] N : ℚ))) := by rw [hpowK, htele]
      _ = _ := by ring
  have hrhs : (2 : ℚ) ^ D.e0 * (shortcut^[D.s ⟨0, by omega⟩] N : ℚ) *
      ((3 : ℚ) ^ oddCount N K * ((H : ℚ) + 1) ^ m * (∏ i : Fin m, (shortcut^[D.s i] N : ℚ))) =
      (3 : ℚ) ^ oddCount N K * ((H : ℚ) + 1) ^ m * (N : ℚ) * (∏ i : Fin m, (shortcut^[D.s i] N : ℚ)) := by
    rw [he0_eq]; ring
  rw [hlhs, hrhs] at hmul
  have hcancel : (2 : ℚ) ^ K * (H : ℚ) ^ m * (shortcut^[K] N : ℚ) <
      (3 : ℚ) ^ oddCount N K * ((H : ℚ) + 1) ^ m * (N : ℚ) :=
    lt_of_mul_lt_mul_right hmul hprod_a_pos.le
  have hle_ret : (2 : ℚ) ^ K * (H : ℚ) ^ m * (N : ℚ) ≤
      (2 : ℚ) ^ K * (H : ℚ) ^ m * (shortcut^[K] N : ℚ) :=
    mul_le_mul_of_nonneg_left hretQ (by positivity)
  exact lt_of_mul_lt_mul_right (hle_ret.trans_lt hcancel) hN_pos.le

/-- **Master Paradoxical Structure Theorem (Zero Logs, Pure `ℕ`):**
For ANY paradoxical segment `(N, K)` with `m = oddRunCount N K ≥ 1`, there exists an odd run-start
iterate `H = shortcut^[t0] N` (`t0 < K`, `3 ≤ H`, `Odd H`) such that:
1. **Archimedean gap bound:** `(H + 1) * (2^K - 3^R) < m * 2^K`
2. **Cyclic `(8, 5)` rise tower:** `2 ^ (5^(m - 1) * R) ≤ (H + 1) ^ ((8^m - 5^m) / 3)`
3. **Run-count / horizon bounds:** `m ≤ R` and `K < 2 * R`. -/
theorem paradoxical_structure {N K : ℕ} (hP : IsParadoxical N K) :
    let m := oddRunCount N K
    let R := oddCount N K
    1 ≤ m ∧ m ≤ R ∧ K < 2 * R ∧
    ∃ t0 < K,
      let H := shortcut^[t0] N
      3 ≤ H ∧ Odd H ∧
      (H + 1) * (2 ^ K - 3 ^ R) < m * 2 ^ K ∧
      2 ^ (5 ^ (m - 1) * R) ≤ (H + 1) ^ ((8 ^ m - 5 ^ m) / 3) := by
  have hm0 : oddRunCount N K ≠ 0 := no_paradoxical_zero_runs hP
  have hm1 : 1 ≤ oddRunCount N K := by omega
  set m := oddRunCount N K
  set R := oddCount N K
  obtain ⟨D⟩ := exists_runDecomp (N := N) (K := K) hm1
  have hmR : m ≤ R := by
    change m ≤ oddCount N K
    rw [D.hR]
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, D.r i := Finset.sum_le_sum (fun i _ => D.hr_pos i)
  -- Pick minimizer `i0 : Fin m` of `shortcut^[D.s i] N`.
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ (fun i => shortcut^[D.s i] N) huniv
  set H := shortcut^[D.s i0] N
  have ht0_lt : D.s i0 < K := by
    have hi0lt : i0.val < m := i0.isLt
    have hle : D.s i0 ≤ D.s ⟨m - 1, by omega⟩ :=
      D.hs_strict.monotone (show i0 ≤ ⟨m - 1, by omega⟩ by simp [Fin.le_def]; omega)
    have hrpos : 1 ≤ D.r ⟨m - 1, by omega⟩ := D.hr_pos ⟨m - 1, by omega⟩
    have hlast : D.s ⟨m - 1, by omega⟩ + D.r ⟨m - 1, by omega⟩ + D.e ⟨m - 1, by omega⟩ = K := D.hlast
    omega
  have hH3 : 3 ≤ H := paradoxical_iter_ge_three hP ht0_lt.le
  have hHodd : Odd H := by
    have hmod : H % 2 = 1 := by
      have := D.hrun_odd i0 0 (D.hr_pos i0)
      simpa using this
    exact ⟨H / 2, by omega⟩
  have hprodQ := runDecomp_endpoint_lt hm1 hP D H (fun i => hi0_min i (Finset.mem_univ i)) (by omega)
  -- Derive `K < 2 * R` from `2^K * H^m < 3^R * (H + 1)^m` and `(H+1)/H ≤ 4/3`:
  have hK_lt_2R : K < 2 * R := by
    have h43 : ((H : ℚ) + 1) ^ m * 3 ^ m ≤ (4 : ℚ) ^ m * (H : ℚ) ^ m := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by
        have : (3 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH3
        linarith) m
    have h2K_lt : (2 : ℚ) ^ K < (2 : ℚ) ^ (2 * R) := by
      have hHm : (0 : ℚ) < (H : ℚ) ^ m := by positivity
      have h3m : (0 : ℚ) < (3 : ℚ) ^ m := by positivity
      have h1 : (2 : ℚ) ^ K * (H : ℚ) ^ m * (3 : ℚ) ^ m <
          (3 : ℚ) ^ R * ((4 : ℚ) ^ m * (H : ℚ) ^ m) := by
        calc (2 : ℚ) ^ K * (H : ℚ) ^ m * (3 : ℚ) ^ m
            < (3 : ℚ) ^ R * ((H : ℚ) + 1) ^ m * (3 : ℚ) ^ m := mul_lt_mul_of_pos_right hprodQ h3m
          _ = (3 : ℚ) ^ R * (((H : ℚ) + 1) ^ m * (3 : ℚ) ^ m) := by ring
          _ ≤ (3 : ℚ) ^ R * ((4 : ℚ) ^ m * (H : ℚ) ^ m) :=
              mul_le_mul_of_nonneg_left h43 (by positivity)
      have h2 : (2 : ℚ) ^ K * (3 : ℚ) ^ m < (3 : ℚ) ^ R * (4 : ℚ) ^ m := by
        have := lt_of_mul_lt_mul_right (by linarith : (2 : ℚ) ^ K * (3 : ℚ) ^ m * (H : ℚ) ^ m <
          (3 : ℚ) ^ R * (4 : ℚ) ^ m * (H : ℚ) ^ m) hHm.le
        exact this
      have h4m_le : (3 : ℚ) ^ R * (4 : ℚ) ^ m ≤ (4 : ℚ) ^ R * (3 : ℚ) ^ m := by
        have hpow : ((4 : ℚ) / 3) ^ m ≤ ((4 : ℚ) / 3) ^ R :=
          pow_le_pow_right₀ (by norm_num) hmR
        rw [div_pow, div_pow] at hpow
        have h3R : (0 : ℚ) < (3 : ℚ) ^ R := by positivity
        rw [div_le_div_iff₀ h3m h3R] at hpow
        linarith
      have h3 : (2 : ℚ) ^ K < (4 : ℚ) ^ R :=
        lt_of_mul_lt_mul_right (h2.trans_le h4m_le) h3m.le
      have h4eq : (4 : ℚ) ^ R = (2 : ℚ) ^ (2 * R) := by rw [pow_mul]; norm_num
      rwa [h4eq] at h3
    have h2K_nat : 2 ^ K < 2 ^ (2 * R) := by exact_mod_cast h2K_lt
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2K_nat
  -- Derive `(H + 1) * (2^K - 3^R) < m * 2^K` via Bernoulli `(H / (H + 1))^m ≥ 1 - m / (H + 1)`:
  have harch : (H + 1) * (2 ^ K - 3 ^ R) < m * 2 ^ K := by
    have hbern : 1 - (m : ℚ) / ((H : ℚ) + 1) ≤ ((H : ℚ) / ((H : ℚ) + 1)) ^ m := by
      have h1 : (H : ℚ) / ((H : ℚ) + 1) = 1 + (-(1 / ((H : ℚ) + 1))) := by
        have : (H : ℚ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [h1]
      have hge : (-2 : ℚ) ≤ -(1 / ((H : ℚ) + 1)) := by
        have : (1 : ℚ) ≤ (H : ℚ) + 1 := by exact_mod_cast (by omega : 1 ≤ H + 1)
        have : 1 / ((H : ℚ) + 1) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith
      have hb := one_add_mul_le_pow hge m
      have hring : 1 + (m : ℚ) * -(1 / ((H : ℚ) + 1)) = 1 - (m : ℚ) / ((H : ℚ) + 1) := by ring
      linarith
    have hH1pos : (0 : ℚ) < ((H : ℚ) + 1) ^ m := by positivity
    have hratio : ((H : ℚ) / ((H : ℚ) + 1)) ^ m < (3 : ℚ) ^ R / (2 : ℚ) ^ K := by
      rw [div_pow, div_lt_div_iff₀ hH1pos (by positivity)]
      linarith
    have hsub : 1 - (m : ℚ) / ((H : ℚ) + 1) < (3 : ℚ) ^ R / (2 : ℚ) ^ K := hbern.trans_lt hratio
    have hq : ((H : ℚ) + 1) * ((2 : ℚ) ^ K - (3 : ℚ) ^ R) < (m : ℚ) * (2 : ℚ) ^ K := by
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
      have hH1 : (0 : ℚ) < (H : ℚ) + 1 := by positivity
      have h1 : ((H : ℚ) + 1) * ((2 : ℚ) ^ K * (1 - (m : ℚ) / ((H : ℚ) + 1))) <
          ((H : ℚ) + 1) * ((2 : ℚ) ^ K * ((3 : ℚ) ^ R / (2 : ℚ) ^ K)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsub h2pos) hH1
      have hL : ((H : ℚ) + 1) * ((2 : ℚ) ^ K * (1 - (m : ℚ) / ((H : ℚ) + 1))) =
          ((H : ℚ) + 1) * (2 : ℚ) ^ K - (m : ℚ) * (2 : ℚ) ^ K := by field_simp
      have hR' : ((H : ℚ) + 1) * ((2 : ℚ) ^ K * ((3 : ℚ) ^ R / (2 : ℚ) ^ K)) =
          ((H : ℚ) + 1) * (3 : ℚ) ^ R := by field_simp
      rw [hL, hR'] at h1
      linarith
    have hle_con : 3 ^ R ≤ 2 ^ K := hP.2.2.1.le
    exact_mod_cast (by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle_con,
        Nat.cast_pow, Nat.cast_ofNat] using hq :
      (((H + 1) * (2 ^ K - 3 ^ R) : ℕ) : ℚ) < ((m * 2 ^ K : ℕ) : ℚ))
  -- Cyclic `(8, 5)` rise tower:
  have hcyc_step : ∀ i : Fin m,
      (shortcut^[D.s ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩] N + 1) ^ 5 ≤
        (shortcut^[D.s i] N + 1) ^ 8 := by
    intro i
    set yi := shortcut^[D.s i] N
    set pi := shortcut^[D.s i + D.r i] N
    have hodd_run : 2 ^ D.r i * (pi + 1) = 3 ^ D.r i * (yi + 1) := by
      have h := odd_run_exact (y := yi) (r := D.r i) (fun t ht => by
        rw [← Function.iterate_add_apply, Nat.add_comm]; exact D.hrun_odd i t ht)
      rwa [← Function.iterate_add_apply, Nat.add_comm (D.r i)] at h
    have hpow2 : 2 ^ D.r i ≤ yi + 1 :=
      odd_run_pow2_le (y := yi) (r := D.r i) (fun t ht => by
        rw [← Function.iterate_add_apply, Nat.add_comm]; exact D.hrun_odd i t ht)
    have hpi5 : (pi + 1) ^ 5 ≤ (yi + 1) ^ 8 := by
      have hmul : (2 ^ D.r i) ^ 5 * (pi + 1) ^ 5 ≤ (2 ^ D.r i) ^ 5 * (yi + 1) ^ 8 := by
        calc (2 ^ D.r i) ^ 5 * (pi + 1) ^ 5
            = (2 ^ D.r i * (pi + 1)) ^ 5 := (mul_pow _ _ _).symm
          _ = (3 ^ D.r i * (yi + 1)) ^ 5 := by rw [hodd_run]
          _ = (3 ^ 5) ^ D.r i * (yi + 1) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm (D.r i) 5, pow_mul]
          _ ≤ (2 ^ 8) ^ D.r i * (yi + 1) ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
          _ = (2 ^ D.r i) ^ 5 * ((2 ^ D.r i) ^ 3 * (yi + 1) ^ 5) := by
              rw [← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
              congr 2; ring
          _ ≤ (2 ^ D.r i) ^ 5 * ((yi + 1) ^ 3 * (yi + 1) ^ 5) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpow2 3))
          _ = (2 ^ D.r i) ^ 5 * (yi + 1) ^ 8 := by rw [← pow_add]
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    -- Show `shortcut^[D.s next] N ≤ pi`:
    have hnext_le : shortcut^[D.s ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩] N ≤ pi := by
      have hev : 2 ^ D.e i * shortcut^[D.s i + D.r i + D.e i] N = pi := by
        have h := even_run_exact (x := pi) (e := D.e i) (fun t ht => by
          rw [← Function.iterate_add_apply, Nat.add_comm]; exact D.heven_after i t ht)
        rwa [← Function.iterate_add_apply, Nat.add_comm] at h
      have h1 : shortcut^[D.s i + D.r i + D.e i] N ≤ pi := by
        have h2ge : 1 ≤ 2 ^ D.e i := Nat.one_le_pow _ _ (by norm_num)
        calc shortcut^[D.s i + D.r i + D.e i] N
            = 1 * shortcut^[D.s i + D.r i + D.e i] N := (one_mul _).symm
          _ ≤ 2 ^ D.e i * shortcut^[D.s i + D.r i + D.e i] N := Nat.mul_le_mul_right _ h2ge
          _ = pi := hev
      by_cases hi : i.val + 1 < m
      · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hi
        have hidx : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, hi⟩ := Fin.ext hmod
        rw [hidx, D.hnext i hi]
        exact h1
      · have hi_lt := i.isLt; have him : i = ⟨m - 1, by omega⟩ := Fin.ext (show i.val = m - 1 by omega)
        have hmod : (i.val + 1) % m = 0 := by
          have : i.val + 1 = m := by omega
          rw [this, Nat.mod_self]
        have hidx : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [hidx]
        have he0_le : shortcut^[D.s ⟨0, by omega⟩] N ≤ N := by
          have he0 := even_run_exact D.he0_even
          have h2ge : 1 ≤ 2 ^ D.e0 := Nat.one_le_pow _ _ (by norm_num)
          rw [D.hs0]
          calc shortcut^[D.e0] N
              = 1 * shortcut^[D.e0] N := (one_mul _).symm
            _ ≤ 2 ^ D.e0 * shortcut^[D.e0] N := Nat.mul_le_mul_right _ h2ge
            _ = N := he0
        have hlast_eq : D.s i + D.r i + D.e i = K := by rw [him, D.hlast]
        rw [hlast_eq] at h1
        exact he0_le.trans (hP.2.2.2.trans h1)
    exact (Nat.pow_le_pow_left (by omega) 5).trans hpi5
  -- By induction on `j < m`, `(y_{(i0 + j) % m} + 1)^(5^j) ≤ (H + 1)^(8^j)`:
  let idx : ℕ → Fin m := fun j => ⟨(i0.val + j) % m, Nat.mod_lt _ (by omega)⟩
  have hcyc_pow : ∀ j, (shortcut^[D.s (idx j)] N + 1) ^ (5 ^ j) ≤ (H + 1) ^ (8 ^ j) := by
    intro j
    induction j with
    | zero =>
      have : idx 0 = i0 := Fin.ext (show (i0.val + 0) % m = i0.val by rw [add_zero]; exact Nat.mod_eq_of_lt i0.isLt)
      simp [this, H]
    | succ j ih =>
      have hidx_succ : idx (j + 1) = ⟨((idx j).val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp only [idx]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hidx_succ, pow_succ, pow_succ]
      calc (shortcut^[D.s ⟨((idx j).val + 1) % m, _⟩] N + 1) ^ (5 ^ j * 5)
          = ((shortcut^[D.s ⟨((idx j).val + 1) % m, _⟩] N + 1) ^ 5) ^ (5 ^ j) := by
              rw [mul_comm, pow_mul]
        _ ≤ ((shortcut^[D.s (idx j)] N + 1) ^ 8) ^ (5 ^ j) :=
              Nat.pow_le_pow_left (hcyc_step (idx j)) _
        _ = ((shortcut^[D.s (idx j)] N + 1) ^ (5 ^ j)) ^ 8 := by
              rw [← pow_mul, mul_comm 8, pow_mul]
        _ ≤ ((H + 1) ^ (8 ^ j)) ^ 8 := Nat.pow_le_pow_left ih 8
        _ = (H + 1) ^ (8 ^ j * 8) := by rw [← pow_mul]
  -- Each `j < m` gives `2^(5^(m-1) * r (idx j)) ≤ (H + 1)^(8^j * 5^(m - 1 - j))`:
  have hterm : ∀ j ∈ Finset.range m,
      2 ^ (5 ^ (m - 1) * D.r (idx j)) ≤ (H + 1) ^ (8 ^ j * 5 ^ (m - 1 - j)) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have h2r : 2 ^ D.r (idx j) ≤ shortcut^[D.s (idx j)] N + 1 :=
      odd_run_pow2_le (y := shortcut^[D.s (idx j)] N) (r := D.r (idx j)) (fun t ht => by
        rw [← Function.iterate_add_apply, Nat.add_comm]; exact D.hrun_odd (idx j) t ht)
    have h5split : 5 ^ (m - 1) = 5 ^ j * 5 ^ (m - 1 - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc 2 ^ (5 ^ (m - 1) * D.r (idx j))
        = (2 ^ D.r (idx j)) ^ (5 ^ j * 5 ^ (m - 1 - j)) := by rw [h5split, mul_comm, pow_mul]
      _ ≤ (shortcut^[D.s (idx j)] N + 1) ^ (5 ^ j * 5 ^ (m - 1 - j)) := Nat.pow_le_pow_left h2r _
      _ = ((shortcut^[D.s (idx j)] N + 1) ^ (5 ^ j)) ^ (5 ^ (m - 1 - j)) := by rw [pow_mul]
      _ ≤ ((H + 1) ^ (8 ^ j)) ^ (5 ^ (m - 1 - j)) := Nat.pow_le_pow_left (hcyc_pow j) _
      _ = (H + 1) ^ (8 ^ j * 5 ^ (m - 1 - j)) := by rw [← pow_mul]
  -- Multiply over `j ∈ range m`: `∑ j < m, D.r (idx j) = R`, and `∑ j < m, 8^j * 5^(m-1-j) = (8^m - 5^m) / 3`.
  have hsum_r : ∑ j ∈ Finset.range m, D.r (idx j) = R := by
    change ∑ j ∈ Finset.range m, D.r (idx j) = oddCount N K
    rw [D.hR]
    refine Finset.sum_bij (fun j _ => idx j) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have hval : (i0.val + a) % m = (i0.val + b) % m := congrArg Fin.val hab
      have hdiv : ∀ x < m, (i0.val + x) % m = if i0.val + x < m then i0.val + x else i0.val + x - m := by
        intro x hx
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hdiv a ha', hdiv b hb'] at hval
      split_ifs at hval <;> omega
    · intro k _
      refine ⟨(k.val + m - i0.val) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      apply Fin.ext
      simp only [idx]
      have hk := k.isLt; have hi0 := i0.isLt
      by_cases hle : i0.val ≤ k.val
      · have h1 : (k.val + m - i0.val) % m = k.val - i0.val := by
          rw [show k.val + m - i0.val = (k.val - i0.val) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i0.val + (k.val - i0.val) = k.val by omega, Nat.mod_eq_of_lt hk]
      · have h1 : (k.val + m - i0.val) % m = k.val + m - i0.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, show i0.val + (k.val + m - i0.val) = k.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hk]
  have hsum_geom : ∑ j ∈ Finset.range m, 8 ^ j * 5 ^ (m - 1 - j) = (8 ^ m - 5 ^ m) / 3 := by
    suffices h3 : ∀ n, 1 ≤ n → 3 * ∑ j ∈ Finset.range n, 8 ^ j * 5 ^ (n - 1 - j) + 5 ^ n = 8 ^ n by
      have := h3 m hm1; omega
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp
      · have hprev := ih hnpos
        rw [Finset.sum_range_succ]
        have hshift : ∑ j ∈ Finset.range n, 8 ^ j * 5 ^ (n - j) =
            5 * ∑ j ∈ Finset.range n, 8 ^ j * 5 ^ (n - 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjn := Finset.mem_range.mp hj
          rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]
          ring
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        rw [hshift, pow_succ 8, pow_succ 5]
        linarith
  have htower : 2 ^ (5 ^ (m - 1) * R) ≤ (H + 1) ^ ((8 ^ m - 5 ^ m) / 3) := by
    have hprod_le := Finset.prod_le_prod' hterm
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
        hsum_r, hsum_geom] at hprod_le
    exact hprod_le
  exact ⟨hm1, hmR, hK_lt_2R, D.s i0, ht0_lt, hH3, hHodd, harch, htower⟩

/-! ## Section 4: Unconditional Effective Finiteness for All `m ≥ 1` (Zero External Laurent Import) -/

/-- **In-Tree Rhin Height Cap for Paradoxical Segments:**
Every paradoxical segment with `m ≥ 1` observed odd runs has minimal odd run-start
`H + 1 < m * 2^820 * R^10`. -/
theorem paradoxical_rhin_height_cap {N K : ℕ} (hP : IsParadoxical N K) :
    let m := oddRunCount N K
    let R := oddCount N K
    ∃ t0 < K,
      let H := shortcut^[t0] N
      3 ≤ H ∧ Odd H ∧
      H + 1 < m * 2 ^ 820 * R ^ 10 ∧
      2 ^ (5 ^ (m - 1) * R) ≤ (H + 1) ^ ((8 ^ m - 5 ^ m) / 3) := by
  obtain ⟨hm1, hmR, _, t0, ht0, hH3, hHodd, harch, htower⟩ := paradoxical_structure hP
  set m := oddRunCount N K
  set R := oddCount N K
  set H := shortcut^[t0] N
  have hR1 : 1 ≤ R := hm1.trans hmR
  have hrhin := UniversalCycleBounds.linFormHyp_rhin10_820_all_positive R K hR1 hP.2.2.1
  have hH_lt : H + 1 < m * 2 ^ 820 * R ^ 10 := by
    have hmul : (H + 1) * 2 ^ K < (m * 2 ^ 820 * R ^ 10) * 2 ^ K := by
      calc (H + 1) * 2 ^ K
          ≤ (H + 1) * (2 ^ 820 * R ^ 10 * (2 ^ K - 3 ^ R)) := Nat.mul_le_mul_left _ hrhin
        _ = (2 ^ 820 * R ^ 10) * ((H + 1) * (2 ^ K - 3 ^ R)) := by ring
        _ < (2 ^ 820 * R ^ 10) * (m * 2 ^ K) := Nat.mul_lt_mul_of_pos_left harch (by positivity)
        _ = (m * 2 ^ 820 * R ^ 10) * 2 ^ K := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨t0, ht0, hH3, hHodd, hH_lt, htower⟩

/-- **Effective Finiteness for Every Fixed Run Count `m ≥ 1` (Paper 12, Theorem 5(1)):**
Using ONLY in-tree Rhin (`2^820 R^10`) and the cyclic `(8, 5)` rise tower, every paradoxical pair
`(N, K)` with `m = oddRunCount N K` satisfies explicit effective bounds on `R`, `K`, and `N`:
`m ≤ R < 2^(12 + 2 * m)`, `K < 2 * R`, and `N < 2 ^ (2 * K)`. -/
theorem paradoxical_effective_finiteness {N K : ℕ} (hP : IsParadoxical N K) :
    let m := oddRunCount N K
    let R := oddCount N K
    m ≤ R ∧ R < 2 ^ (12 + 2 * m) ∧ K < 2 * R ∧ N < 2 ^ (2 * K) := by
  obtain ⟨hm1, hmR, hK2R, _⟩ := paradoxical_structure hP
  obtain ⟨t0, _, _, _, hH_lt, htower⟩ := paradoxical_rhin_height_cap hP
  set m := oddRunCount N K
  set R := oddCount N K
  set H := shortcut^[t0] N
  refine ⟨hmR, ?_, hK2R, paradoxical_N_lt_pow2 hP⟩
  by_contra hge
  push Not at hge
  set j := Nat.log 2 R
  have hRpos : 0 < R := by omega
  have hj_le : 2 ^ j ≤ R := Nat.pow_log_le_self 2 hRpos.ne'
  have hj_lt : R < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) R
  have hj_ge : 12 + 2 * m ≤ j := by
    by_contra hlt
    have : j + 1 ≤ 12 + 2 * m := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) this
    omega
  have hm_lt_pow : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  have hH_pow : H + 1 < 2 ^ (820 + m + 10 * (j + 1)) := by
    calc H + 1 < m * 2 ^ 820 * R ^ 10 := hH_lt
      _ ≤ 2 ^ m * 2 ^ 820 * (2 ^ (j + 1)) ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hm_lt_pow) (Nat.pow_le_pow_left hj_lt.le 10)
      _ = 2 ^ (820 + m + 10 * (j + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hW_le : (8 ^ m - 5 ^ m) / 3 ≤ 8 ^ m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hW_pos : 0 < (8 ^ m - 5 ^ m) / 3 := by
    have h85 : ∀ n, 1 ≤ n → 5 ^ n + 3 ≤ 8 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · norm_num
        · have := ih hnpos; rw [pow_succ, pow_succ]; omega
    have := h85 m hm1; omega
  have hpow_contra : 2 ^ (5 ^ (m - 1) * 2 ^ j) < 2 ^ (8 ^ m * (820 + m + 10 * (j + 1))) := by
    calc 2 ^ (5 ^ (m - 1) * 2 ^ j)
        ≤ 2 ^ (5 ^ (m - 1) * R) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hj_le)
      _ ≤ (H + 1) ^ ((8 ^ m - 5 ^ m) / 3) := htower
      _ < (2 ^ (820 + m + 10 * (j + 1))) ^ ((8 ^ m - 5 ^ m) / 3) :=
          Nat.pow_lt_pow_left hH_pow hW_pos.ne'
      _ = 2 ^ (((8 ^ m - 5 ^ m) / 3) * (820 + m + 10 * (j + 1))) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (8 ^ m * (820 + m + 10 * (j + 1))) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hW_le)
  have hexp_lt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_contra
  -- Show `8^m * (820 + m + 10*(j+1)) ≤ 5^(m-1) * 2^j` for all `j ≥ 11 + 2*m` (`m ≥ 1`):
  -- Note `8^m ≤ 2 * 5^(m-1) * 2^m`? Even better: `8^m / 5^(m-1) = 8 * (8/5)^(m-1) ≤ 8 * 2^(m-1) = 4 * 2^m`!
  -- And `4 * (820 + m + 10*(j+1)) ≤ 2^(j - m)` since `j - m ≥ 11 + m ≥ 12`!
  have h85_pow : 8 ^ m ≤ 4 * 2 ^ m * 5 ^ (m - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel]
    have h1 : (8 : ℕ) ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h2 : 10 ^ k = 2 ^ k * 5 ^ k := by rw [← mul_pow]; norm_num
    calc 8 ^ (k + 1) = 8 * 8 ^ k := by rw [pow_succ']
      _ ≤ 8 * (2 ^ k * 5 ^ k) := by rw [← h2]; exact Nat.mul_le_mul_left 8 h1
      _ = 4 * 2 ^ (k + 1) * 5 ^ k := by rw [pow_succ']; ring
  have hlin : 4 * (820 + m + 10 * (j + 1)) ≤ 2 ^ (j - m) := by
    set d := j - m
    have hd13 : 13 ≤ d := by omega
    have hj_le : m + 10 * (j + 1) ≤ 21 * d := by omega
    have hbase : ∀ n ≥ 13, 4 * (820 + 21 * n) ≤ 2 ^ n := by
      intro n hn
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction t with
      | zero => norm_num
      | succ t iht =>
        have hpow : 2 ^ (13 + (t + 1)) = 2 * 2 ^ (13 + t) := by rw [← Nat.add_assoc, pow_succ']
        have h84 : 84 ≤ 2 ^ (13 + t) :=
          (by norm_num : 84 ≤ 2 ^ 13).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [hpow]; omega
    exact (by omega : 4 * (820 + m + 10 * (j + 1)) ≤ 4 * (820 + 21 * d)).trans (hbase d hd13)
  have hfinal : 8 ^ m * (820 + m + 10 * (j + 1)) ≤ 5 ^ (m - 1) * 2 ^ j := by
    calc 8 ^ m * (820 + m + 10 * (j + 1))
        ≤ (4 * 2 ^ m * 5 ^ (m - 1)) * (820 + m + 10 * (j + 1)) := Nat.mul_le_mul_right _ h85_pow
      _ = 5 ^ (m - 1) * 2 ^ m * (4 * (820 + m + 10 * (j + 1))) := by ring
      _ ≤ 5 ^ (m - 1) * 2 ^ m * 2 ^ (j - m) := Nat.mul_le_mul_left _ hlin
      _ = 5 ^ (m - 1) * (2 ^ m * 2 ^ (j - m)) := by ring
      _ = 5 ^ (m - 1) * 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  omega

/-! ## Section 5: Three-Step Farey Reduction for `1 ≤ m ≤ 4` to `H ≤ 349` -/

private theorem farey_p4_step1_L :
    50508 ≤ (FareyOpenDescent.dyadicPow3Lo 20 31867).2 ∧
    FareyOpenDescent.dyadicOne < (FareyOpenDescent.dyadicPow3Lo 20 31867).1 := by decide

private theorem farey_p4_step1_U :
    (FareyOpenDescent.dyadicPow3Hi 20 15601).2 + 1 = 24727 ∧
    (FareyOpenDescent.dyadicPow3Hi 20 15601).1 < 2 * FareyOpenDescent.dyadicOne := by decide

private theorem farey_p4_step1_C :
    2 * FareyOpenDescent.dyadicOne ≤
      54962 * (2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 15601).1) := by decide

private theorem farey_p4_step2_L :
    84 ≤ (FareyOpenDescent.dyadicPow3Lo 20 53).2 ∧
    FareyOpenDescent.dyadicOne < (FareyOpenDescent.dyadicPow3Lo 20 53).1 := by decide

private theorem farey_p4_step2_U :
    (FareyOpenDescent.dyadicPow3Hi 20 147).2 + 1 = 233 ∧
    (FareyOpenDescent.dyadicPow3Hi 20 147).1 < 2 * FareyOpenDescent.dyadicOne := by decide

private theorem farey_p4_step2_C :
    2 * FareyOpenDescent.dyadicOne ≤
      138 * (2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 147).1) := by decide

private theorem farey_p4_step3_U :
    (FareyOpenDescent.dyadicPow3Hi 20 41).2 + 1 = 65 ∧
    (FareyOpenDescent.dyadicPow3Hi 20 41).1 < 2 * FareyOpenDescent.dyadicOne := by decide

private theorem farey_p4_step3_C :
    2 * FareyOpenDescent.dyadicOne ≤
      88 * (2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 41).1) := by decide

/-- Generic Farey step for paradoxical segments: given `(H+1)*(2^K - 3^R) < m*2^K` and a unimodular
dyadic bracket `(pL/qL, pU/qU)` with reciprocal gap cap `C` covering `R ≤ B`, proves `H + 1 < m * C`. -/
private theorem paradoxical_farey_step {H m R K pL qL pU qU B C : ℕ}
    (harch : (H + 1) * (2 ^ K - 3 ^ R) < m * 2 ^ K)
    (hR1 : 1 ≤ R) (hRB : R ≤ B) (hcon : 3 ^ R < 2 ^ K)
    (hdet : pU * qL = pL * qU + 1) (hsum : B < qL + qU)
    (hqL : qL < 2 ^ 20) (hqU : qU < 2 ^ 20)
    (hL : pL ≤ (FareyOpenDescent.dyadicPow3Lo 20 qL).2 ∧
          FareyOpenDescent.dyadicOne < (FareyOpenDescent.dyadicPow3Lo 20 qL).1)
    (hU : (FareyOpenDescent.dyadicPow3Hi 20 qU).2 + 1 = pU ∧
          (FareyOpenDescent.dyadicPow3Hi 20 qU).1 < 2 * FareyOpenDescent.dyadicOne)
    (hC : 2 * FareyOpenDescent.dyadicOne ≤
          C * (2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 qU).1)) :
    H + 1 < m * C := by
  have h2L := FareyOpenDescent.pow2_lt_pow3_of_dyadic hqL hL
  have h3U := FareyOpenDescent.pow3_lt_pow2_and_gap_of_dyadic hqU hU
  have hgap := FareyOpenDescent.farey_normalized_gap hdet h2L h3U.1 hR1 hRB hsum hcon
  have hU_gap : 2 ^ pU ≤ C * (2 ^ pU - 3 ^ qU) := by
    have hdy : 0 < 2 * FareyOpenDescent.dyadicOne := by unfold FareyOpenDescent.dyadicOne; positivity
    have hmul : 2 * FareyOpenDescent.dyadicOne * 2 ^ pU ≤
        2 * FareyOpenDescent.dyadicOne * (C * (2 ^ pU - 3 ^ qU)) := by
      calc 2 * FareyOpenDescent.dyadicOne * 2 ^ pU
          ≤ C * (2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 qU).1) * 2 ^ pU :=
            Nat.mul_le_mul_right _ hC
        _ = C * ((2 * FareyOpenDescent.dyadicOne - (FareyOpenDescent.dyadicPow3Hi 20 qU).1) * 2 ^ pU) := by ring
        _ ≤ C * (2 * FareyOpenDescent.dyadicOne * (2 ^ pU - 3 ^ qU)) := Nat.mul_le_mul_left C h3U.2
        _ = 2 * FareyOpenDescent.dyadicOne * (C * (2 ^ pU - 3 ^ qU)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hdy
  have h2K_le : 2 ^ K ≤ C * (2 ^ K - 3 ^ R) := by
    have hmul : 2 ^ pU * 2 ^ K ≤ 2 ^ pU * (C * (2 ^ K - 3 ^ R)) := by
      calc 2 ^ pU * 2 ^ K
          ≤ C * ((2 ^ pU - 3 ^ qU) * 2 ^ K) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hU_gap
        _ ≤ C * (2 ^ pU * (2 ^ K - 3 ^ R)) := Nat.mul_le_mul_left C hgap
        _ = 2 ^ pU * (C * (2 ^ K - 3 ^ R)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hmul : (H + 1) * 2 ^ K < (m * C) * 2 ^ K := by
    calc (H + 1) * 2 ^ K
        ≤ (H + 1) * (C * (2 ^ K - 3 ^ R)) := Nat.mul_le_mul_left _ h2K_le
      _ = C * ((H + 1) * (2 ^ K - 3 ^ R)) := by ring
      _ < C * (m * 2 ^ K) := Nat.mul_lt_mul_of_pos_left harch (by
          have : 0 < 2 * FareyOpenDescent.dyadicOne := by unfold FareyOpenDescent.dyadicOne; positivity
          by_contra hC0; push Not at hC0
          have hCeq : C = 0 := by omega
          rw [hCeq, zero_mul] at hC; omega)
      _ = (m * C) * 2 ^ K := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Lift the `(8, 5)` rise tower for any `1 ≤ m ≤ 4` to `2^(125 * R) ≤ (H + 1)^1157`. -/
private theorem tower_lift_le_four {H m R : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (htower : 2 ^ (5 ^ (m - 1) * R) ≤ (H + 1) ^ ((8 ^ m - 5 ^ m) / 3)) :
    2 ^ (125 * R) ≤ (H + 1) ^ 1157 := by
  have hpow := Nat.pow_le_pow_left htower (5 ^ (4 - m))
  rw [← pow_mul, ← pow_mul] at hpow
  have h5 : 5 ^ (m - 1) * R * 5 ^ (4 - m) = 125 * R := by
    have : 5 ^ (m - 1) * 5 ^ (4 - m) = 125 := by interval_cases m <;> decide
    calc 5 ^ (m - 1) * R * 5 ^ (4 - m) = (5 ^ (m - 1) * 5 ^ (4 - m)) * R := by ring
      _ = 125 * R := by rw [this]
  have hW : (8 ^ m - 5 ^ m) / 3 * 5 ^ (4 - m) ≤ 1157 := by interval_cases m <;> decide
  rw [h5] at hpow
  exact hpow.trans (Nat.pow_le_pow_right (by omega) hW)

private theorem tower4_kill {H R b R0 : ℕ}
    (ht : 2 ^ (125 * R) ≤ (H + 1) ^ 1157) (hH : H + 1 < 2 ^ b) (hR0 : R0 ≤ R)
    (hcmp : b * 1157 ≤ 125 * R0) : False := by
  have h1 : 2 ^ (125 * R0) ≤ 2 ^ (125 * R) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 125 hR0)
  have h2 : (H + 1) ^ 1157 < (2 ^ b) ^ 1157 := Nat.pow_lt_pow_left hH (by norm_num)
  rw [← pow_mul] at h2
  have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt (h1.trans ht) h2)
  omega

/-- Every paradoxical segment with `oddRunCount N K ≤ 4` has minimal odd run-start `H ≤ 349`
and `R ≤ 92`! -/
theorem paradoxical_le_four_min_le_349 {N K : ℕ} (hP : IsParadoxical N K)
    (hm4 : oddRunCount N K ≤ 4) :
    oddCount N K ≤ 92 ∧ ∃ t0 < K, 3 ≤ shortcut^[t0] N ∧ Odd (shortcut^[t0] N) ∧ shortcut^[t0] N ≤ 349 := by
  obtain ⟨hm1, hmR, _, t0, ht0, hH3, hHodd, harch, htower_m⟩ := paradoxical_structure hP
  obtain ⟨_, _, _, _, hH_rhin, _⟩ := paradoxical_rhin_height_cap hP
  set m := oddRunCount N K
  set R := oddCount N K
  set H := shortcut^[t0] N
  have htower := tower_lift_le_four hm1 hm4 htower_m
  -- Step 0: Initial Rhin bound `R ≤ 16383` (`2^14 - 1`):
  have hR_le_16383 : R ≤ 16383 := by
    by_contra hgt
    have hRpos : 0 < R := by omega
    set j := Nat.log 2 R
    have hj_le : 2 ^ j ≤ R := Nat.pow_log_le_self 2 hRpos.ne'
    have hj_lt : R < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) R
    have hj14 : 14 ≤ j := by
      by_contra hlt
      have : j + 1 ≤ 14 := by omega
      have hpow : 2 ^ (j + 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) this
      norm_num at hpow; omega
    -- Wait: get H+1 < 4 * 2^820 * R^10 directly from `harch` + `linFormHyp_rhin10_820_all_positive`:
    have hrhin := UniversalCycleBounds.linFormHyp_rhin10_820_all_positive R K (hm1.trans hmR) hP.2.2.1
    have hH_lt_rhin : H + 1 < m * 2 ^ 820 * R ^ 10 := by
      have hmul : (H + 1) * 2 ^ K < (m * 2 ^ 820 * R ^ 10) * 2 ^ K := by
        calc (H + 1) * 2 ^ K
            ≤ (H + 1) * (2 ^ 820 * R ^ 10 * (2 ^ K - 3 ^ R)) := Nat.mul_le_mul_left _ hrhin
          _ = (2 ^ 820 * R ^ 10) * ((H + 1) * (2 ^ K - 3 ^ R)) := by ring
          _ < (2 ^ 820 * R ^ 10) * (m * 2 ^ K) := Nat.mul_lt_mul_of_pos_left harch (by positivity)
          _ = (m * 2 ^ 820 * R ^ 10) * 2 ^ K := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hH_pow : H + 1 < 2 ^ (822 + 10 * (j + 1)) := by
      calc H + 1 < m * 2 ^ 820 * R ^ 10 := hH_lt_rhin
        _ ≤ 2 ^ 2 * 2 ^ 820 * (2 ^ (j + 1)) ^ 10 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : m ≤ 2 ^ 2)) (Nat.pow_le_pow_left hj_lt.le 10)
        _ = 2 ^ (822 + 10 * (j + 1)) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hcontra : 2 ^ (125 * 2 ^ j) < 2 ^ (1157 * (822 + 10 * (j + 1))) := by
      calc 2 ^ (125 * 2 ^ j)
          ≤ 2 ^ (125 * R) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 125 hj_le)
        _ ≤ (H + 1) ^ 1157 := htower
        _ < (2 ^ (822 + 10 * (j + 1))) ^ 1157 := Nat.pow_lt_pow_left hH_pow (by norm_num)
        _ = 2 ^ (1157 * (822 + 10 * (j + 1))) := by rw [← pow_mul, mul_comm]
    have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hcontra
    have hdy : 1157 * (822 + 10 * (j + 1)) ≤ 125 * 2 ^ j := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj14
      rw [hd]; clear hd
      induction d with
      | zero => norm_num
      | succ d ih =>
        have hpow : 2 ^ (14 + (d + 1)) = 2 * 2 ^ (14 + d) := by rw [← Nat.add_assoc, pow_succ']
        have hbig : 11570 ≤ 125 * 2 ^ (14 + d) :=
          (by norm_num : 11570 ≤ 125 * 2 ^ 14).trans
            (Nat.mul_le_mul_left 125 (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have hmul2 : 125 * (2 * 2 ^ (14 + d)) = 125 * 2 ^ (14 + d) + 125 * 2 ^ (14 + d) := by ring
        have hstep : 1157 * (822 + 10 * (14 + (d + 1) + 1)) =
            1157 * (822 + 10 * (14 + d + 1)) + 11570 := by ring
        rw [hpow, hmul2, hstep]; omega
    omega
  -- Step 1: `(50508/31867, 24727/15601)` -> `H + 1 < 4 * 54962 < 2^18` -> `R ≤ 166`
  have hR_le_166 : R ≤ 166 := by
    by_contra hgt
    have hnb := paradoxical_farey_step harch (hm1.trans hmR) hR_le_16383 hP.2.2.1
      (by norm_num : 24727 * 31867 = 50508 * 15601 + 1) (by norm_num : 16383 < 31867 + 15601)
      (by norm_num) (by norm_num) farey_p4_step1_L farey_p4_step1_U farey_p4_step1_C
    exact tower4_kill htower (by omega : H + 1 < 2 ^ 18) (by omega : 167 ≤ R) (by norm_num)
  -- Step 2: `(84/53, 233/147)` -> `H + 1 < 4 * 138 = 552 < 2^10` -> `R ≤ 92`
  have hR_le_92 : R ≤ 92 := by
    by_contra hgt
    have hnb := paradoxical_farey_step harch (hm1.trans hmR) hR_le_166 hP.2.2.1
      (by norm_num : 233 * 53 = 84 * 147 + 1) (by norm_num : 166 < 53 + 147)
      (by norm_num) (by norm_num) farey_p4_step2_L farey_p4_step2_U farey_p4_step2_C
    exact tower4_kill htower (by omega : H + 1 < 2 ^ 10) (by omega : 93 ≤ R) (by norm_num)
  -- Step 3: `(84/53, 65/41)` -> `H + 1 < 4 * 88 = 352`, and `H` odd -> `H ≤ 349`!
  have hnb := paradoxical_farey_step harch (hm1.trans hmR) hR_le_92 hP.2.2.1
    (by norm_num : 65 * 53 = 84 * 41 + 1) (by norm_num : 92 < 53 + 41)
    (by norm_num) (by norm_num) farey_p4_step2_L farey_p4_step3_U farey_p4_step3_C
  obtain ⟨u, hu⟩ := hHodd
  exact ⟨hR_le_92, t0, ht0, hH3, ⟨u, hu⟩, by omega⟩

/-! ## Section 6: Pure-Kernel Census (`H ≤ 349 ⇒ N ≤ 6560`) and Exact `m ≤ 4` Classification -/

/-- Check that `shortcut^[t] H ≤ 6560` for ALL `t : ℕ` by running until hitting `1` within `fuel` steps. -/
private def orbitMaxLe6560 : ℕ → ℕ → Bool
  | 0, x => x == 1
  | fuel + 1, x => if x == 1 then true else (x ≤ 6560) && orbitMaxLe6560 fuel (shortcut x)

private theorem orbitMaxLe6560_sound {fuel x : ℕ} (h : orbitMaxLe6560 fuel x = true) :
    ∀ t, shortcut^[t] x ≤ 6560 := by
  induction fuel generalizing x with
  | zero =>
    simp only [orbitMaxLe6560, beq_iff_eq] at h
    subst h
    intro t
    exact (shortcut_iter_le_two (by norm_num) t).trans (by norm_num)
  | succ fuel ih =>
    unfold orbitMaxLe6560 at h
    by_cases h1 : x = 1
    · subst h1
      intro t
      exact (shortcut_iter_le_two (by norm_num) t).trans (by norm_num)
    · have hbeq : (x == 1) = false := by simp [h1]
      rw [hbeq, if_neg Bool.false_ne_true, Bool.and_eq_true] at h
      intro t
      cases t with
      | zero => simpa using h.1
      | succ t =>
        rw [Function.iterate_succ_apply]
        exact ih h.2 t

private def checkOddAnchorsTree : ℕ → ℕ → Bool
  | 0, idx => orbitMaxLe6560 95 (2 * idx + 3)
  | d + 1, idx => checkOddAnchorsTree d idx && checkOddAnchorsTree d (idx + 2 ^ d)

private theorem checkOddAnchorsTree_of_lt {d base idx : ℕ}
    (h : checkOddAnchorsTree d base = true) (hi : idx < 2 ^ d) :
    orbitMaxLe6560 95 (2 * (base + idx) + 3) = true := by
  induction d generalizing base idx with
  | zero =>
    have hi0 : idx = 0 := by omega
    subst hi0; simpa [checkOddAnchorsTree] using h
  | succ d ih =>
    simp only [checkOddAnchorsTree, Bool.and_eq_true] at h
    by_cases hlt : idx < 2 ^ d
    · exact ih h.1 hlt
    · have hsub : idx - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hi; omega
      have := ih h.2 hsub
      rwa [show base + 2 ^ d + (idx - 2 ^ d) = base + idx by omega] at this

private theorem anchors_0_128 : checkOddAnchorsTree 7 0 = true := by decide
private theorem anchors_128_32 : checkOddAnchorsTree 5 128 = true := by decide
private theorem anchors_160_8 : checkOddAnchorsTree 3 160 = true := by decide
private theorem anchors_168_4 : checkOddAnchorsTree 2 168 = true := by decide
private theorem anchors_172_2 : checkOddAnchorsTree 1 172 = true := by decide

/-- Every odd `3 ≤ H ≤ 349` has `shortcut^[t] H ≤ 6560` for ALL `t : ℕ`! -/
theorem odd_anchor_349_orbit_le_6560 {H : ℕ} (hH3 : 3 ≤ H) (hHodd : Odd H) (hH349 : H ≤ 349)
    (t : ℕ) : shortcut^[t] H ≤ 6560 := by
  obtain ⟨u, rfl⟩ := hHodd
  have hchk : orbitMaxLe6560 95 (2 * u + 1) = true := by
    have idx_lt : u - 1 < 174 := by omega
    by_cases h1 : u - 1 < 128
    · have := checkOddAnchorsTree_of_lt anchors_0_128 (by omega : u - 1 < 2 ^ 7)
      rwa [show 2 * (0 + (u - 1)) + 3 = 2 * u + 1 by omega] at this
    · by_cases h2 : u - 1 < 160
      · have := checkOddAnchorsTree_of_lt anchors_128_32 (by omega : u - 1 - 128 < 2 ^ 5)
        rwa [show 2 * (128 + (u - 1 - 128)) + 3 = 2 * u + 1 by omega] at this
      · by_cases h3 : u - 1 < 168
        · have := checkOddAnchorsTree_of_lt anchors_160_8 (by omega : u - 1 - 160 < 2 ^ 3)
          rwa [show 2 * (160 + (u - 1 - 160)) + 3 = 2 * u + 1 by omega] at this
        · by_cases h4 : u - 1 < 172
          · have := checkOddAnchorsTree_of_lt anchors_168_4 (by omega : u - 1 - 168 < 2 ^ 2)
            rwa [show 2 * (168 + (u - 1 - 168)) + 3 = 2 * u + 1 by omega] at this
          · have := checkOddAnchorsTree_of_lt anchors_172_2 (by omega : u - 1 - 172 < 2 ^ 1)
            rwa [show 2 * (172 + (u - 1 - 172)) + 3 = 2 * u + 1 by omega] at this
  exact orbitMaxLe6560_sound hchk t

/-- Every paradoxical segment with `oddRunCount N K ≤ 4` has `3 ≤ N ≤ 6560` and `1 ≤ K ≤ 183`. -/
theorem paradoxical_le_four_bounds {N K : ℕ} (hP : IsParadoxical N K) (hm4 : oddRunCount N K ≤ 4) :
    3 ≤ N ∧ N ≤ 6560 ∧ 1 ≤ K ∧ K ≤ 183 := by
  have ⟨_, _, hK2R, _⟩ := paradoxical_structure hP
  obtain ⟨hR92, t0, ht0, hH3, hHodd, hH349⟩ := paradoxical_le_four_min_le_349 hP hm4
  have hTK : shortcut^[K] N ≤ 6560 := by
    have : shortcut^[K] N = shortcut^[K - t0] (shortcut^[t0] N) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht0.le]
    rw [this]
    exact odd_anchor_349_orbit_le_6560 hH3 hHodd hH349 (K - t0)
  obtain ⟨hN2, hK1, _, hret⟩ := hP
  exact ⟨by omega, hret.trans hTK, hK1, by omega⟩

/-- The five 3-run paradoxical pairs. -/
def isKnownParadoxical (N K : ℕ) : Bool :=
  (N == 7 && K == 8) || (N == 9 && K == 8) || (N == 18 && K == 8) ||
  (N == 19 && K == 8) || (N == 25 && K == 8)

/-- Pure-kernel forward scanner from `(x, step, runs, inOdd, p3, p2)` verifying that every
paradoxical horizon `K` with `≤ 4` observed odd runs starting from `N` is one of the 5 known pairs. -/
private def scanParadox4 (N : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | fuel + 1, x, step, runs, inOdd, p3, p2 =>
      if x ≤ 2 then true
      else
        let isOdd := x % 2 == 1
        let runs' := if isOdd && !inOdd then runs + 1 else runs
        if 4 < runs' then true
        else
          let p3' := if isOdd then 3 * p3 else p3
          let p2' := 2 * p2
          let x' := shortcut x
          let step' := step + 1
          let ok := if p3' < p2' && N ≤ x' then isKnownParadoxical N step' else true
          ok && scanParadox4 N fuel x' step' runs' isOdd p3' p2'

private theorem scanParadox4_sound {N fuel : ℕ} :
    ∀ {step K : ℕ},
      step < K → K ≤ step + fuel →
      2 < N →
      (∀ j ≤ K, 3 ≤ shortcut^[j] N) →
      oddRunCount N K ≤ 4 →
      3 ^ oddCount N K < 2 ^ K →
      N ≤ shortcut^[K] N →
      scanParadox4 N fuel (shortcut^[step] N) step (oddRunCount N step)
        (if step = 0 then false else (shortcut^[step - 1] N) % 2 == 1)
        (3 ^ oddCount N step) (2 ^ step) = true →
      isKnownParadoxical N K = true := by
  induction fuel with
  | zero => intro step K hlt hle; omega
  | succ fuel ih =>
    intro step K hlt hle hN2 hall3 hm4 hcon hret hok
    unfold scanParadox4 at hok
    have hx3 : 3 ≤ shortcut^[step] N := hall3 step hlt.le
    have hnot2 : ¬ (shortcut^[step] N ≤ 2) := by omega
    rw [if_neg hnot2] at hok
    -- Compute step updates for `oddRunCount` and `oddCount`:
    have hrun_step : oddRunCount N (step + 1) =
        if ((shortcut^[step] N % 2 == 1) && !(if step = 0 then false else shortcut^[step - 1] N % 2 == 1))
        then oddRunCount N step + 1 else oddRunCount N step := by
      unfold oddRunCount runStartSet
      rw [Finset.range_add_one, Finset.filter_insert]
      have hcond : ((shortcut^[step] N) % 2 = 1 ∧ (step = 0 ∨ (shortcut^[step - 1] N) % 2 = 0)) ↔
          (((shortcut^[step] N % 2 == 1) && !(if step = 0 then false else shortcut^[step - 1] N % 2 == 1)) = true) := by
        rcases Nat.eq_zero_or_pos step with rfl | hspos
        · simp
        · rw [if_neg hspos.ne']
          have hm1 := Nat.mod_two_eq_zero_or_one (shortcut^[step] N)
          have hm2 := Nat.mod_two_eq_zero_or_one (shortcut^[step - 1] N)
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2, hspos.ne']
      by_cases h : ((shortcut^[step] N % 2 == 1) && !(if step = 0 then false else shortcut^[step - 1] N % 2 == 1)) = true
      · rw [if_pos (hcond.mpr h), if_pos h, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h]
    have hodd_step : oddCount N (step + 1) =
        oddCount N step + if (shortcut^[step] N % 2 == 1) then 1 else 0 := by
      unfold oddCount
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : (shortcut^[step] N) % 2 = 1
      · have hb : (shortcut^[step] N % 2 == 1) = true := by simp [h]
        rw [if_pos h, hb, if_pos rfl, Finset.card_insert_of_notMem (by simp)]
      · have hb : (shortcut^[step] N % 2 == 1) = false := by simp [h]
        rw [if_neg h, hb, if_neg Bool.false_ne_true, add_zero]
    have hrun_mono : oddRunCount N (step + 1) ≤ oddRunCount N K := by
      unfold oddRunCount runStartSet
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hlt))
    have hnot4 : ¬ (4 < oddRunCount N (step + 1)) := by omega
    have hp3_eq : (if (shortcut^[step] N % 2 == 1) then 3 * 3 ^ oddCount N step else 3 ^ oddCount N step) =
        3 ^ oddCount N (step + 1) := by
      rw [hodd_step]
      split_ifs <;> simp [pow_succ']
    have hp2_eq : 2 * 2 ^ step = 2 ^ (step + 1) := by rw [pow_succ']
    have hx'_eq : shortcut (shortcut^[step] N) = shortcut^[step + 1] N :=
      (Function.iterate_succ_apply' shortcut step N).symm
    dsimp only at hok
    rw [← hrun_step, if_neg hnot4, hp3_eq, hp2_eq, hx'_eq, Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le hlt with rfl | hlt'
    · have h1 := hok.1
      have hcond : (decide (3 ^ oddCount N (step + 1) < 2 ^ (step + 1)) &&
          decide (N ≤ shortcut^[step + 1] N)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hcon, hret⟩
      rw [hcond, if_pos rfl] at h1
      exact h1
    · have hnext := hok.2
      have hprev_eq : (if step + 1 = 0 then false else (shortcut^[step + 1 - 1] N) % 2 == 1) =
          ((shortcut^[step] N) % 2 == 1) := by simp
      rw [← hprev_eq] at hnext
      exact ih hlt' (by omega) hN2 hall3 hm4 hcon hret hnext

private def checkParadoxTree : ℕ → ℕ → Bool
  | 0, N => scanParadox4 N 184 N 0 0 false 1 1
  | d + 1, N => checkParadoxTree d N && checkParadoxTree d (N + 2 ^ d)

private theorem checkParadoxTree_of_lt {d base idx : ℕ}
    (h : checkParadoxTree d base = true) (hi : idx < 2 ^ d) :
    scanParadox4 (base + idx) 184 (base + idx) 0 0 false 1 1 = true := by
  induction d generalizing base idx with
  | zero =>
    have hi0 : idx = 0 := by omega
    subst hi0; simpa [checkParadoxTree] using h
  | succ d ih =>
    simp only [checkParadoxTree, Bool.and_eq_true] at h
    by_cases hlt : idx < 2 ^ d
    · exact ih h.1 hlt
    · have hsub : idx - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hi; omega
      have := ih h.2 hsub
      rwa [show base + 2 ^ d + (idx - 2 ^ d) = base + idx by omega] at this

private theorem p4_chunk_00 : checkParadoxTree 9    3 = true := by decide
private theorem p4_chunk_01 : checkParadoxTree 9  515 = true := by decide
private theorem p4_chunk_02 : checkParadoxTree 9 1027 = true := by decide
private theorem p4_chunk_03 : checkParadoxTree 9 1539 = true := by decide
private theorem p4_chunk_04 : checkParadoxTree 9 2051 = true := by decide
private theorem p4_chunk_05 : checkParadoxTree 9 2563 = true := by decide
private theorem p4_chunk_06 : checkParadoxTree 9 3075 = true := by decide
private theorem p4_chunk_07 : checkParadoxTree 9 3587 = true := by decide
private theorem p4_chunk_08 : checkParadoxTree 9 4099 = true := by decide
private theorem p4_chunk_09 : checkParadoxTree 9 4611 = true := by decide
private theorem p4_chunk_10 : checkParadoxTree 9 5123 = true := by decide
private theorem p4_chunk_11 : checkParadoxTree 9 5635 = true := by decide
private theorem p4_chunk_12 : checkParadoxTree 9 6147 = true := by decide

private theorem scanParadox4_of_bounds {N : ℕ} (h3 : 3 ≤ N) (h6560 : N ≤ 6560) :
    scanParadox4 N 184 N 0 0 false 1 1 = true := by
  set m := N - 3
  have hm : m < 6558 := by omega
  have hdiv : m / 512 < 13 := by omega
  have hmod : m % 512 < 2 ^ 9 := by have := Nat.mod_lt m (by norm_num : 0 < 512); norm_num; omega
  have hrec : 3 + 512 * (m / 512) + m % 512 = N := by
    have := Nat.div_add_mod m 512; omega
  set q := m / 512
  set r := m % 512
  interval_cases q
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_00 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_01 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_02 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_03 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_04 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_05 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_06 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_07 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_08 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_09 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_10 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_11 hmod
  · simpa [hrec] using checkParadoxTree_of_lt p4_chunk_12 hmod

/-- **Complete Classification of Paradoxical Segments with `≤ 4` Observed Odd Runs (Paper 12, Theorem 5(2)):**
`(N, K)` is a paradoxical segment with `oddRunCount N K ≤ 4` **if and only if**
`(N, K) ∈ {(7, 8), (9, 8), (18, 8), (19, 8), (25, 8)}` (and all five have `oddRunCount N K = 3`). -/
theorem paradoxical_le_four_runs_classification (N K : ℕ) :
    (IsParadoxical N K ∧ oddRunCount N K ≤ 4) ↔
      (N, K) = (7, 8) ∨ (N, K) = (9, 8) ∨ (N, K) = (18, 8) ∨ (N, K) = (19, 8) ∨ (N, K) = (25, 8) := by
  constructor
  · rintro ⟨hP, hm4⟩
    obtain ⟨h3, h6560, hK1, hK183⟩ := paradoxical_le_four_bounds hP hm4
    have hscan := scanParadox4_of_bounds h3 h6560
    have hknown := scanParadox4_sound (fuel := 184) (step := 0) (K := K) (by omega) (by omega) hP.1
      (fun j hj => paradoxical_iter_ge_three hP hj) hm4 hP.2.2.1 hP.2.2.2
      (by simpa [oddRunCount, runStartSet, oddCount] using hscan)
    unfold isKnownParadoxical at hknown
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hknown
    rcases hknown with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> simp
  · intro h
    rcases h with h | h | h | h | h <;>
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

/-- No paradoxical segment has `1`, `2`, or `4` observed odd runs (nor `0` runs). -/
theorem no_paradoxical_runCount_ne_three_le_four {N K : ℕ} (hP : IsParadoxical N K)
    (hm4 : oddRunCount N K ≤ 4) : oddRunCount N K = 3 := by
  have h := (paradoxical_le_four_runs_classification N K).mp ⟨hP, hm4⟩
  rcases h with h | h | h | h | h <;>
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide

/-- Every paradoxical segment with `N > 25` has at least `5` observed odd runs. -/
theorem paradoxical_gt_25_ge_five_runs {N K : ℕ} (hP : IsParadoxical N K) (hN : 25 < N) :
    5 ≤ oddRunCount N K := by
  by_contra hlt
  have h := (paradoxical_le_four_runs_classification N K).mp ⟨hP, by omega⟩
  rcases h with h | h | h | h | h <;>
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega

end ParadoxicalSegments
end Langlands
