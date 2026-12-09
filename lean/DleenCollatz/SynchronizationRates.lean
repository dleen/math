import Collatz.ShortcutPair
import Collatz.ShortcutPairHaarLaw
import Collatz.GaoCoalescence
import DleenCollatz.GaoDensityOneQuantitative
import Collatz.SimultaneousWindows
import Collatz.FlagshipActualOrdinaryHaarTail
import Collatz.DensityRateTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# P05: Exact synchronization rates for the Collatz map (`collatz-synchronization-rates`)

This module formalizes the self-contained arithmetic, combinatorial,
discrepancy, dyadic-shell, and synchronized-window theorems of
`preprints/collatz-synchronization-rates/collatz-synchronization-rates.tex`
directly on top of the repository's canonical shortcut-pair kernel
(`Collatz.ShortcutPair`) and strict Gao coalescence (`Collatz.GaoCoalescence`):

1. **Exact constants & harmonic capacity** (`thm:exact`, `harm:capacity`):
   `κ = 2 E[M] / √π`, `β = √(3/2) κ = √6 E[M] / √π`, and `h_cap(s, D) = s + E[M]`.
2. **Lemma `pop:periodic` (Periodic-set discrepancy):**
   Exact sharp discrepancy `|#(I ∩ E)/N - p| ≤ Q p (1 - p) / N`,
   upper bound `≤ (1 + Q/N) p`, and zero discrepancy on complete periods.
3. **Proposition `pop:discrepancy` (Exact absorption-cylinder discrepancy &
   Duran / OEIS A398792 identity):**
   Exact residue count `2^t p_t`, interval discrepancy `≤ 2^t p_t (1 - p_t) / N`,
   and asymptotic transfer `√t · #(I(t) ∩ B_t) / N(t) → κ`.
4. **Lemma `gaoexact:one` (Exponentially sparse visits to one):**
   Unconditional Fibonacci bound `#{x ≥ 1 : ∃ j ≤ k, C^j(x) = 1} ≤ F_{k+3} - 1`
   via no-consecutive-odd ordinary parity words and affine injectivity.
5. **Proposition `gaoexact:adapter` (Exact Gao Fibonacci adapter):**
   Unconditional sandwich `0 ≤ (1 - d̄_k) - Q_k ≤ 2^{1-k} F_{k+3}` with
   exponentially decaying error `√k · 2^{1-k} F_{k+3} → 0` and rate transfer
   `√k Q_k → β ⟹ √k (1 - d̄_k) → β`.
6. **Proposition `prop:tripling-shell` (Sharp dyadic-shell count for `(n, 3n)`):**
   Unconditional exact affine remainder bound `3 c_e < 3^s · 2^k`, exact
   equivalence `T^k(n) = T^k(3n) ↔ integerStateAt 1 0 n k = absorbed` for all
   `n ≥ 2^k`, exact dyadic-shell count `#{n ∈ (2^k, 2^{k+1}] : T^k(n) ≠ T^k(3n)}
   = 2^k · P_{(1,0)}(A > k)`, and identical first-hitting-time sets of `1`.
7. **Section 9 (`pop:blockcounts`, `descent:transfer`, `thm:power-window`,
   `thm:window`):**
   Finite block adjacent-edge defect counts, average offset disagreement bound,
   deterministic early-merger witness transfer (preserving natural and
   logarithmic density one via exact Abel summation), and synchronized Korec /
   Tao descent scale inequalities.

8. **Unconditional Main Theorem (`thm:exact`, `thm:gao-sharp`, `eq:sequence-asymptotic`,
   `pop:discrepancy`):**
   Importing the full 139-module `N04*` / `FlagshipActualOrdinaryHaarTail` Haar
   stationary-uniqueness and physical excursion clock suite, we discharge all
   asymptotic hypotheses and prove **unconditionally**:
   - `unconditional_shortcut_survival_rate`: `√t · P_{(0,1)}(A > t) → κ`,
   - `unconditional_duran_sequence_rate`: `√t · (1 - a(t) / 2^t) → κ` (OEIS A398792),
   - `unconditional_absorption_discrepancy_rate`: `√t · #(I(t) ∩ B_t) / N(t) → κ`
     whenever `2^t / N(t) → 0`,
   - `ordinarySurvivalProp_eq_haar`: exact cylinder identity `Q_k = P(U > k)`,
   - `unconditional_ordinary_survival_rate`: `√k · Q_k → β = √6 · E[M] / √π`,
   - `unconditional_gao_sharp_rate`: `√k · (1 - d̄_k) → β = √6 · E[M] / √π`.
-/

open Filter Finset
open scoped Topology

namespace Collatz.SynchronizationRates

open ShortcutPair GaoCoalescence SimultaneousWindows

/-! ## 1. Exact synchronization constants and harmonic capacity -/

/-- Leading shortcut-clock survival coefficient `κ = 2 E[M] / √π`. -/
noncomputable def kappa (eM : ℝ) : ℝ := 2 * eM / Real.sqrt Real.pi

/-- Leading ordinary-clock survival coefficient `β = √(3/2) · κ`. -/
noncomputable def beta (eM : ℝ) : ℝ := Real.sqrt (3 / 2 : ℝ) * kappa eM

/-- Exact algebraic form `β = √6 · E[M] / √π`. -/
theorem beta_eq_sqrt_six (eM : ℝ) :
    beta eM = Real.sqrt 6 * eM / Real.sqrt Real.pi := by
  unfold beta kappa
  have h1 : Real.sqrt (3 / 2 : ℝ) * 2 = Real.sqrt 6 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    calc Real.sqrt (3 / 2 : ℝ) * 2
        = Real.sqrt (3 / 2 : ℝ) * Real.sqrt 4 := by rw [← h4]
      _ = Real.sqrt ((3 / 2 : ℝ) * 4) := (Real.sqrt_mul (by norm_num) 4).symm
      _ = Real.sqrt 6 := by norm_num
  calc
    Real.sqrt (3 / 2 : ℝ) * (2 * eM / Real.sqrt Real.pi)
        = (Real.sqrt (3 / 2 : ℝ) * 2) * eM / Real.sqrt Real.pi := by ring
    _ = Real.sqrt 6 * eM / Real.sqrt Real.pi := by rw [h1]

theorem kappa_pos {eM : ℝ} (heM : 0 < eM) : 0 < kappa eM := by
  unfold kappa
  exact div_pos (by linarith) (Real.sqrt_pos.mpr Real.pi_pos)

theorem beta_pos {eM : ℝ} (heM : 0 < eM) : 0 < beta eM := by
  unfold beta
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (kappa_pos heM)

/-- Harmonic capacity `h_cap(s, eM) = s + eM` (`harm:capacity`). -/
def harmonicCapacity (s : ℕ) (eM : ℝ) : ℝ := (s : ℝ) + eM

/-- At a level-zero departure, level increases by `1` while future departure
count drops by `1`, keeping `h_cap` invariant. -/
theorem harmonicCapacity_departure_invariant (eM : ℝ) :
    harmonicCapacity 1 (eM - 1) = harmonicCapacity 0 eM := by
  simp [harmonicCapacity]

/-! ## 2. Lemma `pop:periodic`: exact periodic-set discrepancy -/

/-- Exact residue count on any single complete block `[a, a + Q)` of length `Q`. -/
theorem card_filter_Ico_complete_period {Q : ℕ} (hQ : 0 < Q)
    (B : Finset (ZMod Q)) (a : ℕ) :
    ((Finset.Ico a (a + Q)).filter (fun n : ℕ => (n : ZMod Q) ∈ B)).card = B.card := by
  have : NeZero Q := ⟨hQ.ne'⟩
  let f : ℕ → ZMod Q := fun n => (n : ZMod Q)
  have hbij : Set.BijOn f (Finset.Ico a (a + Q) : Set ℕ) (Set.univ : Set (ZMod Q)) := by
    refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
      have hmod : x % Q = y % Q := (ZMod.natCast_eq_natCast_iff' x y Q).mp hxy
      have hx' := Nat.div_add_mod x Q
      have hy' := Nat.div_add_mod y Q
      have hsub : x - y < Q ∧ y - x < Q := by omega
      have hdiv : x / Q = y / Q := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : Q * (x / Q + 1) ≤ Q * (y / Q) := Nat.mul_le_mul_left Q hlt
          nlinarith
        · have h1 : Q * (y / Q + 1) ≤ Q * (x / Q) := Nat.mul_le_mul_left Q hgt
          nlinarith
      nlinarith
    · intro r _
      let k := (r.val + Q - a % Q) % Q
      have hk : k < Q := Nat.mod_lt _ hQ
      refine ⟨a + k, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]
        omega
      · have hmod : (a + k) % Q = r.val := by
          have ha : a % Q < Q := Nat.mod_lt a hQ
          have hr : r.val < Q := ZMod.val_lt r
          dsimp [k]
          have hsum : a % Q + (r.val + Q - a % Q) = r.val + Q := by omega
          calc (a + k) % Q
              = (a % Q + (r.val + Q - a % Q) % Q) % Q := by
                  rw [Nat.add_mod, Nat.mod_mod]
            _ = (a % Q + (r.val + Q - a % Q)) % Q := by
                  rw [Nat.add_mod (a % Q) (r.val + Q - a % Q), Nat.mod_mod]
            _ = (r.val + Q) % Q := by rw [hsum]
            _ = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        have hcast : ((a + k : ℕ) : ZMod Q) = ((r.val : ℕ) : ZMod Q) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
            (by rw [hmod, Nat.mod_eq_of_lt (ZMod.val_lt r)])
        simpa [f] using hcast
  exact Finset.card_bij (s := (Finset.Ico a (a + Q)).filter (fun n : ℕ => f n ∈ B))
    (t := B) (fun n _ => f n)
    (fun n hn => (Finset.mem_filter.mp hn).2)
    (fun x hx y hy hxy => hbij.injOn (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
    (fun r hr => by
      obtain ⟨n, hn, rfl⟩ := hbij.surjOn (Set.mem_univ r)
      exact ⟨n, Finset.mem_filter.mpr ⟨hn, hr⟩, rfl⟩)

/-- Exact residue count on `ℓ` consecutive complete periods `[a, a + ℓ * Q)`. -/
theorem card_filter_Ico_mul_period {Q : ℕ} (hQ : 0 < Q)
    (B : Finset (ZMod Q)) (a ℓ : ℕ) :
    ((Finset.Ico a (a + ℓ * Q)).filter (fun n : ℕ => (n : ZMod Q) ∈ B)).card = ℓ * B.card := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hsplit : Finset.Ico a (a + (ℓ + 1) * Q) =
        Finset.Ico a (a + ℓ * Q) ∪ Finset.Ico (a + ℓ * Q) (a + ℓ * Q + Q) := by
      have h1 : a + (ℓ + 1) * Q = a + ℓ * Q + Q := by ring
      rw [h1]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (ℓ * Q))
        (Nat.le_add_right (a + ℓ * Q) Q)).symm
    have hdisj : Disjoint (Finset.Ico a (a + ℓ * Q))
        (Finset.Ico (a + ℓ * Q) (a + ℓ * Q + Q)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + ℓ * Q) (a + ℓ * Q + Q)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_filter_Ico_complete_period hQ B (a + ℓ * Q)]
    ring

/-- **Lemma `pop:periodic` (Periodic-set discrepancy).**
For any set `B` of `K` residue classes modulo `Q ≥ 1` with `p = K / Q` and any
interval `I = [a, a + N)` of `N ≥ 1` consecutive integers,
`|#(I ∩ E) / N - p| ≤ Q * p * (1 - p) / N` and `#(I ∩ E) / N ≤ (1 + Q / N) * p`. -/
theorem periodic_set_discrepancy {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (B : Finset (ZMod Q)) (a : ℕ) :
    let K : ℕ := B.card
    let p : ℝ := (K : ℝ) / (Q : ℝ)
    let cnt : ℕ := ((Finset.Ico a (a + N)).filter (fun n : ℕ => (n : ZMod Q) ∈ B)).card
    |(cnt : ℝ) / (N : ℝ) - p| ≤ (Q : ℝ) * p * (1 - p) / (N : ℝ) ∧
    (cnt : ℝ) / (N : ℝ) ≤ (1 + (Q : ℝ) / (N : ℝ)) * p := by
  have : NeZero Q := ⟨hQ.ne'⟩
  dsimp only
  set K : ℕ := B.card
  set p : ℝ := (K : ℝ) / (Q : ℝ)
  set ℓ : ℕ := N / Q
  set r : ℕ := N % Q
  have hNr : N = ℓ * Q + r := by
    have h1 := Nat.div_add_mod N Q
    have h2 : Q * (N / Q) = (N / Q) * Q := Nat.mul_comm Q (N / Q)
    change N = (N / Q) * Q + N % Q
    omega
  have hrlt : r < Q := Nat.mod_lt N hQ
  have hKQ : K ≤ Q := by
    calc K = B.card := rfl
      _ ≤ (Finset.univ : Finset (ZMod Q)).card := Finset.card_le_univ B
      _ = Q := ZMod.card Q
  have hsplit : Finset.Ico a (a + N) =
      Finset.Ico a (a + ℓ * Q) ∪ Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r) := by
    have h1 : a + N = a + ℓ * Q + r := by omega
    rw [h1]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (ℓ * Q))
      (Nat.le_add_right (a + ℓ * Q) r)).symm
  have hdisj : Disjoint (Finset.Ico a (a + ℓ * Q))
      (Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)) :=
    Finset.Ico_disjoint_Ico_consecutive a (a + ℓ * Q) (a + ℓ * Q + r)
  set rem := ((Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)).filter
    (fun n : ℕ => (n : ZMod Q) ∈ B)).card
  have hcnt : ((Finset.Ico a (a + N)).filter (fun n : ℕ => (n : ZMod Q) ∈ B)).card =
      ℓ * K + rem := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_filter_Ico_mul_period hQ B a ℓ]
  have hrem_le_r : rem ≤ r := by
    calc rem ≤ (Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)).card := Finset.card_filter_le _ _
      _ = r := by simp
  have hrem_le_K : rem ≤ K := by
    have hsub : Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r) ⊆
        Finset.Ico (a + ℓ * Q) (a + ℓ * Q + Q) :=
      Finset.Ico_subset_Ico_right (by omega)
    calc rem ≤ ((Finset.Ico (a + ℓ * Q) (a + ℓ * Q + Q)).filter
          (fun n : ℕ => (n : ZMod Q) ∈ B)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ = K := card_filter_Ico_complete_period hQ B (a + ℓ * Q)
  have hrem_ge : r + K ≤ Q + rem := by
    have hcompl : ((Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)).filter
        (fun n : ℕ => (n : ZMod Q) ∈ Bᶜ)).card ≤ (Bᶜ).card := by
      have hsub : Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r) ⊆
          Finset.Ico (a + ℓ * Q) (a + ℓ * Q + Q) :=
        Finset.Ico_subset_Ico_right (by omega)
      calc ((Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)).filter
              (fun n : ℕ => (n : ZMod Q) ∈ Bᶜ)).card
          ≤ ((Finset.Ico (a + ℓ * Q) (a + ℓ * Q + Q)).filter
              (fun n : ℕ => (n : ZMod Q) ∈ Bᶜ)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        _ = (Bᶜ).card := card_filter_Ico_complete_period hQ Bᶜ (a + ℓ * Q)
    have hBc : (Bᶜ).card = Q - K := by
      rw [Finset.card_compl, ZMod.card Q]
    have hpart : rem + ((Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)).filter
        (fun n : ℕ => (n : ZMod Q) ∈ Bᶜ)).card = r := by
      have h1 : (Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)).filter
          (fun n : ℕ => (n : ZMod Q) ∈ Bᶜ) =
          (Finset.Ico (a + ℓ * Q) (a + ℓ * Q + r)).filter
          (fun n : ℕ => ¬ (n : ZMod Q) ∈ B) := by
        ext n; simp
      rw [h1, Finset.card_filter_add_card_filter_not]
      simp
    omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNrR : (N : ℝ) = (ℓ : ℝ) * (Q : ℝ) + (r : ℝ) := by exact_mod_cast hNr
  have hcntR : (((Finset.Ico a (a + N)).filter (fun n : ℕ => (n : ZMod Q) ∈ B)).card : ℝ) =
      (ℓ : ℝ) * (K : ℝ) + (rem : ℝ) := by exact_mod_cast hcnt
  have hQp : (Q : ℝ) * p = (K : ℝ) := by
    dsimp [p]; exact mul_div_cancel₀ (K : ℝ) hQpos.ne'
  have hdiff : ((ℓ : ℝ) * (K : ℝ) + (rem : ℝ)) / (N : ℝ) - p =
      ((rem : ℝ) - (r : ℝ) * p) / (N : ℝ) := by
    have hlp : (ℓ : ℝ) * (K : ℝ) = (ℓ : ℝ) * (Q : ℝ) * p := by
      rw [← hQp]; ring
    have hnum : (ℓ : ℝ) * (K : ℝ) + (rem : ℝ) - (N : ℝ) * p = (rem : ℝ) - (r : ℝ) * p := by
      rw [hlp, hNrR]; ring
    rw [div_sub' hNpos.ne', hnum]
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hQpos.le
  have hp1 : p ≤ 1 := (div_le_one hQpos).mpr (by exact_mod_cast hKQ)
  have hrem_upper : (rem : ℝ) - (r : ℝ) * p ≤ (Q : ℝ) * p * (1 - p) := by
    by_cases hrK : r ≤ K
    · have hrR : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrK
      have hremR : (rem : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrem_le_r
      nlinarith [hQp]
    · have hKr : (K : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_of_not_ge hrK)
      have hremK : (rem : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrem_le_K
      nlinarith [hQp]
  have hrem_lower : -((Q : ℝ) * p * (1 - p)) ≤ (rem : ℝ) - (r : ℝ) * p := by
    by_cases hrQK : r ≤ Q - K
    · have h1 : (r : ℝ) + (K : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show r + K ≤ Q by omega)
      have hrem0 : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
      nlinarith [hQp]
    · have h1 : (Q : ℝ) ≤ (r : ℝ) + (K : ℝ) := by exact_mod_cast (show Q ≤ r + K by omega)
      have hrem_geR : (r : ℝ) + (K : ℝ) ≤ (Q : ℝ) + (rem : ℝ) := by exact_mod_cast hrem_ge
      nlinarith [hQp]
  have habs : |((ℓ : ℝ) * (K : ℝ) + (rem : ℝ)) / (N : ℝ) - p| ≤
      (Q : ℝ) * p * (1 - p) / (N : ℝ) := by
    rw [hdiff, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hrem_lower, hrem_upper⟩) hNpos.le
  rw [hcntR]
  refine ⟨habs, ?_⟩
  have h1 := (abs_le.mp habs).2
  have h2 : (Q : ℝ) * p * (1 - p) / (N : ℝ) ≤ (Q : ℝ) * p / (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    nlinarith [hQpos]
  linarith [show (1 + (Q : ℝ) / (N : ℝ)) * p = p + (Q : ℝ) * p / (N : ℝ) by ring]

/-- Zero discrepancy on any complete union of periods (`Q ∣ N`). -/
theorem periodic_set_complete_period {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (hdvd : Q ∣ N) (B : Finset (ZMod Q)) (a : ℕ) :
    (((Finset.Ico a (a + N)).filter (fun n : ℕ => (n : ZMod Q) ∈ B)).card : ℝ) / (N : ℝ) =
      (B.card : ℝ) / (Q : ℝ) := by
  obtain ⟨ℓ, rfl⟩ := hdvd
  have hcnt : ((Finset.Ico a (a + Q * ℓ)).filter (fun n : ℕ => (n : ZMod Q) ∈ B)).card =
      ℓ * B.card := by
    rw [Nat.mul_comm Q ℓ]
    exact card_filter_Ico_mul_period hQ B a ℓ
  rw [hcnt]
  have hℓ : 0 < ℓ := Nat.pos_of_mul_pos_left hN
  have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  push_cast
  field_simp [hQne, hℓne]

/-! ## 3. Proposition `pop:discrepancy`: absorption-cylinder discrepancy & Duran law -/

/-- The canonical nonabsorbed survival probability `S_t(s, D) = P_{(s,D)}(A > t)`. -/
noncomputable def pairSurvival (t : ℕ) (p : State) : ℝ :=
  Binary.survival advance (fun q => q = absorbed) t p

/-- Nonabsorbed residue classes modulo `2^t` from initial state `(s, D)`. -/
def stateNonabsorbedResidues (t s : ℕ) (D : ℤ) : Finset (ZMod (2 ^ t)) :=
  Finset.univ.filter fun r => integerStateAt s D (r.val : ℤ) t ≠ absorbed

theorem card_stateNonabsorbedResidues (t s : ℕ) (D : ℤ) :
    ((stateNonabsorbedResidues t s D).card : ℝ) / (2 : ℝ) ^ t =
      pairSurvival t ⟨s, D⟩ := by
  rw [pairSurvival, survival_eq_residue_ratio]
  congr 2

/-- **Proposition `pop:discrepancy` (Exact absorption-cylinder discrepancy).**
For every interval `I = [a, a + N)` of `N ≥ 1` consecutive integers, every
horizon `t`, and every initial state `(s, D)`,
`|#(I ∩ B_t) / N - p_t| ≤ 2^t p_t (1 - p_t) / N` where `p_t = P_{(s,D)}(A > t)`. -/
theorem exact_absorption_cylinder_discrepancy {N : ℕ} (hN : 0 < N)
    (a t s : ℕ) (D : ℤ) :
    let p_t : ℝ := pairSurvival t ⟨s, D⟩
    let cnt : ℕ := ((Finset.Ico a (a + N)).filter
      (fun n : ℕ => integerStateAt s D (n : ℤ) t ≠ absorbed)).card
    |(cnt : ℝ) / (N : ℝ) - p_t| ≤ (2 : ℝ) ^ t * p_t * (1 - p_t) / (N : ℝ) := by
  have hQ : 0 < 2 ^ t := by positivity
  have hfilter : (Finset.Ico a (a + N)).filter
      (fun n : ℕ => integerStateAt s D (n : ℤ) t ≠ absorbed) =
      (Finset.Ico a (a + N)).filter
      (fun n : ℕ => (n : ZMod (2 ^ t)) ∈ stateNonabsorbedResidues t s D) := by
    ext n
    simp only [Finset.mem_filter, stateNonabsorbedResidues, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    have hcongr : integerStateAt s D (n : ℤ) t =
        integerStateAt s D (((n : ZMod (2 ^ t)).val : ℕ) : ℤ) t := by
      apply integerStateAt_congr
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcongr]
  have hper := (periodic_set_discrepancy hQ hN (stateNonabsorbedResidues t s D) a).1
  dsimp only at hper ⊢
  have hp : ((stateNonabsorbedResidues t s D).card : ℝ) / ((2 ^ t : ℕ) : ℝ) =
      pairSurvival t ⟨s, D⟩ := by
    simpa [Nat.cast_pow] using card_stateNonabsorbedResidues t s D
  rw [hfilter]
  rw [hp, Nat.cast_pow] at hper
  exact hper

/-- **Equation `eq:duran-law` (Complete-period OEIS A398792 identity).**
On `[0, 2^t)`, the count of balanced-absorbed starts `a(t)` satisfies
`a(t) / 2^t = 1 - P_{(0,1)}(A > t)`. -/
theorem complete_period_duran_identity (t : ℕ) :
    (((Finset.range (2 ^ t)).filter
      (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t = absorbed)).card : ℝ) / (2 : ℝ) ^ t =
      1 - pairSurvival t ⟨0, 1⟩ := by
  have hQ : 0 < 2 ^ t := by positivity
  have hrange : Finset.range (2 ^ t) = Finset.Ico 0 (0 + 2 ^ t) := by simp
  have hcompl : ((Finset.range (2 ^ t)).filter
      (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t = absorbed)).card +
      ((Finset.range (2 ^ t)).filter
      (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t ≠ absorbed)).card = 2 ^ t := by
    simpa [ne_eq] using Finset.card_filter_add_card_filter_not
      (s := Finset.range (2 ^ t)) (p := fun n : ℕ => integerStateAt 0 1 (n : ℤ) t = absorbed)
  have hnonabs : (((Finset.range (2 ^ t)).filter
      (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t ≠ absorbed)).card : ℝ) / (2 : ℝ) ^ t =
      pairSurvival t ⟨0, 1⟩ := by
    have hper := periodic_set_complete_period hQ hQ dvd_rfl
      (stateNonabsorbedResidues t 0 1) 0
    have hfilter : (Finset.Ico 0 (0 + 2 ^ t)).filter
        (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t ≠ absorbed) =
        (Finset.Ico 0 (0 + 2 ^ t)).filter
        (fun n : ℕ => (n : ZMod (2 ^ t)) ∈ stateNonabsorbedResidues t 0 1) := by
      ext n
      simp only [Finset.mem_filter, stateNonabsorbedResidues, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ?_
      have hcongr : integerStateAt 0 1 (n : ℤ) t =
          integerStateAt 0 1 (((n : ZMod (2 ^ t)).val : ℕ) : ℤ) t := by
        apply integerStateAt_congr
        rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hcongr]
    rw [hrange, hfilter]
    simpa [Nat.cast_pow, card_stateNonabsorbedResidues] using hper
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hcomplR : (((Finset.range (2 ^ t)).filter
      (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t = absorbed)).card : ℝ) +
      (((Finset.range (2 ^ t)).filter
      (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t ≠ absorbed)).card : ℝ) = (2 : ℝ) ^ t := by
    exact_mod_cast hcompl
  rw [← hnonabs]
  field_simp [h2pos.ne']
  linarith

/-- **Asymptotic rate transfer of Proposition `pop:discrepancy`.**
If `√t · p_t → κ` and `2^t / N(t) → 0`, then on any family of intervals
`I(t) = [a(t), a(t) + N(t))`, `√t · #(I(t) ∩ B_t) / N(t) → κ`. -/
theorem absorption_discrepancy_rate_transfer (a N : ℕ → ℕ) (hN : ∀ t, 0 < N t)
    (s : ℕ) (D : ℤ) (κ : ℝ)
    (hsurv : Tendsto (fun t : ℕ => Real.sqrt t * pairSurvival t ⟨s, D⟩) atTop (𝓝 κ))
    (hwin : Tendsto (fun t : ℕ => (2 : ℝ) ^ t / (N t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => Real.sqrt t *
      ((((Finset.Ico (a t) (a t + N t)).filter
        (fun n : ℕ => integerStateAt s D (n : ℤ) t ≠ absorbed)).card : ℝ) / (N t : ℝ)))
      atTop (𝓝 κ) := by
  have hzero : Tendsto (fun t : ℕ =>
      Real.sqrt t * ((((Finset.Ico (a t) (a t + N t)).filter
        (fun n : ℕ => integerStateAt s D (n : ℤ) t ≠ absorbed)).card : ℝ) / (N t : ℝ)) -
      Real.sqrt t * pairSurvival t ⟨s, D⟩) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ (by simpa using hwin.mul hsurv)
    intro t
    have hdisc := exact_absorption_cylinder_discrepancy (hN t) (a t) t s D
    dsimp only at hdisc
    have hsqrt0 : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
    have hp_ge : 0 ≤ pairSurvival t ⟨s, D⟩ := by
      rw [← card_stateNonabsorbedResidues]; positivity
    have h1mp : 1 - pairSurvival t ⟨s, D⟩ ≤ 1 := by linarith
    have hNpos : (0 : ℝ) < (N t : ℝ) := by exact_mod_cast hN t
    have h2p_nn : 0 ≤ (2 : ℝ) ^ t * pairSurvival t ⟨s, D⟩ := mul_nonneg (by positivity) hp_ge
    calc
      ‖Real.sqrt t * ((((Finset.Ico (a t) (a t + N t)).filter
          (fun n : ℕ => integerStateAt s D (n : ℤ) t ≠ absorbed)).card : ℝ) / (N t : ℝ)) -
        Real.sqrt t * pairSurvival t ⟨s, D⟩‖
          = Real.sqrt t * |((((Finset.Ico (a t) (a t + N t)).filter
              (fun n : ℕ => integerStateAt s D (n : ℤ) t ≠ absorbed)).card : ℝ) / (N t : ℝ)) -
              pairSurvival t ⟨s, D⟩| := by
            rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt0]
      _ ≤ Real.sqrt t * ((2 : ℝ) ^ t * pairSurvival t ⟨s, D⟩ *
            (1 - pairSurvival t ⟨s, D⟩) / (N t : ℝ)) :=
            mul_le_mul_of_nonneg_left hdisc hsqrt0
      _ ≤ Real.sqrt t * ((2 : ℝ) ^ t * pairSurvival t ⟨s, D⟩ / (N t : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hsqrt0
            apply div_le_div_of_nonneg_right _ hNpos.le
            exact mul_le_of_le_one_right h2p_nn h1mp
      _ = ((2 : ℝ) ^ t / (N t : ℝ)) * (Real.sqrt t * pairSurvival t ⟨s, D⟩) := by ring
  simpa using hzero.add hsurv

/-! ## 4. Lemma `gaoexact:one`: exponentially sparse visits to one -/

/-- Ordinary Collatz parity word of length `j`: `true` for odd branch, `false` for even. -/
def ordinaryParityWord (x : ℕ) : ℕ → List Bool
  | 0 => []
  | j + 1 => decide (¬ Even x) :: ordinaryParityWord (Collatz.step x) j

/-- Boolean checker for having no two consecutive `true` (odd) steps. -/
def noConsecTrueBool : List Bool → Bool
  | [] => true
  | [_] => true
  | true :: true :: _ => false
  | false :: b :: rest => noConsecTrueBool (b :: rest)
  | true :: false :: rest => noConsecTrueBool (false :: rest)

/-- A Boolean word has no two consecutive `true` (odd) steps. -/
def NoConsecTrue (w : List Bool) : Prop := noConsecTrueBool w = true

instance decidableNoConsecTrue : DecidablePred NoConsecTrue :=
  fun w => inferInstanceAs (Decidable (noConsecTrueBool w = true))

/-- Every ordinary Collatz parity word has no consecutive odd steps. -/
theorem ordinaryParityWord_noConsecTrue (x j : ℕ) :
    NoConsecTrue (ordinaryParityWord x j) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      unfold NoConsecTrue
      simp only [ordinaryParityWord]
      by_cases hx : Even x
      · simp only [hx, not_true_eq_false, decide_false, noConsecTrueBool]
        exact ih (Collatz.step x)
      · have he : Even (Collatz.step x) := by
          simp only [Collatz.step, hx, ite_false]
          rw [Nat.even_iff] at hx ⊢
          omega
        simp only [hx, not_false_eq_true, decide_true, he, not_true_eq_false, decide_false,
          noConsecTrueBool]
        have hstep := ih (Collatz.step x)
        unfold NoConsecTrue at hstep
        simp only [ordinaryParityWord, he, not_true_eq_false, decide_false] at hstep
        exact hstep

/-- Ordinary Collatz is injective once the parity word is fixed. -/
theorem ordinary_step_injective_of_parity {x y : ℕ}
    (hp : Even x ↔ Even y) (hs : Collatz.step x = Collatz.step y) : x = y := by
  by_cases hx : Even x
  · have hy : Even y := hp.mp hx
    simp only [Collatz.step, hx, hy, ite_true] at hs
    rw [Nat.even_iff] at hx hy
    omega
  · have hy : ¬ Even y := fun h => hx (hp.mpr h)
    simp only [Collatz.step, hx, hy, ite_false] at hs
    omega

theorem ordinary_iterate_injective_of_word (j : ℕ) {x y : ℕ}
    (hw : ordinaryParityWord x j = ordinaryParityWord y j)
    (heq : Collatz.step^[j] x = Collatz.step^[j] y) : x = y := by
  induction j generalizing x y with
  | zero => simpa using heq
  | succ j ih =>
    simp only [ordinaryParityWord, List.cons.injEq] at hw
    have hp : Even x ↔ Even y := by
      have hdec := hw.1
      by_cases hx : Even x <;> by_cases hy : Even y
      · exact ⟨fun _ => hy, fun _ => hx⟩
      · simp [hx, hy] at hdec
      · simp [hx, hy] at hdec
      · exact ⟨fun h => absurd h hx, fun h => absurd h hy⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at heq
    have hstep := ih hw.2 heq
    exact ordinary_step_injective_of_parity hp hstep

/-- Exact count of no-consecutive-`true` words of length `j` is `F_{j+2}`. -/
def noConsecWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | j + 2 =>
    (noConsecWords (j + 1)).image (false :: ·) ∪
    (noConsecWords j).image (fun w => true :: false :: w)

theorem mem_noConsecWords_iff (j : ℕ) (w : List Bool) :
    w ∈ noConsecWords j ↔ w.length = j ∧ NoConsecTrue w := by
  induction j using Nat.strong_induction_on generalizing w with
  | ind j ih =>
    match j with
    | 0 =>
      simp only [noConsecWords, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
    | 1 =>
      simp only [noConsecWords, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩
      · rintro ⟨hl, _⟩
        match w with
        | [false] => left; rfl
        | [true] => right; rfl
        | [] => simp at hl
        | _ :: _ :: _ => simp at hl
    | j + 2 =>
      simp only [noConsecWords, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · obtain ⟨hl, hnc⟩ := (ih (j + 1) (by omega) u).mp hu
          refine ⟨by simp [hl], ?_⟩
          cases u with
          | nil => simp at hl
          | cons b rest => simpa [NoConsecTrue, noConsecTrueBool] using hnc
        · obtain ⟨hl, hnc⟩ := (ih j (by omega) u).mp hu
          refine ⟨by simp [hl], ?_⟩
          cases u with
          | nil => rfl
          | cons b rest => simpa [NoConsecTrue, noConsecTrueBool] using hnc
      · rintro ⟨hl, hnc⟩
        match w with
        | [] => simp at hl
        | [_] => simp at hl
        | false :: b :: rest =>
          left
          have hl' : (b :: rest).length = j + 1 := by
            simp only [List.length_cons] at hl ⊢; omega
          exact ⟨b :: rest, (ih (j + 1) (by omega) (b :: rest)).mpr
            ⟨hl', by simpa [NoConsecTrue, noConsecTrueBool] using hnc⟩, rfl⟩
        | true :: false :: rest =>
          right
          have hl' : rest.length = j := by simp at hl; omega
          refine ⟨rest, (ih j (by omega) rest).mpr ⟨hl', ?_⟩, rfl⟩
          cases rest with
          | nil => rfl
          | cons c rest' => simpa [NoConsecTrue, noConsecTrueBool] using hnc
        | true :: true :: _ => simp [NoConsecTrue, noConsecTrueBool] at hnc

theorem card_noConsecWords (j : ℕ) : (noConsecWords j).card = Nat.fib (j + 2) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => simp [noConsecWords]
    | 1 => decide
    | j + 2 =>
      rw [noConsecWords, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
          ih (j + 1) (by omega), ih j (by omega)]
        have hfib : Nat.fib (j + 2 + 2) = Nat.fib (j + 2) + Nat.fib (j + 1 + 2) := by
          have h := Nat.fib_add_two (n := j + 2)
          simpa [Nat.add_assoc] using h
        omega
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_image] at hw1 hw2
        obtain ⟨_, _, rfl⟩ := hw1
        obtain ⟨_, _, h⟩ := hw2
        cases h

/-- The unique positive preimage of `1` under one ordinary Collatz step is `2`. -/
theorem step_eq_one_iff {x : ℕ} (hx : 1 ≤ x) : Collatz.step x = 1 ↔ x = 2 := by
  constructor
  · intro h
    by_cases he : Even x
    · simp only [Collatz.step, he, ite_true] at h
      rw [Nat.even_iff] at he; omega
    · simp only [Collatz.step, he, ite_false] at h
      omega
  · rintro rfl; decide

/-- Sum identity `1 + ∑_{j=1}^k F_{j+1} = F_{k+3} - 1`. -/
theorem sum_fib_shift (k : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 k, Nat.fib (j + 1) = Nat.fib (k + 3) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hfib : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
      have h := Nat.fib_add_two (n := k + 2)
      simpa [Nat.add_assoc] using h
    have hpos : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
    have hsub : k + 1 + 1 = k + 2 := by omega
    rw [hsub]
    omega

/-- **Lemma `gaoexact:one` (Exponentially sparse visits to one).**
For every cutoff `M` and horizon `k`, the positive integers `1 ≤ x ≤ M` whose
ordinary Collatz trajectory visits `1` by time `k` number at most `F_{k+3} - 1`. -/
theorem sparse_visits_to_one (M k : ℕ) :
    ((Finset.Icc 1 M).filter (fun x => ∃ j ≤ k, Collatz.step^[j] x = 1)).card ≤
      Nat.fib (k + 3) - 1 := by
  classical
  let S := (Finset.Icc 1 M).filter (fun x => ∃ j ≤ k, Collatz.step^[j] x = 1)
  let fiber (j : ℕ) : Finset ℕ :=
    S.filter (fun x => Collatz.step^[j] x = 1 ∧ ∀ i < j, Collatz.step^[i] x ≠ 1)
  have hcover : S ⊆ (Finset.range (k + 1)).biUnion fiber := by
    intro x hx
    have hex : ∃ j ≤ k, Collatz.step^[j] x = 1 := (Finset.mem_filter.mp hx).2
    let j := Nat.find hex
    have hj_spec : j ≤ k ∧ Collatz.step^[j] x = 1 := Nat.find_spec hex
    have hj_min : ∀ i < j, Collatz.step^[i] x ≠ 1 := by
      intro i hi heq
      exact Nat.find_min hex hi ⟨hi.le.trans hj_spec.1, heq⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hx, hj_spec.2, hj_min⟩⟩
  have h0 : (fiber 0).card ≤ 1 := by
    have hsub : fiber 0 ⊆ {1} := by
      intro x hx
      have h1 := (Finset.mem_filter.mp hx).2.1
      simpa using h1
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsucc : ∀ j ∈ Finset.Icc 1 k, (fiber j).card ≤ Nat.fib (j + 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hinj : Set.InjOn (fun x => ordinaryParityWord x (j - 1)) (fiber j : Set ℕ) := by
      intro x hx y hy hword
      have hx1 : 1 ≤ x :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
      have hy1 : 1 ≤ y :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
      have hxj : Collatz.step^[j] x = 1 := (Finset.mem_filter.mp hx).2.1
      have hyj : Collatz.step^[j] y = 1 := (Finset.mem_filter.mp hy).2.1
      have hstep_pos : ∀ z t, 1 ≤ z → 1 ≤ Collatz.step^[t] z := by
        intro z t hz
        induction t with
        | zero => exact hz
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          by_cases he : Even (Collatz.step^[t] z)
          · simp only [Collatz.step, he, ite_true]
            rw [Nat.even_iff] at he; omega
          · simp only [Collatz.step, he, ite_false]; omega
      have hjm : j = (j - 1) + 1 := by omega
      rw [hjm, Function.iterate_succ_apply'] at hxj hyj
      have hx2 : Collatz.step^[j - 1] x = 2 :=
        (step_eq_one_iff (hstep_pos x (j - 1) hx1)).mp hxj
      have hy2 : Collatz.step^[j - 1] y = 2 :=
        (step_eq_one_iff (hstep_pos y (j - 1) hy1)).mp hyj
      exact ordinary_iterate_injective_of_word (j - 1) hword (hx2.trans hy2.symm)
    have hmaps : Set.MapsTo (fun x => ordinaryParityWord x (j - 1))
        (fiber j : Set ℕ) (noConsecWords (j - 1) : Set (List Bool)) := by
      intro x _
      rw [Finset.mem_coe, mem_noConsecWords_iff]
      refine ⟨?_, ordinaryParityWord_noConsecTrue x (j - 1)⟩
      have hlen : ∀ z m, (ordinaryParityWord z m).length = m := by
        intro z m; induction m generalizing z with
        | zero => rfl
        | succ m ih => simp [ordinaryParityWord, ih]
      exact hlen x (j - 1)
    calc (fiber j).card
        ≤ (noConsecWords (j - 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = Nat.fib (j - 1 + 2) := card_noConsecWords (j - 1)
      _ = Nat.fib (j + 1) := by congr 1; omega
  have hrange_split : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  calc S.card
      ≤ ((Finset.range (k + 1)).biUnion fiber).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range (k + 1), (fiber j).card := Finset.card_biUnion_le
    _ = (fiber 0).card + ∑ j ∈ Finset.Icc 1 k, (fiber j).card := by
        rw [hrange_split, Finset.sum_insert (by simp)]
    _ ≤ 1 + ∑ j ∈ Finset.Icc 1 k, Nat.fib (j + 1) :=
        Nat.add_le_add h0 (Finset.sum_le_sum hsucc)
    _ = Nat.fib (k + 3) - 1 := sum_fib_shift k

/-! ## 5. Proposition `gaoexact:adapter`: exact Gao Fibonacci adapter -/

/-- Complete-period balanced ordinary merger by time `k` (without the before-one filter). -/
def BalancedMergedBy (n k : ℕ) : Prop :=
  ∃ m ≤ k, Collatz.step^[m] n = Collatz.step^[m] (n + 1) ∧
    halvingCount n m = halvingCount (n + 1) m

/-- Complete-period ordinary balanced survival proportion `Q_k` on `[0, 2^k)`. -/
noncomputable def ordinarySurvivalProp (k : ℕ) : ℝ := by
  classical
  exact 1 - (((Finset.range (2 ^ k)).filter (fun n => BalancedMergedBy n k)).card : ℝ) /
    (2 : ℝ) ^ k

/-- **Proposition `gaoexact:adapter` (Exact Gao adapter).**
For every `k ≥ 1`, Gao's strict proportion `d̄_k = dyadicProportion k` satisfies
`0 ≤ (1 - d̄_k) - Q_k ≤ 2^{1 - k} F_{k + 3}`. -/
theorem exact_gao_adapter (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (1 - dyadicProportion k) - ordinarySurvivalProp k ∧
    (1 - dyadicProportion k) - ordinarySurvivalProp k ≤
      2 * (Nat.fib (k + 3) : ℝ) / (2 : ℝ) ^ k := by
  classical
  set S_strict := (Finset.Ioo 0 (2 ^ k - 1)).filter (fun n => StrictBy n k)
  set S_bal := (Finset.range (2 ^ k)).filter (fun n => BalancedMergedBy n k)
  have hdyadic : dyadicProportion k = (S_strict.card : ℝ) / (2 : ℝ) ^ k := by
    unfold dyadicProportion
    rw [Terras.natCount_eq_count, Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range (2 ^ k - 1)).filter (fun n => n ∈ {m : ℕ | StrictBy m k}) =
        S_strict := by
      ext n
      simp only [S_strict, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hn, hs⟩; exact ⟨⟨hs.1, hn⟩, hs⟩
      · rintro ⟨⟨_, hn⟩, hs⟩; exact ⟨hn, hs⟩
    rw [hfilt, zpow_neg, zpow_natCast, inv_mul_eq_div]
  have hsub : S_strict ⊆ S_bal := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioo] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    obtain ⟨_, m, hm, heq, hhalv, _⟩ := hn.2
    exact ⟨m, hm, heq, hhalv⟩
  have hle : S_strict.card ≤ S_bal.card := Finset.card_le_card hsub
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let V := (Finset.Icc 1 (2 ^ k)).filter (fun x => ∃ j ≤ k, Collatz.step^[j] x = 1)
  let Vpred := V.image (fun x => x - 1)
  have hdiff_cover : S_bal \ S_strict ⊆ ({0, 2 ^ k - 1} : Finset ℕ) ∪ V ∪ Vpred := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    obtain ⟨hbal, hnotstrict⟩ := hn
    rw [Finset.mem_filter, Finset.mem_range] at hbal
    obtain ⟨hn_lt, m, hm, heq, hhalv⟩ := hbal
    by_cases h0 : n = 0
    · subst h0; simp
    by_cases htop : n = 2 ^ k - 1
    · subst htop; simp
    have hn_ioo : n ∈ Finset.Ioo 0 (2 ^ k - 1) := by
      rw [Finset.mem_Ioo]; omega
    have hnot : ¬ StrictBy n k := fun hs => hnotstrict (Finset.mem_filter.mpr ⟨hn_ioo, hs⟩)
    have hpos_iter : ∀ z j, 1 ≤ z → 1 ≤ Collatz.step^[j] z := by
      intro z j hz
      induction j with
      | zero => exact hz
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        by_cases he : Even (Collatz.step^[j] z)
        · simp only [Collatz.step, he, ite_true]; rw [Nat.even_iff] at he; omega
        · simp only [Collatz.step, he, ite_false]; omega
    have hex_one : (∃ j ≤ k, Collatz.step^[j] n = 1) ∨
        (∃ j ≤ k, Collatz.step^[j] (n + 1) = 1) := by
      by_contra hno
      push Not at hno
      apply hnot
      refine ⟨by omega, m, hm, heq, hhalv, ?_⟩
      intro j hj
      have h1 := hpos_iter n j (by omega)
      have h2 := hpos_iter (n + 1) j (by omega)
      have hne1 := hno.1 j (hj.trans hm)
      have hne2 := hno.2 j (hj.trans hm)
      omega
    rcases hex_one with h1 | h2
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1⟩
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨n + 1, ?_, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩
  have hVcard : V.card ≤ Nat.fib (k + 3) - 1 := sparse_visits_to_one (2 ^ k) k
  have hVpred : Vpred.card ≤ V.card := Finset.card_image_le
  have hpair : ({0, 2 ^ k - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  have hfib_pos : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
  have hsdiff_card : (S_bal \ S_strict).card ≤ 2 * Nat.fib (k + 3) := by
    calc (S_bal \ S_strict).card
        ≤ (({0, 2 ^ k - 1} : Finset ℕ) ∪ V ∪ Vpred).card := Finset.card_le_card hdiff_cover
      _ ≤ (({0, 2 ^ k - 1} : Finset ℕ) ∪ V).card + Vpred.card := Finset.card_union_le _ _
      _ ≤ ({0, 2 ^ k - 1} : Finset ℕ).card + V.card + Vpred.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 + (Nat.fib (k + 3) - 1) + (Nat.fib (k + 3) - 1) := by omega
      _ = 2 * Nat.fib (k + 3) := by omega
  have hsub_eq : S_bal.card - S_strict.card = (S_bal \ S_strict).card := by
    rw [Finset.card_sdiff_of_subset hsub]
  have hdiff_R : (1 - dyadicProportion k) - ordinarySurvivalProp k =
      ((S_bal.card - S_strict.card : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    rw [hdyadic, ordinarySurvivalProp, Nat.cast_sub hle]
    ring
  rw [hdiff_R]
  refine ⟨by positivity, ?_⟩
  rw [hsub_eq]
  apply div_le_div_of_nonneg_right _ h2pos.le
  exact_mod_cast hsdiff_card

/-- Elementary exponential upper bound `F_n ≤ (7/4)^n` for all `n`. -/
theorem fib_le_seven_fourths_pow (n : ℕ) : (Nat.fib n : ℝ) ≤ (7 / 4 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | n + 2 =>
      rw [Nat.fib_add_two, Nat.cast_add]
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      have hpow : (7 / 4 : ℝ) ^ n + (7 / 4 : ℝ) ^ (n + 1) ≤ (7 / 4 : ℝ) ^ (n + 2) := by
        have hpos : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ n := by positivity
        nlinarith [show (7 / 4 : ℝ) ^ (n + 1) = (7 / 4 : ℝ) * (7 / 4 : ℝ) ^ n by ring,
          show (7 / 4 : ℝ) ^ (n + 2) = (49 / 16 : ℝ) * (7 / 4 : ℝ) ^ n by ring]
      linarith

/-- The Fibonacci adapter error vanishes even after multiplying by `√k`. -/
theorem gao_adapter_error_tendsto_zero :
    Tendsto (fun k : ℕ => Real.sqrt k * (2 * (Nat.fib (k + 3) : ℝ) / (2 : ℝ) ^ k))
      atTop (𝓝 0) := by
  have hgeom : Tendsto (fun k : ℕ =>
      (2 * (7 / 4 : ℝ) ^ 3) * ((k : ℝ) * (7 / 8 : ℝ) ^ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) * (7 / 8 : ℝ) ^ k) atTop (𝓝 0) := by
      have h := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := (7 / 8 : ℝ))
        (by norm_num) (by norm_num)
      simpa using h
    simpa using h1.const_mul (2 * (7 / 4 : ℝ) ^ 3)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) hgeom
  have hfib := fib_le_seven_fourths_pow (k + 3)
  have hsqrt : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    rcases k with _ | k
    · simp
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = ((k + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
  have hdiv : (7 / 4 : ℝ) ^ (k + 3) / (2 : ℝ) ^ k = (7 / 4 : ℝ) ^ 3 * (7 / 8 : ℝ) ^ k := by
    rw [pow_add, mul_div_right_comm, ← div_pow]
    norm_num
    ring
  calc
    Real.sqrt k * (2 * (Nat.fib (k + 3) : ℝ) / (2 : ℝ) ^ k)
        ≤ (k : ℝ) * (2 * (7 / 4 : ℝ) ^ (k + 3) / (2 : ℝ) ^ k) := by
          apply mul_le_mul hsqrt _ (by positivity) (Nat.cast_nonneg k)
          apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * (7 / 4 : ℝ) ^ 3) * ((k : ℝ) * (7 / 8 : ℝ) ^ k) := by
          rw [mul_div_assoc, hdiv]; ring

/-- Rate transfer for Proposition `gaoexact:adapter`: `√k Q_k → β ⟹ √k (1 - d̄_k) → β`. -/
theorem gao_adapter_rate_transfer {β : ℝ}
    (hQ : Tendsto (fun k : ℕ => Real.sqrt k * ordinarySurvivalProp k) atTop (𝓝 β)) :
    Tendsto (fun k : ℕ => Real.sqrt k * (1 - dyadicProportion k)) atTop (𝓝 β) := by
  have hdiff : Tendsto (fun k : ℕ =>
      Real.sqrt k * (1 - dyadicProportion k) - Real.sqrt k * ordinarySurvivalProp k)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ gao_adapter_error_tendsto_zero
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [← mul_sub]
      exact mul_nonneg (Real.sqrt_nonneg _) (exact_gao_adapter k hk).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (exact_gao_adapter k hk).2 (Real.sqrt_nonneg _)
  simpa using hdiff.add hQ

/-! ## 6. Proposition `prop:tripling-shell`: sharp dyadic-shell count for `(n, 3n)` -/

theorem shortcutZ_iterate_natCast (k n : ℕ) :
    shortcutZ^[k] (n : ℤ) = (Collatz.shortcutStep^[k] n : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, shortcutZ_natCast]

/-- Exact affine iterate formula for `shortcutStep` with the sharp remainder
bound `3 * c < 3 ^ s * 2 ^ k`. -/
theorem shortcut_affine_with_bound (k n : ℕ) :
    ∃ c : ℕ, 2 ^ k * (Collatz.shortcutStep^[k] n) =
      3 ^ (oddCountZ k (n : ℤ)) * n + c ∧
      3 * c < 3 ^ (oddCountZ k (n : ℤ)) * 2 ^ k := by
  induction k generalizing n with
  | zero =>
    refine ⟨0, by simp [oddCountZ], by simp [oddCountZ]⟩
  | succ k ih =>
    obtain ⟨c, haff, hbd⟩ := ih (Collatz.shortcutStep n)
    have hcast : shortcutZ (n : ℤ) = (Collatz.shortcutStep n : ℤ) := shortcutZ_natCast n
    have hp : ((n : ℤ) % 2 = 0) ↔ Even n := by
      rw [Nat.even_iff]
      change ((n % 2 : ℕ) : ℤ) = 0 ↔ n % 2 = 0
      exact Int.natCast_eq_zero
    rw [Function.iterate_succ_apply]
    by_cases hn : Even n
    · have hb : oddBitZ (n : ℤ) = 0 := by simp [oddBitZ, parityZ_eq_false (hp.mpr hn)]
      have hs : oddCountZ (k + 1) (n : ℤ) = oddCountZ k (Collatz.shortcutStep n : ℤ) := by
        simp [oddCountZ, hb, hcast]
      have hstep : 2 * Collatz.shortcutStep n = n := by
        simp only [Collatz.shortcutStep, hn, ite_true]
        rw [Nat.even_iff] at hn; omega
      refine ⟨2 * c, ?_, ?_⟩
      · rw [hs]
        calc 2 ^ (k + 1) * Collatz.shortcutStep^[k] (Collatz.shortcutStep n)
            = 2 * (2 ^ k * Collatz.shortcutStep^[k] (Collatz.shortcutStep n)) := by
              rw [pow_succ]; ring
          _ = 2 * (3 ^ oddCountZ k (Collatz.shortcutStep n : ℤ) * Collatz.shortcutStep n + c) := by
              rw [haff]
          _ = 3 ^ oddCountZ k (Collatz.shortcutStep n : ℤ) * (2 * Collatz.shortcutStep n) + 2 * c := by
              ring
          _ = 3 ^ oddCountZ k (Collatz.shortcutStep n : ℤ) * n + 2 * c := by rw [hstep]
      · rw [hs, pow_succ]
        nlinarith
    · have hb : oddBitZ (n : ℤ) = 1 := by
        simp [oddBitZ, parityZ_eq_true (fun hz => hn (hp.mp hz))]
      have hs : oddCountZ (k + 1) (n : ℤ) = 1 + oddCountZ k (Collatz.shortcutStep n : ℤ) := by
        simp [oddCountZ, hb, hcast]
      have hstep : 2 * Collatz.shortcutStep n = 3 * n + 1 := by
        simp only [Collatz.shortcutStep, hn, ite_false]
        rw [Nat.even_iff] at hn; omega
      set s' := oddCountZ k (Collatz.shortcutStep n : ℤ)
      refine ⟨3 ^ s' + 2 * c, ?_, ?_⟩
      · rw [hs, pow_add, pow_one]
        calc 2 ^ (k + 1) * Collatz.shortcutStep^[k] (Collatz.shortcutStep n)
            = 2 * (2 ^ k * Collatz.shortcutStep^[k] (Collatz.shortcutStep n)) := by
              rw [pow_succ]; ring
          _ = 2 * (3 ^ s' * Collatz.shortcutStep n + c) := by rw [haff]
          _ = 3 ^ s' * (2 * Collatz.shortcutStep n) + 2 * c := by ring
          _ = 3 ^ s' * (3 * n + 1) + 2 * c := by rw [hstep]
          _ = 3 ^ (1 + s') * n + (3 ^ s' + 2 * c) := by rw [pow_add, pow_one]; ring
      · rw [hs, pow_add, pow_one, pow_succ]
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have h3s : 1 ≤ 3 ^ s' := Nat.one_le_pow s' 3 (by decide)
        nlinarith

/-- **Proposition `prop:tripling-shell` (Pointwise exact cylinder criterion).**
For every `k ≥ 1` and `n ≥ 2^k`, numerical meeting `T^k(n) = T^k(3n)` holds if
and only if the depth-`k` cylinder of `n` is absorbed from state `(1, 0)`. -/
theorem tripling_eq_iff_absorbed (k n : ℕ) (hn : 2 ^ k ≤ n) :
    Collatz.shortcutStep^[k] n = Collatz.shortcutStep^[k] (3 * n) ↔
      integerStateAt 1 0 (n : ℤ) k = absorbed := by
  constructor
  · intro heq
    obtain ⟨ce, haffe, hbde⟩ := shortcut_affine_with_bound k n
    obtain ⟨cf, hafff, hbdf⟩ := shortcut_affine_with_bound k (3 * n)
    set s := oddCountZ k (n : ℤ)
    set b := oddCountZ k ((3 * n : ℕ) : ℤ)
    have hmul : 3 ^ s * n + ce = 3 ^ (b + 1) * n + cf := by
      calc 3 ^ s * n + ce
          = 2 ^ k * Collatz.shortcutStep^[k] n := haffe.symm
        _ = 2 ^ k * Collatz.shortcutStep^[k] (3 * n) := by rw [heq]
        _ = 3 ^ b * (3 * n) + cf := hafff
        _ = 3 ^ (b + 1) * n + cf := by rw [pow_succ]; ring
    have hsb : s = b + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : s ≤ b := by omega
        have h3le : 3 ^ s ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hle
        have h3b1 : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [pow_succ]; ring
        have hsn : 3 ^ s * 2 ^ k ≤ 3 ^ s * n := Nat.mul_le_mul_left _ hn
        have hbn : 3 ^ s * n ≤ 3 ^ b * n := Nat.mul_le_mul_right n h3le
        nlinarith
      · have hle : b + 2 ≤ s := by omega
        have h3le : 3 ^ (b + 2) ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hle
        have h3b2 : 3 ^ (b + 2) = 9 * 3 ^ b := by rw [pow_succ, pow_succ]; ring
        have h3b1 : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [pow_succ]; ring
        have hbn : 3 ^ b * 2 ^ k ≤ 3 ^ b * n := Nat.mul_le_mul_left _ hn
        have hsn : 3 ^ (b + 2) * n ≤ 3 ^ s * n := Nat.mul_le_mul_right n h3le
        nlinarith
    have hsign := signedLevel_eq_oddCount_difference (initialConfiguration 1 0 (n : ℤ)) k
    have hright : (initialConfiguration 1 0 (n : ℤ)).right = ((3 * n : ℕ) : ℤ) := by
      simp [initialConfiguration, Configuration.right, Configuration.other]
    have hleft : (initialConfiguration 1 0 (n : ℤ)).left = (n : ℤ) := by
      simp [initialConfiguration, Configuration.left]
    have hinit : (initialConfiguration 1 0 (n : ℤ)).signedLevel = 1 := by
      simp [initialConfiguration, Configuration.signedLevel]
    rw [hright, hleft, hinit] at hsign
    have hsign0 : (configurationAt 1 0 (n : ℤ) k).signedLevel = 0 := by
      change (configurationStep^[k] (initialConfiguration 1 0 (n : ℤ))).signedLevel = 0
      rw [hsign]
      have hsbZ : (s : ℤ) = (b : ℤ) + 1 := by exact_mod_cast hsb
      omega
    have hlev0 : (configurationAt 1 0 (n : ℤ) k).state.level = 0 := by
      unfold Configuration.signedLevel at hsign0
      cases hrev : (configurationAt 1 0 (n : ℤ) k).reversed <;>
        simp only [hrev, Bool.false_eq_true, ite_true, ite_false] at hsign0 <;> omega
    have hlr : (configurationAt 1 0 (n : ℤ) k).left = (configurationAt 1 0 (n : ℤ) k).right := by
      change (configurationStep^[k] (initialConfiguration 1 0 (n : ℤ))).left =
        (configurationStep^[k] (initialConfiguration 1 0 (n : ℤ))).right
      rw [configuration_iterate_left, configuration_iterate_right, hleft, hright,
        shortcutZ_iterate_natCast, shortcutZ_iterate_natCast, heq]
    have hoff0 : (configurationAt 1 0 (n : ℤ) k).state.offset = 0 := by
      unfold Configuration.left Configuration.right Configuration.other at hlr
      rw [hlev0, pow_zero, one_mul] at hlr
      cases hrev : (configurationAt 1 0 (n : ℤ) k).reversed <;>
        simp only [hrev, Bool.false_eq_true, ite_true, ite_false] at hlr <;> omega
    change (configurationAt 1 0 (n : ℤ) k).state = ⟨0, 0⟩
    cases hs_eq : (configurationAt 1 0 (n : ℤ) k).state with
    | mk lv off =>
      rw [hs_eq] at hlev0 hoff0
      simp only at hlev0 hoff0
      subst hlev0; subst hoff0; rfl
  · intro habs
    have heqZ := absorption_shortcut_eq 1 0 (n : ℤ) k habs
    simp only [pow_one, add_zero] at heqZ
    have h3n : 3 * (n : ℤ) = ((3 * n : ℕ) : ℤ) := by push_cast; ring
    rw [h3n, shortcutZ_iterate_natCast, shortcutZ_iterate_natCast] at heqZ
    exact_mod_cast heqZ

/-- **Proposition `prop:tripling-shell` (Exact dyadic-shell count).**
On the complete dyadic shell `(2^k, 2^{k+1}]`,
`#{n ∈ (2^k, 2^{k+1}] : T^k(n) ≠ T^k(3n)} = 2^k · P_{(1,0)}(A > k)`. -/
theorem tripling_dyadic_shell_exact_count (k : ℕ) :
    (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter
      (fun n : ℕ => Collatz.shortcutStep^[k] n ≠ Collatz.shortcutStep^[k] (3 * n))).card : ℝ) =
      (2 : ℝ) ^ k * pairSurvival k ⟨1, 0⟩ := by
  have hQ : 0 < 2 ^ k := by positivity
  have hIco : Finset.Ioc (2 ^ k) (2 ^ (k + 1)) = Finset.Ico (2 ^ k + 1) (2 ^ k + 1 + 2 ^ k) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico, pow_succ]
    omega
  have hfilter : (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter
      (fun n : ℕ => Collatz.shortcutStep^[k] n ≠ Collatz.shortcutStep^[k] (3 * n)) =
      (Finset.Ico (2 ^ k + 1) (2 ^ k + 1 + 2 ^ k)).filter
      (fun n : ℕ => (n : ZMod (2 ^ k)) ∈ stateNonabsorbedResidues k 1 0) := by
    rw [hIco]
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, stateNonabsorbedResidues,
      Finset.mem_univ, true_and]
    refine and_congr_right fun hn => ?_
    rw [ne_eq, tripling_eq_iff_absorbed k n (by omega)]
    have hcongr : integerStateAt 1 0 (n : ℤ) k =
        integerStateAt 1 0 (((n : ZMod (2 ^ k)).val : ℕ) : ℤ) k := by
      apply integerStateAt_congr
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcongr]
  rw [hfilter, card_filter_Ico_complete_period hQ (stateNonabsorbedResidues k 1 0) (2 ^ k + 1)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [← card_stateNonabsorbedResidues k 1 0]
  field_simp [h2pos.ne']

/-- One shortcut step loses at most a factor of `2`. -/
theorem le_two_mul_shortcutStep (n : ℕ) : n ≤ 2 * Collatz.shortcutStep n := by
  by_cases hn : Even n
  · simp only [Collatz.shortcutStep, hn, ite_true]; rw [Nat.even_iff] at hn; omega
  · simp only [Collatz.shortcutStep, hn, ite_false]; omega

theorem le_pow_mul_shortcutIterate (n i : ℕ) :
    n ≤ 2 ^ i * Collatz.shortcutStep^[i] n := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc n ≤ 2 ^ i * Collatz.shortcutStep^[i] n := ih
      _ ≤ 2 ^ i * (2 * Collatz.shortcutStep (Collatz.shortcutStep^[i] n)) :=
        Nat.mul_le_mul_left _ (le_two_mul_shortcutStep _)
      _ = 2 ^ (i + 1) * Collatz.shortcutStep^[i + 1] n := by
        rw [Function.iterate_succ_apply', pow_succ]; ring

/-- If `n > 2^k` and `T^k(n) = T^k(3n)`, neither trajectory visits `1` before step `k`,
so `n` and `3n` have the exact same hitting-time set of `1`. -/
theorem tripling_same_hit_one_set {k n : ℕ} (hn : 2 ^ k < n)
    (heq : Collatz.shortcutStep^[k] n = Collatz.shortcutStep^[k] (3 * n)) :
    ∀ t : ℕ, Collatz.shortcutStep^[t] n = 1 ↔ Collatz.shortcutStep^[t] (3 * n) = 1 := by
  intro t
  by_cases ht : t < k
  · have hpow : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) ht.le
    have hgt1 : 1 < Collatz.shortcutStep^[t] n := by
      by_contra hle
      have h1 : Collatz.shortcutStep^[t] n ≤ 1 := by omega
      have h2 := le_pow_mul_shortcutIterate n t
      have h3 : 2 ^ t * Collatz.shortcutStep^[t] n ≤ 2 ^ t * 1 := Nat.mul_le_mul_left _ h1
      omega
    have hgt2 : 1 < Collatz.shortcutStep^[t] (3 * n) := by
      by_contra hle
      have h1 : Collatz.shortcutStep^[t] (3 * n) ≤ 1 := by omega
      have h2 := le_pow_mul_shortcutIterate (3 * n) t
      have h3 : 2 ^ t * Collatz.shortcutStep^[t] (3 * n) ≤ 2 ^ t * 1 := Nat.mul_le_mul_left _ h1
      omega
    omega
  · have hge : k ≤ t := Nat.le_of_not_lt ht
    have hsame := iterate_eq_of_eq_at_le Collatz.shortcutStep n (3 * n) hge heq
    rw [hsame]

/-! ## 7. Section 9: Finite block counts and synchronized descent transfers -/

/-- **Lemma `pop:blockcounts` (Part 1: adjacent-edge block defect count).**
On any interval `I = [a, a + N)` of `N ≥ 1` positive anchors, the number of
anchors whose block `n, ..., n + H` has at least one unabsorbed adjacent edge at
horizon `h` is at most `H * (N * S_h(1) + 2^h * S_h(1) * (1 - S_h(1)))`, and
every other anchor synchronizes its whole block at ordinary time `2h` and all
later times. -/
theorem finite_block_adjacent_defect_count {N : ℕ} (hN : 0 < N)
    (a H h : ℕ) :
    let S := pairSurvival h ⟨0, 1⟩
    let bad := (Finset.Ico a (a + N)).filter
      (fun n : ℕ => ∃ d < H, integerStateAt 0 1 ((n + d : ℕ) : ℤ) h ≠ absorbed)
    (bad.card : ℝ) ≤ (H : ℝ) * ((N : ℝ) * S + (2 : ℝ) ^ h * S * (1 - S)) := by
  classical
  dsimp only
  set S := pairSurvival h ⟨0, 1⟩
  let edgeBad (d : ℕ) := (Finset.Ico a (a + N)).filter
    (fun n : ℕ => integerStateAt 0 1 ((n + d : ℕ) : ℤ) h ≠ absorbed)
  have hcover : (Finset.Ico a (a + N)).filter
      (fun n : ℕ => ∃ d < H, integerStateAt 0 1 ((n + d : ℕ) : ℤ) h ≠ absorbed) ⊆
      (Finset.range H).biUnion edgeBad := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, d, hdH, hne⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hdH,
      Finset.mem_filter.mpr ⟨hnI, hne⟩⟩
  have hedge : ∀ d ∈ Finset.range H,
      ((edgeBad d).card : ℝ) ≤ (N : ℝ) * S + (2 : ℝ) ^ h * S * (1 - S) := by
    intro d _
    have hshift : (edgeBad d).card =
        ((Finset.Ico (a + d) (a + d + N)).filter
          (fun m : ℕ => integerStateAt 0 1 (m : ℤ) h ≠ absorbed)).card := by
      refine Finset.card_bij (fun n _ => n + d) ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro x _ y _ hxy; omega
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Ico] at hm
        refine ⟨m - d, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨by omega, by simpa [show m - d + d = m by omega] using hm.2⟩
    rw [hshift]
    have hdisc := (abs_le.mp (exact_absorption_cylinder_discrepancy hN (a + d) h 0 1)).2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hmul := mul_le_mul_of_nonneg_right hdisc hNpos.le
    have h1 : ((((Finset.Ico (a + d) (a + d + N)).filter
        (fun m : ℕ => integerStateAt 0 1 (m : ℤ) h ≠ absorbed)).card : ℝ) / (N : ℝ) - S) *
          (N : ℝ) =
        (((Finset.Ico (a + d) (a + d + N)).filter
          (fun m : ℕ => integerStateAt 0 1 (m : ℤ) h ≠ absorbed)).card : ℝ) - (N : ℝ) * S := by
      field_simp [hNpos.ne']
    have h2 : ((2 : ℝ) ^ h * S * (1 - S) / (N : ℝ)) * (N : ℝ) =
        (2 : ℝ) ^ h * S * (1 - S) := by
      field_simp [hNpos.ne']
    linarith
  have hsum_nat : ((Finset.Ico a (a + N)).filter
      (fun n : ℕ => ∃ d < H, integerStateAt 0 1 ((n + d : ℕ) : ℤ) h ≠ absorbed)).card ≤
      ∑ d ∈ Finset.range H, (edgeBad d).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc
    (((Finset.Ico a (a + N)).filter
      (fun n : ℕ => ∃ d < H, integerStateAt 0 1 ((n + d : ℕ) : ℤ) h ≠ absorbed)).card : ℝ)
        ≤ ∑ d ∈ Finset.range H, ((edgeBad d).card : ℝ) := by exact_mod_cast hsum_nat
    _ ≤ ∑ _d ∈ Finset.range H, ((N : ℝ) * S + (2 : ℝ) ^ h * S * (1 - S)) :=
        Finset.sum_le_sum hedge
    _ = (H : ℝ) * ((N : ℝ) * S + (2 : ℝ) ^ h * S * (1 - S)) := by
        simp [Finset.sum_const]; ring

/-- **Lemma `pop:blockcounts` (Part 2: average offset disagreement bound).**
For `a ≥ 1`, `N ≥ 1`, `H ≥ 1`, `h ≥ 1`, let `r_{H,h}(n)` be the fraction of
offsets `0 ≤ d < H` with `C^{2h}(n + d) ≠ C^{2h}(n)`. Then its average over
`I = [a, a + N)` is bounded by `(1/H) ∑_{d=1}^{H-1} S_h(d) + 2^h / N`. -/
theorem finite_block_average_disagreement {a N H : ℕ} (ha : 1 ≤ a) (hN : 0 < N)
    (hH : 0 < H) (h : ℕ) :
    let r : ℕ → ℝ := fun n =>
      (((Finset.range H).filter (fun d => Collatz.step^[2 * h] (n + d) ≠
        Collatz.step^[2 * h] n)).card : ℝ) / (H : ℝ)
    (∑ n ∈ Finset.Ico a (a + N), r n) / (N : ℝ) ≤
      (∑ d ∈ Finset.Ico 1 H, pairSurvival h ⟨0, (d : ℤ)⟩) / (H : ℝ) +
        (2 : ℝ) ^ h / (N : ℝ) := by
  classical
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hswap : ∑ n ∈ Finset.Ico a (a + N),
      (((Finset.range H).filter (fun d => Collatz.step^[2 * h] (n + d) ≠
        Collatz.step^[2 * h] n)).card : ℝ) =
      ∑ d ∈ Finset.range H,
        (((Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + d) ≠
          Collatz.step^[2 * h] n)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  have hd0 : ((Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + 0) ≠
      Collatz.step^[2 * h] n)).card = 0 := by simp
  have hrange : Finset.range H = insert 0 (Finset.Ico 1 H) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hd_bound : ∀ d ∈ Finset.Ico 1 H,
      (((Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + d) ≠
        Collatz.step^[2 * h] n)).card : ℝ) ≤
      (N : ℝ) * pairSurvival h ⟨0, (d : ℤ)⟩ + (2 : ℝ) ^ h := by
    intro d _
    have hsub : (Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + d) ≠
        Collatz.step^[2 * h] n) ⊆
        (Finset.Ico a (a + N)).filter
          (fun n : ℕ => integerStateAt 0 (d : ℤ) (n : ℤ) h ≠ absorbed) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, fun habs => hn.2 ?_⟩
      have hn1 : 1 ≤ n := ha.trans (Finset.mem_Ico.mp hn.1).1
      obtain ⟨m, hm, heq⟩ := absorption_same_clock (d : ℤ) (n : ℤ) h
        (by exact_mod_cast hn1) (by omega) habs
      have hcast : ((n : ℤ) + (d : ℤ)).toNat = n + d := by
        have : (n : ℤ) + (d : ℤ) = ((n + d : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      rw [Int.toNat_natCast, hcast] at heq
      exact (iterate_eq_of_eq_at_le Collatz.step n (n + d) hm heq).symm
    have hdisc := (abs_le.mp (exact_absorption_cylinder_discrepancy hN a h 0 (d : ℤ))).2
    have hp_le : pairSurvival h ⟨0, (d : ℤ)⟩ ≤ 1 := by
      rw [← card_stateNonabsorbedResidues]
      have hc : (stateNonabsorbedResidues h 0 (d : ℤ)).card ≤ 2 ^ h :=
        (Finset.card_le_univ _).trans_eq (ZMod.card (2 ^ h))
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
    have hp_ge : 0 ≤ pairSurvival h ⟨0, (d : ℤ)⟩ := by
      rw [← card_stateNonabsorbedResidues]; positivity
    have hprod : pairSurvival h ⟨0, (d : ℤ)⟩ * (1 - pairSurvival h ⟨0, (d : ℤ)⟩) ≤ 1 := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hdisc hNpos.le
    have hcard_le : (((Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + d) ≠
        Collatz.step^[2 * h] n)).card : ℝ) ≤
        (((Finset.Ico a (a + N)).filter
          (fun n : ℕ => integerStateAt 0 (d : ℤ) (n : ℤ) h ≠ absorbed)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h1 : ((((Finset.Ico a (a + N)).filter
        (fun n : ℕ => integerStateAt 0 (d : ℤ) (n : ℤ) h ≠ absorbed)).card : ℝ) / (N : ℝ) -
        pairSurvival h ⟨0, (d : ℤ)⟩) * (N : ℝ) =
        (((Finset.Ico a (a + N)).filter
          (fun n : ℕ => integerStateAt 0 (d : ℤ) (n : ℤ) h ≠ absorbed)).card : ℝ) -
        (N : ℝ) * pairSurvival h ⟨0, (d : ℤ)⟩ := by field_simp [hNpos.ne']
    have h2 : ((2 : ℝ) ^ h * pairSurvival h ⟨0, (d : ℤ)⟩ *
        (1 - pairSurvival h ⟨0, (d : ℤ)⟩) / (N : ℝ)) * (N : ℝ) =
        (2 : ℝ) ^ h * (pairSurvival h ⟨0, (d : ℤ)⟩ *
          (1 - pairSurvival h ⟨0, (d : ℤ)⟩)) := by
      field_simp [hNpos.ne']
    have h3 : (2 : ℝ) ^ h * (pairSurvival h ⟨0, (d : ℤ)⟩ *
        (1 - pairSurvival h ⟨0, (d : ℤ)⟩)) ≤ (2 : ℝ) ^ h := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ h by positivity]
    linarith
  have hsum_le : ∑ d ∈ Finset.Ico 1 H,
      (((Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + d) ≠
        Collatz.step^[2 * h] n)).card : ℝ) ≤
      (N : ℝ) * (∑ d ∈ Finset.Ico 1 H, pairSurvival h ⟨0, (d : ℤ)⟩) +
        (H : ℝ) * (2 : ℝ) ^ h := by
    calc
      ∑ d ∈ Finset.Ico 1 H,
        (((Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + d) ≠
          Collatz.step^[2 * h] n)).card : ℝ)
          ≤ ∑ d ∈ Finset.Ico 1 H,
            ((N : ℝ) * pairSurvival h ⟨0, (d : ℤ)⟩ + (2 : ℝ) ^ h) :=
            Finset.sum_le_sum hd_bound
      _ = (N : ℝ) * (∑ d ∈ Finset.Ico 1 H, pairSurvival h ⟨0, (d : ℤ)⟩) +
            ((Finset.Ico 1 H).card : ℝ) * (2 : ℝ) ^ h := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (∑ d ∈ Finset.Ico 1 H, pairSurvival h ⟨0, (d : ℤ)⟩) +
            (H : ℝ) * (2 : ℝ) ^ h := by
            have hcard : (Finset.Ico 1 H).card ≤ H := by simp
            have hcardR : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by exact_mod_cast hcard
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ h by positivity]
  calc
    (∑ n ∈ Finset.Ico a (a + N),
        (((Finset.range H).filter (fun d => Collatz.step^[2 * h] (n + d) ≠
          Collatz.step^[2 * h] n)).card : ℝ) / (H : ℝ)) / (N : ℝ)
        = (∑ n ∈ Finset.Ico a (a + N),
            (((Finset.range H).filter (fun d => Collatz.step^[2 * h] (n + d) ≠
              Collatz.step^[2 * h] n)).card : ℝ)) / ((H : ℝ) * (N : ℝ)) := by
          rw [← Finset.sum_div, div_div]
    _ = (∑ d ∈ Finset.Ico 1 H,
          (((Finset.Ico a (a + N)).filter (fun n : ℕ => Collatz.step^[2 * h] (n + d) ≠
            Collatz.step^[2 * h] n)).card : ℝ)) / ((H : ℝ) * (N : ℝ)) := by
          rw [hswap, hrange, Finset.sum_insert (by simp), hd0, Nat.cast_zero, zero_add]
    _ ≤ ((N : ℝ) * (∑ d ∈ Finset.Ico 1 H, pairSurvival h ⟨0, (d : ℤ)⟩) +
          (H : ℝ) * (2 : ℝ) ^ h) / ((H : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = (∑ d ∈ Finset.Ico 1 H, pairSurvival h ⟨0, (d : ℤ)⟩) / (H : ℝ) +
          (2 : ℝ) ^ h / (N : ℝ) := by
          field_simp [hHpos.ne', hNpos.ne']

/-- **Lemma `descent:transfer` (Deterministic early-merger witness transfer).**
If a block `D` of offsets has merged with anchor `n` by ordinary time `m`, and
`v ≤ n / 2^m`, then any ordinary witness `C^t(n) < v` automatically satisfies
`t > m` and yields the same small value `C^t(n + d) = C^t(n) < v` for every
`d ∈ D`. -/
theorem early_merger_witness_transfer {n m t : ℕ} {v : ℝ} (D : Set ℕ)
    (hmerge : ∀ d ∈ D, Collatz.step^[m] (n + d) = Collatz.step^[m] n)
    (hv : v ≤ (n : ℝ) / (2 : ℝ) ^ m)
    (hwit : (Collatz.step^[t] n : ℝ) < v) :
    m < t ∧ ∀ d ∈ D,
      Collatz.step^[t] (n + d) = Collatz.step^[t] n ∧
        (Collatz.step^[t] (n + d) : ℝ) < v := by
  have hmt : m < t := by
    by_contra hle
    have htm : t ≤ m := Nat.le_of_not_lt hle
    have hpow : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) htm
    have hlow : (n : ℝ) ≤ (2 : ℝ) ^ t * (Collatz.step^[t] n : ℝ) := by
      exact_mod_cast le_pow_mul_iterate n t
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hvn : v * (2 : ℝ) ^ m ≤ (n : ℝ) := (le_div_iff₀ h2m).mp hv
    have hct : (0 : ℝ) ≤ (Collatz.step^[t] n : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨hmt, fun d hd => ?_⟩
  have heq := iterate_eq_of_eq_at_le Collatz.step (n + d) n hmt.le (hmerge d hd)
  exact ⟨heq, heq ▸ hwit⟩

/-- Scale inequality for **Corollary `thm:power-window` (Synchronized Korec descent)**:
for `0 < δ < (1 - c) / 2`, `2^j ≤ n`, and `M = 2 * ⌊δ j⌋`,
we have `n^c ≤ n / 2^M`. -/
theorem synchronized_korec_scale_ineq {c δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < (1 - c) / 2) {j n : ℕ} (hn : 2 ^ j ≤ n) :
    (n : ℝ) ^ c ≤ (n : ℝ) / (2 : ℝ) ^ (2 * Nat.floor (δ * (j : ℝ))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    exact_mod_cast this.trans hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  set M := 2 * Nat.floor (δ * (j : ℝ))
  have hM_le : (M : ℝ) ≤ 2 * δ * (j : ℝ) := by
    have hfl : (Nat.floor (δ * (j : ℝ)) : ℝ) ≤ δ * (j : ℝ) :=
      Nat.floor_le (mul_nonneg hδ0.le (Nat.cast_nonneg j))
    dsimp [M]
    push_cast
    linarith
  have h2M_le : (2 : ℝ) ^ M ≤ (n : ℝ) ^ (2 * δ) := by
    have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn
    calc (2 : ℝ) ^ M = (2 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast 2 M).symm
      _ ≤ (2 : ℝ) ^ (2 * δ * (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
      _ = ((2 : ℝ) ^ (j : ℝ)) ^ (2 * δ) := by
          rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ (n : ℝ) ^ (2 * δ) :=
          Real.rpow_le_rpow (by positivity) h2j (by linarith)
  have h2Mpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [le_div_iff₀ h2Mpos]
  calc (n : ℝ) ^ c * (2 : ℝ) ^ M
      ≤ (n : ℝ) ^ c * (n : ℝ) ^ (2 * δ) :=
        mul_le_mul_of_nonneg_left h2M_le (Real.rpow_nonneg hn0.le c)
    _ = (n : ℝ) ^ (c + 2 * δ) := (Real.rpow_add hn0 c (2 * δ)).symm
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = (n : ℝ) := Real.rpow_one _

/-- Scale inequality for **Corollary `thm:window` (Synchronized Tao descent)**:
for `2^j ≤ n` and `M = 2 * ⌊j / 4⌋`, we have `min(f, n^(1/4)) ≤ n / 2^M`. -/
theorem synchronized_tao_scale_ineq (f : ℝ) {j n : ℕ} (hn : 2 ^ j ≤ n) :
    min f ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) / (2 : ℝ) ^ (2 * (j / 4)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    exact_mod_cast this.trans hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h2M_le : (2 : ℝ) ^ (2 * (j / 4)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn
    have hM_le : ((2 * (j / 4) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (j : ℝ) := by
      have : 2 * (j / 4) * 2 ≤ j := by omega
      have hR : ((2 * (j / 4) : ℕ) : ℝ) * 2 ≤ (j : ℝ) := by exact_mod_cast this
      linarith
    calc (2 : ℝ) ^ (2 * (j / 4)) = (2 : ℝ) ^ ((2 * (j / 4) : ℕ) : ℝ) :=
          (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
      _ = ((2 : ℝ) ^ (j : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2j (by norm_num)
  have h2Mpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (j / 4)) := by positivity
  calc min f ((n : ℝ) ^ (1 / 4 : ℝ))
      ≤ (n : ℝ) ^ (1 / 4 : ℝ) := min_le_right _ _
    _ ≤ (n : ℝ) / (2 : ℝ) ^ (2 * (j / 4)) := by
        rw [le_div_iff₀ h2Mpos]
        calc (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * (j / 4))
            ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left h2M_le (Real.rpow_nonneg hn0.le _)
          _ = (n : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hn0]; norm_num
          _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _

/-- Exact discrete Abel summation identity for the harmonic sum of a predicate `A`. -/
theorem harmonic_sum_abel_identity (A : ℕ → Prop) [DecidablePred A]
    {N₀ N : ℕ} (hN : N₀ ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter A, (1 / (n : ℝ))) -
      (∑ n ∈ (Finset.Icc 1 N₀).filter A, (1 / (n : ℝ))) =
      (((Finset.Icc 1 N).filter A).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N₀).filter A).card : ℝ) / (N₀ : ℝ) +
        ∑ m ∈ Finset.Ico N₀ N,
          (((Finset.Icc 1 m).filter A).card : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico N₀ (k + 1) = insert k (Finset.Ico N₀ k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmemIco : k ∉ Finset.Ico N₀ k := by simp
    have hfilt : (Finset.Icc 1 (k + 1)).filter A =
        if A (k + 1) then insert (k + 1) ((Finset.Icc 1 k).filter A)
        else (Finset.Icc 1 k).filter A := by
      rw [hIcc, Finset.filter_insert]
    have hnotmemF : k + 1 ∉ (Finset.Icc 1 k).filter A := by simp
    have hsum_step : ∑ n ∈ (Finset.Icc 1 (k + 1)).filter A, (1 / (n : ℝ)) =
        (∑ n ∈ (Finset.Icc 1 k).filter A, (1 / (n : ℝ))) +
          if A (k + 1) then 1 / ((k + 1 : ℕ) : ℝ) else 0 := by
      rw [hfilt]; split_ifs with hA
      · rw [Finset.sum_insert hnotmemF]; ring
      · ring
    have hcard_step : (((Finset.Icc 1 (k + 1)).filter A).card : ℝ) =
        (((Finset.Icc 1 k).filter A).card : ℝ) + if A (k + 1) then 1 else 0 := by
      rw [hfilt]; split_ifs with hA
      · rw [Finset.card_insert_of_notMem hnotmemF]; push_cast; ring
      · ring
    rw [hsum_step, hIco, Finset.sum_insert hnotmemIco, hcard_step]
    have h1 : (∑ n ∈ (Finset.Icc 1 k).filter A, (1 / (n : ℝ))) +
        (if A (k + 1) then 1 / ((k + 1 : ℕ) : ℝ) else 0) -
        (∑ n ∈ (Finset.Icc 1 N₀).filter A, (1 / (n : ℝ))) =
        ((∑ n ∈ (Finset.Icc 1 k).filter A, (1 / (n : ℝ))) -
          (∑ n ∈ (Finset.Icc 1 N₀).filter A, (1 / (n : ℝ)))) +
          (if A (k + 1) then 1 / ((k + 1 : ℕ) : ℝ) else 0) := by ring
    rw [h1, ih]
    split_ifs <;> ring

/-- Natural-density-one sets have logarithmic density one: if `A` has counting
function bounded by `ε * m` for `m ≥ N₀`, then its harmonic sum up to `N` is
bounded by `(∑_{n=1}^{N₀} 1/n) + ε * (1 + ∑_{m=N₀}^{N-1} 1/m)`.
Combined with `early_merger_witness_transfer`, this gives the full density
preservation in `descent:transfer` / `thm:window`. -/
theorem harmonic_sum_le_of_counting_bound {A : ℕ → Prop} [DecidablePred A]
    {ε : ℝ} (hε : 0 ≤ ε) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hcnt : ∀ m, N₀ ≤ m → (((Finset.Icc 1 m).filter A).card : ℝ) ≤ ε * (m : ℝ))
    (N : ℕ) (hN : N₀ ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter A, (1 / (n : ℝ)) ≤
      (∑ n ∈ Finset.Icc 1 N₀, (1 / (n : ℝ))) +
        ε * (1 + ∑ m ∈ Finset.Ico N₀ N, (1 / (m : ℝ))) := by
  have habel := harmonic_sum_abel_identity A hN
  have hhead : ∑ n ∈ (Finset.Icc 1 N₀).filter A, (1 / (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N₀, (1 / (n : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN₀.trans hN
  have hlast : (((Finset.Icc 1 N).filter A).card : ℝ) / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    exact hcnt N hN
  have hneg : 0 ≤ (((Finset.Icc 1 N₀).filter A).card : ℝ) / (N₀ : ℝ) := by positivity
  have hsum : ∑ m ∈ Finset.Ico N₀ N,
      (((Finset.Icc 1 m).filter A).card : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤
      ε * ∑ m ∈ Finset.Ico N₀ N, (1 / (m : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hm_ge : N₀ ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hN₀.trans hm_ge
    have hdiff_nonneg : 0 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := one_div_le_one_div_of_le hm_pos this
      linarith
    have hdiff_eq : (m : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
      ring
    have hstep1 : (((Finset.Icc 1 m).filter A).card : ℝ) *
        (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) ≤
        (ε * (m : ℝ)) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (hcnt m hm_ge) hdiff_nonneg
    have hstep2 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_pos (by push_cast; linarith)
    calc (((Finset.Icc 1 m).filter A).card : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))
        ≤ ε * ((m : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) := by linarith
      _ = ε * (1 / ((m + 1 : ℕ) : ℝ)) := by rw [hdiff_eq]
      _ ≤ ε * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hstep2 hε
  linarith


/-! ## 8. Unconditional Main Theorem (`thm:exact`, `thm:gao-sharp`, `pop:discrepancy`) -/

section UnconditionalMain

open MeasureTheory Collatz.FlagshipActualHaarTail

/-- Canonical Haar expected departure count `E[M]` from `FlagshipActualHaarTail`. -/
noncomputable abbrev canonicalMeanM : ℝ := FlagshipActualHaarTail.actualMean

theorem canonicalKappa_eq :
    FlagshipActualHaarTail.kappa = kappa canonicalMeanM := rfl

theorem canonicalBeta_eq :
    FlagshipActualHaarTail.kappa * Real.sqrt (3 / 2 : ℝ) = beta canonicalMeanM := by
  rw [canonicalKappa_eq, beta, mul_comm]

theorem canonicalBeta_eq_sqrt_six :
    FlagshipActualHaarTail.kappa * Real.sqrt (3 / 2 : ℝ) =
      Real.sqrt 6 * canonicalMeanM / Real.sqrt Real.pi := by
  rw [canonicalBeta_eq, beta_eq_sqrt_six]

/-- At integer deadlines `t : ℕ`, the real survival event `actualSurvival t`
coincides pointwise with `{x | stateAt 0 1 x t ≠ absorbed}`. -/
theorem actualSurvival_nat_eq (t : ℕ) :
    actualSurvival (t : ℝ) = {x : PadicInt 2 | stateAt 0 1 x t ≠ absorbed} := by
  ext x
  simp only [actualSurvival, Set.mem_ofPred_eq, ne_eq]
  constructor
  · intro h hab
    exact h ⟨t, le_rfl, (balancedAt_iff_absorbed x t).mpr hab⟩
  · rintro h ⟨n, hnt, hbal⟩
    have hnle : n ≤ t := by exact_mod_cast hnt
    exact h ((balancedAt_iff_absorbed x t).mp (balancedAt_stable x hbal hnle))

theorem haar_actualSurvival_nat (t : ℕ) :
    haar.real (actualSurvival (t : ℝ)) = pairSurvival t ⟨0, 1⟩ := by
  rw [actualSurvival_nat_eq, measureReal_def, haar_nonabsorbed 0 1 t, pairSurvival]

/-- **Unconditional `thm:exact` (shortcut clock):**
`√t · P_{(0,1)}(A > t) → κ = 2 E[M] / √π`. -/
theorem unconditional_shortcut_survival_rate :
    Tendsto (fun t : ℕ => Real.sqrt (t : ℝ) * pairSurvival t ⟨0, 1⟩)
      atTop (𝓝 (kappa canonicalMeanM)) := by
  have hreal := FlagshipActualHaarTail.actual_balanced_haar_survival_tail
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  refine hnat.congr (fun t => ?_)
  simp only [Function.comp_apply, haar_actualSurvival_nat]

/-- **Unconditional `eq:sequence-asymptotic` (Duran / OEIS A398792):**
`√t · (1 - a(t) / 2^t) → κ`. -/
theorem unconditional_duran_sequence_rate :
    Tendsto (fun t : ℕ => Real.sqrt (t : ℝ) *
      (1 - (((Finset.range (2 ^ t)).filter
        (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t = absorbed)).card : ℝ) / (2 : ℝ) ^ t))
      atTop (𝓝 (kappa canonicalMeanM)) := by
  refine unconditional_shortcut_survival_rate.congr (fun t => ?_)
  rw [complete_period_duran_identity t]
  ring

/-- **Unconditional Proposition `pop:discrepancy`:**
For every interval sequence `I(t) = [a(t), a(t) + N(t))` with `2^t / N(t) → 0`,
`√t · #(I(t) ∩ B_t) / N(t) → κ`. -/
theorem unconditional_absorption_discrepancy_rate (a N : ℕ → ℕ) (hN : ∀ t, 0 < N t)
    (hwin : Tendsto (fun t : ℕ => (2 : ℝ) ^ t / (N t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => Real.sqrt (t : ℝ) *
      ((((Finset.Ico (a t) (a t + N t)).filter
        (fun n : ℕ => integerStateAt 0 1 (n : ℤ) t ≠ absorbed)).card : ℝ) / (N t : ℝ)))
      atTop (𝓝 (kappa canonicalMeanM)) :=
  absorption_discrepancy_rate_transfer a N hN 0 1 (kappa canonicalMeanM)
    unconditional_shortcut_survival_rate hwin

/-- Parity of a natural cast into `ℤ₂`. -/
theorem parityP_natCast (n : ℕ) : parityP (n : PadicInt 2) = decide (¬ Even n) := by
  by_cases hn : Even n
  · obtain ⟨k, rfl⟩ := hn
    have hf : parityP (((k + k : ℕ) : PadicInt 2)) = false := by
      rw [parityP_false_iff]
      have h2 : ((k + k : ℕ) : PadicInt 2) = 2 * (k : PadicInt 2) := by push_cast; ring
      exact (two_dvd_iff_parityHom _).mp ⟨(k : PadicInt 2), h2⟩
    have hev : Even (k + k) := ⟨k, rfl⟩
    rw [hf]
    simp [hev]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    obtain ⟨k, rfl⟩ := hodd
    have ht : parityP (((2 * k + 1 : ℕ) : PadicInt 2)) = true := by
      rw [parityP_true_iff]
      have h2 : ((2 * k + 1 : ℕ) : PadicInt 2) = 2 * (k : PadicInt 2) + 1 := by push_cast; ring
      rw [h2, map_add, map_one, (two_dvd_iff_parityHom _).mp (dvd_mul_right 2 _), zero_add]
    rw [ht]
    simp [hn]

/-- Ordinary `2`-adic Collatz step agrees with `Collatz.step` on naturals. -/
theorem ordinaryP_natCast (n : ℕ) :
    ordinaryP (n : PadicInt 2) = (Collatz.step n : PadicInt 2) := by
  by_cases hn : Even n
  · have hp : parityP (n : PadicInt 2) = false := by rw [parityP_natCast]; simp [hn]
    have hstep : Collatz.step n = n / 2 := by simp [Collatz.step, hn]
    have hmul : (2 : PadicInt 2) * (n / 2 : ℕ) = (n : PadicInt 2) := by
      obtain ⟨k, rfl⟩ := hn
      have : (k + k) / 2 = k := by omega
      rw [this]; push_cast; ring
    have hdvd : (2 : PadicInt 2) ∣ (n : PadicInt 2) :=
      (two_dvd_iff_parityHom _).mpr ((parityP_false_iff _).mp hp)
    have h2 : (2 : PadicInt 2) * ordinaryP (n : PadicInt 2) = (n : PadicInt 2) := by
      simp only [ordinaryP, hp, Bool.false_eq_true, ite_false]
      exact two_mul_halfP hdvd
    rw [hstep]
    have h2ne : (2 : PadicInt 2) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h2ne (h2.trans hmul.symm)
  · have hp : parityP (n : PadicInt 2) = true := by rw [parityP_natCast]; simp [hn]
    have hstep : Collatz.step n = 3 * n + 1 := by simp [Collatz.step, hn]
    simp only [ordinaryP, hp, ite_true, hstep]
    push_cast; ring

theorem ordinaryP_iterate_natCast (m n : ℕ) :
    ordinaryP^[m] (n : PadicInt 2) = (Collatz.step^[m] n : PadicInt 2) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, ordinaryP_natCast]

/-- On naturals, `ordinaryOddCount m n + halvingCount n m = m`. -/
theorem ordinaryOddCount_add_halvingCount (m n : ℕ) :
    ordinaryOddCount m (n : PadicInt 2) + halvingCount n m = m := by
  induction m generalizing n with
  | zero => simp [ordinaryOddCount, halvingCount]
  | succ m ih =>
    simp only [ordinaryOddCount, halvingCount, ordinaryP_natCast, oddBitP, parityP_natCast]
    have h := ih (Collatz.step n)
    by_cases hn : Even n <;> simp [hn] <;> omega

/-- Padic balanced merger witness through ordinary time `k`, expressed purely
through shortcut heights `a ≤ k`. -/
def PadicBalancedBy (x : PadicInt 2) (k : ℕ) : Prop :=
  ∃ a ≤ k, balancedAt x a ∧ a + oddCountP a x - 1 ≤ k

/-- Reduction of `toZModPow a` from `toZModPow k` when `a ≤ k`. -/
theorem toZModPow_eq_of_le {a k : ℕ} (hak : a ≤ k) {x y : PadicInt 2}
    (h : PadicInt.toZModPow k x = PadicInt.toZModPow k y) :
    PadicInt.toZModPow a x = PadicInt.toZModPow a y := by
  have hsub : PadicInt.toZModPow k (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hmem : x - y ∈ RingHom.ker (PadicInt.toZModPow k) := hsub
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  have hdvd : (2 : PadicInt 2) ^ a ∣ x - y := (pow_dvd_pow (2 : PadicInt 2) hak).trans hmem
  have hmem' : x - y ∈ RingHom.ker (PadicInt.toZModPow a) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact hdvd
  have hsub' : PadicInt.toZModPow a (x - y) = 0 := hmem'
  rw [map_sub, sub_eq_zero] at hsub'
  exact hsub'

/-- `PadicBalancedBy x k` depends only on `x mod 2^k`. -/
theorem padicBalancedBy_congr {k : ℕ} {x y : PadicInt 2}
    (h : PadicInt.toZModPow k x = PadicInt.toZModPow k y) :
    PadicBalancedBy x k ↔ PadicBalancedBy y k := by
  have hiff : ∀ a ≤ k, (balancedAt x a ∧ a + oddCountP a x - 1 ≤ k) ↔
      (balancedAt y a ∧ a + oddCountP a y - 1 ≤ k) := by
    intro a hak
    have ha := toZModPow_eq_of_le hak h
    have hst : stateAt 0 1 x a = stateAt 0 1 y a := by
      rw [stateAt_eq_residue, stateAt_eq_residue, ha]
    have hoc : oddCountP a x = oddCountP a y := by
      rw [oddCountP_eq_residueOddCount, oddCountP_eq_residueOddCount, ha]
    rw [balancedAt_iff_absorbed, balancedAt_iff_absorbed, hst, hoc]
  exact ⟨fun ⟨a, ha, hrest⟩ => ⟨a, ha, (hiff a ha).mp hrest⟩,
    fun ⟨a, ha, hrest⟩ => ⟨a, ha, (hiff a ha).mpr hrest⟩⟩

/-- On naturals, `PadicBalancedBy n k ↔ BalancedMergedBy n k`. -/
theorem padicBalancedBy_natCast_iff (n k : ℕ) :
    PadicBalancedBy (n : PadicInt 2) k ↔ BalancedMergedBy n k := by
  classical
  constructor
  · rintro ⟨a, _, hbal, htime⟩
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      exact seed_ne_successor (n : PadicInt 2) hbal.1
    have hpred := balancedAt_ordinary_predecessor_grid (n : PadicInt 2) a ha_pos hbal
    set m := a + oddCountP a (n : PadicInt 2) - 1
    have hcast1 : ((n : PadicInt 2) + 1) = ((n + 1 : ℕ) : PadicInt 2) := by push_cast; ring
    have heqP : (Collatz.step^[m] n : PadicInt 2) = (Collatz.step^[m] (n + 1) : PadicInt 2) := by
      rw [← ordinaryP_iterate_natCast, ← ordinaryP_iterate_natCast, ← hcast1]
      exact hpred
    have heqN : Collatz.step^[m] n = Collatz.step^[m] (n + 1) := Nat.cast_injective heqP
    -- Odd counts agree at `m` since they agree at `m + 1 = a + oddCountP a n` and endpoints agree at `m`
    have hT : m + 1 = a + oddCountP a (n : PadicInt 2) := by omega
    have hcountT : ordinaryOddCount (m + 1) (n : PadicInt 2) =
        ordinaryOddCount (m + 1) ((n : PadicInt 2) + 1) := by
      rw [hT, ordinaryOddCount_completed_grid, hbal.2, ordinaryOddCount_completed_grid]
    have hcountM : ordinaryOddCount m (n : PadicInt 2) =
        ordinaryOddCount m ((n : PadicInt 2) + 1) :=
      ordinaryOddCount_eq_of_meet_of_later_eq (Nat.le_succ m) hpred hcountT
    rw [hcast1] at hcountM
    have hh1 := ordinaryOddCount_add_halvingCount m n
    have hh2 := ordinaryOddCount_add_halvingCount m (n + 1)
    exact ⟨m, htime, heqN, by omega⟩
  · rintro ⟨m, hmk, heqN, hhalv⟩
    have hcast1 : ((n : PadicInt 2) + 1) = ((n + 1 : ℕ) : PadicInt 2) := by push_cast; ring
    have hm_ord : ordinaryAt (n : PadicInt 2) m := by
      unfold ordinaryAt
      rw [hcast1, ordinaryP_iterate_natCast, ordinaryP_iterate_natCast, heqN]
    have hcountM : ordinaryOddCount m (n : PadicInt 2) =
        ordinaryOddCount m ((n : PadicInt 2) + 1) := by
      rw [hcast1]
      have hh1 := ordinaryOddCount_add_halvingCount m n
      have hh2 := ordinaryOddCount_add_halvingCount m (n + 1)
      omega
    have hex : ∃ t : ℕ, ordinaryAt (n : PadicInt 2) t := ⟨m, hm_ord⟩
    let u : ℕ := Nat.find hex
    have hu_meet : ordinaryAt (n : PadicInt 2) u := Nat.find_spec hex
    have hu_first : ∀ v < u, ¬ ordinaryAt (n : PadicInt 2) v := fun v hv => Nat.find_min hex hv
    have hu_le : u ≤ m := Nat.find_min' hex hm_ord
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0] at hu_meet
      exact ordinaryAt_zero_not _ hu_meet
    have hcountU : ordinaryOddCount u (n : PadicInt 2) =
        ordinaryOddCount u ((n : PadicInt 2) + 1) :=
      ordinaryOddCount_eq_of_meet_of_later_eq hu_le hu_meet hcountM
    have hcountNext : ordinaryOddCount (u + 1) (n : PadicInt 2) =
        ordinaryOddCount (u + 1) ((n : PadicInt 2) + 1) := by
      rw [ordinaryOddCount_succ_tail, ordinaryOddCount_succ_tail, hcountU, hu_meet]
    have heven : parityP (ordinaryP^[u] (n : PadicInt 2)) = false :=
      ordinary_first_meeting_even hu_meet hu_first
    have hevenOther : parityP (ordinaryP^[u] ((n : PadicInt 2) + 1)) = false := by
      rw [← hu_meet]; exact heven
    obtain ⟨b, hbheight, hbtime, hbpoint⟩ :=
      completed_grid_of_even_predecessor (u + 1) (n : PadicInt 2) (by omega) (by simpa using heven)
    obtain ⟨c, hcheight, hctime, hcpoint⟩ :=
      completed_grid_of_even_predecessor (u + 1) ((n : PadicInt 2) + 1) (by omega)
        (by simpa using hevenOther)
    have hbc : b = c := by rw [hbheight, hcheight, hcountNext]
    rw [← hbc] at hctime hcpoint
    have hmeetNext : ordinaryP^[u + 1] (n : PadicInt 2) =
        ordinaryP^[u + 1] ((n : PadicInt 2) + 1) := by
      simpa only [Function.iterate_succ_apply'] using congrArg ordinaryP hu_meet
    have hbal : balancedAt (n : PadicInt 2) b :=
      ⟨hbpoint.trans (hmeetNext.trans hcpoint.symm), by omega⟩
    -- At step `0`, one of `n, n + 1` is odd, so `ordinaryOddCount u ≥ 1`, hence `oddCountP b ≥ 1`
    have hodd_pos : 1 ≤ oddCountP b (n : PadicInt 2) := by
      have hstep0 : 1 ≤ ordinaryOddCount u (n : PadicInt 2) := by
        have h1 : 1 ≤ u := hu_pos
        obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
        by_cases hpar : parityP (n : PadicInt 2) = true
        · rw [hu']; simp [ordinaryOddCount, oddBitP, hpar]
        · have hpar1 : parityP ((n : PadicInt 2) + 1) = true := by
            have h0 : parityP (n : PadicInt 2) = false := by
              cases hp : parityP (n : PadicInt 2)
              · rfl
              · exact absurd hp hpar
            rw [parityP_false_iff] at h0
            rw [parityP_true_iff, map_add, map_one, h0, zero_add]
          rw [hcountU, hu']
          simp [ordinaryOddCount, oddBitP, hpar1]
      have hle : ordinaryOddCount u (n : PadicInt 2) ≤ ordinaryOddCount (u + 1) (n : PadicInt 2) := by
        rw [ordinaryOddCount_succ_tail]; omega
      have heq_oc : ordinaryOddCount (u + 1) (n : PadicInt 2) = oddCountP b (n : PadicInt 2) := by
        rw [hbtime, ordinaryOddCount_completed_grid]
      omega
    exact ⟨b, by omega, hbal, by omega⟩

/-- **Lemma `gaoexact:cylinders` (exact Haar probability of ordinary survival):**
`ordinarySurvivalProp k = haar.real (actualOrdinarySurvival k)`. -/
theorem ordinarySurvivalProp_eq_haar (k : ℕ) :
    ordinarySurvivalProp k = haar.real (actualOrdinarySurvival (k : ℝ)) := by
  classical
  -- Step 1: `actualOrdinarySurvival k =ᵐ[haar] {x | ¬ PadicBalancedBy x k}`
  have hae : actualOrdinarySurvival (k : ℝ) =ᵐ[haar] {x : PadicInt 2 | ¬ PadicBalancedBy x k} := by
    filter_upwards [actualU_first_balanced_clock_ae] with x ⟨a, ha_pos, ha_eq, hu_eq⟩
    change (x ∈ actualOrdinarySurvival (k : ℝ)) ↔ ¬ PadicBalancedBy x k
    rw [mem_actualOrdinarySurvival_iff_actualU (Nat.cast_nonneg k) x, Nat.floor_natCast]
    constructor
    · intro hgt ⟨b, _, hbal, htime⟩
      have hab : a ≤ b := by
        have hle : actualA x ≤ (b : WithTop ℕ) := (actualA_le_iff x b).mpr hbal
        rw [ha_eq] at hle
        exact WithTop.coe_le_coe.mp hle
      have hoc : oddCountP a x ≤ oddCountP b x := oddCountP_monotone x hab
      have hlt : k < a + oddCountP a x - 1 := by
        rw [hu_eq] at hgt
        exact WithTop.coe_lt_coe.mp hgt
      omega
    · intro hnot
      by_contra hle
      have hule : actualU x ≤ (k : WithTop ℕ) := le_of_not_gt hle
      rw [hu_eq] at hule
      have htime : a + oddCountP a x - 1 ≤ k := WithTop.coe_le_coe.mp hule
      have hbal : balancedAt x a := (actualA_le_iff x a).mp (by rw [ha_eq])
      -- Since `a > 0` and `balancedAt x a`, at least one step is odd (`oddCountP a x ≥ 1`)
      have hodd_pos : 1 ≤ oddCountP a x := by
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        by_cases hpar : parityP x = true
        · simp [oddCountP, oddBitP, hpar]
        · have h0 : parityP x = false := by
            cases hp : parityP x
            · rfl
            · exact absurd hp hpar
          have hpar1 : parityP (x + 1) = true := by
            rw [parityP_false_iff] at h0
            rw [parityP_true_iff, map_add, map_one, h0, zero_add]
          rw [hbal.2]
          simp [oddCountP, oddBitP, hpar1]
      exact hnot ⟨a, by omega, hbal, htime⟩
  -- Step 2: `{x | ¬ PadicBalancedBy x k}` is a finite cylinder union modulo `2^k`
  let R : Finset (ZMod (2 ^ k)) :=
    Finset.univ.filter (fun r => ¬ BalancedMergedBy r.val k)
  have hcyl : {x : PadicInt 2 | ¬ PadicBalancedBy x k} =
      ⋃ r ∈ R, ShortcutPair.cylinder k r := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, R, Finset.mem_filter, Finset.mem_univ,
      true_and, ShortcutPair.cylinder, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hnot
      refine ⟨PadicInt.toZModPow k x, ?_, rfl⟩
      intro hbal
      apply hnot
      have hcongr : PadicInt.toZModPow k x =
          PadicInt.toZModPow k ((PadicInt.toZModPow k x).val : PadicInt 2) := by
        simp
      exact (padicBalancedBy_congr hcongr).mpr ((padicBalancedBy_natCast_iff _ k).mpr hbal)
    · rintro ⟨r, hnot, rfl⟩ hbal
      apply hnot
      have hcongr : PadicInt.toZModPow k x =
          PadicInt.toZModPow k ((PadicInt.toZModPow k x).val : PadicInt 2) := by
        simp
      exact (padicBalancedBy_natCast_iff _ k).mp ((padicBalancedBy_congr hcongr).mp hbal)
  -- Step 3: Compare `R.card` with `2^k - #{n < 2^k : BalancedMergedBy n k}`
  have hRcard : R.card =
      ((Finset.range (2 ^ k)).filter (fun n => ¬ BalancedMergedBy n k)).card := by
    have : NeZero (2 ^ k) := ⟨(by positivity : 0 < 2 ^ k).ne'⟩
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_range.mpr (ZMod.val_lt r), hr.2⟩
    · intro r1 _ r2 _ hval
      exact ZMod.val_injective (2 ^ k) hval
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨(n : ZMod (2 ^ k)), ?_, ZMod.val_natCast_of_lt hn.1⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [ZMod.val_natCast_of_lt hn.1] using hn.2⟩
  have hcompl : ((Finset.range (2 ^ k)).filter (fun n => BalancedMergedBy n k)).card +
      ((Finset.range (2 ^ k)).filter (fun n => ¬ BalancedMergedBy n k)).card = 2 ^ k := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := Finset.range (2 ^ k)) (p := fun n => BalancedMergedBy n k)
  rw [measureReal_congr hae, hcyl, measureReal_def, haar_cylinder_union k R]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [hRcard, ordinarySurvivalProp]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcomplR : (((Finset.range (2 ^ k)).filter (fun n => BalancedMergedBy n k)).card : ℝ) +
      (((Finset.range (2 ^ k)).filter (fun n => ¬ BalancedMergedBy n k)).card : ℝ) =
      (2 : ℝ) ^ k := by exact_mod_cast hcompl
  field_simp [h2pos.ne']
  linarith

/-- **Unconditional `thm:exact` (ordinary clock on complete periods):**
`√k · Q_k → β = √6 · E[M] / √π`. -/
theorem unconditional_ordinary_survival_rate :
    Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * ordinarySurvivalProp k)
      atTop (𝓝 (beta canonicalMeanM)) := by
  have hreal := FlagshipActualHaarTail.actual_ordinary_haar_survival_tail
  rw [canonicalBeta_eq] at hreal
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  refine hnat.congr (fun k => ?_)
  simp only [Function.comp_apply, ordinarySurvivalProp_eq_haar]

/-- **Unconditional `thm:gao-sharp` (Exact Gao dyadic synchronization rate):**
`√k · (1 - d̄_k) → β = √6 · E[M] / √π`. -/
theorem unconditional_gao_sharp_rate :
    Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * (1 - dyadicProportion k))
      atTop (𝓝 (beta canonicalMeanM)) :=
  gao_adapter_rate_transfer unconditional_ordinary_survival_rate

end UnconditionalMain

end Collatz.SynchronizationRates
