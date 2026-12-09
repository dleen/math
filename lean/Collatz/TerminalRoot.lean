import Collatz.Basic

/-! Exact arithmetic and finite path bookkeeping for ordinary terminal roots.
The basin predicate uses the actual ordinary map; no termination outside an
exhibited finite path is asserted. -/
namespace Collatz.TerminalRoot
open Collatz

def Basin (v n : ℕ) : Prop := ∃ t : ℕ, (step^[t]) n = v
def FirstHit (v n : ℕ) : Prop :=
  ∃ t : ℕ, (step^[t]) n = v ∧ ∀ s < t, (step^[s]) n ≠ v
def IsPowerOfTwo (n : ℕ) : Prop := ∃ h : ℕ, n = 2 ^ h
def root (k : ℕ) : ℕ := (4 ^ k - 1) / 3

theorem root_two : root 2 = 5 := by norm_num [root]

theorem pow_four_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      norm_num [ih]

theorem basin_one : Basin 1 1 := ⟨0, rfl⟩

theorem basin_two : Basin 1 2 := by
  refine ⟨1, ?_⟩
  norm_num [step, even_iff_two_dvd]

theorem step_root_two : step (root 2) = 4 ^ 2 := by
  rw [root_two]
  norm_num [step, even_iff_two_dvd]

theorem root_two_terminal_equation : 3 * root 2 + 1 = 4 ^ 2 := by
  rw [root_two]
  norm_num

theorem root_two_boundary : Odd (root 2) ∧ 1 < root 2 := by
  rw [root_two]
  norm_num

theorem root_equation (k : ℕ) : 3 * root k + 1 = 4 ^ k := by
  have hm := Nat.mod_add_div (4 ^ k - 1) 3
  have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  have hr := pow_four_mod_three k
  have hd : (4 ^ k - 1) % 3 = 0 := by omega
  unfold root
  omega

theorem root_odd {k : ℕ} (hk : 1 ≤ k) : Odd (root k) := by
  have he := root_equation k
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add] at he
  have hm : root (1 + l) % 2 = 1 := by omega
  exact Nat.odd_iff.mpr hm

theorem root_gt_one {k : ℕ} (hk : 2 ≤ k) : 1 < root k := by
  have he := root_equation k
  have hp : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
  norm_num at hp
  omega

theorem root_injective : Function.Injective root := by
  intro k l h
  have he : (4 : ℕ) ^ k = 4 ^ l := by rw [← root_equation k, ← root_equation l, h]
  exact (Nat.pow_right_injective (by omega : 2 ≤ 4)) he

theorem step_two_mul (n : ℕ) : step (2 * n) = n := by
  simp [step]

theorem step_power_succ (h : ℕ) : step (2 ^ (h + 1)) = 2 ^ h := by
  rw [pow_succ, Nat.mul_comm, step_two_mul]

theorem power_step {n : ℕ} (hn : IsPowerOfTwo n) : IsPowerOfTwo (step n) := by
  obtain ⟨h, rfl⟩ := hn
  cases h with
  | zero => exact ⟨2, by norm_num [step]⟩
  | succ h => exact ⟨h, step_power_succ h⟩

theorem power_iterate {n : ℕ} (hn : IsPowerOfTwo n) (t : ℕ) :
    IsPowerOfTwo ((step^[t]) n) := by
  induction t with
  | zero => exact hn
  | succ t ih => simpa [Function.iterate_succ_apply'] using power_step ih

theorem power_basin (h : ℕ) : Basin 1 (2 ^ h) := by
  refine ⟨h, ?_⟩
  induction h with
  | zero => rfl
  | succ h ih => simpa [Function.iterate_succ_apply, step_power_succ] using ih

theorem odd_not_even {n : ℕ} (ho : Odd n) : ¬ Even n := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := ho
  omega

theorem odd_power_eq_one {n : ℕ} (ho : Odd n) (hp : IsPowerOfTwo n) : n = 1 := by
  obtain ⟨h, rfl⟩ := hp
  cases h with
  | zero => rfl
  | succ h =>
      have he : Even (2 ^ (h + 1)) := by rw [pow_succ]; exact even_two.mul_left _
      exact False.elim (odd_not_even ho he)

theorem root_not_power {k : ℕ} (hk : 2 ≤ k) : ¬ IsPowerOfTwo (root k) := by
  intro hp
  have := odd_power_eq_one (root_odd (by omega : 1 ≤ k)) hp
  have := root_gt_one hk
  omega

theorem root_step {k : ℕ} (hk : 1 ≤ k) : step (root k) = 4 ^ k := by
  rw [step, ite_eq_right (odd_not_even (root_odd hk)), root_equation]

theorem basin_trans {u v n : ℕ} (hu : Basin u n) (hv : Basin v u) : Basin v n := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  exact ⟨t + s, by rw [Function.iterate_add_apply, hs, ht]⟩

theorem basin_prepend {v n : ℕ} (h : Basin v (step n)) : Basin v n := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

theorem root_basin_one {k : ℕ} (hk : 2 ≤ k) : Basin 1 (root k) := by
  apply basin_prepend
  rw [root_step (by omega : 1 ≤ k)]
  have h : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [h]
  exact power_basin _

theorem power_preimage {n : ℕ} (hp : IsPowerOfTwo (step n)) :
    IsPowerOfTwo n ∨ ∃ k, 2 ≤ k ∧ n = root k := by
  by_cases hn : IsPowerOfTwo n
  · exact Or.inl hn
  right
  obtain ⟨h, hh⟩ := hp
  by_cases he : Even n
  · have hn2 : n = 2 * (n / 2) := by obtain ⟨a, ha⟩ := he; omega
    have hs : n / 2 = 2 ^ h := by simpa [step, he] using hh
    exact False.elim (hn ⟨h + 1, by rw [hn2, hs, pow_succ, Nat.mul_comm]⟩)
  · have hs : 3 * n + 1 = 2 ^ h := by simpa [step, he] using hh
    rcases Nat.even_or_odd h with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hp4 : 2 ^ h = 4 ^ k := by rw [hk, ← two_mul, pow_mul]; norm_num
      have hnroot : n = root k := by have := root_equation k; omega
      have hk2 : 2 ≤ k := by
        by_contra hc
        have hkcases : k = 0 ∨ k = 1 := by omega
        rcases hkcases with rfl | rfl
        · norm_num [root] at hnroot
          subst n
          norm_num at he
        · have hn1 : n = 1 := by simpa [root] using hnroot
          exact hn ⟨0, by simpa using hn1⟩
      exact ⟨k, hk2, hnroot⟩
    · have hp4 : 2 ^ h = 4 ^ k * 2 := by rw [hk, pow_add, pow_mul]; norm_num
      have hm := pow_four_mod_three k
      have hsmod := congrArg (fun x : ℕ => x % 3) hs
      rw [hp4] at hsmod
      simp [Nat.add_mod, Nat.mul_mod, hm] at hsmod

theorem basin_partition {n : ℕ} :
    Basin 1 n ↔ IsPowerOfTwo n ∨ ∃ k, 2 ≤ k ∧ Basin (root k) n := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing n with
    | zero =>
        have hn : n = 1 := ht
        exact Or.inl ⟨0, by simpa using hn⟩
    | succ t ih =>
        have ht' : (step^[t]) (step n) = 1 := by simpa [Function.iterate_succ_apply] using ht
        rcases ih ht' with hp | ⟨k, hk, hb⟩
        · rcases power_preimage hp with hp' | ⟨k, hk, rfl⟩
          · exact Or.inl hp'
          · exact Or.inr ⟨k, hk, 0, rfl⟩
        · exact Or.inr ⟨k, hk, basin_prepend hb⟩
  · rintro (⟨h, rfl⟩ | ⟨k, hk, hb⟩)
    · exact power_basin h
    · exact basin_trans hb (root_basin_one hk)

theorem power_basin_disjoint {k n : ℕ} (hk : 2 ≤ k)
    (hp : IsPowerOfTwo n) : ¬ Basin (root k) n := by
  rintro ⟨t, ht⟩
  exact root_not_power hk (ht ▸ power_iterate hp t)

theorem root_basin_unique {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hb : Basin (root l) (root k)) : k = l := by
  obtain ⟨t, ht⟩ := hb
  cases t with
  | zero => exact root_injective ht
  | succ t =>
      have hp : IsPowerOfTwo (step (root k)) := by
        refine ⟨2 * k, ?_⟩
        rw [root_step (by omega : 1 ≤ k), pow_mul]
        norm_num
      have hpow := power_iterate hp t
      have heq : (step^[t]) (step (root k)) = root l := by
        simpa [Function.iterate_succ_apply] using ht
      exact False.elim (root_not_power hl (heq ▸ hpow))

theorem basin_comparable {u v n : ℕ} (hu : Basin u n) (hv : Basin v n) :
    Basin v u ∨ Basin u v := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  rcases le_total s t with hst | hts
  · left
    refine ⟨t - s, ?_⟩
    rw [← hs, ← Function.iterate_add_apply, Nat.sub_add_cancel hst, ht]
  · right
    refine ⟨s - t, ?_⟩
    rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel hts, hs]

theorem terminal_label_unique {k l n : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hu : Basin (root k) n) (hv : Basin (root l) n) : k = l := by
  rcases basin_comparable hu hv with h | h
  · exact root_basin_unique hk hl h
  · exact (root_basin_unique hl hk h).symm

theorem iterate_zero (t : ℕ) : (step^[t]) 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Function.iterate_succ_apply', ih, step]

theorem basin_positive {v n : ℕ} (hv : 0 < v) (hn : Basin v n) : 0 < n := by
  obtain ⟨t, ht⟩ := hn
  by_contra hc
  have hn0 : n = 0 := by omega
  rw [hn0, iterate_zero] at ht
  omega

theorem basin_iff_firstHit {v n : ℕ} : Basin v n ↔ FirstHit v n := by
  constructor
  · intro h
    exact ⟨Nat.find h, Nat.find_spec h, fun s hs => Nat.find_min h hs⟩
  · rintro ⟨t, ht, _⟩
    exact ⟨t, ht⟩

theorem root_tail_power {k t : ℕ} (hk : 2 ≤ k) (ht : 0 < t) :
    IsPowerOfTwo ((step^[t]) (root k)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Function.iterate_succ_apply]
  apply power_iterate
  refine ⟨2 * k, ?_⟩
  rw [root_step (by omega : 1 ≤ k), pow_mul]
  norm_num

/-- Before the first visit to 1, the last odd value above 1 is the unique
    terminal root; every later ordinary value is a power of two. -/
theorem first_hit_last_odd {n T : ℕ} (hT : (step^[T]) n = 1)
    (hfirst : ∀ s < T, (step^[s]) n ≠ 1) (hpower : ¬ IsPowerOfTwo n) :
    ∃ k t, 2 ≤ k ∧ t < T ∧ (step^[t]) n = root k ∧
      Odd (root k) ∧ 1 < root k ∧
      (∀ s, t < s → IsPowerOfTwo ((step^[s]) n)) ∧
      (∀ s < t, (step^[s]) n ≠ root k) ∧
      (∀ s < T, (step^[s]) n ≠ 1) := by
  obtain ⟨k, hk, hb⟩ := (basin_partition.mp ⟨T, hT⟩).resolve_left hpower
  obtain ⟨t, ht, htfirst⟩ := basin_iff_firstHit.mp hb
  have htt : t < T := by
    by_contra hc
    have hle : T ≤ t := by omega
    have hp : IsPowerOfTwo ((step^[t]) n) := by
      rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hT]
      exact power_iterate ⟨0, rfl⟩ _
    exact root_not_power hk (ht ▸ hp)
  refine ⟨k, t, hk, htt, ht, root_odd (by omega), root_gt_one hk, ?_, htfirst, hfirst⟩
  intro s hs
  have hle : t ≤ s := by omega
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, ht]
  exact root_tail_power hk (by omega)

end Collatz.TerminalRoot
