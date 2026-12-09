import Collatz.FiniteFirstEntrance
import Collatz.TargetPredecessorSeed

/-!
# Syracuse reachability and first shortcut entrance

Every finite positive odd Syracuse path supplies a first shortcut entrance to
its endpoint. The endpoint may be periodic.
-/

namespace Collatz.FiniteSyracuseEntrance

open Function TargetPredecessorSeed FiniteFirstEntrance

lemma shortcut_iterate_dyadic (e a : ℕ) :
    shortcutStep^[e] (2 ^ e * a) = a := by
  induction e with
  | zero => simp
  | succ e ih =>
      have he : Even (2 ^ (e + 1) * a) := by
        rw [pow_succ]
        exact ⟨2 ^ e * a, by ring⟩
      rw [iterate_succ_apply, shortcutStep_of_even he]
      have hd : (2 ^ (e + 1) * a) / 2 = 2 ^ e * a := by
        rw [pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ (by omega : 0 < 2)]
      rw [hd]
      exact ih

lemma shortcut_iterate_of_edge {u a e : ℕ} (hu : Odd u) (he : 0 < e)
    (hedge : 3 * u + 1 = 2 ^ e * a) : shortcutStep^[e] u = a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  rw [iterate_succ_apply, shortcutStep_of_odd hu, hedge]
  have hd : (2 ^ (d + 1) * a) / 2 = 2 ^ d * a := by
    rw [pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ (by omega : 0 < 2)]
  rw [hd]
  exact shortcut_iterate_dyadic d a

lemma exists_shortcut_time_syracuse {u : ℕ} (hu : Odd u) :
    ∃ e : ℕ, 0 < e ∧ shortcutStep^[e] u = syracuse u := by
  have hpos : 0 < 3 * u + 1 := by omega
  have heven : Even (3 * u + 1) := by
    obtain ⟨k, hk⟩ := hu
    exact ⟨3 * k + 2, by omega⟩
  have he : 0 < padicValNat 2 (3 * u + 1) := by
    apply Nat.pos_of_ne_zero
    rw [Nat.padicValNat_def]
    exact (dvd_iff_multiplicity_ne_zero hpos.ne').mp (even_iff_two_dvd.mp heven)
  refine ⟨_, he, shortcut_iterate_of_edge hu he ?_⟩
  exact (oddPart_factorization (3 * u + 1)).symm

lemma syracuse_iterate_pos_odd (u d : ℕ) (hu : 0 < u) (ho : Odd u) :
    0 < syracuse^[d] u ∧ Odd (syracuse^[d] u) := by
  induction d with
  | zero => exact ⟨hu, ho⟩
  | succ d ih =>
      rw [iterate_succ_apply']
      exact ⟨oddPart_positive (by omega), oddPart_odd (by omega)⟩

theorem exists_shortcut_time_of_syracuse (u d : ℕ) (hu : 0 < u) (ho : Odd u) :
    ∃ L : ℕ, shortcutStep^[L] u = syracuse^[d] u := by
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨e, _, he⟩ := exists_shortcut_time_syracuse
        (syracuse_iterate_pos_odd u d hu ho).2
      refine ⟨e + L, ?_⟩
      rw [iterate_add_apply, hL, he, iterate_succ_apply']

/-- Minimize only the finite hitting time; no hypothesis on the continuation. -/
theorem exists_first_shortcut_entrance {u a d : ℕ} (hu : 0 < u) (ho : Odd u)
    (hhit : syracuse^[d] u = a) :
    ∃ L : ℕ, Terras.accelerated^[L] u = a ∧
      ∀ i < L, Terras.accelerated^[i] u ≠ Terras.accelerated^[L] u := by
  obtain ⟨L, hL⟩ := exists_shortcut_time_of_syracuse u d hu ho
  have hex : ∃ L, shortcutStep^[L] u = a := ⟨L, hL.trans hhit⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rw [accelerated_eq_shortcutStep]
    exact Nat.find_spec hex
  · intro i hi heq
    rw [accelerated_eq_shortcutStep, Nat.find_spec hex] at heq
    exact Nat.find_min hex hi heq

end Collatz.FiniteSyracuseEntrance

#print axioms Collatz.FiniteSyracuseEntrance.exists_first_shortcut_entrance
