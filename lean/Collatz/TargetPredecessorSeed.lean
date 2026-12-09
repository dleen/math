import Collatz.PredecessorDensity
import Collatz.TerminalRootDepth
import Mathlib.Data.Nat.MaxPowDiv

/-!
# Canonical odd dynamics and finite nonreturn selection

Elementary supporting lemmas for record `8a9d39a2`. The odd part uses Mathlib's
verified maximal-power division. The ordinary map is literally `Collatz.step`.
No convergence or analytic density premise is used.
-/

namespace Collatz.TargetPredecessorSeed

/-- The odd cofactor, with the conventional value zero at zero. -/
def oddPart (n : ℕ) : ℕ := n.divMaxPow 2

/-- The standard odd-to-odd Syracuse formula, used on positive odd inputs. -/
def syracuse (n : ℕ) : ℕ := oddPart (3 * n + 1)

/-- No positive iterate returns to the point; eventual periodicity is allowed. -/
def NoReturn {α : Type*} (f : α → α) (x : α) : Prop :=
  ∀ k : ℕ, 0 < k → (f^[k]) x ≠ x

theorem periodic_same_image_eq {α : Type*} {f : α → α} {x y : α}
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx : (f^[m]) x = x) (hy : (f^[n]) y = y) (hxy : f x = f y) : x = y :=
  (show Function.IsPeriodicPt f m x from hx).eq_of_apply_eq
    (show Function.IsPeriodicPt f n y from hy) hm hn hxy

/-- A distinct pair with the same image contains a nonperiodic point. -/
theorem noReturn_or_of_same_image {α : Type*} {f : α → α} {x y : α}
    (hne : x ≠ y) (himage : f x = f y) : NoReturn f x ∨ NoReturn f y := by
  classical
  by_contra h
  simp only [not_or, NoReturn, not_forall, not_not, exists_prop] at h
  obtain ⟨⟨m, hm, hx⟩, ⟨n, hn, hy⟩⟩ := h
  exact hne (periodic_same_image_eq hm hn hx hy himage)

/-- Nonperiodicity supplies the exact collision clock. -/
theorem hit_time_unique {α : Type*} {f : α → α} {source target : α} {d e : ℕ}
    (h : NoReturn f target) (hd : (f^[d]) source = target)
    (he : (f^[e]) source = target) : d = e :=
  PredecessorDensity.hit_time_unique_of_no_return h hd he

theorem oddPart_factorization (n : ℕ) : 2 ^ padicValNat 2 n * oddPart n = n := by
  rw [Nat.padicValNat_def]; exact Nat.pow_multiplicity_mul_divMaxPow 2 n

/-- Exact dictionary with the usual quotient-by-valuation formula. -/
theorem oddPart_eq_division (n : ℕ) : oddPart n = n / 2 ^ padicValNat 2 n := by
  calc
    oddPart n = (2 ^ padicValNat 2 n * oddPart n) / 2 ^ padicValNat 2 n :=
      (Nat.mul_div_cancel_left _ (by positivity)).symm
    _ = n / 2 ^ padicValNat 2 n :=
      congrArg (fun x => x / 2 ^ padicValNat 2 n) (oddPart_factorization n)

theorem oddPart_positive {n : ℕ} (hn : 0 < n) : 0 < oddPart n := by
  have h := oddPart_factorization n
  by_contra hbad
  have hz : oddPart n = 0 := by omega
  rw [hz, Nat.mul_zero] at h
  omega

theorem oddPart_odd {n : ℕ} (hn : 0 < n) : Odd (oddPart n) := by
  apply Nat.not_even_iff_odd.mp
  apply (not_congr even_iff_two_dvd).mpr
  exact Nat.not_dvd_divMaxPow (by norm_num) hn.ne'

@[simp] theorem oddPart_two_pow_mul (e a : ℕ) : oddPart (2 ^ e * a) = oddPart a :=
  Nat.divMaxPow_base_pow_mul (by norm_num) a e

/-- The recorded inverse edge has the canonical Syracuse endpoint even if `a`
is even, since all powers of two in `a` are stripped as well. -/
theorem syracuse_eq_oddPart_of_edge {r a e : ℕ}
    (h : 3 * r + 1 = 2 ^ e * a) : syracuse r = oddPart a := by
  simp only [syracuse, h, oddPart_two_pow_mul]

/-- The ordinary path visits the original target, including even targets. -/
theorem ordinary_iterate_of_edge {r a e : ℕ} (hr : Odd r)
    (h : 3 * r + 1 = 2 ^ e * a) : (Collatz.step^[e + 1]) r = a := by
  rw [Function.iterate_succ_apply, Collatz.step,
    ite_eq_right (Nat.not_even_iff_odd.mpr hr), h]
  exact TerminalRoot.iterate_dyadic e a

theorem ordinary_reaches_of_edge {r a e : ℕ} (hr : Odd r)
    (h : 3 * r + 1 = 2 ^ e * a) : PredecessorDensity.Reaches r a :=
  ⟨e + 1, ordinary_iterate_of_edge hr h⟩

/-- The local odd inverse-word relation receives the same exact endpoint. -/
theorem oddPath_of_edge {r a e : ℕ} (ha : 0 < a) (hr : Odd r) (he : 0 < e)
    (h : 3 * r + 1 = 2 ^ e * a) :
    TerminalRoot.OddPath (oddPart a) [e + padicValNat 2 a - 1] r := by
  apply TerminalRoot.OddPath.cons _ (TerminalRoot.OddPath.nil (oddPart_odd ha)) hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ e + padicValNat 2 a), pow_add,
    Nat.mul_assoc, oddPart_factorization]
  exact h

/-- Positive control for target one. -/
theorem target_one_control : syracuse 5 = oddPart 1 ∧
    (Collatz.step^[5]) 5 = 1 := by
  constructor
  · exact syracuse_eq_oddPart_of_edge (e := 4) (by norm_num)
  · exact ordinary_iterate_of_edge (e := 4) (by norm_num) (by norm_num)

/-- The even target ten is visited before its odd endpoint five. -/
theorem target_ten_control : syracuse 13 = oddPart 10 ∧
    oddPart 10 = 5 ∧ (Collatz.step^[3]) 13 = 10 := by
  refine ⟨syracuse_eq_oddPart_of_edge (e := 2) (by norm_num), ?_,
    ordinary_iterate_of_edge (e := 2) (by norm_num) (by norm_num)⟩
  have h : 10 = 2 ^ 1 * 5 := by norm_num
  rw [h, oddPart_two_pow_mul]
  norm_num [oddPart, Nat.divMaxPow,
    Nat.maxPowDvdDiv_of_not_dvd (by decide : ¬ 2 ∣ 5)]

end Collatz.TargetPredecessorSeed

#print axioms Collatz.TargetPredecessorSeed.periodic_same_image_eq
#print axioms Collatz.TargetPredecessorSeed.noReturn_or_of_same_image
#print axioms Collatz.TargetPredecessorSeed.ordinary_iterate_of_edge
#print axioms Collatz.TargetPredecessorSeed.oddPath_of_edge
#print axioms Collatz.TargetPredecessorSeed.target_one_control
#print axioms Collatz.TargetPredecessorSeed.target_ten_control
#print axioms Collatz.TargetPredecessorSeed.hit_time_unique
#print axioms Collatz.TargetPredecessorSeed.oddPart_eq_division
#print axioms Collatz.TargetPredecessorSeed.syracuse_eq_oddPart_of_edge
