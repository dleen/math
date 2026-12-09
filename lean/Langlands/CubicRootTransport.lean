import Langlands.EisensteinThetaSeries
import Mathlib.FieldTheory.Finite.Basic

/-! At good primes, multiplying a rational radicand by a rational cube
does not change the actual number of roots in the residue field. -/
namespace Langlands.CubicRootTransport
open EisensteinThetaSeries

theorem clear_denominators {q t : ℚ} {a : ℤ} (h : q=(a:ℚ)*t^3) :
    q.num*(t.den:ℤ)^3=a*t.num^3*(q.den:ℤ) := by
  have e : (q.num:ℚ)/(q.den:ℚ) = (a:ℚ)*((t.num:ℚ)/(t.den:ℚ))^3 := by
    simpa only [Rat.num_div_den] using h
  field_simp at e
  calc
    _ = (q.den:ℤ)*a*t.num^3 := by exact_mod_cast e
    _ = _ := by ring

theorem card_twist {p : ℕ} [Fact p.Prime] {A R Q : ZMod p} (hR : R≠0)
    (hQ : Q=A*R^3) :
    ((Finset.univ : Finset (ZMod p)).filter (fun x => x^3=Q)).card =
    ((Finset.univ : Finset (ZMod p)).filter (fun x => x^3=A)).card := by
  classical
  apply Finset.card_bij' (fun x _ => x/R) (fun x _ => x*R)
  · intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    rw [div_pow,hx,hQ,mul_div_cancel_right₀ _ (pow_ne_zero _ hR)]
  · intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    rw [mul_pow,hx,hQ]
  · intro x _; exact div_mul_cancel₀ x hR
  · intro x _; exact mul_div_cancel_right₀ x hR

theorem count_transport {p : ℕ} [Fact p.Prime] (q t : ℚ) (a : ℤ)
    (hq : q=(a:ℚ)*t^3) (hqden : ¬ p ∣ q.den)
    (htden : ¬ p ∣ t.den) (htnum : ¬ (p:ℤ) ∣ t.num) :
    cubicRootCount q p Fact.out = cubicRootCount (a:ℚ) p Fact.out := by
  classical
  let R := (t.num : ZMod p)/(t.den : ZMod p)
  let Q := (q.num : ZMod p)/(q.den : ZMod p)
  have dq : (q.den : ZMod p)≠0 := fun e => hqden ((ZMod.natCast_eq_zero_iff ..).mp e)
  have dt : (t.den : ZMod p)≠0 := fun e => htden ((ZMod.natCast_eq_zero_iff ..).mp e)
  have nt : (t.num : ZMod p)≠0 := fun e => htnum ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  have hR : R≠0 := div_ne_zero nt dt
  have hQ : Q=(a:ZMod p)*R^3 := by
    have e := congrArg (Int.cast : ℤ → ZMod p) (clear_denominators hq)
    dsimp [Q,R]
    field_simp [dq,dt]
    push_cast at e
    linear_combination e
  unfold cubicRootCount
  simp only [Rat.den_intCast,Rat.num_intCast,Nat.cast_one,one_mul]
  convert card_twist hR hQ using 1
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  dsimp [Q]
  rw [eq_div_iff dq,mul_comm]

/-- A prime inert in the Eisenstein field has a unique cube root for
every residue class, including zero. -/
theorem inert_count {p : ℕ} (hp : p.Prime) (hh : p%3=2) (q : ℚ)
    (hden : ¬ p ∣ q.den) : cubicRootCount q p hp = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (q.num : ZMod p)/(q.den : ZMod p)
  have hd : (q.den : ZMod p)≠0 := fun e => hden ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hk : 3*(2*(p/3)+1)=2*(p-1)+1 := by have := hp.pos; omega
  have recover (x : ZMod p) : (x^3)^(2*(p/3)+1) = x := by
    by_cases h : x=0
    · subst x; simp
    · rw [←pow_mul,hk,pow_succ, mul_comm 2, pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow,one_mul]
  have hX : ∀ x : ZMod p, (q.den:ZMod p)*x^3=(q.num:ZMod p) ↔ x=a^(2*(p/3)+1) := by
    intro x
    have h0 : (q.den:ZMod p)*x^3=(q.num:ZMod p) ↔ x^3=a := by
      dsimp [a];rw [eq_div_iff hd,mul_comm]
    rw [h0]
    constructor
    · intro h;rw [←h,recover]
    · rintro rfl
      rw [← pow_mul, Nat.mul_comm, pow_mul, recover]
  unfold cubicRootCount
  apply Finset.card_eq_one.mpr
  refine ⟨a^(2*(p/3)+1),?_⟩
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact hX x

end Langlands.CubicRootTransport
