import DleenMath.NegativeHaarDrift.OddBlocks

/-! # The finite periodic average in the odd-prime linear bound -/
namespace DleenMath.NegativeHaarDrift
open Polynomial Finset

/-- The multiplicative order `ord_p(2)` used in Theorem `rate`. -/
noncomputable def twoOrder (p : ℕ) [Fact p.Prime] : ℕ := orderOf (2 : ZMod p)
noncomputable def residueSum (p : ℕ) [Fact p.Prime] : ℕ :=
  ∑ i ∈ range (twoOrder p), 2 ^ i % p
noncomputable def alpha (p : ℕ) [Fact p.Prime] : ℝ := (residueSum p : ℝ) / (p * twoOrder p)

variable (p : ℕ) [Fact p.Prime]

/-- Positivity of the order, with precisely the odd-characteristic hypothesis. -/
theorem twoOrder_pos (hp : Odd p) : 0 < twoOrder p := by
  have hp2 := (Fact.out : Nat.Prime p).two_le
  have hp3 : 2 < p := by obtain ⟨q, hq⟩ := hp; omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hh := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  apply IsOfFinOrder.orderOf_pos
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one htwo⟩

theorem two_residue_periodic (n : ℕ) : 2 ^ (n + twoOrder p) % p = 2 ^ n % p := by
  have heZ : (2 : ZMod p) ^ (n + twoOrder p) = (2 : ZMod p) ^ n := by
    rw [pow_add]
    change (2 : ZMod p) ^ n * (2 : ZMod p) ^ orderOf (2 : ZMod p) = _
    rw [pow_orderOf_eq_one, mul_one]
  have he : ((2 ^ (n + twoOrder p) : ℕ) : ZMod p) = ((2 ^ n : ℕ) : ZMod p) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using heZ
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

theorem residueSum_lt (hp : Odd p) : 0 < residueSum p ∧ residueSum p < p * twoOrder p := by
  have hd := twoOrder_pos p hp
  have hp2 := (Fact.out : Nat.Prime p).two_le
  have hlo : 1 ≤ residueSum p := by
    have hh := Finset.single_le_sum (f := fun i => 2 ^ i % p)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hd)
    simpa [residueSum, Nat.mod_eq_of_lt (by omega : 1 < p)] using hh
  have hle : residueSum p ≤ (twoOrder p) * (p - 1) := by
    calc
      _ ≤ ∑ _i ∈ range (twoOrder p), (p - 1) := by
        apply Finset.sum_le_sum
        intro i _
        have hh := Nat.mod_lt (2 ^ i) (Fact.out : Nat.Prime p).pos
        omega
      _ = _ := by simp
  constructor
  · omega
  · have hpred : p - 1 + 1 = p := by omega
    have hm := Nat.mul_lt_mul_of_pos_left (by omega : p - 1 < p) hd
    nlinarith

/-- Exact decomposition of a periodic sum into full periods and a remainder. -/
theorem periodic_sum_divmod (r : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
    (hper : ∀ i, r (i + d) = r i) (h : ℕ) :
    ∑ i ∈ range h, r i = (h / d) * (∑ i ∈ range d, r i) + ∑ i ∈ range (h % d), r i := by
  have hshift : ∀ q i, r (i + q * d) = r i := by
    intro q
    induction q with
    | zero => intro i; simp
    | succ q ih =>
      intro i
      rw [show i + (q + 1) * d = (i + q * d) + d by ring, hper, ih]
  have hfull : ∀ q, ∑ i ∈ range (q * d), r i = q * (∑ i ∈ range d, r i) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * d = q * d + d by ring, sum_range_add, ih]
      have hh : (∑ i ∈ range d, r (q * d + i)) = ∑ i ∈ range d, r i := by
        apply sum_congr rfl
        intro i _
        rw [Nat.add_comm, hshift]
      rw [hh]
      ring
  conv_lhs => rw [← Nat.div_add_mod h d]
  rw [Nat.mul_comm d (h / d), sum_range_add, hfull]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm, hshift]

/-- The bounded deficit of any initial segment of a nonnegative periodic sequence. -/
theorem periodic_sum_deficit (r : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
    (hper : ∀ i, r (i + d) = r i) (h : ℕ) :
    (∑ i ∈ range d, r i) * h ≤
      d * (∑ i ∈ range h, r i) + (d - 1) * (∑ i ∈ range d, r i) := by
  let S := ∑ i ∈ range d, r i
  have he := periodic_sum_divmod r d hd hper h
  have hsum : (h / d) * S ≤ ∑ i ∈ range h, r i := by
    change (h / d) * (∑ i ∈ range d, r i) ≤ _
    rw [he]
    omega
  have hrem : h % d ≤ d - 1 := by have := Nat.mod_lt h hd; omega
  calc
    S * h = S * ((h / d) * d + h % d) := by
      congr 1
      simpa only [Nat.mul_comm d (h / d)] using (Nat.div_add_mod h d).symm
    _ = d * ((h / d) * S) + (h % d) * S := by ring
    _ ≤ d * (∑ i ∈ range h, r i) + (d - 1) * S :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsum) (Nat.mul_le_mul_right _ hrem)

variable {k : Type*} [Field k] [CharP k p]
include p

/-- The periodic average converts the exact block law into the uniform
linear lower bound at every completed `p`-step induced block. -/
theorem odd_block_linear_bound (hp : Odd p) (j : ℕ) :
    residueSum p * j + twoOrder p ≤
      twoOrder p * ((W (1 : k))^[p * j] X).natDegree + (twoOrder p - 1) * residueSum p := by
  obtain ⟨h, l, b, A, hj, _, _, _, hdegree⟩ := odd_block_degree_accounting (k := k) p hp j
  have hd := twoOrder_pos p hp
  have hdef := periodic_sum_deficit (fun i => 2 ^ i % p) (twoOrder p) hd
    (two_residue_periodic p) h
  have hS := (residueSum_lt p hp).2.le
  have hSl := Nat.mul_le_mul_right l hS
  rw [hdegree]
  change residueSum p * j + twoOrder p ≤ _
  change residueSum p * h ≤ twoOrder p * (∑ i ∈ range h, 2 ^ i % p) +
    (twoOrder p - 1) * residueSum p at hdef
  calc
    _ = twoOrder p + (residueSum p * h + residueSum p * l) := by rw [← hj]; ring
    _ ≤ twoOrder p + ((twoOrder p * (∑ i ∈ range h, 2 ^ i % p) +
        (twoOrder p - 1) * residueSum p) + (p * twoOrder p) * l) := by omega
    _ = _ := by ring

end DleenMath.NegativeHaarDrift
