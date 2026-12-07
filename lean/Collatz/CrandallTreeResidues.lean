import Collatz.CrandallChildrenBijection

/-!
# Residues in the backward tree of `U_q`: T1 at every fertile node, T1a and T3

This module kernel-checks, for a prime `q`, parts of §1–§2 of
`artifacts/crandall-large-q-0926/proof.md` (finding `05863fc2`).  It builds on the root case
of T1 in `Collatz.CrandallChildrenBijection` (`f`, `mul_f`, `f_sub_dvd_iff_int`).

**Hypotheses.**  As in that module, `q` is a prime and `ℓ` a natural number with
`q ∣ 2^ℓ - 1` and `q^2 ∤ 2^ℓ - 1`.  For `ℓ = ord_q 2` this is the non-Wieferich
condition.  Any `ℓ` satisfying the two divisibilities works: the children with exponents
`a₀ + ℓ t` form a subfamily of all children, and every statement below that uses `ℓ` is an
existence statement.

**Objects.**
* `U q x = x / 2` on even `x`, `(q x + 1) / 2` on odd `x`, on `ℕ`, and
  `ReachesOne q x := ∃ k, (U q)^[k] x = 1`.
* `IsOddChild q y x`: `x` is odd and positive and `2^a y = q x + 1` for some `a ≥ 1`.
* `Gen q n x`: generations.  `Gen q 0 1`, and `Gen q (n+1) x` when `x ≠ 1` is an odd child
  of some `y` with `Gen q n y`.
* `child q ℓ a₀ y t = (2^(a₀ + ℓ t) y - 1) / q`, the prose's `x_t`.

**Results.**
* Dynamics: `IsOddChild.reachesOne` (transfer), `Gen.unique` (the generation of a node is
  unique), and `reachesOne_iff_gen`: for odd `q`, `x` reaches 1 exactly when `x = 2^j z`
  with `z` in some generation.
* **T1 at a general node** (prime `q`): `child_sub_child_zero` (Lemma 1,
  `x_t = x_0 + 2^a₀ y f(t)`), `child_sub_dvd_iff` (`q^k ∣ x_t - x_s ↔ q^k ∣ t - s`),
  `child_block_bijective` (T1 (iii): each block of `q^k` consecutive `t` maps bijectively
  onto `ZMod (q^k)`), and `children_infinite` (the odd children of a fertile `y` meet every
  class mod `q^k` infinitely often).  `child_wieferich_stuck` is the Wieferich contrast.
* **T1a (a)**, for any `q` with a Wieferich witness `p` (`WieferichWitness q p`):
  `WieferichWitness.gen_le_one` (no node of generation `≥ 2`) and
  `WieferichWitness.reachesOne_cases` (every `x` reaching 1 is `2^j` or `2^j z` with `z` an
  odd child of 1 divisible by `p`).  `wieferichWitness_of_orderOf` derives the witness from
  `p q ∣ 2^(ord_q 2) - 1`.
* **T1a (b)**: `gen_infinite`, every generation `n + 1` meets every class mod `q^k`
  infinitely often.  `gen_dichotomy` packages (a) and (b) for prime `q` and
  `ℓ = orderOf (2 : ZMod q)`.
* **T3**: `reachesOne_classes_infinite`, every pair (class mod `2^e`, class mod `q^k`),
  with either parity, contains infinitely many `x` reaching 1 (this also gives the first
  bullet of Corollary T3a), and `reachesOne_odd_classes_infinite`, the odd form stated in T3.

The proof of T3 is an induction on `e` over *all* classes mod `2^e`: an odd class is reached
through the child with exponent `a = 1` of a node in the class `(1 + q c)/2 mod 2^(e-1)`,
which may be even, and an even class by doubling.  The prose instead keeps the parent odd
and uses the exponent `a = v₂(1 + q c)`; `reachesOne_odd_classes_infinite_prose` formalizes
that route too, with `lift_step` as its key step.

* **T3b**: `joint_classes_mod_prime`, for a prime `r ≠ 2, q` with `gcd(q, ord_r 2^ℓ) = 1`,
  every joint class `(b mod q, ρ mod r)` contains an odd `x` reaching 1; the transitivity
  step is the abstract `affine_closed_eq_univ`.

Composite `q` is not formalized here.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Collatz.CrandallTree

/-! ### The map `U q`, reaching 1, odd children, generations -/

/-- The map `U_q`: `x / 2` on even `x`, `(q x + 1) / 2` on odd `x`. -/
def U (q x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (q * x + 1) / 2

/-- `x` reaches `1` under iteration of `U q`. -/
def ReachesOne (q x : ℕ) : Prop := ∃ k : ℕ, (U q)^[k] x = 1

/-- `x` is an odd child of `y`: `x` is odd and positive and `2^a y = q x + 1` for some
`a ≥ 1`.  Then `U q x = 2^(a-1) y`, and `a - 1` halvings lead to `y`
(`IsOddChild.iterate_eq`).  Oddness and positivity of `x` follow from the equation
(`isOddChild_of_eq`). -/
def IsOddChild (q y x : ℕ) : Prop := Odd x ∧ 0 < x ∧ ∃ a ≥ 1, 2 ^ a * y = q * x + 1

/-- Generations of the backward tree of `1`: `Gen q 0 1`, and `Gen q (n+1) x` when `x` is an
odd child of some `y` with `Gen q n y`, excluding the trivial loop `x = 1`. -/
inductive Gen (q : ℕ) : ℕ → ℕ → Prop
  | root : Gen q 0 1
  | step {n y x : ℕ} : Gen q n y → IsOddChild q y x → x ≠ 1 → Gen q (n + 1) x

variable {q ℓ : ℕ}

theorem U_even {x : ℕ} (h : x % 2 = 0) : U q x = x / 2 := by
  unfold U
  rw [if_pos h]

theorem U_odd {x : ℕ} (h : x % 2 = 1) : U q x = (q * x + 1) / 2 := by
  unfold U
  rw [if_neg (by omega)]

theorem U_two_mul (x : ℕ) : U q (2 * x) = x := by
  rw [U_even (by omega)]
  omega

theorem U_zero : U q 0 = 0 := by
  simp [U]

theorem iterate_U_two_pow_mul (j y : ℕ) : (U q)^[j] (2 ^ j * y) = y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 2 ^ (j + 1) * y = 2 * (2 ^ j * y) := by ring
    rw [h, Function.iterate_succ_apply, U_two_mul, ih]

theorem reachesOne_one : ReachesOne q 1 := ⟨0, rfl⟩

theorem ReachesOne.of_iterate {x j : ℕ} (h : ReachesOne q ((U q)^[j] x)) :
    ReachesOne q x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩

theorem ReachesOne.two_pow_mul {y : ℕ} (j : ℕ) (h : ReachesOne q y) :
    ReachesOne q (2 ^ j * y) :=
  ReachesOne.of_iterate (j := j) (by rw [iterate_U_two_pow_mul]; exact h)

theorem ReachesOne.two_mul {y : ℕ} (h : ReachesOne q y) : ReachesOne q (2 * y) :=
  ReachesOne.of_iterate (j := 1) (by rw [Function.iterate_one, U_two_mul]; exact h)

/-- `0` does not reach `1`, so every element of `S_q` is positive. -/
theorem ReachesOne.pos {x : ℕ} (h : ReachesOne q x) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · obtain ⟨k, hk⟩ := h
    rw [Function.iterate_fixed U_zero] at hk
    omega
  · exact hx

/-- The equation `2^a y = q x + 1` with `a ≥ 1` forces `x` to be odd. -/
theorem odd_of_two_pow_mul_eq {a y x : ℕ} (ha : 1 ≤ a) (h : 2 ^ a * y = q * x + 1) :
    Odd x := by
  by_contra hx
  have hxe : Even x := Nat.not_odd_iff_even.mp hx
  have h1 : Even (2 ^ a * y) :=
    Nat.even_mul.mpr (Or.inl (Nat.even_pow.mpr ⟨even_two, by omega⟩))
  rw [h] at h1
  exact Nat.even_add_one.mp h1 (Nat.even_mul.mpr (Or.inr hxe))

/-- `IsOddChild q y x` from the equation alone. -/
theorem isOddChild_of_eq {a y x : ℕ} (ha : 1 ≤ a) (h : 2 ^ a * y = q * x + 1) :
    IsOddChild q y x :=
  ⟨odd_of_two_pow_mul_eq ha h, (odd_of_two_pow_mul_eq ha h).pos, a, ha, h⟩

/-- `IsOddChild q y X.toNat` from an integer equation `q X = 2^a y - 1`, `X ≥ 0`. -/
theorem isOddChild_of_int {a y : ℕ} (ha : 1 ≤ a) {X : ℤ} (hX : 0 ≤ X)
    (h : (q : ℤ) * X = 2 ^ a * (y : ℤ) - 1) : IsOddChild q y X.toNat := by
  have hXc : ((X.toNat : ℕ) : ℤ) = X := Int.toNat_of_nonneg hX
  generalize X.toNat = N at hXc ⊢
  subst hXc
  apply isOddChild_of_eq ha
  have h' : ((2 ^ a * y : ℕ) : ℤ) = ((q * N + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- An odd child reaches its parent: `(U q)^[a] x = y`. -/
theorem IsOddChild.iterate_eq {y x : ℕ} (h : IsOddChild q y x) : ∃ a, (U q)^[a] x = y := by
  obtain ⟨hx, -, a, ha, he⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  refine ⟨b + 1, ?_⟩
  have e : q * x + 1 = 2 * (2 ^ b * y) := by
    rw [← he]
    ring
  rw [Function.iterate_succ_apply, U_odd (Nat.odd_iff.mp hx), e,
    Nat.mul_div_cancel_left _ two_pos, iterate_U_two_pow_mul]

/-- **Transfer.**  An odd child of a node that reaches 1 reaches 1. -/
theorem IsOddChild.reachesOne {y x : ℕ} (h : IsOddChild q y x) (hy : ReachesOne q y) :
    ReachesOne q x := by
  obtain ⟨a, ha⟩ := h.iterate_eq
  exact ReachesOne.of_iterate (j := a) (by rw [ha]; exact hy)

theorem Gen.odd {n x : ℕ} (h : Gen q n x) : Odd x := by
  cases h with
  | root => exact odd_one
  | step _ hc _ => exact hc.1

theorem Gen.reachesOne {n x : ℕ} (h : Gen q n x) : ReachesOne q x := by
  induction h with
  | root => exact reachesOne_one
  | step _ hc _ ih => exact hc.reachesOne ih

theorem gen_zero_iff {x : ℕ} : Gen q 0 x ↔ x = 1 := by
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact Gen.root

theorem gen_one_iff {x : ℕ} : Gen q 1 x ↔ IsOddChild q 1 x ∧ x ≠ 1 := by
  constructor
  · intro h
    cases h with
    | step hy hc hx1 =>
      rw [gen_zero_iff] at hy
      subst hy
      exact ⟨hc, hx1⟩
  · rintro ⟨hc, hx1⟩
    exact Gen.step Gen.root hc hx1

theorem odd_part_eq_aux {a d y z : ℕ} (hy : Odd y) (h : 2 ^ a * y = 2 ^ (a + d) * z) :
    y = z := by
  rw [pow_add, mul_assoc] at h
  have h' : y = 2 ^ d * z := Nat.eq_of_mul_eq_mul_left (by positivity) h
  cases d with
  | zero => simpa using h'
  | succ d =>
    exfalso
    have hev : Even y := by
      rw [h']
      exact Nat.even_mul.mpr (Or.inl (Nat.even_pow.mpr ⟨even_two, by omega⟩))
    exact Nat.not_even_iff_odd.mpr hy hev

/-- The odd part is unique: `2^a y = 2^b z` with `y`, `z` odd gives `y = z`. -/
theorem odd_part_unique {a b y z : ℕ} (hy : Odd y) (hz : Odd z)
    (h : 2 ^ a * y = 2 ^ b * z) : y = z := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact odd_part_eq_aux hy h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (odd_part_eq_aux hz h.symm).symm

/-- The generation of a node is unique: the parent of an odd child is its odd part
`(q x + 1) / 2^v₂(q x + 1)`, and `1` has no parent in the tree. -/
theorem Gen.unique {n m x : ℕ} (hn : Gen q n x) (hm : Gen q m x) : n = m := by
  induction hn generalizing m with
  | root =>
    cases hm with
    | root => rfl
    | step _ _ h1 => exact absurd rfl h1
  | @step n y x hy hc hx1 ih =>
    cases hm with
    | root => exact absurd rfl hx1
    | @step n' y' _ hy' hc' _ =>
      obtain ⟨-, -, a, -, ha⟩ := hc
      obtain ⟨-, -, a', -, ha'⟩ := hc'
      have hyy : y = y' := odd_part_unique hy.odd hy'.odd (ha.trans ha'.symm)
      subst hyy
      rw [ih hy']

/-- For odd `q`, `x` reaches 1 exactly when `x = 2^j z` with `z` in some generation. -/
theorem reachesOne_iff_gen (hq : q % 2 = 1) {x : ℕ} :
    ReachesOne q x ↔ ∃ n j z, Gen q n z ∧ x = 2 ^ j * z := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing x with
    | zero => exact ⟨0, 0, 1, Gen.root, by simpa using hk⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨n, j, z, hz, hUx⟩ := ih hk
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx
      · rw [U_even hx] at hUx
        refine ⟨n, j + 1, z, hz, ?_⟩
        rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc]
        generalize 2 ^ j * z = w at hUx ⊢
        omega
      · rw [U_odd hx] at hUx
        have hqx : q * x % 2 = 1 :=
          Nat.odd_iff.mp ((Nat.odd_iff.mpr hq).mul (Nat.odd_iff.mpr hx))
        have he : 2 ^ (j + 1) * z = q * x + 1 := by
          rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc]
          generalize 2 ^ j * z = w at hUx ⊢
          generalize q * x = v at hUx hqx ⊢
          omega
        by_cases hx1 : x = 1
        · exact ⟨0, 0, 1, Gen.root, by simp [hx1]⟩
        · exact ⟨n + 1, 0, x, Gen.step hz (isOddChild_of_eq (by omega) he) hx1, by ring⟩
  · rintro ⟨n, j, z, hz, rfl⟩
    exact hz.reachesOne.two_pow_mul j

/-! ### T1 at a general fertile node -/

/-- The children `x_t = (2^(a₀ + ℓ t) y - 1) / q` of `y`; an exact division when
`q ∣ 2^a₀ y - 1` (`y` fertile with admissible exponent `a₀`) and `q ∣ 2^ℓ - 1`. -/
def child (q ℓ a₀ : ℕ) (y : ℤ) (t : ℕ) : ℤ := ((2 : ℤ) ^ (a₀ + ℓ * t) * y - 1) / (q : ℤ)

theorem dvd_child_num (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) {a₀ : ℕ} {y : ℤ}
    (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1) (t : ℕ) : (q : ℤ) ∣ 2 ^ (a₀ + ℓ * t) * y - 1 := by
  have e : (2 : ℤ) ^ (a₀ + ℓ * t) * y - 1 =
      (2 ^ a₀ * y - 1) + 2 ^ a₀ * y * (2 ^ (ℓ * t) - 1) := by
    rw [pow_add]
    ring
  rw [e]
  exact dvd_add hfert (Dvd.dvd.mul_left (hq1.trans (two_pow_sub_one_dvd ℓ t)) _)

/-- The defining identity `q x_t = 2^(a₀ + ℓ t) y - 1`. -/
theorem mul_child (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) {a₀ : ℕ} {y : ℤ}
    (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1) (t : ℕ) :
    (q : ℤ) * child q ℓ a₀ y t = 2 ^ (a₀ + ℓ * t) * y - 1 :=
  Int.mul_ediv_cancel' (dvd_child_num hq1 hfert t)

/-- **Lemma 1 (children formula).**  `x_t = x_0 + 2^a₀ y f(t)`. -/
theorem child_sub_child_zero (hq0 : q ≠ 0) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) {a₀ : ℕ} {y : ℤ}
    (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1) (t : ℕ) :
    child q ℓ a₀ y t - child q ℓ a₀ y 0 = 2 ^ a₀ * y * f q ℓ t := by
  have hq0' : (q : ℤ) ≠ 0 := by exact_mod_cast hq0
  apply mul_left_cancel₀ hq0'
  have e1 := mul_child hq1 hfert t
  have e0 := mul_child hq1 hfert 0
  have ef := mul_f hq1 t
  rw [mul_zero, add_zero] at e0
  rw [pow_add] at e1
  linear_combination e1 - e0 - 2 ^ a₀ * y * ef

theorem child_sub_child (hq0 : q ≠ 0) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) {a₀ : ℕ} {y : ℤ}
    (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1) (s t : ℕ) :
    child q ℓ a₀ y t - child q ℓ a₀ y s = 2 ^ a₀ * y * (f q ℓ t - f q ℓ s) := by
  linear_combination child_sub_child_zero hq0 hq1 hfert t - child_sub_child_zero hq0 hq1 hfert s

/-- `2^a₀ y ≡ 1 (mod q)` is coprime to `q^k`. -/
theorem isCoprime_fert {a₀ : ℕ} {y : ℤ} (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1) (k : ℕ) :
    IsCoprime ((q : ℤ) ^ k) (2 ^ a₀ * y) := by
  obtain ⟨m, hm⟩ := hfert
  exact IsCoprime.pow_left ⟨-m, 1, by linear_combination hm⟩

/-- **T1 (iii), differences.**  For a fertile `y`, `q^k ∣ x_t - x_s ↔ q^k ∣ t - s`. -/
theorem child_sub_dvd_iff (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {a₀ : ℕ} {y : ℤ} (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1)
    (k s t : ℕ) :
    (q : ℤ) ^ k ∣ child q ℓ a₀ y t - child q ℓ a₀ y s ↔ (q : ℤ) ^ k ∣ (t : ℤ) - (s : ℤ) := by
  rw [child_sub_child hq.ne_zero hq1 hfert, ← f_sub_dvd_iff_int hq hq1 hW k s t]
  exact ⟨(isCoprime_fert hfert k).dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- A map `g : ℕ → ℤ` with `q^k ∣ g t - g s ↔ q^k ∣ t - s` is a bijection from every block
of `q^k` consecutive integers onto `ZMod (q^k)`. -/
theorem block_bijective (hq0 : q ≠ 0) {k : ℕ} {g : ℕ → ℤ}
    (hg : ∀ s t : ℕ, (q : ℤ) ^ k ∣ g t - g s ↔ (q : ℤ) ^ k ∣ (t : ℤ) - (s : ℤ)) (t0 : ℕ) :
    Function.Bijective (fun i : Fin (q ^ k) => ((g (t0 + i.val) : ℤ) : ZMod (q ^ k))) := by
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq0⟩
  have hinj : Function.Injective
      (fun i : Fin (q ^ k) => ((g (t0 + i.val) : ℤ) : ZMod (q ^ k))) := by
    intro i j hij
    have h : ((q ^ k : ℕ) : ℤ) ∣ g (t0 + j.val) - g (t0 + i.val) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hij
    rw [Nat.cast_pow, hg] at h
    have hi : ((i.val : ℕ) : ℤ) < (q : ℤ) ^ k := by exact_mod_cast i.isLt
    have hj : ((j.val : ℕ) : ℤ) < (q : ℤ) ^ k := by exact_mod_cast j.isLt
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    apply Fin.ext
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩

/-- **T1 (iii) at a general fertile node** (prime non-Wieferich `q`).  For every fertile `y`
(`q ∣ 2^a₀ y - 1`), every `k` and every block `t0, …, t0 + q^k - 1`, the map
`t ↦ x_t mod q^k` is a bijection onto `ZMod (q^k)`. -/
theorem child_block_bijective (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {a₀ : ℕ} {y : ℤ} (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1)
    (k t0 : ℕ) :
    Function.Bijective
      (fun i : Fin (q ^ k) => ((child q ℓ a₀ y (t0 + i.val) : ℤ) : ZMod (q ^ k))) :=
  block_bijective (g := child q ℓ a₀ y) hq.ne_zero
    (fun s t => child_sub_dvd_iff hq hq1 hW hfert k s t) t0

/-- Block surjectivity: every block of `q^k` consecutive `t` has some `x_t ≡ c (mod q^k)`. -/
theorem child_block_surj (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {a₀ : ℕ} {y : ℤ} (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1)
    (k t0 : ℕ) (c : ℤ) :
    ∃ t : ℕ, t0 ≤ t ∧ t < t0 + q ^ k ∧ (q : ℤ) ^ k ∣ child q ℓ a₀ y t - c := by
  obtain ⟨i, hi⟩ := (child_block_bijective hq hq1 hW hfert k t0).2 (c : ZMod (q ^ k))
  have hlt := i.isLt
  refine ⟨t0 + i.val, Nat.le_add_right t0 i.val, by omega, ?_⟩
  have h : ((q ^ k : ℕ) : ℤ) ∣ c - child q ℓ a₀ y (t0 + i.val) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi
  rw [Nat.cast_pow, dvd_sub_comm] at h
  exact h

/-- **Wieferich contrast at a general node.**  If `q^2 ∣ 2^ℓ - 1`, every `x_t` is
`≡ x_0 (mod q)`. -/
theorem child_wieferich_stuck (hq0 : q ≠ 0) (hW : (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {a₀ : ℕ}
    {y : ℤ} (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1) (t : ℕ) :
    (q : ℤ) ∣ child q ℓ a₀ y t - child q ℓ a₀ y 0 := by
  have hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1 := (dvd_pow_self (q : ℤ) two_ne_zero).trans hW
  rw [child_sub_child_zero hq0 hq1 hfert]
  exact dvd_mul_of_dvd_right (wieferich_stuck hq0 hW t) _

theorem child_pos (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) {a₀ y : ℕ} (ha₀ : 1 ≤ a₀) (hy : 0 < y)
    (hfert : (q : ℤ) ∣ 2 ^ a₀ * (y : ℤ) - 1) (t : ℕ) : 0 < child q ℓ a₀ y t := by
  have e := mul_child hq1 hfert t
  have h2 : (2 : ℕ) ≤ 2 ^ (a₀ + ℓ * t) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (a₀ + ℓ * t) := Nat.pow_le_pow_right two_pos (by omega)
  have h2' : (2 : ℤ) ≤ 2 ^ (a₀ + ℓ * t) := by exact_mod_cast h2
  have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy
  have hq' : (0 : ℤ) ≤ q := by positivity
  have h3 : (0 : ℤ) < (q : ℤ) * child q ℓ a₀ y t := by
    rw [e]
    nlinarith
  exact pos_of_mul_pos_right h3 hq'

theorem toNat_eq_toNat {X Y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X.toNat = Y.toNat) :
    X = Y := by
  rw [← Int.toNat_of_nonneg hX, ← Int.toNat_of_nonneg hY, h]

/-- `t ↦ x_t` is injective (the numerators `2^(a₀ + ℓ t) y - 1` are). -/
theorem child_toNat_injective (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) (hℓ : ℓ ≠ 0) {a₀ y : ℕ}
    (ha₀ : 1 ≤ a₀) (hy : 0 < y) (hfert : (q : ℤ) ∣ 2 ^ a₀ * (y : ℤ) - 1) :
    Function.Injective (fun t => (child q ℓ a₀ y t).toNat) := by
  intro s t hst
  have hpos := child_pos hq1 ha₀ hy hfert
  have e : child q ℓ a₀ y s = child q ℓ a₀ y t :=
    toNat_eq_toNat (hpos s).le (hpos t).le hst
  have es := mul_child hq1 hfert s
  have et := mul_child hq1 hfert t
  rw [e] at es
  have hy' : (y : ℤ) ≠ 0 := by exact_mod_cast hy.ne'
  have h2 : (2 : ℤ) ^ (a₀ + ℓ * s) = 2 ^ (a₀ + ℓ * t) := by
    apply mul_right_cancel₀ hy'
    linarith
  have h2n : (2 : ℕ) ^ (a₀ + ℓ * s) = 2 ^ (a₀ + ℓ * t) := by exact_mod_cast h2
  have h3 : a₀ + ℓ * s = a₀ + ℓ * t := Nat.pow_right_injective (le_refl 2) h2n
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hℓ) (by omega)

/-- **T1 at a general node, infinitely often.**  For a fertile `y` (`q ∣ 2^a₀ y - 1`,
`a₀ ≥ 1`), every class `c mod q^k` contains infinitely many odd children of `y`.  (`y > 0`
is not assumed: `q ∤ -1`.) -/
theorem children_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {a₀ y : ℕ} (ha₀ : 1 ≤ a₀)
    (hfert : (q : ℤ) ∣ 2 ^ a₀ * (y : ℤ) - 1) (k : ℕ) (c : ℤ) :
    {x : ℕ | IsOddChild q y x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - c}.Infinite := by
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with rfl | h
    · exfalso
      have h1 : (q : ℤ) ∣ 1 := by simpa using dvd_neg.mpr hfert
      exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by rwa [Nat.cast_one]))
    · exact h
  have hpos := child_pos hq1 ha₀ hy hfert
  have hS : {t : ℕ | (q : ℤ) ^ k ∣ child q ℓ a₀ y t - c}.Infinite :=
    Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨t, ht, -, hdvd⟩ := child_block_surj hq hq1 hW hfert k (N + 1) c
      exact ⟨t, hdvd, by omega⟩
  refine Set.infinite_of_injOn_mapsTo (f := fun t => (child q ℓ a₀ y t).toNat) ?_ ?_ hS
  · intro s _ t _ hst
    exact child_toNat_injective hq1 (ell_ne_zero hW) ha₀ hy hfert hst
  · intro t ht
    show IsOddChild q y (child q ℓ a₀ y t).toNat ∧
      (q : ℤ) ^ k ∣ ((child q ℓ a₀ y t).toNat : ℤ) - c
    refine ⟨isOddChild_of_int (by omega : 1 ≤ a₀ + ℓ * t) (hpos t).le
      (mul_child hq1 hfert t), ?_⟩
    rw [Int.toNat_of_nonneg (hpos t).le]
    exact ht

/-! ### T1a (a): a Wieferich witness bounds the depth of the tree -/

/-- A Wieferich witness for `U q`: a divisor `p > 1` of `q` with `p q ∣ 2^m - 1` whenever
`q ∣ 2^m - 1` (the `ℕ` form of `ModTwoCoprime.WieferichWitness q 1 p`). -/
def WieferichWitness (q p : ℕ) : Prop :=
  1 < p ∧ p ∣ q ∧ ∀ m : ℕ, (q : ℤ) ∣ 2 ^ m - 1 → (p : ℤ) * q ∣ 2 ^ m - 1

/-- `p q ∣ 2^(ord_q 2) - 1` gives a Wieferich witness.  (For one `ℓ` that is not a multiple
of the order this fails: `q = p = 3`, `ℓ = 6`.) -/
theorem wieferichWitness_of_orderOf {p : ℕ} (hp : 1 < p) (hpq : p ∣ q)
    (h : (p : ℤ) * q ∣ 2 ^ orderOf (2 : ZMod q) - 1) : WieferichWitness q p := by
  refine ⟨hp, hpq, fun m hm => ?_⟩
  have h2 : (2 : ZMod q) ^ m = 1 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ m - 1) q).mpr hm
    push_cast at h0
    exact sub_eq_zero.mp h0
  obtain ⟨t, rfl⟩ := orderOf_dvd_of_pow_eq_one h2
  exact h.trans (two_pow_sub_one_dvd _ t)

/-- Every odd child of `1` is divisible by `p`. -/
theorem WieferichWitness.dvd_of_isOddChild_one {p : ℕ} (hW : WieferichWitness q p)
    (hq0 : q ≠ 0) {x : ℕ} (hx : IsOddChild q 1 x) : p ∣ x := by
  obtain ⟨-, -, a, -, ha⟩ := hx
  have hz : (2 : ℤ) ^ a - 1 = q * x := by
    have h' : ((2 ^ a * 1 : ℕ) : ℤ) = ((q * x + 1 : ℕ) : ℤ) := by rw [ha]
    push_cast at h'
    linarith
  have h1 := hW.2.2 a ⟨x, hz⟩
  rw [hz, mul_comm (p : ℤ) q] at h1
  exact Int.natCast_dvd_natCast.mp ((mul_dvd_mul_iff_left (by exact_mod_cast hq0)).mp h1)

/-- A multiple of `p` has no odd child. -/
theorem WieferichWitness.not_isOddChild {p : ℕ} (hW : WieferichWitness q p) {y x : ℕ}
    (hy : p ∣ y) : ¬ IsOddChild q y x := by
  rintro ⟨-, -, a, -, ha⟩
  have h1 : p ∣ q * x + 1 := by
    rw [← ha]
    exact Dvd.dvd.mul_left hy _
  have h2 : p ∣ q * x := Dvd.dvd.mul_right hW.2.1 x
  have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  have h4 := Nat.le_of_dvd one_pos h3
  have h5 := hW.1
  omega

theorem WieferichWitness.gen_cases {p : ℕ} (hW : WieferichWitness q p) (hq0 : q ≠ 0)
    {n x : ℕ} (h : Gen q n x) : (n = 0 ∧ x = 1) ∨ (n = 1 ∧ p ∣ x) := by
  induction h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | step _ hc _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨-, hpy⟩
    · exact Or.inr ⟨rfl, hW.dvd_of_isOddChild_one hq0 hc⟩
    · exact absurd hc (hW.not_isOddChild hpy)

/-- **T1a (a), generation form.**  Under a Wieferich witness no node has generation `≥ 2`:
`G_n = ∅` for `n ≥ 2`. -/
theorem WieferichWitness.gen_le_one {p : ℕ} (hW : WieferichWitness q p) (hq0 : q ≠ 0)
    {n x : ℕ} (h : Gen q n x) : n ≤ 1 := by
  rcases hW.gen_cases hq0 h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

/-- **T1a (a), dynamics form.**  Under a Wieferich witness and odd `q`, every `x` reaching 1
is a power of 2, or `2^j z` with `z ≠ 1` an odd child of `1` divisible by `p`. -/
theorem WieferichWitness.reachesOne_cases (hq : q % 2 = 1) {p : ℕ}
    (hW : WieferichWitness q p) {x : ℕ} (hx : ReachesOne q x) :
    (∃ j, x = 2 ^ j) ∨ ∃ j z, x = 2 ^ j * z ∧ IsOddChild q 1 z ∧ z ≠ 1 ∧ p ∣ z := by
  obtain ⟨n, j, z, hz, rfl⟩ := (reachesOne_iff_gen hq).mp hx
  have hq0 : q ≠ 0 := by omega
  rcases hW.gen_cases hq0 hz with ⟨-, rfl⟩ | ⟨rfl, hpz⟩
  · exact Or.inl ⟨j, mul_one _⟩
  · obtain ⟨hc, hz1⟩ := gen_one_iff.mp hz
    exact Or.inr ⟨j, z, rfl, hc, hz1, hpz⟩

/-! ### T1a (b): every generation meets every class -/

theorem gen_step_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {n y : ℕ} (hy : Gen q n y)
    (hy1 : (q : ℤ) ∣ (y : ℤ) - 1) (k : ℕ) (c : ℤ) :
    {x : ℕ | Gen q (n + 1) x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - c}.Infinite := by
  have hfert : (q : ℤ) ∣ 2 ^ ℓ * (y : ℤ) - 1 := by
    have e : (2 : ℤ) ^ ℓ * y - 1 = (2 ^ ℓ - 1) * y + (y - 1) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right hq1 _) hy1
  have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (ell_ne_zero hW)
  refine ((children_infinite hq hq1 hW hℓ hfert k c).sdiff (Set.finite_singleton 1)).mono ?_
  rintro x ⟨⟨hc, hxc⟩, hx1⟩
  exact ⟨Gen.step hy hc hx1, hxc⟩

/-- **T1a (b).**  For a prime non-Wieferich `q`, every generation `G_(n+1)` contains
infinitely many elements of every residue class modulo every `q^k`. -/
theorem gen_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (n k : ℕ) (c : ℤ) :
    {x : ℕ | Gen q (n + 1) x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - c}.Infinite := by
  induction n generalizing k c with
  | zero => exact gen_step_infinite hq hq1 hW Gen.root (by simp) k c
  | succ n ih =>
    obtain ⟨y, hy, hy1⟩ := (ih 1 1).nonempty
    exact gen_step_infinite hq hq1 hW hy (by rwa [pow_one] at hy1) k c

/-- **T1a, the Franco–Pomerance dichotomy for prime `q`**, with `ℓ = ord_q 2`: if
`q^2 ∣ 2^ℓ - 1` there is no node of generation `≥ 2`; otherwise every generation `n + 1`
meets every class modulo every `q^k` infinitely often. -/
theorem gen_dichotomy (hq : q.Prime) :
    ((q : ℤ) ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1 → ∀ n x, Gen q n x → n ≤ 1) ∧
    (¬ (q : ℤ) ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1 →
      ∀ n k (c : ℤ), {x : ℕ | Gen q (n + 1) x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - c}.Infinite) := by
  have hq1 : (q : ℤ) ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [pow_orderOf_eq_one, sub_self]
  constructor
  · intro hW n x h
    have hwit : WieferichWitness q q :=
      wieferichWitness_of_orderOf hq.one_lt dvd_rfl (by rwa [← sq])
    exact hwit.gen_le_one hq.ne_zero h
  · intro hW n k c
    exact gen_infinite hq hq1 hW n k c

/-! ### T3: joint classes mod `2^e` and mod `q^k` -/

theorem isCoprime_two (hq : q % 2 = 1) : IsCoprime (2 : ℤ) q := by
  obtain ⟨j, hj⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
  exact ⟨-(j : ℤ), 1, by rw [hj]; push_cast; ring⟩

/-- `2^a` is invertible modulo `q^m` for odd `q`. -/
theorem exists_two_pow_mul_sub_dvd (hq : q % 2 = 1) (a m : ℕ) (r : ℤ) :
    ∃ s : ℤ, (q : ℤ) ^ m ∣ 2 ^ a * s - r := by
  obtain ⟨u, v, huv⟩ := (isCoprime_two hq).pow (m := a) (n := m)
  exact ⟨u * r, -(r * v), by linear_combination r * huv⟩

theorem pos_of_mul_eq {X r : ℤ} (h : (q : ℤ) * X = r) (hr : 0 < r) : 0 < X := by
  have hq' : (0 : ℤ) ≤ q := by positivity
  exact pos_of_mul_pos_right (by rw [h]; exact hr) hq'

/-- **T3, all classes** (and the first bullet of Corollary T3a).  For a prime non-Wieferich
`q`, every `e`, `k` and every pair of classes `c mod 2^e`, `b mod q^k` (of either parity),
infinitely many `x` reaching 1 satisfy `x ≡ c (mod 2^e)` and `x ≡ b (mod q^k)`. -/
theorem reachesOne_classes_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) (e k : ℕ) (c b : ℤ) :
    {x : ℕ | ReachesOne q x ∧ (2 : ℤ) ^ e ∣ (x : ℤ) - c ∧ (q : ℤ) ^ k ∣ (x : ℤ) - b}.Infinite := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqz : Odd (q : ℤ) := (Int.odd_coe_nat q).mpr (odd_of_nonWieferich hq hq1 hW)
  induction e generalizing k c b with
  | zero =>
    have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (ell_ne_zero hW)
    refine (children_infinite hq hq1 hW hℓ (y := 1) (by simpa using hq1) k b).mono ?_
    rintro x ⟨hx, hxb⟩
    exact ⟨hx.reachesOne reachesOne_one, by simp, hxb⟩
  | succ e ih =>
    rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · -- An even class `c`: the doubles `2 y` of the class `c / 2 mod 2^e`.
      obtain ⟨b₀, hb₀⟩ := exists_two_pow_mul_sub_dvd hqo 1 k b
      refine Set.infinite_of_injOn_mapsTo (f := fun y : ℕ => 2 * y) ?_ ?_ (ih k (c / 2) b₀)
      · intro y₁ _ y₂ _ h
        have h' : 2 * y₁ = 2 * y₂ := h
        omega
      · rintro y ⟨hy, hyc, hyb⟩
        show ReachesOne q (2 * y) ∧ (2 : ℤ) ^ (e + 1) ∣ ((2 * y : ℕ) : ℤ) - c ∧
          (q : ℤ) ^ k ∣ ((2 * y : ℕ) : ℤ) - b
        refine ⟨hy.two_mul, ?_, ?_⟩
        · have e1 : ((2 * y : ℕ) : ℤ) - c = 2 * ((y : ℤ) - c / 2) := by
            push_cast
            omega
          rw [e1, pow_succ']
          exact mul_dvd_mul_left 2 hyc
        · have e2 : ((2 * y : ℕ) : ℤ) - b = 2 * ((y : ℤ) - b₀) + (2 ^ 1 * b₀ - b) := by
            push_cast
            ring
          rw [e2]
          exact dvd_add (Dvd.dvd.mul_left hyb 2) hb₀
    · -- An odd class `c`: the child `(2 y - 1) / q` (exponent `1`) of a node `y` in the
      -- class `(1 + q c) / 2 mod 2^e` and `(1 + q b) / 2 mod q^(k+1)`.
      obtain ⟨m, hm⟩ : Odd ((q : ℤ) * c) := hqz.mul (Int.odd_iff.mpr hc)
      obtain ⟨b₁, hb₁⟩ := exists_two_pow_mul_sub_dvd hqo 1 (k + 1) (1 + q * b)
      have key : ∀ y : ℕ, (q : ℤ) ^ (k + 1) ∣ (y : ℤ) - b₁ →
          (q : ℤ) * ((2 * (y : ℤ) - 1) / q) = 2 * y - 1 ∧
            (q : ℤ) ^ (k + 1) ∣ 2 * (y : ℤ) - 1 - q * b := by
        intro y hyb
        have hA : (q : ℤ) ^ (k + 1) ∣ 2 * (y : ℤ) - 1 - q * b := by
          have e1 : 2 * (y : ℤ) - 1 - q * b =
              2 * ((y : ℤ) - b₁) + (2 ^ 1 * b₁ - (1 + q * b)) := by ring
          rw [e1]
          exact dvd_add (Dvd.dvd.mul_left hyb 2) hb₁
        have hB : (q : ℤ) ∣ 2 * (y : ℤ) - 1 := by
          have e2 : 2 * (y : ℤ) - 1 = (2 * (y : ℤ) - 1 - q * b) + q * b := by ring
          rw [e2]
          exact dvd_add ((dvd_pow_self (q : ℤ) (Nat.succ_ne_zero k)).trans hA)
            (dvd_mul_right _ _)
        exact ⟨Int.mul_ediv_cancel' hB, hA⟩
      refine Set.infinite_of_injOn_mapsTo
        (f := fun y : ℕ => ((2 * (y : ℤ) - 1) / q).toNat) ?_ ?_ (ih (k + 1) (m + 1) b₁)
      · intro y₁ hy₁ y₂ hy₂ h
        obtain ⟨e₁, -⟩ := key y₁ hy₁.2.2
        obtain ⟨e₂, -⟩ := key y₂ hy₂.2.2
        have p₁ := hy₁.1.pos
        have p₂ := hy₂.1.pos
        have n₁ := pos_of_mul_eq e₁ (by omega)
        have n₂ := pos_of_mul_eq e₂ (by omega)
        have hX := toNat_eq_toNat n₁.le n₂.le h
        rw [hX] at e₁
        omega
      · rintro y ⟨hy, hyc, hyb⟩
        obtain ⟨hX, hA⟩ := key y hyb
        have hy0 := hy.pos
        have hpos := pos_of_mul_eq hX (by omega)
        show ReachesOne q ((2 * (y : ℤ) - 1) / q).toNat ∧
          (2 : ℤ) ^ (e + 1) ∣ ((((2 * (y : ℤ) - 1) / q).toNat : ℕ) : ℤ) - c ∧
          (q : ℤ) ^ k ∣ ((((2 * (y : ℤ) - 1) / q).toNat : ℕ) : ℤ) - b
        rw [Int.toNat_of_nonneg hpos.le]
        refine ⟨(isOddChild_of_int (a := 1) le_rfl hpos.le (by rw [hX, pow_one])).reachesOne hy,
          ?_, ?_⟩
        · apply (isCoprime_two hqo).pow_left.dvd_of_dvd_mul_left
          have e3 : (q : ℤ) * ((2 * (y : ℤ) - 1) / q - c) = 2 * ((y : ℤ) - (m + 1)) := by
            rw [mul_sub, hX]
            linear_combination -hm
          rw [e3, pow_succ']
          exact mul_dvd_mul_left 2 hyc
        · have e4 : (q : ℤ) * ((2 * (y : ℤ) - 1) / q - b) = 2 * (y : ℤ) - 1 - q * b := by
            rw [mul_sub, hX]
          rw [pow_succ', ← e4] at hA
          exact (mul_dvd_mul_iff_left hq0).mp hA

/-- **T3.**  For a prime non-Wieferich `q`, every `e ≥ 1`, every `k`, every odd class
`c mod 2^e` and every class `b mod q^k` contain infinitely many odd `x` reaching 1. -/
theorem reachesOne_odd_classes_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {e : ℕ} (he : 1 ≤ e) (k : ℕ) {c : ℤ} (hc : Odd c)
    (b : ℤ) :
    {x : ℕ | Odd x ∧ ReachesOne q x ∧ (2 : ℤ) ^ e ∣ (x : ℤ) - c ∧
      (q : ℤ) ^ k ∣ (x : ℤ) - b}.Infinite := by
  refine (reachesOne_classes_infinite hq hq1 hW e k c b).mono ?_
  rintro x ⟨hx, hxc, hxb⟩
  refine ⟨?_, hx, hxc, hxb⟩
  have h2 : (2 : ℤ) ∣ (x : ℤ) - c := (dvd_pow_self (2 : ℤ) (by omega : e ≠ 0)).trans hxc
  have hc' := Int.odd_iff.mp hc
  exact Nat.odd_iff.mpr (by omega)

/-! ### T3 by the route of `proof.md` §2 -/

/-- **The step of T3 in `proof.md` §2.**  If `a ≥ 1`, `y > 0`,
`2^a y ≡ 1 + q c (mod 2^e)` and `2^a y ≡ 1 + q b (mod q^(k+1))`, then `y` is fertile with
`a` admissible, and its child `x = (2^a y - 1)/q` (exponent `a`) lies in the class
`(c mod 2^e, b mod q^k)`. -/
theorem lift_step (hqo : q % 2 = 1) {a e k y : ℕ} (ha : 1 ≤ a) (hy : 0 < y) {b c : ℤ}
    (h2 : (2 : ℤ) ^ e ∣ 2 ^ a * (y : ℤ) - (1 + q * c))
    (hqk : (q : ℤ) ^ (k + 1) ∣ 2 ^ a * (y : ℤ) - (1 + q * b)) :
    IsOddChild q y ((2 ^ a * (y : ℤ) - 1) / q).toNat ∧
      (2 : ℤ) ^ e ∣ (2 ^ a * (y : ℤ) - 1) / q - c ∧
      (q : ℤ) ^ k ∣ (2 ^ a * (y : ℤ) - 1) / q - b ∧
      0 < (2 ^ a * (y : ℤ) - 1) / q ∧
      (q : ℤ) * ((2 ^ a * (y : ℤ) - 1) / q) = 2 ^ a * (y : ℤ) - 1 := by
  have hq0 : (q : ℤ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  have hB : (q : ℤ) ∣ 2 ^ a * (y : ℤ) - 1 := by
    have e2 : 2 ^ a * (y : ℤ) - 1 = (2 ^ a * (y : ℤ) - (1 + q * b)) + q * b := by ring
    rw [e2]
    exact dvd_add ((dvd_pow_self (q : ℤ) (Nat.succ_ne_zero k)).trans hqk) (dvd_mul_right _ _)
  have hX : (q : ℤ) * ((2 ^ a * (y : ℤ) - 1) / q) = 2 ^ a * (y : ℤ) - 1 :=
    Int.mul_ediv_cancel' hB
  have h2a : (2 : ℤ) ≤ 2 ^ a := by
    have h' : (2 : ℕ) ≤ 2 ^ a := by
      simpa using Nat.pow_le_pow_right two_pos ha
    exact_mod_cast h'
  have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy
  have hpos : 0 < (2 ^ a * (y : ℤ) - 1) / q := pos_of_mul_eq hX (by nlinarith)
  refine ⟨isOddChild_of_int ha hpos.le hX, ?_, ?_, hpos, hX⟩
  · apply (isCoprime_two hqo).pow_left.dvd_of_dvd_mul_left
    have e3 : (q : ℤ) * ((2 ^ a * (y : ℤ) - 1) / q - c) = 2 ^ a * (y : ℤ) - (1 + q * c) := by
      rw [mul_sub, hX]
      ring
    rw [e3]
    exact h2
  · have e4 : (q : ℤ) * ((2 ^ a * (y : ℤ) - 1) / q - b) = 2 ^ a * (y : ℤ) - (1 + q * b) := by
      rw [mul_sub, hX]
      ring
    rw [pow_succ', ← e4] at hqk
    exact (mul_dvd_mul_iff_left hq0).mp hqk

/-- `min(v₂(d), e)`, as the largest `a ≤ e` with `2^a ∣ d`. -/
theorem exists_two_adic_cap (d : ℤ) (e : ℕ) :
    ∃ a, a ≤ e ∧ (2 : ℤ) ^ a ∣ d ∧ (a < e → ¬ (2 : ℤ) ^ (a + 1) ∣ d) ∧
      ∀ m, m ≤ e → (2 : ℤ) ^ m ∣ d → m ≤ a := by
  classical
  exact ⟨Nat.findGreatest (fun a => (2 : ℤ) ^ a ∣ d) e, Nat.findGreatest_le e,
    Nat.findGreatest_spec (P := fun a => (2 : ℤ) ^ a ∣ d) (Nat.zero_le e) (by simp),
    fun h => Nat.findGreatest_is_greatest (Nat.lt_add_one _) (Nat.succ_le_of_lt h),
    fun _ hm hdm => Nat.le_findGreatest hm hdm⟩

/-- **T3 by the route of `proof.md` §2.**  The statement of
`reachesOne_odd_classes_infinite` (here for every `e`), proved by the prose's induction on `e`
over odd classes:
* if `2^e ∣ 1 + q c`, the children `x_t` of `1` with exponent `ℓ + ℓ t ≥ e` all lie in
  `c mod 2^e`, and T1 (iii) places infinitely many of them in `b mod q^k`;
* otherwise `a = v₂(1 + q c) < e`, and the child with exponent `a` of each odd `y ∈ S_q` in the
  class `((1 + q c)/2^a mod 2^(e-a), (1 + q b) 2^(-a) mod q^(k+1))` (induction hypothesis) lies in
  `(c mod 2^e, b mod q^k)` (`lift_step`). -/
theorem reachesOne_odd_classes_infinite_prose (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) :
    ∀ (e k : ℕ) (c b : ℤ), Odd c →
      {x : ℕ | Odd x ∧ ReachesOne q x ∧ (2 : ℤ) ^ e ∣ (x : ℤ) - c ∧
        (q : ℤ) ^ k ∣ (x : ℤ) - b}.Infinite := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  have hqz : Odd (q : ℤ) := (Int.odd_coe_nat q).mpr (odd_of_nonWieferich hq hq1 hW)
  have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (ell_ne_zero hW)
  have hfert1 : (q : ℤ) ∣ 2 ^ ℓ * ((1 : ℕ) : ℤ) - 1 := by simpa using hq1
  have hpos := child_pos hq1 hℓ one_pos hfert1
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro k c b hc
    by_cases hge : (2 : ℤ) ^ e ∣ 1 + q * c
    · -- The children `x_t` of `1` with `t ≥ e`, so exponent `ℓ + ℓ t ≥ e`.
      have hS : {t : ℕ | e ≤ t ∧ (q : ℤ) ^ k ∣ child q ℓ ℓ ((1 : ℕ) : ℤ) t - b}.Infinite :=
        Set.infinite_of_forall_exists_gt fun N => by
          obtain ⟨t, ht, -, hdvd⟩ := child_block_surj hq hq1 hW hfert1 k (N + 1 + e) b
          exact ⟨t, ⟨by omega, hdvd⟩, by omega⟩
      refine Set.infinite_of_injOn_mapsTo
        (f := fun t => (child q ℓ ℓ ((1 : ℕ) : ℤ) t).toNat) ?_ ?_ hS
      · intro s _ t _ hst
        exact child_toNat_injective hq1 (ell_ne_zero hW) hℓ one_pos hfert1 hst
      · rintro t ⟨hte, htb⟩
        have hch := isOddChild_of_int (by omega : 1 ≤ ℓ + ℓ * t) (hpos t).le
          (mul_child hq1 hfert1 t)
        have htl : t ≤ ℓ * t := Nat.le_mul_of_pos_left t (by omega)
        show Odd (child q ℓ ℓ ((1 : ℕ) : ℤ) t).toNat ∧
          ReachesOne q (child q ℓ ℓ ((1 : ℕ) : ℤ) t).toNat ∧
          (2 : ℤ) ^ e ∣ ((child q ℓ ℓ ((1 : ℕ) : ℤ) t).toNat : ℤ) - c ∧
          (q : ℤ) ^ k ∣ ((child q ℓ ℓ ((1 : ℕ) : ℤ) t).toNat : ℤ) - b
        rw [Int.toNat_of_nonneg (hpos t).le]
        refine ⟨hch.1, hch.reachesOne reachesOne_one, ?_, htb⟩
        apply (isCoprime_two hqo).pow_left.dvd_of_dvd_mul_left
        have e5 : (q : ℤ) * (child q ℓ ℓ ((1 : ℕ) : ℤ) t - c) =
            2 ^ (ℓ + ℓ * t) - (1 + q * c) := by
          rw [mul_sub, mul_child hq1 hfert1 t, Nat.cast_one]
          ring
        rw [e5]
        exact dvd_sub (pow_dvd_pow 2 (by omega)) hge
    · -- `a = v₂(1 + q c) < e`: the child with exponent `a`.
      obtain ⟨a, hae, hda, hmax, hall⟩ := exists_two_adic_cap (1 + q * c) e
      have h2d : (2 : ℤ) ^ 1 ∣ 1 + q * c := by
        obtain ⟨m, hm⟩ := hqz.mul hc
        exact ⟨m + 1, by rw [hm]; ring⟩
      have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | h
        · exact (hge (by simp)).elim
        · exact h
      have ha1 : 1 ≤ a := hall 1 he1 h2d
      have hae' : a < e := lt_of_le_of_ne hae (fun h => hge (h ▸ hda))
      obtain ⟨c', hc'⟩ := hda
      have hc'odd : Odd c' := by
        rcases Int.emod_two_eq_zero_or_one c' with h0 | h1
        · exfalso
          obtain ⟨w, hw⟩ : ∃ w, c' = 2 * w := ⟨c' / 2, by omega⟩
          exact hmax hae' ⟨w, by rw [hc', hw]; ring⟩
        · exact Int.odd_iff.mpr h1
      obtain ⟨b', hb'⟩ := exists_two_pow_mul_sub_dvd hqo a (k + 1) (1 + q * b)
      have key : ∀ y : ℕ, 0 < y → (2 : ℤ) ^ (e - a) ∣ (y : ℤ) - c' →
          (q : ℤ) ^ (k + 1) ∣ (y : ℤ) - b' →
          IsOddChild q y ((2 ^ a * (y : ℤ) - 1) / q).toNat ∧
            (2 : ℤ) ^ e ∣ (2 ^ a * (y : ℤ) - 1) / q - c ∧
            (q : ℤ) ^ k ∣ (2 ^ a * (y : ℤ) - 1) / q - b ∧
            0 < (2 ^ a * (y : ℤ) - 1) / q ∧
            (q : ℤ) * ((2 ^ a * (y : ℤ) - 1) / q) = 2 ^ a * (y : ℤ) - 1 := by
        intro y hy hyc hyb
        refine lift_step hqo ha1 hy ?_ ?_
        · have hsplit : (2 : ℤ) ^ e = 2 ^ a * 2 ^ (e - a) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hc', ← mul_sub, hsplit]
          exact mul_dvd_mul_left _ hyc
        · have e6 : 2 ^ a * (y : ℤ) - (1 + q * b) =
              2 ^ a * ((y : ℤ) - b') + (2 ^ a * b' - (1 + q * b)) := by ring
          rw [e6]
          exact dvd_add (Dvd.dvd.mul_left hyb _) hb'
      refine Set.infinite_of_injOn_mapsTo
        (f := fun y : ℕ => ((2 ^ a * (y : ℤ) - 1) / q).toNat) ?_ ?_
        (ih (e - a) (by omega) (k + 1) c' b' hc'odd)
      · intro y₁ hy₁ y₂ hy₂ h
        obtain ⟨-, -, -, p₁, e₁⟩ := key y₁ hy₁.2.1.pos hy₁.2.2.1 hy₁.2.2.2
        obtain ⟨-, -, -, p₂, e₂⟩ := key y₂ hy₂.2.1.pos hy₂.2.2.1 hy₂.2.2.2
        have hX := toNat_eq_toNat p₁.le p₂.le h
        rw [hX] at e₁
        have h2a : (2 : ℤ) ^ a * y₁ = 2 ^ a * y₂ := by linarith
        have h12 : (y₁ : ℤ) = y₂ :=
          mul_left_cancel₀ (pow_ne_zero a (two_ne_zero : (2 : ℤ) ≠ 0)) h2a
        exact_mod_cast h12
      · rintro y ⟨-, hy, hyc, hyb⟩
        obtain ⟨hch, hx2, hxq, hxpos, -⟩ := key y hy.pos hyc hyb
        show Odd ((2 ^ a * (y : ℤ) - 1) / q).toNat ∧
          ReachesOne q ((2 ^ a * (y : ℤ) - 1) / q).toNat ∧
          (2 : ℤ) ^ e ∣ ((((2 ^ a * (y : ℤ) - 1) / q).toNat : ℕ) : ℤ) - c ∧
          (q : ℤ) ^ k ∣ ((((2 ^ a * (y : ℤ) - 1) / q).toNat : ℕ) : ℤ) - b
        rw [Int.toNat_of_nonneg hxpos.le]
        exact ⟨hch.1, hch.reachesOne hy, hx2, hxq⟩

/-! ### T3b: prime moduli `r` with `gcd(q, ord_r 2^ℓ) = 1` -/

/-- **The transitivity step of T3b.**  A nonempty subset of `ZMod r` (`r` prime) closed under
two affine maps `z ↦ l z + μ` and `z ↦ l' z + μ`, with `l ≠ l'` nonzero and `μ ≠ 0`, is
everything: the commutator of the two maps is the translation by `(l - l') μ ≠ 0`. -/
theorem affine_closed_eq_univ {r : ℕ} [hr : Fact r.Prime] {P : Set (ZMod r)}
    (hne : P.Nonempty) {l l' μ : ZMod r} (hl : l ≠ 0) (hl' : l' ≠ 0) (hll : l ≠ l')
    (hμ : μ ≠ 0) (hA : ∀ z ∈ P, l * z + μ ∈ P) (hB : ∀ z ∈ P, l' * z + μ ∈ P) (z : ZMod r) :
    z ∈ P := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  -- An injective self-map of the finite set `P` is onto `P`.
  have pre : ∀ m : ZMod r, m ≠ 0 → (∀ w ∈ P, m * w + μ ∈ P) →
      ∀ w ∈ P, ∃ v ∈ P, m * v + μ = w := by
    intro m hm hmP w hw
    have hinj : Function.Injective (fun v : ZMod r => m * v + μ) := by
      intro v₁ v₂ h
      have h' : m * v₁ + μ = m * v₂ + μ := h
      exact mul_left_cancel₀ hm (add_right_cancel h')
    have hsub : (fun v : ZMod r => m * v + μ) '' P ⊆ P := by
      rintro _ ⟨v, hv, rfl⟩
      exact hmP v hv
    have heq := Set.eq_of_subset_of_ncard_le hsub (Set.ncard_image_of_injective P hinj).ge
    rw [← heq] at hw
    obtain ⟨v, hv, hvw⟩ := hw
    exact ⟨v, hv, hvw⟩
  have hδ : (l - l') * μ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hll) hμ
  have htrans : ∀ w ∈ P, w + (l - l') * μ ∈ P := by
    intro w hw
    obtain ⟨w₁, hw₁, h₁⟩ := pre l' hl' hB w hw
    obtain ⟨w₂, hw₂, h₂⟩ := pre l hl hA w₁ hw₁
    have e : w + (l - l') * μ = l * (l' * w₂ + μ) + μ := by
      linear_combination -h₁ - l' * h₂
    rw [e]
    exact hA _ (hB w₂ hw₂)
  obtain ⟨p₀, hp₀⟩ := hne
  have hn : ∀ n : ℕ, p₀ + (n : ZMod r) * ((l - l') * μ) ∈ P := by
    intro n
    induction n with
    | zero => simpa using hp₀
    | succ n ih =>
      have e : p₀ + ((n + 1 : ℕ) : ZMod r) * ((l - l') * μ) =
          (p₀ + (n : ZMod r) * ((l - l') * μ)) + (l - l') * μ := by
        push_cast
        ring
      rw [e]
      exact htrans _ ih
  have hz := hn ((z - p₀) / ((l - l') * μ)).val
  have e : p₀ + (((z - p₀) / ((l - l') * μ)).val : ZMod r) * ((l - l') * μ) = z := by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hδ]
    ring
  rwa [e] at hz

/-- For `gcd(q, π) = 1`, the children `x_(π s)` of a fertile `y` meet every class mod `q`. -/
theorem exists_child_mul (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {π : ℕ} (hcop : Nat.Coprime q π) {a₀ : ℕ} {y : ℤ}
    (hfert : (q : ℤ) ∣ 2 ^ a₀ * y - 1) (b : ℤ) :
    ∃ s : ℕ, (q : ℤ) ∣ child q ℓ a₀ y (π * s) - b := by
  have hcopZ : IsCoprime (q : ℤ) (π : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hg : ∀ s t : ℕ, (q : ℤ) ^ 1 ∣ child q ℓ a₀ y (π * t) - child q ℓ a₀ y (π * s) ↔
      (q : ℤ) ^ 1 ∣ (t : ℤ) - (s : ℤ) := by
    intro s t
    rw [child_sub_dvd_iff hq hq1 hW hfert 1 (π * s) (π * t), pow_one]
    push_cast
    rw [← mul_sub]
    exact ⟨hcopZ.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  obtain ⟨i, hi⟩ := (block_bijective (g := fun s => child q ℓ a₀ y (π * s)) (k := 1)
    hq.ne_zero hg 0).2 (b : ZMod (q ^ 1))
  refine ⟨0 + i.val, ?_⟩
  have h : ((q ^ 1 : ℕ) : ℤ) ∣ b - child q ℓ a₀ y (π * (0 + i.val)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi
  rw [Nat.cast_pow, pow_one, dvd_sub_comm] at h
  exact h

/-- **T3b** (prime `q`).  Let `q` be non-Wieferich for `ℓ`, and let `r ∤ 2q` be a prime with
`gcd(q, ord_r(2^ℓ)) = 1`.  Every joint class `(b mod q, ρ mod r)` contains an odd `x`
reaching 1. -/
theorem joint_classes_mod_prime (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {r : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hcop : Nat.Coprime q (orderOf ((2 : ZMod r) ^ ℓ))) (b : ℤ) (ρ : ZMod r) :
    ∃ x : ℕ, Odd x ∧ ReachesOne q x ∧ (q : ℤ) ∣ (x : ℤ) - b ∧ (x : ZMod r) = ρ := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (ell_ne_zero hW)
  have hqr : (q : ZMod r) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hrq ((Nat.prime_dvd_prime_iff_eq hr.out hq).mp h)
  have h2r : (2 : ZMod r) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp h')
  have hu0 : (q : ZMod r)⁻¹ ≠ 0 := inv_ne_zero hqr
  let P : Set (ZMod r) := {σ | ∀ b : ℤ, ∃ x : ℕ, Odd x ∧ ReachesOne q x ∧
    (q : ℤ) ∣ (x : ℤ) - b ∧ (x : ZMod r) = σ}
  -- A node `y ∈ S_q` with admissible exponent `a₀` puts `q⁻¹ (2^a₀ y - 1) mod r` into `P`:
  -- its children `x_t` with `t ≡ 0 (mod ord_r 2^ℓ)` meet every class mod `q`.
  have node : ∀ (y a₀ : ℕ), ReachesOne q y → 1 ≤ a₀ → (q : ℤ) ∣ 2 ^ a₀ * (y : ℤ) - 1 →
      (q : ZMod r)⁻¹ * (2 ^ a₀ * (y : ZMod r) - 1) ∈ P := by
    intro y a₀ hy ha₀ hfert b'
    obtain ⟨s, hs⟩ := exists_child_mul hq hq1 hW hcop hfert b'
    have hpos := child_pos hq1 ha₀ hy.pos hfert (orderOf ((2 : ZMod r) ^ ℓ) * s)
    have hch := isOddChild_of_int (by omega : 1 ≤ a₀ + ℓ * (orderOf ((2 : ZMod r) ^ ℓ) * s))
      hpos.le (mul_child hq1 hfert _)
    refine ⟨_, hch.1, hch.reachesOne hy, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg hpos.le]
      exact hs
    · have hc : (((child q ℓ a₀ y (orderOf ((2 : ZMod r) ^ ℓ) * s)).toNat : ℕ) : ZMod r) =
          ((child q ℓ a₀ y (orderOf ((2 : ZMod r) ^ ℓ) * s) : ℤ) : ZMod r) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
      have hm := congrArg (Int.cast : ℤ → ZMod r)
        (mul_child hq1 hfert (orderOf ((2 : ZMod r) ^ ℓ) * s))
      push_cast at hm
      rw [pow_add, pow_mul, pow_mul, pow_orderOf_eq_one, one_pow, mul_one] at hm
      rw [hc, ← hm, inv_mul_cancel_left₀ hqr]
  have hP0 : (q : ZMod r)⁻¹ * (2 ^ ℓ * ((1 : ℕ) : ZMod r) - 1) ∈ P :=
    node 1 ℓ reachesOne_one hℓ (by simpa using hq1)
  -- Closure: `σ ∈ P` gives `q⁻¹ (2^c σ - 1) ∈ P` for `c ≥ 1`, through a node `y ≡ σ (mod r)`
  -- with `y ≡ 2^(-c) (mod q)`, for which `c` is admissible.
  have hstep : ∀ c : ℕ, 1 ≤ c → ∀ σ ∈ P, (q : ZMod r)⁻¹ * (2 ^ c * σ - 1) ∈ P := by
    intro c hc σ hσ
    obtain ⟨β, hβ⟩ := exists_two_pow_mul_sub_dvd hqo c 1 1
    rw [pow_one] at hβ
    obtain ⟨y, -, hy, hyβ, hyσ⟩ := hσ β
    have hfert : (q : ℤ) ∣ 2 ^ c * (y : ℤ) - 1 := by
      have e : 2 ^ c * (y : ℤ) - 1 = 2 ^ c * ((y : ℤ) - β) + (2 ^ c * β - 1) := by ring
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left hyβ _) hβ
    have hmem := node y c hy hc hfert
    rwa [hyσ] at hmem
  have h4r : (4 : ZMod r) ≠ 0 := by
    rw [show (4 : ZMod r) = 2 * 2 by norm_num]
    exact mul_ne_zero h2r h2r
  have hne : (q : ZMod r)⁻¹ * 2 ≠ (q : ZMod r)⁻¹ * 4 := by
    intro h
    apply h2r
    have h' := mul_left_cancel₀ hu0 h
    linear_combination -h'
  have hall : ρ ∈ P := affine_closed_eq_univ ⟨_, hP0⟩ (mul_ne_zero hu0 h2r)
    (mul_ne_zero hu0 h4r) hne (neg_ne_zero.mpr hu0)
    (fun z hz => by
      have hmem := hstep 1 le_rfl z hz
      convert hmem using 1
      ring)
    (fun z hz => by
      have hmem := hstep 2 (by norm_num) z hz
      convert hmem using 1
      ring) ρ
  exact hall b

end Collatz.CrandallTree

#print axioms Collatz.CrandallTree.IsOddChild.reachesOne
#print axioms Collatz.CrandallTree.Gen.unique
#print axioms Collatz.CrandallTree.reachesOne_iff_gen
#print axioms Collatz.CrandallTree.child_sub_child_zero
#print axioms Collatz.CrandallTree.child_sub_dvd_iff
#print axioms Collatz.CrandallTree.child_block_bijective
#print axioms Collatz.CrandallTree.child_block_surj
#print axioms Collatz.CrandallTree.child_wieferich_stuck
#print axioms Collatz.CrandallTree.children_infinite
#print axioms Collatz.CrandallTree.wieferichWitness_of_orderOf
#print axioms Collatz.CrandallTree.WieferichWitness.gen_le_one
#print axioms Collatz.CrandallTree.WieferichWitness.reachesOne_cases
#print axioms Collatz.CrandallTree.gen_infinite
#print axioms Collatz.CrandallTree.gen_dichotomy
#print axioms Collatz.CrandallTree.reachesOne_classes_infinite
#print axioms Collatz.CrandallTree.reachesOne_odd_classes_infinite
#print axioms Collatz.CrandallTree.lift_step
#print axioms Collatz.CrandallTree.reachesOne_odd_classes_infinite_prose
#print axioms Collatz.CrandallTree.affine_closed_eq_univ
#print axioms Collatz.CrandallTree.joint_classes_mod_prime
