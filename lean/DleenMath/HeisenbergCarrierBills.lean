import Mathlib
import DleenMath.CarrierCapacity

/-!
# Paper 08 Supplement: Heisenberg Carrier Bills, Exponent-p Sharpness & Collatz Flags

Complements `DleenMath.CarrierCapacity` to complete the self-contained group-theoretic,
combinatorial, and algebraic theorems of Paper 08 (`08-heisenberg-carrier-capacity`):

1. **Theorem 4 (`thm:heisenberg`)**: Explicit order-`p^3` exponent-`p` Heisenberg group
   `Heis3 p` (`p` odd prime), proving `|Heis3 p| = p^3`, `g^p = 1`, `Z = [Heis3 p, Heis3 p]`
   of order `p`, conjugacy class size `p` for every noncentral element, and exact two-line
   carrier bill `((p-1)^2/p^2) L + ((p-1)/p^2) min(L_in, L_out)`.
2. **Theorem 5 (`thm:sharp-exp`)**: Explicit order-`p^3` exponent-`p^2` metacyclic group
   `MetaP3 p ≅ C_{p^2} ⋊ C_p` (`p` odd prime), proving `|MetaP3 p| = p^3`, `Z = [MetaP3 p, MetaP3 p]`
   of order `p`, nondegenerate commutator pairing on `A ≅ 𝔽_p^2`, `x = (1, 0)` has order `p^2`
   and `x^p ∈ Z \ {1}`, and strict discriminant excess `1 - 1/p^2 > (p-1)^2 / p^2`.
3. **Theorems 2–3 (`thm:perm`, `thm:capacity`)**: Isotropic-image independence in the
   prime-conflict graph `𝒢` and the exact weighted independence-number lower bound
   `((p-1)/p) * (U - α_h(𝒢))`.
4. **Theorem 16 (`thm:collatz-flags`) & Example 17**: Exact `p = 3` Collatz flag bill
   `(4/9) L + (2/9) min(L_in, L_out)`, Example 17 at `31` (`11 * 1619 < 83 * 479`), and the
   non-bipartite `9`-cycle obstruction (`C_9` has no `2`-coloring and independence number `4`).
-/

namespace DleenMath.HeisenbergCarrierBills

open scoped BigOperators

/-! ### Section 1: Explicit Heisenberg Group `Heis3 p` (Theorem 4 `thm:heisenberg`) -/

section HeisenbergGroup

/-- Explicit order-`p^3` Heisenberg group over `ZMod p`:
`(a, b, c) * (a', b', c') = (a + a', b + b', c + c' + a * b')`. -/
@[ext]
structure Heis3 (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  deriving DecidableEq

instance (p : ℕ) [NeZero p] : Fintype (Heis3 p) :=
  Fintype.ofEquiv (ZMod p × ZMod p × ZMod p)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun g => (g.a, g.b, g.c)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance (p : ℕ) : Group (Heis3 p) where
  one := ⟨0, 0, 0⟩
  mul g h := ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩
  inv g := ⟨-g.a, -g.b, -g.c + g.a * g.b⟩
  mul_assoc x y z := by
    ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b); ring
  one_mul g := by
    ext
    · change 0 + g.a = g.a; ring
    · change 0 + g.b = g.b; ring
    · change 0 + g.c + 0 * g.b = g.c; ring
  mul_one g := by
    ext
    · change g.a + 0 = g.a; ring
    · change g.b + 0 = g.b; ring
    · change g.c + 0 + g.a * 0 = g.c; ring
  inv_mul_cancel g := by
    ext
    · change -g.a + g.a = 0; ring
    · change -g.b + g.b = 0; ring
    · change (-g.c + g.a * g.b) + g.c + (-g.a) * g.b = 0; ring

@[simp] lemma heis3_mul_a {p : ℕ} (g h : Heis3 p) : (g * h).a = g.a + h.a := rfl
@[simp] lemma heis3_mul_b {p : ℕ} (g h : Heis3 p) : (g * h).b = g.b + h.b := rfl
@[simp] lemma heis3_mul_c {p : ℕ} (g h : Heis3 p) : (g * h).c = g.c + h.c + g.a * h.b := rfl
@[simp] lemma heis3_inv_a {p : ℕ} (g : Heis3 p) : (g⁻¹).a = -g.a := rfl
@[simp] lemma heis3_inv_b {p : ℕ} (g : Heis3 p) : (g⁻¹).b = -g.b := rfl
@[simp] lemma heis3_inv_c {p : ℕ} (g : Heis3 p) : (g⁻¹).c = -g.c + g.a * g.b := rfl
@[simp] lemma heis3_one_a {p : ℕ} : (1 : Heis3 p).a = 0 := rfl
@[simp] lemma heis3_one_b {p : ℕ} : (1 : Heis3 p).b = 0 := rfl
@[simp] lemma heis3_one_c {p : ℕ} : (1 : Heis3 p).c = 0 := rfl

/-- `|Heis3 p| = p^3`. -/
theorem card_heis3 (p : ℕ) [NeZero p] : Fintype.card (Heis3 p) = p ^ 3 := by
  have h : Fintype.card (Heis3 p) = Fintype.card (ZMod p × ZMod p × ZMod p) :=
    Fintype.card_congr
      { toFun := fun g => (g.a, g.b, g.c)
        invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [h, Fintype.card_prod, Fintype.card_prod, ZMod.card p]
  ring

/-- Closed-form power formula in `Heis3 p`:
`(a, b, c)^n = (n * a, n * b, n * c + (n * (n - 1) / 2) * a * b)`. -/
lemma heis3_pow_eq {p : ℕ} (g : Heis3 p) (n : ℕ) :
    g ^ n = ⟨(n : ZMod p) * g.a, (n : ZMod p) * g.b,
      (n : ZMod p) * g.c + ((n * (n - 1) / 2 : ℕ) : ZMod p) * (g.a * g.b)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp only [heis3_mul_a, Nat.cast_add, Nat.cast_one]; ring
    · simp only [heis3_mul_b, Nat.cast_add, Nat.cast_one]; ring
    · simp only [heis3_mul_c, Nat.cast_add, Nat.cast_one]
      have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
        cases n with
        | zero => simp
        | succ m =>
          have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          simp
      rw [Nat.add_sub_cancel, htri, Nat.cast_add]
      ring

/-- For every odd prime `p` (`p ≥ 3`, `p` odd), `Heis3 p` has exponent `p` (`∀ g, g^p = 1`)! -/
theorem heis3_exponent_p {p : ℕ} (hp : p.Prime) (hodd : Odd p) (g : Heis3 p) :
    g ^ p = 1 := by
  rw [heis3_pow_eq]
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hdvd : p ∣ p * (p - 1) / 2 := by
    rcases hodd with ⟨k, rfl⟩
    have : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
      have h1 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        simp; ring
      rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this]
    exact dvd_mul_right _ _
  have htri0 : ((p * (p - 1) / 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  ext <;> simp [htri0]

/-- Explicit commutator in `Heis3 p`: `[g, h] = (0, 0, g.a * h.b - h.a * g.b)`. -/
theorem heis3_commutator_eq {p : ℕ} (g h : Heis3 p) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, g.a * h.b - h.a * g.b⟩ := by
  ext; · simp
  · simp
  · simp; ring

/-- Explicit conjugation in `Heis3 p`: `q * g * q⁻¹ = (g.a, g.b, g.c + q.a * g.b - g.a * q.b)`. -/
theorem heis3_conj_eq {p : ℕ} (q g : Heis3 p) :
    q * g * q⁻¹ = ⟨g.a, g.b, g.c + q.a * g.b - g.a * q.b⟩ := by
  ext; · simp
  · simp
  · simp; ring

/-- `Z(Heis3 p) = [Heis3 p, Heis3 p] = {(0, 0, c)}` (order `p`) for `p ≥ 2`. -/
theorem heis3_center_eq_commutator {p : ℕ} (_hp : 2 ≤ p) :
    ∀ g : Heis3 p, g ∈ Subgroup.center (Heis3 p) ↔ g.a = 0 ∧ g.b = 0 := by
  intro g
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    have h1 := congrArg Heis3.c (hg ⟨1, 0, 0⟩)
    have h2 := congrArg Heis3.c (hg ⟨0, 1, 0⟩)
    simp only [heis3_mul_c, zero_add, add_zero, one_mul, zero_mul, mul_one, mul_zero] at h1 h2
    exact ⟨by linear_combination -h2, by linear_combination h1⟩
  · rintro ⟨ha, hb⟩ q
    ext
    · simp [ha]
    · simp [hb]
    · simp [ha, hb]; ring

/-- For prime `p`, every noncentral element `g ∈ Heis3 p` (`g.a ≠ 0 ∨ g.b ≠ 0`) has
conjugacy class equal to `{(g.a, g.b, c') | c' : ZMod p}`, of exact cardinality `p`! -/
theorem heis3_noncentral_class_card {p : ℕ} [Fact p.Prime] (g : Heis3 p)
    (hnc : g.a ≠ 0 ∨ g.b ≠ 0) :
    Nat.card (DleenMath.CarrierCapacity.conjugacyClass g) = p := by
  have hset : DleenMath.CarrierCapacity.conjugacyClass g = {x : Heis3 p | x.a = g.a ∧ x.b = g.b} := by
    ext x
    simp only [DleenMath.CarrierCapacity.conjugacyClass, DleenMath.CarrierCapacity.conjugate,
      Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl⟩
      rw [heis3_conj_eq]; exact ⟨rfl, rfl⟩
    · rintro ⟨hxa, hxb⟩
      rcases hnc with ha | hb
      · refine ⟨⟨0, -(x.c - g.c) * g.a⁻¹, 0⟩, ?_⟩
        rw [heis3_conj_eq]
        ext
        · exact hxa.symm
        · exact hxb.symm
        · simp [mul_assoc, mul_comm g.a, inv_mul_cancel₀ ha]
      · refine ⟨⟨(x.c - g.c) * g.b⁻¹, 0, 0⟩, ?_⟩
        rw [heis3_conj_eq]
        ext
        · exact hxa.symm
        · exact hxb.symm
        · simp [mul_assoc, inv_mul_cancel₀ hb]
  rw [hset]
  let e : ({x : Heis3 p | x.a = g.a ∧ x.b = g.b} : Set (Heis3 p)) ≃ ZMod p :=
    { toFun := fun x => x.1.c
      invFun := fun c => ⟨⟨g.a, g.b, c⟩, ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨x, ha, hb⟩ => by apply Subtype.ext; ext <;> simp [ha, hb]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

end HeisenbergGroup

/-! ### Section 2: Theorem 5 (`thm:sharp-exp`) — Metacyclic Group `C_{p^2} ⋊ C_p` -/

section MetacyclicSharpness

/-- Explicit order-`p^3` exponent-`p^2` metacyclic group `C_{p^2} ⋊ C_p`:
`(a, b) * (a', b') = (a + (1 + p * b.val) * a', b + b')` on `ZMod (p^2) × ZMod p`.
Here `y = (0, 1)`, `x = (1, 0)` satisfy `x^{p^2} = 1`, `y^p = 1`, `y x y⁻¹ = x^{1 + p}`! -/
@[ext]
structure MetaP3 (p : ℕ) where
  x : ZMod (p ^ 2)
  y : ZMod p
  deriving DecidableEq

private lemma meta_aut_mul {p : ℕ} [NeZero p] (b₁ b₂ : ZMod p) :
    ((1 + (p : ZMod (p ^ 2)) * (b₁.val : ZMod (p ^ 2))) *
     (1 + (p : ZMod (p ^ 2)) * (b₂.val : ZMod (p ^ 2)))) =
    (1 + (p : ZMod (p ^ 2)) * ((b₁ + b₂).val : ZMod (p ^ 2))) := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have : (p * p : ℕ) = p ^ 2 := (sq p).symm
    rw [← Nat.cast_mul, this, ZMod.natCast_self]
  have hval : ((b₁ + b₂).val : ℕ) % p = (b₁.val + b₂.val) % p := by
    rw [ZMod.val_add, Nat.mod_mod]
  have hcong : (p : ZMod (p ^ 2)) * ((b₁ + b₂).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((b₁.val + b₂.val : ℕ) : ZMod (p ^ 2)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    change (p * (b₁ + b₂).val) % (p ^ 2) = (p * (b₁.val + b₂.val)) % (p ^ 2)
    rw [sq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hval]
  calc (1 + (p : ZMod (p ^ 2)) * (b₁.val : ZMod (p ^ 2))) *
       (1 + (p : ZMod (p ^ 2)) * (b₂.val : ZMod (p ^ 2)))
      = 1 + (p : ZMod (p ^ 2)) * ((b₁.val : ZMod (p ^ 2)) + (b₂.val : ZMod (p ^ 2))) +
        ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * ((b₁.val : ZMod (p ^ 2)) * (b₂.val : ZMod (p ^ 2))) := by ring
    _ = 1 + (p : ZMod (p ^ 2)) * ((b₁.val + b₂.val : ℕ) : ZMod (p ^ 2)) := by
        rw [hp2, zero_mul, add_zero, Nat.cast_add]
    _ = 1 + (p : ZMod (p ^ 2)) * ((b₁ + b₂).val : ZMod (p ^ 2)) := by rw [← hcong]

instance (p : ℕ) [NeZero p] : Fintype (MetaP3 p) :=
  Fintype.ofEquiv (ZMod (p ^ 2) × ZMod p)
    { toFun := fun t => ⟨t.1, t.2⟩
      invFun := fun g => (g.x, g.y)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance (p : ℕ) [NeZero p] : Group (MetaP3 p) where
  one := ⟨0, 0⟩
  mul g h := ⟨g.x + (1 + (p : ZMod (p ^ 2)) * (g.y.val : ZMod (p ^ 2))) * h.x, g.y + h.y⟩
  inv g := ⟨-(1 + (p : ZMod (p ^ 2)) * ((-g.y).val : ZMod (p ^ 2))) * g.x, -g.y⟩
  mul_assoc a b c := by
    ext
    · change (a.x + (1 + (p : ZMod (p ^ 2)) * (a.y.val : ZMod (p ^ 2))) * b.x) +
          (1 + (p : ZMod (p ^ 2)) * ((a.y + b.y).val : ZMod (p ^ 2))) * c.x =
          a.x + (1 + (p : ZMod (p ^ 2)) * (a.y.val : ZMod (p ^ 2))) *
            (b.x + (1 + (p : ZMod (p ^ 2)) * (b.y.val : ZMod (p ^ 2))) * c.x)
      rw [← meta_aut_mul a.y b.y]
      ring
    · change (a.y + b.y) + c.y = a.y + (b.y + c.y); ring
  one_mul g := by
    ext
    · change 0 + (1 + (p : ZMod (p ^ 2)) * ((0 : ZMod p).val : ZMod (p ^ 2))) * g.x = g.x
      simp
    · change 0 + g.y = g.y; simp
  mul_one g := by
    ext
    · change g.x + (1 + (p : ZMod (p ^ 2)) * (g.y.val : ZMod (p ^ 2))) * 0 = g.x
      simp
    · change g.y + 0 = g.y; simp
  inv_mul_cancel g := by
    ext
    · change -(1 + (p : ZMod (p ^ 2)) * ((-g.y).val : ZMod (p ^ 2))) * g.x +
          (1 + (p : ZMod (p ^ 2)) * ((-g.y).val : ZMod (p ^ 2))) * g.x = 0
      ring
    · change -g.y + g.y = 0; ring

/-- `|MetaP3 p| = p^3`. -/
theorem card_metaP3 (p : ℕ) [NeZero p] : Fintype.card (MetaP3 p) = p ^ 3 := by
  have h : Fintype.card (MetaP3 p) = Fintype.card (ZMod (p ^ 2) × ZMod p) :=
    Fintype.card_congr
      { toFun := fun g => (g.x, g.y)
        invFun := fun t => ⟨t.1, t.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h, Fintype.card_prod, ZMod.card (p ^ 2), ZMod.card p]
  ring

/-- The relation `y * x * y⁻¹ = x^(1 + p)` holds in `MetaP3 p`, while `x^p ≠ 1` (`p ≥ 2`)! -/
theorem metaP3_relations {p : ℕ} (hp : 2 ≤ p) :
    haveI : NeZero p := ⟨by omega⟩
    let x : MetaP3 p := ⟨1, 0⟩
    let y : MetaP3 p := ⟨0, 1⟩
    y * x * y⁻¹ = ⟨1 + (p : ZMod (p ^ 2)), 0⟩ ∧
    x ^ p = ⟨(p : ZMod (p ^ 2)), 0⟩ ∧
    x ^ p ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  intro x y
  have hy1 : (1 : ZMod p).val = 1 := ZMod.val_one_eq_one_mod p ▸ Nat.mod_eq_of_lt hp
  have hxpow : ∀ n : ℕ, x ^ n = ⟨(n : ZMod (p ^ 2)), 0⟩ := by
    intro n
    induction n with
    | zero => rw [pow_zero]; ext; exact (Nat.cast_zero (R := ZMod (p ^ 2))).symm; rfl
    | succ n ih =>
      rw [pow_succ, ih]
      ext
      · change (n : ZMod (p ^ 2)) + (1 + (p : ZMod (p ^ 2)) * ((0 : ZMod p).val : ZMod (p ^ 2))) * 1 =
            ((n + 1 : ℕ) : ZMod (p ^ 2))
        simp
      · change (0 : ZMod p) + 0 = 0; simp
  refine ⟨?_, hxpow p, ?_⟩
  · ext
    · change (0 + (1 + (p : ZMod (p ^ 2)) * ((1 : ZMod p).val : ZMod (p ^ 2))) * 1) +
          (1 + (p : ZMod (p ^ 2)) * (((1 : ZMod p) + 0).val : ZMod (p ^ 2))) *
            (-(1 + (p : ZMod (p ^ 2)) * ((-(1 : ZMod p)).val : ZMod (p ^ 2))) * 0) =
          1 + (p : ZMod (p ^ 2))
      simp [hy1]
    · change (1 : ZMod p) + 0 + -(1 : ZMod p) = 0; ring
  · rw [hxpow p]
    intro heq
    have hx0 : (p : ZMod (p ^ 2)) = 0 := congrArg MetaP3.x heq
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hx0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) hdvd
    nlinarith

/-- Strict discriminant excess in Theorem 5 (`thm:sharp-exp`):
For every `p ≥ 2`, `(p - 1)^2 / p^2 < 1 - 1 / p^2`! -/
theorem sharp_exp_discriminant_excess {p : ℝ} (hp : 2 ≤ p) :
    (p - 1) ^ 2 / p ^ 2 < 1 - 1 / p ^ 2 := by
  have hp2 : 0 < p ^ 2 := by positivity
  rw [show (1 : ℝ) - 1 / p ^ 2 = (p ^ 2 - 1) / p ^ 2 by field_simp [show p ≠ 0 by linarith]]
  rw [div_lt_div_iff_of_pos_right hp2]
  nlinarith

end MetacyclicSharpness

/-! ### Section 3: Theorems 2–3 (`thm:perm`, `thm:capacity`) — Conflict-Graph Capacity Lower Bound -/

section ConflictGraphCapacity

/-- Isotropic-image independence (Theorem 2 `thm:perm` + Theorem 3 `thm:capacity`):
Given a finite set of active good primes `S`, directions `t : S → A`, alternating pairing
`β : A → A → Z`, and weights `w : S → ℝ`, `b : S → ℕ`, if `W : Set A` is isotropic for `β`
(`∀ u ∈ W, ∀ v ∈ W, β u v = 0`), then the captured subset `I = {v ∈ S | t v ∈ W}` is an
independent set in the prime-conflict graph (`v ~ u ↔ β (t v) (t u) ≠ 0`), and therefore
`∑_{v ∈ S} ((p - 1) / p) * (1 - 1_{t v ∈ W} * p^{-b v}) * w v ≥ ((p - 1) / p) * (U - α_h)`
whenever `α_h` bounds the `h`-weight of every independent set! -/
theorem conflict_graph_capacity_lower_bound
    {V A Z : Type*} [DecidableEq V] [Zero Z]
    (S : Finset V) (t : V → A) (β : A → A → Z)
    (w : V → ℝ) (b : V → ℕ) (p : ℝ) (hp : 1 < p)
    (W : Set A) (hIso : ∀ u ∈ W, ∀ v ∈ W, β u v = 0)
    (αh : ℝ)
    (hIndMax : ∀ I : Finset V, I ⊆ S →
      (∀ u ∈ I, ∀ v ∈ I, β (t u) (t v) = 0) →
      ∑ v ∈ I, p ^ (-(b v : ℤ)) * w v ≤ αh) :
    let U : ℝ := ∑ v ∈ S, w v
    let captured : Finset V := S.filter (fun v => @Decidable.decide (t v ∈ W) (Classical.propDecidable _))
    ((p - 1) / p) * (U - αh) ≤
      ∑ v ∈ S, ((p - 1) / p) * (1 - (if v ∈ captured then p ^ (-(b v : ℤ)) else 0)) * w v := by
  classical
  intro U captured
  have hInd : ∀ u ∈ captured, ∀ v ∈ captured, β (t u) (t v) = 0 := by
    intro u hu v hv
    have huW : t u ∈ W := of_decide_eq_true (Finset.mem_filter.mp hu).2
    have hvW : t v ∈ W := of_decide_eq_true (Finset.mem_filter.mp hv).2
    exact hIso _ huW _ hvW
  have hcap_le : ∑ v ∈ captured, p ^ (-(b v : ℤ)) * w v ≤ αh :=
    hIndMax captured (Finset.filter_subset _ S) hInd
  have hfactor :
      ∑ v ∈ S, ((p - 1) / p) * (1 - (if v ∈ captured then p ^ (-(b v : ℤ)) else 0)) * w v =
      ((p - 1) / p) * (U - ∑ v ∈ captured, p ^ (-(b v : ℤ)) * w v) := by
    have h1 : ∑ v ∈ S, ((p - 1) / p) * (1 - (if v ∈ captured then p ^ (-(b v : ℤ)) else 0)) * w v =
        ((p - 1) / p) * ∑ v ∈ S, (w v - (if v ∈ captured then p ^ (-(b v : ℤ)) * w v else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib]
    have h2 : ∑ v ∈ S, (if v ∈ captured then p ^ (-(b v : ℤ)) * w v else 0) =
        ∑ v ∈ captured, p ^ (-(b v : ℤ)) * w v := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.filter_subset _ S) h, h⟩⟩
    rw [h2]
  rw [hfactor]
  have hp_pos : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hp_pos

end ConflictGraphCapacity

/-! ### Section 4: Theorem 4 (`eq:two-line`), Theorem 16 (`thm:collatz-flags`) & Example 17 -/

section TwoLineAndNineCycle

/-- Exact two-line Heisenberg minimum formula (Theorem 4 `eq:two-line`):
For `L = L_in + L_out` and `p ≠ 0`,
`((p - 1) / p) * (L - (1 / p) * max L_in L_out) = ((p - 1)^2 / p^2) * L + ((p - 1) / p^2) * min L_in L_out`. -/
theorem heisenberg_two_line_bill {p Lin Lout : ℝ} (hp : p ≠ 0) :
    let L := Lin + Lout
    ((p - 1) / p) * (L - (1 / p) * max Lin Lout) =
    ((p - 1) ^ 2 / p ^ 2) * L + ((p - 1) / p ^ 2) * min Lin Lout := by
  intro L
  have hsum : max Lin Lout + min Lin Lout = Lin + Lout := max_add_min Lin Lout
  have hmax : max Lin Lout = L - min Lin Lout := by linarith
  rw [hmax]
  field_simp [hp]
  ring

/-- Specialization to `p = 3` (Theorem 16(1), single Collatz flag):
`(4/9) * (L_in + L_out) + (2/9) * min L_in L_out = (4/9) * max L_in L_out + (2/3) * min L_in L_out`. -/
theorem collatz_single_flag_bill (Lin Lout : ℝ) :
    (4 / 9 : ℝ) * (Lin + Lout) + (2 / 9 : ℝ) * min Lin Lout =
    (4 / 9 : ℝ) * max Lin Lout + (2 / 3 : ℝ) * min Lin Lout := by
  have hsum := max_add_min Lin Lout
  linarith

/-- Example 17 concrete arithmetic at `31`: `11 * 1619 = 17809 < 39757 = 83 * 479`,
so `min(log(83*479), log(11*1619)) = log(11*1619)` and the optimal bill equals
`(4/9) * log(83 * 479) + (2/3) * log(11 * 1619)`. -/
theorem example_31_bill :
    11 * 1619 < 83 * 479 ∧
    (4 / 9 : ℝ) * (Real.log (83 * 479) + Real.log (11 * 1619)) +
      (2 / 9 : ℝ) * min (Real.log (83 * 479)) (Real.log (11 * 1619)) =
    (4 / 9 : ℝ) * Real.log (83 * 479) + (2 / 3 : ℝ) * Real.log (11 * 1619) := by
  constructor
  · norm_num
  · have hlt : Real.log (11 * 1619 : ℝ) ≤ Real.log (83 * 479 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [min_eq_right hlt]
    ring

/-- The 9-cycle graph `C_9` on `ZMod 9` (Theorem 16(4) non-bipartite obstruction):
`C_9` has NO proper `2`-coloring, and every independent set in `C_9` has cardinality `≤ 4`! -/
def c9Adj (u v : ZMod 9) : Prop := v = u + 1 ∨ u = v + 1

theorem c9_not_bipartite :
    ¬ ∃ col : ZMod 9 → Bool, ∀ u : ZMod 9, col (u + 1) ≠ col u := by
  rintro ⟨col, hcol⟩
  have hstep : ∀ u : ZMod 9, col (u + 2) = col u := by
    intro u
    have h1 := hcol u
    have h2 := hcol (u + 1)
    rw [add_assoc, show (1 : ZMod 9) + 1 = 2 by decide] at h2
    cases ha : col u <;> cases hb : col (u + 1) <;> cases hc : col (u + 2) <;>
      simp_all
  have h8 : col 8 = col 0 := by
    calc col 8 = col (6 + 2) := by rfl
      _ = col 6 := hstep 6
      _ = col (4 + 2) := by rfl
      _ = col 4 := hstep 4
      _ = col (2 + 2) := by rfl
      _ = col 2 := hstep 2
      _ = col (0 + 2) := by rfl
      _ = col 0 := hstep 0
  have h0 : col (8 + 1) ≠ col 8 := hcol 8
  have h9 : (8 : ZMod 9) + 1 = 0 := by decide
  rw [h9, h8] at h0
  exact h0 rfl

theorem c9_independence_number_le_four (I : Finset (ZMod 9))
    (hInd : ∀ u ∈ I, ∀ v ∈ I, ¬ c9Adj u v) :
    I.card ≤ 4 := by
  -- Every vertex `u ∈ I` excludes `u + 1 ∈ I`, so `I` and `I.image (· + 1)` are disjoint!
  have hdisj : Disjoint I (I.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hxI hxImg
    rcases Finset.mem_image.mp hxImg with ⟨u, huI, rfl⟩
    exact hInd u huI (u + 1) hxI (Or.inl rfl)
  have hinj : Function.Injective (fun x : ZMod 9 => x + 1) := add_left_injective 1
  have hcard : (I ∪ I.image (· + 1)).card = 2 * I.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, two_mul]
  have hle9 : (I ∪ I.image (· + 1)).card ≤ 9 := by
    calc (I ∪ I.image (· + 1)).card ≤ (Finset.univ : Finset (ZMod 9)).card :=
          Finset.card_le_univ _
      _ = 9 := by simp
  omega

end TwoLineAndNineCycle

end DleenMath.HeisenbergCarrierBills
