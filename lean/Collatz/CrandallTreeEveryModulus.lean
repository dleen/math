import Collatz.CrandallTreeResidues

/-!
# Every residue class of every modulus meets the backward tree of `U_q`

This module kernel-checks, for a prime `q`, the theorems of
`artifacts/crandall-lean-0926/coupled.md` (W5, crandall-lean-0926): the set `S_q` of positive
integers that reach 1 under `U_q` meets every residue class of every modulus, infinitely often,
when `q` is non-Wieferich; and for a Wieferich prime `q` the class `(3 mod 4, 1 mod q)` is
missed.

**Hypotheses.**  As in `Collatz.CrandallTreeResidues`: `q` is a prime and `ℓ` a natural number
with `q ∣ 2^ℓ - 1` and `q^2 ∤ 2^ℓ - 1` (for `ℓ = ord_q 2`, the non-Wieferich condition).

**Structure** (W5's numbering, `coupled.md` §4).
* `FullClass q m n w ρ`: the pair `(w + q^n ℤ, ρ mod m)` is *complete* ("full"): every finer
  class `b mod q^k` (`k ≥ n`, `b ≡ w mod q^n`) contains an odd `x` reaching 1 with
  `x ≡ ρ (mod m)`.  `fullSet q m` is W5's `P(m)`.  Well-definedness: `fullClass_congr` (the
  notion depends only on `w mod q^n`) and `lift_center_congr` (W5's remark on Lemma 1: the
  lifted centre `(2^c w - 1)/q mod q^(n-1)` depends only on `w mod q^n`).
* **Lemma 1** `fullClass_lift`: the child map `x ↦ (2^c x - 1)/q` lifts completeness one
  `q`-adic level.  **Lemma 1′** `fullSet_closed`: `P(m)` is closed under every
  `A_c(ρ) = q⁻¹(2^c ρ - 1)`, `c ≥ 1`.  Both rest on `child_step`.
* **Lemma 2** `exists_fullClass`: the pigeonhole over `ZMod m` (nested `q`-adic classes against
  T1a (b), `gen_infinite`).
* **F3** `child_recenter` with the congruence `f_sub_mul_f_one_dvd`
  (`(2^(ℓ t) - 1)/q ≡ t D (mod q)`, `D = (2^ℓ - 1)/q`), and `exists_child_one_mod`.
* **Lemma 3** `fullSet_nonempty_of_fullClass`: descending induction to `P(m) ≠ ∅`.
* **Lemma 4** `affine_closed_eq_univ_zmod`: two affine maps of `ZMod m` whose commutator is
  translation by a unit act transitively.
* **Theorem A** `fullSet_eq_univ`, `odd_joint_classes_coprime_infinite`: for `gcd(m, 2q) = 1`,
  every joint class `(b mod q^k, ρ mod m)` contains infinitely many odd `x` reaching 1.
* **Theorem B** `reachesOne_joint_classes_infinite` (W1's one-bit induction of T3 with a third
  modulus carried along), and the main theorems `reachesOne_every_modulus_infinite`,
  `reachesOne_zmod_every_modulus_infinite`, `odd_reachesOne_every_modulus_infinite`; with
  pairwise distinct odd parts, `reachesOne_every_modulus_oddParts_infinite`; and
  **Corollary B′** `not_forall_reachesOne_mem_union`.
* **Converse** (Corollary C, prime `q`): `not_reachesOne_of_wieferich`, and the
  characterization `every_modulus_iff_nonWieferich`.

Composite `q` is not formalized here.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace Collatz.CrandallTree

variable {q ℓ : ℕ}

/-! ### Auxiliary arithmetic -/

/-- `a` is invertible modulo `n` when `IsCoprime a n`. -/
theorem exists_mul_sub_dvd_of_isCoprime {a n : ℤ} (h : IsCoprime a n) (r : ℤ) :
    ∃ s : ℤ, n ∣ a * s - r := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u * r, -(r * v), by linear_combination r * huv⟩

/-- A class `w ≡ 1 (mod q)` is fertile with exponent `ℓ`. -/
theorem fert_of_dvd_sub_one (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) {w : ℤ} (hw : (q : ℤ) ∣ w - 1) :
    (q : ℤ) ∣ 2 ^ ℓ * w - 1 := by
  have e : (2 : ℤ) ^ ℓ * w - 1 = (2 ^ ℓ - 1) * w + (w - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right hq1 _) hw

theorem natCast_toNat_zmod {m : ℕ} {X : ℤ} (hX : 0 ≤ X) :
    ((X.toNat : ℕ) : ZMod m) = ((X : ℤ) : ZMod m) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hX]

/-! ### Lemma 4: affine transitivity on `ZMod m` -/

/-- **Lemma 4 (affine transitivity on `ZMod m`).**  Let `m ≠ 0`.  A nonempty `P ⊆ ZMod m`
closed under `z ↦ l z + μ` and `z ↦ l' z + μ`, with `l`, `l'` units and `(l - l') μ` a unit,
is all of `ZMod m`: both maps permute `P`, and their commutator is the translation by the unit
`(l - l') μ`, whose multiples exhaust `ZMod m`.  (W1's `affine_closed_eq_univ` with the field
`ZMod r` replaced by the ring `ZMod m`.) -/
theorem affine_closed_eq_univ_zmod {m : ℕ} [NeZero m] {P : Set (ZMod m)} (hne : P.Nonempty)
    {l l' μ : ZMod m} (hl : IsUnit l) (hl' : IsUnit l') (hδ : IsUnit ((l - l') * μ))
    (hA : ∀ z ∈ P, l * z + μ ∈ P) (hB : ∀ z ∈ P, l' * z + μ ∈ P) (z : ZMod m) : z ∈ P := by
  -- An injective self-map of the finite set `P` is onto `P`.
  have pre : ∀ a : ZMod m, IsUnit a → (∀ w ∈ P, a * w + μ ∈ P) →
      ∀ w ∈ P, ∃ v ∈ P, a * v + μ = w := by
    intro a ha haP w hw
    have hinj : Function.Injective (fun v : ZMod m => a * v + μ) := by
      intro v₁ v₂ h
      have h' : a * v₁ + μ = a * v₂ + μ := h
      exact ha.mul_left_cancel (add_right_cancel h')
    have hsub : (fun v : ZMod m => a * v + μ) '' P ⊆ P := by
      rintro _ ⟨v, hv, rfl⟩
      exact haP v hv
    have heq := Set.eq_of_subset_of_ncard_le hsub (Set.ncard_image_of_injective P hinj).ge
    rw [← heq] at hw
    obtain ⟨v, hv, hvw⟩ := hw
    exact ⟨v, hv, hvw⟩
  have htrans : ∀ w ∈ P, w + (l - l') * μ ∈ P := by
    intro w hw
    obtain ⟨w₁, hw₁, h₁⟩ := pre l' hl' hB w hw
    obtain ⟨w₂, hw₂, h₂⟩ := pre l hl hA w₁ hw₁
    have e : w + (l - l') * μ = l * (l' * w₂ + μ) + μ := by
      linear_combination -h₁ - l' * h₂
    rw [e]
    exact hA _ (hB w₂ hw₂)
  obtain ⟨p₀, hp₀⟩ := hne
  have hn : ∀ n : ℕ, p₀ + (n : ZMod m) * ((l - l') * μ) ∈ P := by
    intro n
    induction n with
    | zero => simpa using hp₀
    | succ n ih =>
      have e : p₀ + ((n + 1 : ℕ) : ZMod m) * ((l - l') * μ) =
          (p₀ + (n : ZMod m) * ((l - l') * μ)) + (l - l') * μ := by
        push_cast
        ring
      rw [e]
      exact htrans _ ih
  obtain ⟨u, hu⟩ := hδ
  have hz := hn ((z - p₀) * ↑u⁻¹).val
  have e : p₀ + ((((z - p₀) * ↑u⁻¹).val : ℕ) : ZMod m) * ((l - l') * μ) = z := by
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
    ring
  rwa [e] at hz

/-! ### Complete classes (W5's "full" pairs) and Lemma 1 -/

/-- **Complete class** (W5, `coupled.md` §4, Definition).  The pair `(w + q^n ℤ, ρ)` is
complete when for every `k ≥ n` and every `b ≡ w (mod q^n)` there is an odd `x` reaching 1 with
`x ≡ b (mod q^k)` and `x ≡ ρ (mod m)`. -/
def FullClass (q m n : ℕ) (w : ℤ) (ρ : ZMod m) : Prop :=
  ∀ k : ℕ, n ≤ k → ∀ b : ℤ, (q : ℤ) ^ n ∣ b - w →
    ∃ x : ℕ, Odd x ∧ ReachesOne q x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - b ∧ (x : ZMod m) = ρ

/-- W5's `P(m)`: the residues `ρ` such that `(ℤ, ρ)` is complete, that is, `ρ` is met jointly
with every class modulo every `q^k`. -/
def fullSet (q m : ℕ) : Set (ZMod m) := {ρ | FullClass q m 0 0 ρ}

theorem mem_fullSet {m : ℕ} {ρ : ZMod m} :
    ρ ∈ fullSet q m ↔ ∀ (k : ℕ) (b : ℤ),
      ∃ x : ℕ, Odd x ∧ ReachesOne q x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - b ∧ (x : ZMod m) = ρ := by
  change FullClass q m 0 0 ρ ↔ _
  unfold FullClass
  constructor
  · intro h k b
    exact h k (Nat.zero_le k) b (by simp)
  · intro h k _ b _
    exact h k b

/-- **Well-definedness (a).**  Completeness of `(w + q^n ℤ, ρ)` depends only on the class of
`w` modulo `q^n`. -/
theorem fullClass_congr {m n : ℕ} {w w' : ℤ} {ρ : ZMod m} (h : (q : ℤ) ^ n ∣ w - w') :
    FullClass q m n w ρ ↔ FullClass q m n w' ρ := by
  unfold FullClass
  constructor
  · intro H k hk b hb
    apply H k hk b
    have h1 := dvd_sub hb h
    rwa [sub_sub_sub_cancel_right] at h1
  · intro H k hk b hb
    apply H k hk b
    have h1 := dvd_add hb h
    rwa [sub_add_sub_cancel] at h1

/-- **Well-definedness (b)** (W5's remark on Lemma 1).  The lifted centre `(2^c w - 1)/q`
modulo `q^n` depends only on `w` modulo `q^(n+1)`. -/
theorem lift_center_congr {c n : ℕ} {w w' : ℤ} (hq0 : (q : ℤ) ≠ 0)
    (hw : (q : ℤ) ∣ 2 ^ c * w - 1) (hw' : (q : ℤ) ∣ 2 ^ c * w' - 1)
    (h : (q : ℤ) ^ (n + 1) ∣ w - w') :
    (q : ℤ) ^ n ∣ (2 ^ c * w - 1) / q - (2 ^ c * w' - 1) / q := by
  have e : (q : ℤ) * ((2 ^ c * w - 1) / q - (2 ^ c * w' - 1) / q) = 2 ^ c * (w - w') := by
    rw [mul_sub, Int.mul_ediv_cancel' hw, Int.mul_ediv_cancel' hw']
    ring
  have h2 : (q : ℤ) ^ (n + 1) ∣ (q : ℤ) * ((2 ^ c * w - 1) / q - (2 ^ c * w' - 1) / q) := by
    rw [e]
    exact Dvd.dvd.mul_left h _
  rw [pow_succ'] at h2
  exact (mul_dvd_mul_iff_left hq0).mp h2

/-- **The child step** behind Lemmas 1 and 1′.  If `x` reaches 1, `x ≡ b (mod q^(k+1))`,
`2^c b ≡ 1 + q b' (mod q^(k+1))` with `c ≥ 1`, `x ≡ ρ (mod m)` and `q σ = 2^c ρ - 1` in
`ZMod m` (`q` a unit there), then the odd child `x' = (2^c x - 1)/q` reaches 1,
`x' ≡ b' (mod q^k)` and `x' ≡ σ (mod m)`.  Only `q` odd is used, not primality. -/
theorem child_step {m : ℕ} (hqo : q % 2 = 1) (hqm : IsUnit (q : ZMod m)) {c k : ℕ}
    (hc : 1 ≤ c) {x : ℕ} (hx : ReachesOne q x) {b b' : ℤ}
    (hb : (q : ℤ) ^ (k + 1) ∣ 2 ^ c * b - (1 + q * b'))
    (hxb : (q : ℤ) ^ (k + 1) ∣ (x : ℤ) - b) {ρ σ : ZMod m} (hxρ : (x : ZMod m) = ρ)
    (hσ : (q : ZMod m) * σ = 2 ^ c * ρ - 1) :
    ∃ x' : ℕ, Odd x' ∧ ReachesOne q x' ∧ (q : ℤ) ^ k ∣ (x' : ℤ) - b' ∧ (x' : ZMod m) = σ := by
  have hqk : (q : ℤ) ^ (k + 1) ∣ 2 ^ c * (x : ℤ) - (1 + q * b') := by
    have e : (2 : ℤ) ^ c * x - (1 + q * b') =
        2 ^ c * ((x : ℤ) - b) + (2 ^ c * b - (1 + q * b')) := by
      ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left hxb _) hb
  obtain ⟨hch, -, hxq, hpos, hX⟩ :=
    lift_step (e := 0) (c := 0) hqo hc hx.pos (by rw [pow_zero]; exact one_dvd _) hqk
  refine ⟨((2 ^ c * (x : ℤ) - 1) / q).toNat, hch.1, hch.reachesOne hx, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hpos.le]
    exact hxq
  · have hm := congrArg (Int.cast : ℤ → ZMod m) hX
    push_cast at hm
    rw [hxρ] at hm
    rw [natCast_toNat_zmod hpos.le]
    apply hqm.mul_left_cancel
    rw [hm, hσ]

/-- **Lemma 1 (a complete class lifts one `q`-adic level).**  Let `c ≥ 1` and
`2^c w ≡ 1 (mod q)`.  If `(w + q^(n+1) ℤ, ρ)` is complete, then so is
`((2^c w - 1)/q + q^n ℤ, A_c ρ)`, where `q · A_c ρ = 2^c ρ - 1` in `ZMod m`. -/
theorem fullClass_lift {m : ℕ} (hqo : q % 2 = 1) (hqm : IsUnit (q : ZMod m)) {c n : ℕ}
    (hc : 1 ≤ c) {w : ℤ} (hw : (q : ℤ) ∣ 2 ^ c * w - 1) {ρ σ : ZMod m}
    (hσ : (q : ZMod m) * σ = 2 ^ c * ρ - 1) (h : FullClass q m (n + 1) w ρ) :
    FullClass q m n ((2 ^ c * w - 1) / q) σ := by
  unfold FullClass at h ⊢
  intro k hk b' hb'
  have hW' : (q : ℤ) * ((2 ^ c * w - 1) / q) = 2 ^ c * w - 1 := Int.mul_ediv_cancel' hw
  obtain ⟨b, hb⟩ := exists_two_pow_mul_sub_dvd hqo c (k + 1) (1 + q * b')
  have hbw : (q : ℤ) ^ (n + 1) ∣ b - w := by
    have h1 : (q : ℤ) ^ (n + 1) ∣ 2 ^ c * b - (1 + q * b') :=
      (pow_dvd_pow (q : ℤ) (by omega : n + 1 ≤ k + 1)).trans hb
    have h2 : (q : ℤ) ^ (n + 1) ∣ q * (b' - (2 ^ c * w - 1) / q) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ hb'
    have h3 : (q : ℤ) ^ (n + 1) ∣ 2 ^ c * (b - w) := by
      have e : (2 : ℤ) ^ c * (b - w) =
          (2 ^ c * b - (1 + q * b')) + q * (b' - (2 ^ c * w - 1) / q) := by
        linear_combination hW'
      rw [e]
      exact dvd_add h1 h2
    exact ((isCoprime_two hqo).pow (m := c) (n := n + 1)).symm.dvd_of_dvd_mul_left h3
  obtain ⟨x, _, hxr, hxb, hxρ⟩ := h (k + 1) (by omega) b hbw
  exact child_step hqo hqm hc hxr hb hxb hxρ hσ

/-- **Lemma 1′ (`P(m)` is closed under every `A_c`, `c ≥ 1`).** -/
theorem fullSet_closed {m : ℕ} (hqo : q % 2 = 1) (hqm : IsUnit (q : ZMod m)) {c : ℕ}
    (hc : 1 ≤ c) {ρ σ : ZMod m} (hρ : ρ ∈ fullSet q m)
    (hσ : (q : ZMod m) * σ = 2 ^ c * ρ - 1) : σ ∈ fullSet q m := by
  rw [mem_fullSet] at hρ ⊢
  intro k b'
  obtain ⟨b, hb⟩ := exists_two_pow_mul_sub_dvd hqo c (k + 1) (1 + q * b')
  obtain ⟨x, _, hxr, hxb, hxρ⟩ := hρ (k + 1) b
  exact child_step hqo hqm hc hxr hb hxb hxρ hσ

/-! ### Lemma 2: the pigeonhole over `ZMod m` -/

/-- **Lemma 2 (some class is complete).**  For prime non-Wieferich `q` and `m ≠ 0` there are
`n`, `w ≡ 1 (mod q)` and `ρ` with `(w + q^(n+1) ℤ, ρ)` complete.  Otherwise nested `q`-adic
classes, one per residue of `ZMod m`, end in a class `w + q^(n+1) ℤ` with no odd element of
`S_q`, against T1a (b) (`gen_infinite`). -/
theorem exists_fullClass (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {m : ℕ} [NeZero m] :
    ∃ (n : ℕ) (w : ℤ) (ρ : ZMod m), (q : ℤ) ∣ w - 1 ∧ FullClass q m (n + 1) w ρ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ S : Finset (ZMod m), ∃ (n : ℕ) (w : ℤ), (q : ℤ) ∣ w - 1 ∧
      ∀ ρ ∈ S, ∀ x : ℕ, Odd x → ReachesOne q x → (q : ℤ) ^ (n + 1) ∣ (x : ℤ) - w →
        (x : ZMod m) ≠ ρ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 1, by simp, by simp⟩
    | insert ρ S _ ih =>
      obtain ⟨n, w, hw, hS⟩ := ih
      have hnf := hcon n w ρ hw
      unfold FullClass at hnf
      push Not at hnf
      obtain ⟨k, hk, b, hbw, hno⟩ := hnf
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨k', b, ?_, ?_⟩
      · have e : b - 1 = (b - w) + (w - 1) := by ring
        rw [e]
        exact dvd_add ((dvd_pow_self (q : ℤ) (Nat.succ_ne_zero n)).trans hbw) hw
      · intro ρ' hρ' x hxo hxr hxb
        rcases Finset.mem_insert.mp hρ' with rfl | hρ'S
        · exact hno x hxo hxr hxb
        · apply hS ρ' hρ'S x hxo hxr
          have e : (x : ℤ) - w = ((x : ℤ) - b) + (b - w) := by ring
          rw [e]
          exact dvd_add ((pow_dvd_pow (q : ℤ) hk).trans hxb) hbw
  obtain ⟨n, w, _, hall⟩ := key Finset.univ
  obtain ⟨x, hx, hxw⟩ := (gen_infinite hq hq1 hW 0 (n + 1) w).nonempty
  exact hall (x : ZMod m) (Finset.mem_univ _) x hx.odd hx.reachesOne hxw rfl

/-! ### F3 (re-centering) and Lemma 3 -/

/-- **The congruence `(2^(ℓ t) - 1)/q ≡ t D (mod q)`**, where `D = (2^ℓ - 1)/q = f q ℓ 1`:
`f q ℓ t = D Σ_{i<t} 2^(ℓ i)` and each `2^(ℓ i) ≡ 1 (mod q)`. -/
theorem f_sub_mul_f_one_dvd (hq0 : q ≠ 0) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) (t : ℕ) :
    (q : ℤ) ∣ f q ℓ t - t * f q ℓ 1 := by
  induction t with
  | zero => simp [f]
  | succ t ih =>
    have h := f_add_sub hq0 hq1 t 1
    have hd : (q : ℤ) ∣ 2 ^ (ℓ * t) - 1 := hq1.trans (two_pow_sub_one_dvd ℓ t)
    have e : f q ℓ (t + 1) - ((t + 1 : ℕ) : ℤ) * f q ℓ 1 =
        (f q ℓ t - t * f q ℓ 1) + (2 ^ (ℓ * t) - 1) * f q ℓ 1 := by
      push_cast
      linear_combination h
    rw [e]
    exact dvd_add ih (Dvd.dvd.mul_right hd _)

/-- **F3 (re-centering).**  For `w ≡ 1 (mod q)` the children
`w_t = (2^(ℓ (1 + t)) w - 1)/q` satisfy `w_t ≡ w_0 + t D (mod q)`. -/
theorem child_recenter (hq0 : q ≠ 0) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) {w : ℤ}
    (hw : (q : ℤ) ∣ w - 1) (t : ℕ) :
    (q : ℤ) ∣ child q ℓ ℓ w t - (child q ℓ ℓ w 0 + t * f q ℓ 1) := by
  have hfert := fert_of_dvd_sub_one hq1 hw
  have h := child_sub_child_zero hq0 hq1 hfert t
  have e : child q ℓ ℓ w t - (child q ℓ ℓ w 0 + t * f q ℓ 1) =
      (2 ^ ℓ * w - 1) * f q ℓ t + (f q ℓ t - t * f q ℓ 1) := by
    linear_combination h
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right hfert _) (f_sub_mul_f_one_dvd hq0 hq1 t)

/-- **The choice of `t` in Lemma 3.**  For `w ≡ 1 (mod q)` some child `w_t` is again
`≡ 1 (mod q)`: by F3 and `gcd(D, q) = 1` (non-Wieferich), take `t ≡ D⁻¹ (1 - w_0) (mod q)`. -/
theorem exists_child_one_mod (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {w : ℤ} (hw : (q : ℤ) ∣ w - 1) :
    ∃ t : ℕ, (q : ℤ) ∣ child q ℓ ℓ w t - 1 := by
  have := Fact.mk hq
  have : NeZero q := ⟨hq.ne_zero⟩
  have hD : ((f q ℓ 1 : ℤ) : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h1 := (pow_dvd_f_iff hq hq1 hW 1 1).mp (by rwa [pow_one])
    rw [pow_one] at h1
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod q,
      τ * ((f q ℓ 1 : ℤ) : ZMod q) = 1 - ((child q ℓ ℓ w 0 : ℤ) : ZMod q) :=
    ⟨_, div_mul_cancel₀ _ hD⟩
  refine ⟨τ.val, ?_⟩
  have h2 : (q : ℤ) ∣ child q ℓ ℓ w 0 + (τ.val : ℤ) * f q ℓ 1 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, hτ, Int.cast_one]
    ring
  have e : child q ℓ ℓ w τ.val - 1 =
      (child q ℓ ℓ w τ.val - (child q ℓ ℓ w 0 + (τ.val : ℤ) * f q ℓ 1)) +
        (child q ℓ ℓ w 0 + (τ.val : ℤ) * f q ℓ 1 - 1) := by
    ring
  rw [e]
  exact dvd_add (child_recenter hq.ne_zero hq1 hw τ.val) h2

/-- **Lemma 3 (`P(m) ≠ ∅`).**  If `(w + q^(n+1) ℤ, ρ)` is complete with `w ≡ 1 (mod q)`, then
`P(m)` is nonempty: apply Lemma 1 `n + 1` times, with exponents `c = ℓ (1 + t)` chosen by
`exists_child_one_mod` to keep the centre `≡ 1 (mod q)`. -/
theorem fullSet_nonempty_of_fullClass (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {m : ℕ} (hqm : IsUnit (q : ZMod m)) :
    ∀ (n : ℕ) (w : ℤ) (ρ : ZMod m), (q : ℤ) ∣ w - 1 → FullClass q m (n + 1) w ρ →
      (fullSet q m).Nonempty := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (ell_ne_zero hW)
  obtain ⟨qi, hqi⟩ := hqm.exists_right_inv
  intro n
  induction n with
  | zero =>
    intro w ρ hw hfull
    have hσ : (q : ZMod m) * (qi * (2 ^ ℓ * ρ - 1)) = 2 ^ ℓ * ρ - 1 := by
      rw [← mul_assoc, hqi, one_mul]
    have h0 := fullClass_lift hqo hqm hℓ (fert_of_dvd_sub_one hq1 hw) hσ hfull
    refine ⟨qi * (2 ^ ℓ * ρ - 1), ?_⟩
    show FullClass q m 0 0 (qi * (2 ^ ℓ * ρ - 1))
    exact (fullClass_congr (by simp)).mp h0
  | succ n ih =>
    intro w ρ hw hfull
    obtain ⟨t, ht⟩ := exists_child_one_mod hq hq1 hW hw
    have hσ : (q : ZMod m) * (qi * (2 ^ (ℓ + ℓ * t) * ρ - 1)) = 2 ^ (ℓ + ℓ * t) * ρ - 1 := by
      rw [← mul_assoc, hqi, one_mul]
    have h1 := fullClass_lift hqo hqm (by omega : 1 ≤ ℓ + ℓ * t)
      (dvd_child_num hq1 (fert_of_dvd_sub_one hq1 hw) t) hσ hfull
    exact ih _ _ ht h1

/-! ### Theorem A: joint classes modulo `q^k` and modulo `m` prime to `2q` -/

/-- **Theorem A, residue form: `P(m) = ZMod m`.**  For prime non-Wieferich `q` and
`gcd(m, 2q) = 1`, every `ρ : ZMod m` is met jointly with every class modulo every `q^k` by an
odd `x` reaching 1. -/
theorem fullSet_eq_univ (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {m : ℕ} (hm : Nat.Coprime m (2 * q)) (ρ : ZMod m) :
    ρ ∈ fullSet q m := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hm
    omega
  have : NeZero m := ⟨hm0⟩
  have hqm : IsUnit (q : ZMod m) :=
    (ZMod.isUnit_iff_coprime q m).mpr (Nat.Coprime.coprime_dvd_right (dvd_mul_left q 2) hm).symm
  have h2m : IsUnit (2 : ZMod m) := by
    have h := (ZMod.isUnit_iff_coprime 2 m).mpr
      (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 q) hm).symm
    exact_mod_cast h
  obtain ⟨n, w, ρ₀, hw, hfull⟩ := exists_fullClass hq hq1 hW (m := m)
  have hne := fullSet_nonempty_of_fullClass hq hq1 hW hqm n w ρ₀ hw hfull
  obtain ⟨u, hu⟩ := id hqm
  have hqi : (q : ZMod m) * ↑u⁻¹ = 1 := by
    rw [← hu]
    exact Units.mul_inv u
  have hqiu : IsUnit (↑u⁻¹ : ZMod m) := Units.isUnit u⁻¹
  refine affine_closed_eq_univ_zmod (l := 2 * ↑u⁻¹) (l' := 4 * ↑u⁻¹) (μ := -↑u⁻¹) hne
    (h2m.mul hqiu) ?_ ?_ ?_ ?_ ρ
  · have h4 : (4 : ZMod m) = 2 * 2 := by norm_num
    rw [h4]
    exact (h2m.mul h2m).mul hqiu
  · have e : (2 * (↑u⁻¹ : ZMod m) - 4 * ↑u⁻¹) * -↑u⁻¹ = 2 * (↑u⁻¹ * ↑u⁻¹) := by ring
    rw [e]
    exact h2m.mul (hqiu.mul hqiu)
  · intro z hz
    exact fullSet_closed hqo hqm (c := 1) le_rfl hz
      (by linear_combination (2 * z - 1) * hqi)
  · intro z hz
    exact fullSet_closed hqo hqm (c := 2) (by norm_num) hz
      (by linear_combination (4 * z - 1) * hqi)

/-- If every class modulo every power of `q` meets a predicate `Pr`, then every class modulo
`q^k` meets it infinitely often: the class `b mod q^k` contains the class
`b' mod q^(k + N + 1)` with `b' = (b mod q^k) + q^k (N + 1)`, whose natural elements exceed
`N`. -/
theorem infinite_of_forall_pow_dvd (hq : 1 < q) (Pr : ℕ → Prop)
    (h : ∀ (K : ℕ) (b : ℤ), ∃ x : ℕ, Pr x ∧ (q : ℤ) ^ K ∣ (x : ℤ) - b) (k : ℕ) (b : ℤ) :
    {x : ℕ | Pr x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - b}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
  have hM : (0 : ℤ) < (q : ℤ) ^ k := pow_pos hq0 k
  have hM1 : (1 : ℤ) ≤ (q : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast hq.le)
  have hP : (0 : ℤ) < (q : ℤ) ^ (N + 1) := pow_pos hq0 (N + 1)
  have hbig : (N : ℤ) + 1 + 1 ≤ (q : ℤ) ^ (N + 1) := by
    have h1 : N + 1 < q ^ (N + 1) := Nat.lt_pow_self hq
    have h1' : ((N + 1 : ℕ) : ℤ) < ((q ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h1'
    exact Int.add_one_le_iff.mpr h1'
  obtain ⟨x, hx, hxb⟩ := h (k + (N + 1)) (b % (q : ℤ) ^ k + (q : ℤ) ^ k * ((N : ℤ) + 1))
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · have h1 : (q : ℤ) ^ k ∣ (x : ℤ) - (b % (q : ℤ) ^ k + (q : ℤ) ^ k * ((N : ℤ) + 1)) :=
      (pow_dvd_pow (q : ℤ) (Nat.le_add_right k (N + 1))).trans hxb
    have h2 : (q : ℤ) ^ k ∣ (b % (q : ℤ) ^ k + (q : ℤ) ^ k * ((N : ℤ) + 1)) - b := by
      rw [Int.emod_def]
      exact ⟨(N : ℤ) + 1 - b / (q : ℤ) ^ k, by ring⟩
    have h3 := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at h3
  · obtain ⟨j, hj⟩ := hxb
    rw [pow_add] at hj
    have hr0 : 0 ≤ b % (q : ℤ) ^ k := Int.emod_nonneg b hM.ne'
    have hr1 : b % (q : ℤ) ^ k < (q : ℤ) ^ k := Int.emod_lt_of_pos b hM
    have hx0 : (0 : ℤ) ≤ x := Nat.cast_nonneg x
    have hQ : (0 : ℤ) < (q : ℤ) ^ k * (q : ℤ) ^ (N + 1) := mul_pos hM hP
    have hlow : (N : ℤ) + 1 ≤ (q : ℤ) ^ k * ((N : ℤ) + 1) :=
      le_mul_of_one_le_left (by positivity) hM1
    have hup : (q : ℤ) ^ k * ((N : ℤ) + 1 + 1) ≤ (q : ℤ) ^ k * (q : ℤ) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left hbig hM.le
    have hj0 : 0 ≤ j := by
      by_contra hneg
      have hj1 : j ≤ -1 := by omega
      have h5 := mul_le_mul_of_nonneg_left hj1 hQ.le
      linarith
    have h6 : 0 ≤ (q : ℤ) ^ k * (q : ℤ) ^ (N + 1) * j := mul_nonneg hQ.le hj0
    have hxN : (N : ℤ) < x := by linarith
    exact_mod_cast hxN

/-- **Theorem A** (prime `q`).  Let `q` be non-Wieferich for `ℓ` and `gcd(m, 2q) = 1`.  For
every `k`, every `b : ℤ` and every `ρ : ZMod m`, infinitely many odd `x` reaching 1 satisfy
`x ≡ b (mod q^k)` and `x ≡ ρ (mod m)`. -/
theorem odd_joint_classes_coprime_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {m : ℕ} (hm : Nat.Coprime m (2 * q)) (k : ℕ) (b : ℤ)
    (ρ : ZMod m) :
    {x : ℕ | Odd x ∧ ReachesOne q x ∧ (q : ℤ) ^ k ∣ (x : ℤ) - b ∧ (x : ZMod m) = ρ}.Infinite := by
  have hall := mem_fullSet.mp (fullSet_eq_univ hq hq1 hW hm ρ)
  have hP : ∀ (K : ℕ) (b' : ℤ), ∃ x : ℕ,
      (Odd x ∧ ReachesOne q x ∧ (x : ZMod m) = ρ) ∧ (q : ℤ) ^ K ∣ (x : ℤ) - b' := by
    intro K b'
    obtain ⟨x, h1, h2, h3, h4⟩ := hall K b'
    exact ⟨x, ⟨h1, h2, h4⟩, h3⟩
  refine (infinite_of_forall_pow_dvd hq.one_lt
    (fun x => Odd x ∧ ReachesOne q x ∧ (x : ZMod m) = ρ) hP k b).mono ?_
  rintro x ⟨⟨h1, h2, h4⟩, h3⟩
  exact ⟨h1, h2, h3, h4⟩

/-! ### Theorem B: every class of every modulus -/

/-- **Theorem B, joint form** (W1's one-bit induction of T3 with a third modulus `m` carried
along).  For prime non-Wieferich `q`, `gcd(m, 2q) = 1`, every `e`, `k` and all classes
`c mod 2^e`, `b mod q^k`, `r mod m`, infinitely many `x` reaching 1 lie in the joint class.
The base `e = 0` is Theorem A; an odd class `c mod 2^(e+1)` is reached through the child
`(2 y - 1)/q` of a node `y` in the parent class, an even class by doubling. -/
theorem reachesOne_joint_classes_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {m : ℕ} (hm : Nat.Coprime m (2 * q)) (e k : ℕ)
    (c b r : ℤ) :
    {x : ℕ | ReachesOne q x ∧ (2 : ℤ) ^ e ∣ (x : ℤ) - c ∧ (q : ℤ) ^ k ∣ (x : ℤ) - b ∧
      (m : ℤ) ∣ (x : ℤ) - r}.Infinite := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqz : Odd (q : ℤ) := (Int.odd_coe_nat q).mpr (odd_of_nonWieferich hq hq1 hW)
  have hmo : m % 2 = 1 := Nat.odd_iff.mp
    (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 q) hm))
  have hmq : IsCoprime (m : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.coprime_dvd_right (dvd_mul_left q 2) hm)
  have h2m : IsCoprime (2 : ℤ) (m : ℤ) := isCoprime_two hmo
  induction e generalizing k c b r with
  | zero =>
    refine (odd_joint_classes_coprime_infinite hq hq1 hW hm k b (r : ZMod m)).mono ?_
    rintro x ⟨-, hx, hxb, hxr⟩
    refine ⟨hx, by simp, hxb, ?_⟩
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub r (x : ℤ) m).mp
    rw [Int.cast_natCast]
    exact hxr.symm
  | succ e ih =>
    rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · -- An even class `c`: the doubles `2 y` of the class `(c / 2, b / 2, r / 2)`.
      obtain ⟨b₀, hb₀⟩ := exists_two_pow_mul_sub_dvd hqo 1 k b
      obtain ⟨r₀, hr₀⟩ := exists_mul_sub_dvd_of_isCoprime h2m r
      refine Set.infinite_of_injOn_mapsTo (f := fun y : ℕ => 2 * y) ?_ ?_ (ih k (c / 2) b₀ r₀)
      · intro y₁ _ y₂ _ h
        have h' : 2 * y₁ = 2 * y₂ := h
        omega
      · rintro y ⟨hy, hyc, hyb, hyr⟩
        show ReachesOne q (2 * y) ∧ (2 : ℤ) ^ (e + 1) ∣ ((2 * y : ℕ) : ℤ) - c ∧
          (q : ℤ) ^ k ∣ ((2 * y : ℕ) : ℤ) - b ∧ (m : ℤ) ∣ ((2 * y : ℕ) : ℤ) - r
        refine ⟨hy.two_mul, ?_, ?_, ?_⟩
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
        · have e3 : ((2 * y : ℕ) : ℤ) - r = 2 * ((y : ℤ) - r₀) + (2 * r₀ - r) := by
            push_cast
            ring
          rw [e3]
          exact dvd_add (Dvd.dvd.mul_left hyr 2) hr₀
    · -- An odd class `c`: the child `(2 y - 1) / q` (exponent `1`) of a node `y` in the class
      -- `((1 + q c) / 2 mod 2^e, (1 + q b) / 2 mod q^(k+1), (1 + q r) / 2 mod m)`.
      obtain ⟨j, hj⟩ : Odd ((q : ℤ) * c) := hqz.mul (Int.odd_iff.mpr hc)
      obtain ⟨b₁, hb₁⟩ := exists_two_pow_mul_sub_dvd hqo 1 (k + 1) (1 + q * b)
      obtain ⟨r₁, hr₁⟩ := exists_mul_sub_dvd_of_isCoprime h2m (1 + q * r)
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
        (f := fun y : ℕ => ((2 * (y : ℤ) - 1) / q).toNat) ?_ ?_ (ih (k + 1) (j + 1) b₁ r₁)
      · intro y₁ hy₁ y₂ hy₂ h
        obtain ⟨e₁, -⟩ := key y₁ hy₁.2.2.1
        obtain ⟨e₂, -⟩ := key y₂ hy₂.2.2.1
        have p₁ := hy₁.1.pos
        have p₂ := hy₂.1.pos
        have n₁ := pos_of_mul_eq e₁ (by omega)
        have n₂ := pos_of_mul_eq e₂ (by omega)
        have hX := toNat_eq_toNat n₁.le n₂.le h
        rw [hX] at e₁
        omega
      · rintro y ⟨hy, hyc, hyb, hyr⟩
        obtain ⟨hX, hA⟩ := key y hyb
        have hy0 := hy.pos
        have hpos := pos_of_mul_eq hX (by omega)
        show ReachesOne q ((2 * (y : ℤ) - 1) / q).toNat ∧
          (2 : ℤ) ^ (e + 1) ∣ ((((2 * (y : ℤ) - 1) / q).toNat : ℕ) : ℤ) - c ∧
          (q : ℤ) ^ k ∣ ((((2 * (y : ℤ) - 1) / q).toNat : ℕ) : ℤ) - b ∧
          (m : ℤ) ∣ ((((2 * (y : ℤ) - 1) / q).toNat : ℕ) : ℤ) - r
        rw [Int.toNat_of_nonneg hpos.le]
        refine ⟨(isOddChild_of_int (a := 1) le_rfl hpos.le (by rw [hX, pow_one])).reachesOne hy,
          ?_, ?_, ?_⟩
        · apply (isCoprime_two hqo).pow_left.dvd_of_dvd_mul_left
          have e3 : (q : ℤ) * ((2 * (y : ℤ) - 1) / q - c) = 2 * ((y : ℤ) - (j + 1)) := by
            rw [mul_sub, hX]
            linear_combination -hj
          rw [e3, pow_succ']
          exact mul_dvd_mul_left 2 hyc
        · have e4 : (q : ℤ) * ((2 * (y : ℤ) - 1) / q - b) = 2 * (y : ℤ) - 1 - q * b := by
            rw [mul_sub, hX]
          rw [pow_succ', ← e4] at hA
          exact (mul_dvd_mul_iff_left hq0).mp hA
        · apply hmq.dvd_of_dvd_mul_left
          have e5 : (q : ℤ) * ((2 * (y : ℤ) - 1) / q - r) =
              2 * ((y : ℤ) - r₁) + (2 * r₁ - (1 + q * r)) := by
            rw [mul_sub, hX]
            ring
          rw [e5]
          exact dvd_add (Dvd.dvd.mul_left hyr 2) hr₁

/-- Every `N ≠ 0` is `2^e q^k m` with `gcd(m, 2q) = 1`. -/
theorem modulus_split (hq : q.Prime) {N : ℕ} (hN : N ≠ 0) :
    ∃ e k m : ℕ, Nat.Coprime m (2 * q) ∧ N = 2 ^ e * (q ^ k * m) := by
  obtain ⟨e, N₁, hN₁, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN
  obtain ⟨k, m, hqm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN₁.pos.ne' q hq.one_lt.ne'
  refine ⟨e, k, m, Nat.Coprime.mul_right ?_ ?_, rfl⟩
  · exact Nat.coprime_two_right.mpr (Nat.odd_mul.mp hN₁).2
  · exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm).symm

/-- Gluing the three coprime moduli `2^e`, `q^k`, `m`. -/
theorem joint_dvd_of_coprime (hqo : q % 2 = 1) {m : ℕ} (hm : Nat.Coprime m (2 * q)) {e k : ℕ}
    {z : ℤ} (h2 : (2 : ℤ) ^ e ∣ z) (hqk : (q : ℤ) ^ k ∣ z) (hmz : (m : ℤ) ∣ z) :
    ((2 ^ e * (q ^ k * m) : ℕ) : ℤ) ∣ z := by
  have hmo : m % 2 = 1 := Nat.odd_iff.mp
    (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 q) hm))
  have hmq : IsCoprime (m : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.coprime_dvd_right (dvd_mul_left q 2) hm)
  have h1 : IsCoprime ((2 : ℤ) ^ e) ((q : ℤ) ^ k * (m : ℤ)) :=
    IsCoprime.mul_right (isCoprime_two hqo).pow (isCoprime_two hmo).pow_left
  have h3 : IsCoprime ((q : ℤ) ^ k) (m : ℤ) := hmq.symm.pow_left
  push_cast
  exact h1.mul_dvd h2 (h3.mul_dvd hqk hmz)

/-- **Theorem B (every class of every modulus)**, prime `q`.  For `q` non-Wieferich for `ℓ`,
every modulus `N ≠ 0` and every `a : ℤ`, infinitely many `x` reaching 1 satisfy
`x ≡ a (mod N)`.  (`N ≠ 0` is needed: `(0 : ℤ) ∣ x - a` pins `x = a`.) -/
theorem reachesOne_every_modulus_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {N : ℕ} (hN : N ≠ 0) (a : ℤ) :
    {x : ℕ | ReachesOne q x ∧ (N : ℤ) ∣ (x : ℤ) - a}.Infinite := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  obtain ⟨e, k, m, hm, rfl⟩ := modulus_split hq hN
  refine (reachesOne_joint_classes_infinite hq hq1 hW hm e k a a a).mono ?_
  rintro x ⟨hx, h2, hqk, hmx⟩
  exact ⟨hx, joint_dvd_of_coprime hqo hm h2 hqk hmx⟩

/-- **Theorem B, `ZMod` form.**  For every `N ≠ 0` and every `c : ZMod N`, infinitely many `x`
reaching 1 have `x ≡ c (mod N)`. -/
theorem reachesOne_zmod_every_modulus_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {N : ℕ} [NeZero N] (c : ZMod N) :
    {x : ℕ | ReachesOne q x ∧ (x : ZMod N) = c}.Infinite := by
  refine (reachesOne_every_modulus_infinite hq hq1 hW (NeZero.ne N) (c.val : ℤ)).mono ?_
  rintro x ⟨hx, hdvd⟩
  refine ⟨hx, ?_⟩
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (c.val : ℤ) (x : ℤ) N).mpr hdvd
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.symm

/-- **Theorem B, odd elements.**  If the class `a mod N` contains odd integers (`N` odd or `a`
odd), infinitely many odd `x` reaching 1 lie in it. -/
theorem odd_reachesOne_every_modulus_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {N : ℕ} (hN : N ≠ 0) (a : ℤ) (hodd : Odd N ∨ Odd a) :
    {x : ℕ | Odd x ∧ ReachesOne q x ∧ (N : ℤ) ∣ (x : ℤ) - a}.Infinite := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  obtain ⟨e, k, m, hm, rfl⟩ := modulus_split hq hN
  rcases Nat.eq_zero_or_pos e with rfl | he
  · refine (odd_joint_classes_coprime_infinite hq hq1 hW hm k a (a : ZMod m)).mono ?_
    rintro x ⟨hxo, hx, hqk, hxr⟩
    refine ⟨hxo, hx, joint_dvd_of_coprime hqo hm (by simp) hqk ?_⟩
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub a (x : ℤ) m).mp
    rw [Int.cast_natCast]
    exact hxr.symm
  · have ha : Odd a := by
      rcases hodd with h | h
      · exfalso
        have h2 : Even (2 ^ e * (q ^ k * m)) :=
          Nat.even_mul.mpr (Or.inl (Nat.even_pow.mpr ⟨even_two, he.ne'⟩))
        exact Nat.not_even_iff_odd.mpr h h2
      · exact h
    refine (reachesOne_joint_classes_infinite hq hq1 hW hm e k a a a).mono ?_
    rintro x ⟨hx, h2, hqk, hmx⟩
    refine ⟨?_, hx, joint_dvd_of_coprime hqo hm h2 hqk hmx⟩
    have h2' : (2 : ℤ) ∣ (x : ℤ) - a := (dvd_pow_self (2 : ℤ) he.ne').trans h2
    have ha' := Int.odd_iff.mp ha
    exact Nat.odd_iff.mpr (by omega)

/-- **Theorem B with pairwise distinct odd parts, joint form.**  The set of odd parts `z` of
elements `2^j z` reaching 1 in a joint class `(c mod 2^e, b mod q^k, r mod m)` is infinite.
An even class `c` inherits the odd parts of the class `c / 2 mod 2^(e-1)` (doubling), an odd
class has odd elements (`reachesOne_joint_classes_infinite`), and `e = 0` is Theorem A. -/
theorem oddPart_joint_classes_infinite (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {m : ℕ} (hm : Nat.Coprime m (2 * q)) (e k : ℕ)
    (c b r : ℤ) :
    {z : ℕ | Odd z ∧ ∃ j : ℕ, ReachesOne q (2 ^ j * z) ∧
      (2 : ℤ) ^ e ∣ ((2 ^ j * z : ℕ) : ℤ) - c ∧ (q : ℤ) ^ k ∣ ((2 ^ j * z : ℕ) : ℤ) - b ∧
      (m : ℤ) ∣ ((2 ^ j * z : ℕ) : ℤ) - r}.Infinite := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  have hmo : m % 2 = 1 := Nat.odd_iff.mp
    (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 q) hm))
  have h2m : IsCoprime (2 : ℤ) (m : ℤ) := isCoprime_two hmo
  induction e generalizing k c b r with
  | zero =>
    refine (odd_joint_classes_coprime_infinite hq hq1 hW hm k b (r : ZMod m)).mono ?_
    rintro x ⟨hxo, hx, hxb, hxr⟩
    have hxm : (m : ℤ) ∣ (x : ℤ) - r := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub r (x : ℤ) m).mp
      rw [Int.cast_natCast]
      exact hxr.symm
    refine ⟨hxo, 0, ?_⟩
    have e0 : 2 ^ 0 * x = x := by ring
    rw [e0]
    exact ⟨hx, by simp, hxb, hxm⟩
  | succ e ih =>
    rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · obtain ⟨b₀, hb₀⟩ := exists_two_pow_mul_sub_dvd hqo 1 k b
      obtain ⟨r₀, hr₀⟩ := exists_mul_sub_dvd_of_isCoprime h2m r
      refine (ih k (c / 2) b₀ r₀).mono ?_
      rintro z ⟨hz, j, hy, hyc, hyb, hyr⟩
      refine ⟨hz, j + 1, ?_⟩
      have e0 : 2 ^ (j + 1) * z = 2 * (2 ^ j * z) := by ring
      rw [e0]
      generalize 2 ^ j * z = y at hy hyc hyb hyr ⊢
      refine ⟨hy.two_mul, ?_, ?_, ?_⟩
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
      · have e3 : ((2 * y : ℕ) : ℤ) - r = 2 * ((y : ℤ) - r₀) + (2 * r₀ - r) := by
          push_cast
          ring
        rw [e3]
        exact dvd_add (Dvd.dvd.mul_left hyr 2) hr₀
    · refine (reachesOne_joint_classes_infinite hq hq1 hW hm (e + 1) k c b r).mono ?_
      rintro x ⟨hx, h2, hqk, hmx⟩
      have hxo : Odd x := by
        have h2' : (2 : ℤ) ∣ (x : ℤ) - c :=
          (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero e)).trans h2
        exact Nat.odd_iff.mpr (by omega)
      refine ⟨hxo, 0, ?_⟩
      have e0 : 2 ^ 0 * x = x := by ring
      rw [e0]
      exact ⟨hx, h2, hqk, hmx⟩

/-- **Theorem B with pairwise distinct odd parts** (W5's statement).  For every `N ≠ 0` and
`a : ℤ`, infinitely many odd `z` have some `2^j z` reaching 1 with `2^j z ≡ a (mod N)`: the
class `a mod N` contains infinitely many elements of `S_q` with pairwise distinct odd parts. -/
theorem reachesOne_every_modulus_oddParts_infinite (hq : q.Prime)
    (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1) (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {N : ℕ} (hN : N ≠ 0)
    (a : ℤ) :
    {z : ℕ | Odd z ∧ ∃ j : ℕ, ReachesOne q (2 ^ j * z) ∧
      (N : ℤ) ∣ ((2 ^ j * z : ℕ) : ℤ) - a}.Infinite := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (odd_of_nonWieferich hq hq1 hW)
  obtain ⟨e, k, m, hm, rfl⟩ := modulus_split hq hN
  refine (oddPart_joint_classes_infinite hq hq1 hW hm e k a a a).mono ?_
  rintro z ⟨hz, j, hy, h2, hqk, hmz⟩
  exact ⟨hz, j, hy, joint_dvd_of_coprime hqo hm h2 hqk hmz⟩

/-- **Corollary B′ (T3a for every modulus).**  For a finite set `F` of odd numbers, a modulus
`N ≠ 0` and a proper subset `Q` of `ZMod N`, the inclusion
`S_q ⊆ {2^j f : j ≥ 0, f ∈ F} ∪ {x : x mod N ∈ Q}` fails. -/
theorem not_forall_reachesOne_mem_union (hq : q.Prime) (hq1 : (q : ℤ) ∣ 2 ^ ℓ - 1)
    (hW : ¬ (q : ℤ) ^ 2 ∣ 2 ^ ℓ - 1) {F : Set ℕ} (hF : F.Finite) (hFodd : ∀ f ∈ F, Odd f)
    {N : ℕ} [NeZero N] {Q : Set (ZMod N)} (hQ : Q ≠ Set.univ) :
    ¬ ∀ x : ℕ, ReachesOne q x → (∃ j f : ℕ, f ∈ F ∧ x = 2 ^ j * f) ∨ (x : ZMod N) ∈ Q := by
  intro hall
  obtain ⟨c, hc⟩ : ∃ c, c ∉ Q := by
    by_contra h
    push Not at h
    exact hQ (Set.eq_univ_of_forall h)
  obtain ⟨z, ⟨hz, j, hy, hdvd⟩, hzF⟩ :=
    (reachesOne_every_modulus_oddParts_infinite hq hq1 hW (NeZero.ne N)
      (c.val : ℤ)).exists_notMem_finite hF
  rcases hall _ hy with ⟨j', f, hf, he⟩ | hQx
  · apply hzF
    rw [odd_part_unique hz (hFodd f hf) he]
    exact hf
  · apply hc
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (c.val : ℤ) ((2 ^ j * z : ℕ) : ℤ) N).mpr hdvd
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at h
    rw [h]
    exact hQx

/-! ### The converse (Corollary C, prime `q`) -/

/-- **The Wieferich obstruction.**  Under a Wieferich witness `p` (for prime `q`:
`q^2 ∣ 2^(ord_q 2) - 1`, `wieferichWitness_of_orderOf`), no `x` reaching 1 lies in the class
`x ≡ 3 (mod 4)`, `x ≡ 1 (mod p)`: such an `x` is odd and `≠ 1`, so T1a (a) makes it divisible
by `p`. -/
theorem not_reachesOne_of_wieferich (hq : q % 2 = 1) {p : ℕ} (hW : WieferichWitness q p)
    {x : ℕ} (hx : ReachesOne q x) (h4 : (4 : ℤ) ∣ (x : ℤ) - 3) (hp : (p : ℤ) ∣ (x : ℤ) - 1) :
    False := by
  have hxo : Odd x := by
    rw [Nat.odd_iff]
    omega
  rcases hW.reachesOne_cases hq hx with ⟨j, rfl⟩ | ⟨j, z, rfl, -, -, hpz⟩
  · have hj : j = 0 := by
      by_contra hj
      exact Nat.not_even_iff_odd.mpr hxo (Nat.even_pow.mpr ⟨even_two, hj⟩)
    subst hj
    have e : ((2 ^ 0 : ℕ) : ℤ) = 1 := by norm_num
    rw [e] at h4
    omega
  · have hj : j = 0 := by
      by_contra hj
      exact Nat.not_even_iff_odd.mpr hxo
        (Nat.even_mul.mpr (Or.inl (Nat.even_pow.mpr ⟨even_two, hj⟩)))
    subst hj
    rw [pow_zero, one_mul] at hp
    have h1 : (p : ℤ) ∣ 1 := by
      have h := dvd_sub (Int.natCast_dvd_natCast.mpr hpz) hp
      rwa [sub_sub_cancel] at h
    have h2 : p ∣ 1 := by exact_mod_cast h1
    have h3 := Nat.le_of_dvd one_pos h2
    have h5 := hW.1
    omega

/-- **Corollary C for an odd prime `q`.**  `S_q` meets every residue class of every modulus
if and only if `q` is non-Wieferich (`q^2 ∤ 2^(ord_q 2) - 1`).  The Wieferich direction uses
the class `x ≡ 1 + 2 q^2 (mod 4 q)`, that is `x ≡ 3 (mod 4)`, `x ≡ 1 (mod q)`. -/
theorem every_modulus_iff_nonWieferich (hq : q.Prime) (hq2 : q ≠ 2) :
    (∀ N : ℕ, N ≠ 0 → ∀ a : ℤ, ∃ x : ℕ, ReachesOne q x ∧ (N : ℤ) ∣ (x : ℤ) - a) ↔
      ¬ (q : ℤ) ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hq1 : (q : ℤ) ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [pow_orderOf_eq_one, sub_self]
  constructor
  · intro h hW
    have hwit : WieferichWitness q q :=
      wieferichWitness_of_orderOf hq.one_lt dvd_rfl (by rwa [← sq])
    obtain ⟨x, hx, hdvd⟩ := h (4 * q) (by have := hq.pos; omega) (1 + 2 * (q : ℤ) ^ 2)
    push_cast at hdvd
    obtain ⟨t, ht⟩ : Odd (q : ℤ) := (Int.odd_coe_nat q).mpr (hq.odd_of_ne_two hq2)
    apply not_reachesOne_of_wieferich hqo hwit hx
    · have e : (x : ℤ) - 3 = ((x : ℤ) - (1 + 2 * (q : ℤ) ^ 2)) + 4 * (2 * t ^ 2 + 2 * t) := by
        rw [ht]
        ring
      rw [e]
      exact dvd_add ((dvd_mul_right 4 (q : ℤ)).trans hdvd) (dvd_mul_right _ _)
    · have e : (x : ℤ) - 1 = ((x : ℤ) - (1 + 2 * (q : ℤ) ^ 2)) + q * (2 * q) := by ring
      rw [e]
      exact dvd_add ((dvd_mul_left (q : ℤ) 4).trans hdvd) (dvd_mul_right _ _)
  · intro hW N hN a
    exact (reachesOne_every_modulus_infinite hq hq1 hW hN a).nonempty

end Collatz.CrandallTree

#print axioms Collatz.CrandallTree.affine_closed_eq_univ_zmod
#print axioms Collatz.CrandallTree.fullClass_congr
#print axioms Collatz.CrandallTree.lift_center_congr
#print axioms Collatz.CrandallTree.fullClass_lift
#print axioms Collatz.CrandallTree.fullSet_closed
#print axioms Collatz.CrandallTree.exists_fullClass
#print axioms Collatz.CrandallTree.f_sub_mul_f_one_dvd
#print axioms Collatz.CrandallTree.child_recenter
#print axioms Collatz.CrandallTree.fullSet_nonempty_of_fullClass
#print axioms Collatz.CrandallTree.fullSet_eq_univ
#print axioms Collatz.CrandallTree.odd_joint_classes_coprime_infinite
#print axioms Collatz.CrandallTree.reachesOne_joint_classes_infinite
#print axioms Collatz.CrandallTree.reachesOne_every_modulus_infinite
#print axioms Collatz.CrandallTree.reachesOne_zmod_every_modulus_infinite
#print axioms Collatz.CrandallTree.odd_reachesOne_every_modulus_infinite
#print axioms Collatz.CrandallTree.not_reachesOne_of_wieferich
#print axioms Collatz.CrandallTree.every_modulus_iff_nonWieferich
#print axioms Collatz.CrandallTree.oddPart_joint_classes_infinite
#print axioms Collatz.CrandallTree.reachesOne_every_modulus_oddParts_infinite
#print axioms Collatz.CrandallTree.not_forall_reachesOne_mem_union
