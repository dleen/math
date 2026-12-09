import Langlands.CFCubicGap
import Mathlib.Data.Finset.Sort

/-!
# Quadratic separation and finite height packing

The hypotheses are on distinct numerical states, not time indices.  A consumer
counting orbit positions must separately supply injectivity of those positions.
-/

namespace Langlands.Collision

/-- Any two distinct points of the set, in increasing order, are quadratically
separated. -/
def QuadraticallySeparated (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → x ^ 2 ≤ y

/-- A common actual cubeclass at one clock gives quadratic separation. -/
theorem same_clock_fiber_separated {k : ℕ} {S : Finset ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (label : CubeClass)
    (hlabel : ∀ x (hx : x ∈ S), chargeClass k x (hpos x hx) = label) :
    QuadraticallySeparated S := by
  intro x hx y hy hxy
  have hc : chargeClass k x (hpos x hx) =
      chargeClass k y (lt_trans (hpos x hx) hxy) := by
    exact (hlabel x hx).trans (hlabel y hy).symm
  have hg := same_clock_quadratic_gap (hpos x hx) hxy hc
  nlinarith only [hg]

/-- A member of any nonempty quadratically separated set is at least `m`
raised to an exponent that doubles with each additional member. -/
theorem quadratic_packing_witness {S : Finset ℕ} {m : ℕ}
    (hne : S.Nonempty) (hlow : ∀ x ∈ S, m ≤ x)
    (hsep : QuadraticallySeparated S) :
    ∃ x ∈ S, m ^ (2 ^ (S.card - 1)) ≤ x := by
  let f := S.orderEmbOfFin rfl
  have hgrowth : ∀ n (hn : n < S.card), m ^ (2 ^ n) ≤ f ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      simpa using hlow (f ⟨0, hn⟩) (S.orderEmbOfFin_mem rfl ⟨0, hn⟩)
    | succ n ih =>
      intro hn
      have hn' : n < S.card := by omega
      have hf : f ⟨n, hn'⟩ < f ⟨n + 1, hn⟩ := by
        apply f.strictMono
        exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self n)
      have hs := hsep (f ⟨n, hn'⟩) (S.orderEmbOfFin_mem rfl ⟨n, hn'⟩)
        (f ⟨n + 1, hn⟩) (S.orderEmbOfFin_mem rfl ⟨n + 1, hn⟩) hf
      calc
        m ^ (2 ^ (n + 1)) = (m ^ (2 ^ n)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ (f ⟨n, hn'⟩) ^ 2 := Nat.pow_le_pow_left (ih hn') 2
        _ ≤ f ⟨n + 1, hn⟩ := hs
  have hc : 0 < S.card := Finset.card_pos.mpr hne
  have hi : S.card - 1 < S.card := by omega
  exact ⟨f ⟨S.card - 1, hi⟩, S.orderEmbOfFin_mem rfl _, hgrowth _ hi⟩

/-- Cancel the starting height, then compare exponents in base two. -/
theorem exponent_bound_of_scaled_power {a L p N : ℕ}
    (ha : 0 < a) (hp : 1 ≤ p) (hlow : 2 ^ L ≤ a)
    (hupper : a ^ p ≤ a * 2 ^ N) :
    L * (p - 1) ≤ N := by
  have hp' : p - 1 + 1 = p := by omega
  have hscaled : a * (2 ^ L) ^ (p - 1) ≤ a * 2 ^ N := by
    calc
      a * (2 ^ L) ^ (p - 1) ≤ a * a ^ (p - 1) :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_left hlow _)
      _ = a ^ p := by
        calc
          a * a ^ (p - 1) = a ^ (p - 1) * a := by ac_rfl
          _ = a ^ (p - 1 + 1) := by rw [pow_succ]
          _ = a ^ p := by rw [hp']
      _ ≤ a * 2 ^ N := hupper
  have hcancel : (2 ^ L) ^ (p - 1) ≤ 2 ^ N :=
    Nat.le_of_mul_le_mul_left hscaled ha
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [pow_mul] using hcancel

/-- A height bound on the `q`th powers gives an explicit dyadic packing bound.
The hypothesis `2 ^ L ≤ m ^ q` records the available starting scale. -/
theorem quadratic_packing_height {S : Finset ℕ} {m q L N : ℕ}
    (hne : S.Nonempty) (hm : 0 < m)
    (hlow : ∀ x ∈ S, m ≤ x) (hsep : QuadraticallySeparated S)
    (hscale : 2 ^ L ≤ m ^ q)
    (hupper : ∀ x ∈ S, x ^ q ≤ m ^ q * 2 ^ N) :
    L * (2 ^ (S.card - 1) - 1) ≤ N := by
  obtain ⟨x, hx, hlarge⟩ := quadratic_packing_witness hne hlow hsep
  have hpower : (m ^ q) ^ (2 ^ (S.card - 1)) ≤ x ^ q := by
    have h := Nat.pow_le_pow_left hlarge q
    simpa only [← pow_mul, Nat.mul_comm] using h
  apply exponent_bound_of_scaled_power (pow_pos hm q)
    (pow_pos (by decide : 0 < (2 : ℕ)) _) hscale
  exact hpower.trans (hupper x hx)

/-- In particular, a multiplicative height range of `2 ^ N` contains at most
logarithmically many quadratically separated members. -/
theorem quadratic_packing_escape {S : Finset ℕ} {m N : ℕ}
    (hne : S.Nonempty) (hm : 2 ≤ m)
    (hlow : ∀ x ∈ S, m ≤ x) (hsep : QuadraticallySeparated S)
    (hupper : ∀ x ∈ S, x ≤ m * 2 ^ N) :
    2 ^ (S.card - 1) ≤ N + 1 := by
  have h := quadratic_packing_height (q := 1) (L := 1) hne (by omega)
    hlow hsep (by simpa using hm) (by simpa using hupper)
  have hp : 1 ≤ 2 ^ (S.card - 1) := pow_pos (by decide : 0 < (2 : ℕ)) _
  omega

/-- A convenient polynomial majorant for an exponential growth bound. -/
theorem square_le_two_pow_succ (r : ℕ) : r ^ 2 ≤ 2 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    by_cases hr : 3 ≤ r
    · have hlarge : 3 * r ≤ r ^ 2 := by
        have h := Nat.mul_le_mul_left r hr
        nlinarith only [h]
      have hstep : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by
        nlinarith only [hlarge, hr]
      calc
        (r + 1) ^ 2 ≤ 2 * r ^ 2 := hstep
        _ ≤ 2 * 2 ^ (r + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (r + 1 + 1) := by simp only [pow_succ]; ring
    · have hsmall : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hsmall with rfl | rfl | rfl <;> norm_num

/-- The exponential packing bound also gives a square-root majorant, suitable
for proving sublinear multiplicity in any window with height exponent `N`. -/
theorem quadratic_packing_escape_sqrt {S : Finset ℕ} {m N : ℕ}
    (hne : S.Nonempty) (hm : 2 ≤ m)
    (hlow : ∀ x ∈ S, m ≤ x) (hsep : QuadraticallySeparated S)
    (hupper : ∀ x ∈ S, x ≤ m * 2 ^ N) :
    S.card ^ 2 ≤ 4 * (N + 1) := by
  have hb := quadratic_packing_escape hne hm hlow hsep hupper
  have hc : 1 ≤ S.card := Finset.card_pos.mpr hne
  have he : S.card + 1 = (S.card - 1) + 2 := by omega
  calc
    S.card ^ 2 ≤ 2 ^ (S.card + 1) := square_le_two_pow_succ _
    _ = 4 * 2 ^ (S.card - 1) := by rw [he, pow_add]; norm_num [mul_comm]
    _ ≤ 4 * (N + 1) := Nat.mul_le_mul_left 4 hb

/-- Elementary growth needed to turn the exponential packing bound into a
linear bound for fibers of size at least five. -/
theorem three_mul_le_two_pow_sub_one {r : ℕ} (hr : 5 ≤ r) :
    3 * r ≤ 2 ^ (r - 1) - 1 := by
  have h : ∀ r : ℕ, 5 ≤ r → 3 * r + 1 ≤ 2 ^ (r - 1) := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro hr
      by_cases hr' : 5 ≤ r
      · have hi := ih hr'
        have he : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [he, pow_succ]
        omega
      · have he : r = 4 := by omega
        subst r
        norm_num
  have hp := h r hr
  omega

/-- Numerical packing bound for a height window of fifth-power length `3*s`.
The hypotheses are purely finite; applying them to a cycle requires separate
proofs of the minimum, window and injectivity properties. -/
theorem quadratic_packing_cycle_ratio {S : Finset ℕ} {m s : ℕ}
    (hm : 65536 ≤ m) (hs : 306 ≤ s)
    (hlow : ∀ x ∈ S, m ≤ x) (hsep : QuadraticallySeparated S)
    (hupper : ∀ x ∈ S, x ^ 5 ≤ m ^ 5 * 2 ^ (3 * s)) :
    306 * S.card ≤ 4 * s := by
  by_cases hne : S.Nonempty
  · have hscale : 2 ^ 80 ≤ m ^ 5 := by
      calc
        (2 : ℕ) ^ 80 = ((2 : ℕ) ^ 16) ^ 5 := by rw [← pow_mul]
        _ ≤ m ^ 5 := Nat.pow_le_pow_left
          (by simpa only [show (2 : ℕ) ^ 16 = 65536 by norm_num] using hm) 5
    have hb := quadratic_packing_height (q := 5) (L := 80) hne (by omega)
      hlow hsep hscale hupper
    by_cases hc : 5 ≤ S.card
    · have hg := three_mul_le_two_pow_sub_one hc
      omega
    · omega
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

end Langlands.Collision
