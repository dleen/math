import Collatz.SeamAffineWord

/-!
# Paper 25: signed cylinders and exact restarts

Words are chronological lists, with `true` denoting an odd input. The offset
may be any odd integer. In particular both signs in Paper 25 are included.
-/

namespace Collatz.PrescribedContinuations

open SeamAffineWord

abbrev shortcut (σ : ℤ) : ℤ → ℤ := DReflection.U 3 σ

def Follows (σ : ℤ) : List Bool → ℤ → Prop
  | [], _ => True
  | b :: v, x => decide (Odd x) = b ∧ Follows σ v (shortcut σ x)

theorem follows_iff_word (σ x : ℤ) (u : List Bool) :
    Follows σ u x ↔ DReflection.word 3 σ x u.length = u := by
  induction u generalizing x with
  | nil => simp [Follows]
  | cons b v ih =>
    simp only [Follows, List.length_cons, DReflection.word_succ, List.cons.injEq]
    rw [ih]

theorem follows_append (σ : ℤ) (u v : List Bool) (x : ℤ) :
    Follows σ (u++v) x ↔ Follows σ u x ∧ Follows σ v ((shortcut σ)^[u.length] x) := by
  induction u generalizing x with
  | nil => simp [Follows]
  | cons b u ih =>
    simp only [List.cons_append,Follows,ih,List.length_cons,Function.iterate_succ_apply]
    exact and_assoc.symm

theorem shortcut_branch {σ x : ℤ} (hσ : Odd σ) (b : Bool)
    (hb : decide (Odd x) = b) :
    2 * shortcut σ x = letterMultiplier b * x + σ * letterOffset b := by
  cases b
  · have hx : Even x := by
      have := of_decide_eq_false hb
      simpa only [← Int.not_even_iff_odd, not_not] using this
    simpa [letterMultiplier, letterOffset] using
      (DReflection.two_mul_U_of_even (a := 3) (d := σ) hx)
  · have hx : ¬ Even x := Int.not_even_iff_odd.mpr (of_decide_eq_true hb)
    simpa [letterMultiplier, letterOffset] using
      (DReflection.two_mul_U_of_not_even (a := 3) (d := σ) (by norm_num) hσ hx)

private theorem step_linear_form {σ x : ℤ} (hσ : Odd σ) (b : Bool) (v : List Bool)
    (hb : decide (Odd x) = b) :
    wordQ (b :: v) * x + σ * wordC (b :: v) =
      2 * (wordQ v * shortcut σ x + σ * wordC v) := by
  rw [wordQ_cons, wordC_cons]
  linear_combination -wordQ v * shortcut_branch hσ b hb

/-- Lemma `lem:cylinder`, affine identity, for every odd increment. -/
theorem signed_affine {σ : ℤ} (hσ : Odd σ) (u : List Bool) (x : ℤ)
    (h : Follows σ u x) :
    wordP u * (shortcut σ)^[u.length] x = wordQ u * x + σ * wordC u := by
  induction u generalizing x with
  | nil => simp [wordP, wordQ, wordC, oddCount, FirstReturn.ones]
  | cons b v ih =>
    obtain ⟨hb, hv⟩ := h
    have hi := ih (shortcut σ x) hv
    rw [wordP_cons, List.length_cons, Function.iterate_succ_apply,
      step_linear_form hσ b v hb]
    linear_combination 2 * hi

/-- The cleared final numerator characterizes the entire actual cylinder;
integrality is sufficient, not merely necessary. -/
theorem follows_iff_dvd {σ : ℤ} (hσ : Odd σ) (u : List Bool) (x : ℤ) :
    Follows σ u x ↔ wordP u ∣ wordQ u * x + σ * wordC u := by
  constructor
  · intro h
    exact ⟨(shortcut σ)^[u.length] x, (signed_affine hσ u x h).symm⟩
  · intro h
    induction u generalizing x with
    | nil => trivial
    | cons b v ih =>
      have hm := Int.dvd_iff_emod_eq_zero.mp
        (dvd_trans (show (2 : ℤ) ∣ wordP (b :: v) from
          ⟨wordP v, wordP_cons b v⟩) h)
      have hq := Int.odd_iff.mp (wordQ_odd v)
      have hs := Int.odd_iff.mp hσ
      have hb : decide (Odd x) = b := by
        cases b
        · apply decide_eq_false
          rw [Int.odd_iff]
          simp [wordQ_cons, wordC_cons, letterMultiplier, letterOffset,
            Int.add_emod, Int.mul_emod, hq, hs] at hm
          omega
        · apply decide_eq_true
          rw [Int.odd_iff]
          simp [wordQ_cons, wordC_cons, letterMultiplier, letterOffset,
            Int.add_emod, Int.mul_emod, hq, hs] at hm
          omega
      refine ⟨hb, ih (shortcut σ x) ?_⟩
      obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      rw [step_linear_form hσ b v hb, wordP_cons] at hk
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num)
      simpa [mul_assoc] using hk

theorem follows_shift {σ : ℤ} (hσ : Odd σ) {u : List Bool} {z : ℤ}
    (hz : Follows σ u z) (v : ℤ) : Follows σ u (z + wordP u * v) := by
  rw [follows_iff_dvd hσ] at hz ⊢
  convert hz.add (dvd_mul_right (wordP u) (wordQ u * v)) using 1; ring

theorem scale_coprime (u : List Bool) : IsCoprime (wordP u) (wordQ u) := by
  exact (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow

/-- Each signed word is exactly one residue class. -/
theorem cylinder_class {σ : ℤ} (hσ : Odd σ) {u : List Bool} {z : ℤ}
    (hz : Follows σ u z) (x : ℤ) :
    Follows σ u x ↔ Int.ModEq (wordP u) x z := by
  rw [follows_iff_dvd hσ] at hz ⊢
  rw [Int.modEq_iff_dvd]
  constructor
  · intro hx
    apply (scale_coprime u).dvd_of_dvd_mul_left
    convert hz.sub hx using 1; ring
  · intro hx
    have hd := hz.sub (hx.mul_left (wordQ u))
    convert hd using 1; ring

/-- Existence and uniqueness of the canonical representative, for arbitrary
odd increments and both signs. -/
theorem canonical_exists_unique {σ : ℤ} (hσ : Odd σ) (u : List Bool) :
    ∃! z : ℤ, 0 ≤ z ∧ z < wordP u ∧ Follows σ u z := by
  obtain ⟨a,b,hab⟩ := scale_coprime u
  let z₀ := -b * σ * wordC u
  have hz₀ : Follows σ u z₀ := by
    rw [follows_iff_dvd hσ]
    refine ⟨a * σ * wordC u, ?_⟩
    dsimp [z₀]
    linear_combination -σ * wordC u * hab
  let z := z₀ % wordP u
  have hz : Follows σ u z := (cylinder_class hσ hz₀ z).mpr (by
    exact Int.mod_modEq z₀ (wordP u))
  refine ⟨z, ⟨Int.emod_nonneg _ (ne_of_gt (wordP_pos u)),
    Int.emod_lt_of_pos _ (wordP_pos u), hz⟩, ?_⟩
  rintro x ⟨hx₀,hx₁,hx⟩
  have he := (cylinder_class hσ hz x).mp hx
  have hz₀' : 0 ≤ z := Int.emod_nonneg _ (ne_of_gt (wordP_pos u))
  have hz₁ : z < wordP u := Int.emod_lt_of_pos _ (wordP_pos u)
  change x % wordP u = z % wordP u at he
  simpa [Int.emod_eq_of_lt hx₀ hx₁, Int.emod_eq_of_lt hz₀' hz₁] using he

/-- Proposition `aff:restart-identity`, including negative quotient parameters. -/
theorem exact_restart {σ : ℤ} (hσ : Odd σ) {u : List Bool} {z : ℤ}
    (hz : Follows σ u z) (v : ℤ) :
    (shortcut σ)^[u.length] (z + wordP u * v) =
      (shortcut σ)^[u.length] z + wordQ u * v := by
  have h₁ := signed_affine hσ u z hz
  have h₂ := signed_affine hσ u _ (follows_shift hσ hz v)
  apply mul_left_cancel₀ (ne_of_gt (wordP_pos u))
  linear_combination h₂ - h₁

/-- Once the original binary horizon is exhausted, a cylinder contains at most
one source in the original half-open source interval. -/
theorem no_fresh_quotient {m s : ℕ} (hms : m ≤ s) {z v w : ℤ}
    (hv₀ : 0 ≤ z + 2^s * v) (hv₁ : z + 2^s * v < 2^m)
    (hw₀ : 0 ≤ z + 2^s * w) (hw₁ : z + 2^s * w < 2^m) : v = w := by
  have hp : (0 : ℤ) < 2^s := by positivity
  have hm : (2 : ℤ)^m ≤ 2^s := pow_le_pow_right₀ (by norm_num) hms
  by_contra h
  rcases lt_or_gt_of_ne h with h | h <;> have := Int.add_one_le_iff.mpr h <;> nlinarith

/-- Negation transfers actual words between the two signs. -/
theorem signs_same_word {σ : ℤ} (hσ : Odd σ) (x : ℤ) (m : ℕ) :
    DReflection.word 3 (-σ) (-x) m = DReflection.word 3 σ x m :=
  DReflection.word_neg (by norm_num) hσ x m

theorem shortcut_positive {σ x : ℤ} (hσ : σ = 1 ∨ σ = -1) (hx : 0 < x) :
    0 < shortcut σ x := by
  have hodd : Odd σ := by rcases hσ with rfl | rfl <;> norm_num
  by_cases he : Even x
  · have h := DReflection.two_mul_U_of_even (a := 3) (d := σ) he
    change 2*shortcut σ x = x at h
    omega
  · have h := DReflection.two_mul_U_of_not_even (a := 3) (d := σ)
      (by norm_num) hodd he
    change 2*shortcut σ x = 3*x+σ at h
    rcases hσ with rfl | rfl <;> omega

theorem iterate_shortcut_positive {σ x : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 < x) (m : ℕ) : 0 < (shortcut σ)^[m] x := by
  induction m with
  | zero => exact hx
  | succ m ih => simpa only [Function.iterate_succ_apply'] using shortcut_positive hσ ih

theorem follows_zero_oddCount {σ : ℤ} {u : List Bool} (h : Follows σ u 0) :
    oddCount u = 0 := by
  have hw := (follows_iff_word σ 0 u).mp h
  rw [DReflection.word_at_zero] at hw
  rw [← hw]
  change FirstReturn.ones (List.replicate u.length false) = 0
  generalize u.length = n
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, FirstReturn.ones] using ih

/-- Reflection of canonical representatives, with residue labels permuted. -/
theorem follows_reflect {σ : ℤ} (hσ : Odd σ) {u : List Bool} {z : ℤ}
    (hz : Follows σ u z) : Follows (-σ) u (wordP u-z) := by
  rw [follows_iff_dvd hσ] at hz
  rw [follows_iff_dvd hσ.neg]
  convert (dvd_mul_right (wordP u) (wordQ u)).sub hz using 1; ring

/-- The positive canonical endpoint is the least positive ternary
representative, for either sign (Lemma `lem:cylinder`). -/
theorem canonical_endpoint_bounds {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {u : List Bool} {z : ℤ} (hz₀ : 0 ≤ z) (hz₁ : z < wordP u)
    (hk : 0 < oddCount u) (hz : Follows σ u z) :
    0 < (shortcut σ)^[u.length] z ∧ (shortcut σ)^[u.length] z < wordQ u := by
  have hodd : Odd σ := by rcases hσ with rfl | rfl <;> norm_num
  have hzpos : 0 < z := by
    by_contra hn
    have he : z = 0 := by omega
    subst z
    have := follows_zero_oddCount hz
    omega
  have h₁ := signed_affine hodd u z hz
  have href := follows_reflect hodd hz
  have h₂ := signed_affine hodd.neg u (wordP u-z) href
  have hminus : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hy := iterate_shortcut_positive hσ hzpos u.length
  have hy' := iterate_shortcut_positive hminus (by omega : 0 < wordP u-z) u.length
  have hp := wordP_pos u
  constructor
  · exact hy
  · nlinarith

/-- Concrete constants used by the mixed-shape system and the appendix. -/
theorem mixed_tile_constants :
    (wordP [true,true,true], wordQ [true,true,true], wordC [true,true,true]) =
      (8,27,19) ∧
    (wordP [true,true,false,true,true,true], wordQ [true,true,false,true,true,true],
      wordC [true,true,false,true,true,true]) = (64,243,287) := by
  norm_num [wordP, wordQ, wordC, oddCount, FirstReturn.ones]

theorem appendix_tile_constants :
    wordC [true,true,true,true,true,false,true,true,true] = 6913 ∧
    wordC [true,true,false,true,true,true,true,true,true] = 8965 := by
  norm_num [wordC, wordQ, oddCount, FirstReturn.ones]

theorem appendix_conjugacy (σ z z' e : ℤ) :
    512 * (108*z'-σ) = 6561 * (108*z-σ) + σ*(6913+2052*e) ↔
      512*z' = 6561*z + σ*(8+19*e) := by
  constructor <;> intro h <;> nlinarith [h]

end Collatz.PrescribedContinuations
