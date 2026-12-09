import Langlands.JointRigidity
import Langlands.JointOrbitAlgebra
import Langlands.JointComponentCut
import Langlands.JointNormalForm
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Local orbit equations suffice for all finite history identities

A finite set of starts has a finite cut to disjoint representatives. On the
representatives, reduce only the periodic rows. The normal form evaluates
unchanged in *any* model of the edge equations. At the actual histories a
vanishing normal form is zero as a polynomial, by rectangular independence.
The proof uses the actual component partition, not an oracle available to a
user of the polynomial decision procedure.
-/

open scoped LaurentSeries RatFunc Polynomial
namespace Langlands.History

open MvPolynomial Langlands.JointOrbitAlgebra

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

private inductive Row (c : Positive) where
  | free (h : ¬ EventuallyPeriodic shortcut c.val)
  | cyc (t p : ℕ) (hp : 0 < p)
      (hc : (shortcut^[p]) ((shortcut^[t]) c.val) = (shortcut^[t]) c.val)
      (least : LeastLag shortcut c.val p)

private noncomputable def rowOf (c : Positive) : Row c := by
  classical
  exact if h : EventuallyPeriodic shortcut c.val then
    let ht := (exists_least_eventual_lag h).choose_spec
    let hd := ht.choose_spec
    Row.cyc _ _ hd.1 hd.2.1 hd.2.2
  else Row.free h

private noncomputable def modulus {c : Positive} : Row c → Option (Polynomial Base)
  | .free _ => none
  | .cyc t p _ _ _ => some (Polynomial.X^(2^p) + Polynomial.X +
      Polynomial.C (eventualRhs shortcut c.val t p : Base))

private def width {c : Positive} (d : ℕ) : Row c → ℕ
  | .free _ => d+1
  | .cyc _ p _ _ _ => p

private theorem row_no_short {c : Positive} (row : Row c) (d : ℕ) :
    ¬ ShortReturn shortcut c.val (width d row) := by
  cases row with
  | free ha =>
    rintro ⟨t,p,hp,_,hc⟩
    exact ha ⟨t,p,hp,hc⟩
  | cyc _ _ _ _ hl => exact hl

private theorem cyc_degree (a : Base) {p : ℕ} (hp : 0 < p) :
    (Polynomial.X^(2^p) + Polynomial.X + Polynomial.C a).natDegree = 2^p := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne')

private theorem modulus_properties {c : Positive} (row : Row c) (q : Polynomial Base)
    (h : modulus row = some q) : q.Monic ∧ 0 < q.natDegree := by
  cases row with
  | free _ => simp [modulus] at h
  | cyc t p hp hc hl =>
    simp only [modulus, Option.some.injEq] at h
    subst q
    constructor
    · rw [← minpoly_eq_eventual c.val t p c.property hp hc hl]
      exact minpoly.monic (eventually_periodic_algebraic shortcut c.val t p hp hc).isIntegral
    · rw [cyc_degree _ hp]
      positivity

private theorem modulus_root {R : Type*} [CommRing R] [Algebra Base R] [CharP R 2]
    (M : EdgeModel R) {c : Positive} (row : Row c) (q : Polynomial Base)
    (h : modulus row = some q) : Polynomial.aeval (M.lookup c) q = 0 := by
  cases row with
  | free _ => simp [modulus] at h
  | cyc t p _ hc _ =>
    simp only [modulus, Option.some.injEq] at h
    subst q
    simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      M.eventual_equation c t p hc, CharTwo.add_self_eq_zero]

/-- For disjoint representatives the separate monic cycle equations generate
all relations; unresolved aperiodic rows need no equation. -/
theorem transport_disjoint_relation {r : ℕ} {R : Type*} [CommRing R] [Algebra Base R] [CharP R 2]
    (M : EdgeModel R) (c : Fin r → Positive)
    (hdisj : ∀ i l, i ≠ l → ∀ u v : ℕ, (shortcut^[u]) (c i).val ≠ (shortcut^[v]) (c l).val)
    (P : MvPolynomial (Fin r) Base)
    (he : aeval (fun i => laurentHistory shortcut (c i).val) P = 0) :
    aeval (fun i => M.lookup (c i)) P = 0 := by
  classical
  let rows (i : Fin r) := rowOf (c i)
  let mu (i : Fin r) := modulus (rows i)
  let N := JointNormalForm.normalForm mu P
  let D (i : Fin r) := width (N.degreeOf i) (rows i)
  have hnorm (E : EdgeModel R) : aeval (fun i => E.lookup (c i)) N = aeval (fun i => E.lookup (c i)) P :=
    JointNormalForm.aeval_normalForm mu _ (fun i q hq => modulus_root E (rows i) q hq) _
  have hnorm' := JointNormalForm.aeval_normalForm mu (fun i => actualModel.lookup (c i))
    (fun i q hq => modulus_root actualModel (rows i) q hq) P
  have hmono (i : Fin r) (q : Polynomial Base) (hq : mu i = some q) :
      q.Monic ∧ 0 < q.natDegree := modulus_properties (rows i) _ hq
  have hbound (e : Fin r →₀ ℕ) (he : e ∈ N.support) (i : Fin r) : e i < 2^(D i) := by
    cases hr : rows i with
    | free _ =>
      have hle := MvPolynomial.le_degreeOf_of_mem_support i he
      simpa only [D,hr,width] using hle.trans_lt
        ((Nat.lt_succ_self _).trans (Nat.lt_two_pow_self))
    | cyc t p hp _ _ =>
      let q : Polynomial Base := Polynomial.X^(2^p) + Polynomial.X +
        Polynomial.C (eventualRhs shortcut (c i).val t p : Base)
      have hq : mu i = some q := by simp [mu,hr,modulus,q]
      have hdeg := JointNormalForm.support_normalForm_lt mu
        (fun j q' h' => (hmono j q' h').1) (fun j q' h' => (hmono j q' h').2) P i q hq e he
      simpa only [D,hr,width,q,cyc_degree _ hp] using hdeg
  have hN : N = 0 := joint_rectangle_eq_zero (fun i => (c i).val) D
    (fun i => (c i).property) hdisj (fun i => row_no_short (rows i) _) N hbound (hnorm'.trans he)
  rw [← hnorm M, hN, map_zero]

private noncomputable def cutSubstitution {r m : ℕ} (s : Fin r → Positive)
    (g : Fin r → Fin m) (k : Fin r → ℕ) (i : Fin r) : MvPolynomial (Fin m) Base :=
  C (headPolynomial shortcut (s i).val (k i) : Base) + (X (g i))^(2^(k i))

private theorem cut_substitution_eval {r m : ℕ} {A : Type*} [CommRing A] [Algebra Base A] [CharP A 2]
    (E : EdgeModel A) (s : Fin r → Positive) (c : Fin m → Positive)
    (g : Fin r → Fin m) (k : Fin r → ℕ)
    (hadv : ∀ i, advance (s i) (k i) = c (g i)) (P : MvPolynomial (Fin r) Base) :
    aeval (fun j => E.lookup (c j)) (bind₁ (cutSubstitution s g k) P) =
      aeval (fun i => E.lookup (s i)) P := by
  rw [aeval_bind₁]
  apply congrArg (fun v : Fin r → A => aeval v P)
  funext i
  simp only [cutSubstitution, map_add, map_pow, aeval_C, aeval_X]
  rw [← hadv, ← E.head_transport]

/-- Every identity on any named finite tuple of actual histories holds in
every characteristic-two base algebra satisfying the local orbit equations. -/
theorem transport_family_relation {r : ℕ} {R : Type*} [CommRing R] [Algebra Base R] [CharP R 2]
    (M : EdgeModel R) (s : Fin r → Positive) (P : MvPolynomial (Fin r) Base)
    (h : aeval (fun i => laurentHistory shortcut (s i).val) P = 0) :
    aeval (fun i => M.lookup (s i)) P = 0 := by
  classical
  obtain ⟨m,b,g,k,_,hb,hk,hdisj⟩ := exists_shortcut_component_cut r (fun i => (s i).val)
    (fun i => (s i).property)
  let c (i : Fin m) : Positive := ⟨b i,hb i⟩
  have hadv (i : Fin r) : advance (s i) (k i) = c (g i) := Subtype.ext (hk i)
  have hactual : aeval (fun i => laurentHistory shortcut (c i).val)
      (bind₁ (cutSubstitution s g k) P) = 0 :=
    (cut_substitution_eval actualModel s c g k hadv P).trans h
  exact (cut_substitution_eval M s c g k hadv P).symm.trans
    (transport_disjoint_relation M c hdisj _ hactual)

end Langlands.History
