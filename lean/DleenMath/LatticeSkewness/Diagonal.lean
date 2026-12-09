import DleenMath.LatticeSkewness.Basic

/-!
# The infinite-word diagonal step

The final paragraph of Section 7 reduces Corollary 1.2 to finite extensions
with arbitrarily large widths and prescribed prefixes. This module proves
that reduction for any property of a width and finite word. It does not supply
the finite extremal construction.
-/

namespace DleenMath.LatticeSkewness

noncomputable section

/-- Agreement of an infinite input with a finite prefix. -/
def HasPrefix (w : ℕ → Bool) (s : List Bool) : Prop :=
  ∀ i : Fin s.length, w i.val = s[i.val]

/-- An infinite input contains every finite binary string. -/
def ContainsAllStrings (w : ℕ → Bool) : Prop :=
  ∀ s : List Bool, ∃ a : ℕ, ∀ i : Fin s.length, w (a + i.val) = s[i.val]

/-- The eventual-periodicity convention used in Corollary 1.2. -/
def EventuallyPeriodic (w : ℕ → Bool) : Prop :=
  ∃ a p : ℕ, 0 < p ∧ ∀ j, a ≤ j → w (j + p) = w j

/-- Universality itself precludes an eventual period. -/
theorem not_eventuallyPeriodic_of_containsAllStrings {w : ℕ → Bool}
    (hw : ContainsAllStrings w) : ¬ EventuallyPeriodic w := by
  rintro ⟨a, p, hp, hperiod⟩
  let s := List.replicate (a + p) false ++ [true]
  obtain ⟨u, hu⟩ := hw s
  have h₀ := hu ⟨a, by simp only [s, List.length_append, List.length_replicate,
    List.length_singleton]; omega⟩
  have h₁ := hu ⟨a + p, by simp [s]⟩
  have ha : a < a + p := by omega
  simp [s, ha] at h₀
  simp [s] at h₁
  have ht := hperiod (u + a) (by omega)
  rw [h₀, Nat.add_assoc, h₁] at ht
  contradiction

private def enumeratedString (k : ℕ) : List Bool :=
  (Encodable.decode (α := List Bool) k).getD []

private theorem enumeratedString_surjective : Function.Surjective enumeratedString := by
  intro s
  exact ⟨Encodable.encode s, by simp [enumeratedString]⟩

/-- The precise diagonal implication used by Corollary 1.2. Every finite
property admitting arbitrary prefix extensions has a single universal,
non-eventually-periodic input containing certificates at increasing widths. -/
theorem exists_universal_diagonal (Good : ℕ → List Bool → Prop)
    (extend : ∀ lower : ℕ, ∀ pref : List Bool,
      ∃ ℓ s, lower < ℓ ∧ pref <+: s ∧ Good ℓ s) :
    ∃ w : ℕ → Bool, ContainsAllStrings w ∧ ¬ EventuallyPeriodic w ∧
      ∃ widths : ℕ → ℕ, StrictMono widths ∧
        ∀ k, ∃ s, Good (widths k) s ∧ HasPrefix w s := by
  choose L S hlt hpre hgood using extend
  let stage : ℕ → ℕ × List Bool :=
    Nat.rec (0, []) (fun k state =>
      let pref := state.2 ++ (false :: enumeratedString k)
      (L state.1 pref, S state.1 pref))
  have hstage (k : ℕ) : stage (k + 1) =
      (L (stage k).1 ((stage k).2 ++ (false :: enumeratedString k)),
       S (stage k).1 ((stage k).2 ++ (false :: enumeratedString k))) := rfl
  have hprefix (k : ℕ) :
      (stage k).2 ++ (false :: enumeratedString k) <+: (stage (k + 1)).2 := by
    rw [hstage]
    exact hpre _ _
  have hstep (k : ℕ) : (stage k).2 <+: (stage (k + 1)).2 :=
    (List.prefix_append _ _).trans (hprefix k)
  have hnest {a b : ℕ} (hab : a ≤ b) : (stage a).2 <+: (stage b).2 := by
    induction b, hab using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ b hab ih => exact ih.trans (hstep b)
  have hlength (k : ℕ) : k ≤ (stage k).2.length := by
    induction k with
    | zero => omega
    | succ k ih =>
      have h := (hprefix k).length_le
      simp only [List.length_append, List.length_cons] at h
      omega
  let w : ℕ → Bool := fun j => (stage (j + 1)).2[j]'(by have := hlength (j + 1); omega)
  have hagree (k : ℕ) : HasPrefix w (stage k).2 := by
    intro i
    let K := max k (i.val + 1)
    have h₀ := (hnest (a := i.val + 1) (b := K) (Nat.le_max_right _ _)).getElem
      (i := i.val) (by have := hlength (i.val + 1); omega)
    have h₁ := (hnest (a := k) (b := K) (Nat.le_max_left _ _)).getElem i.isLt
    exact h₀.trans h₁.symm
  have huniv : ContainsAllStrings w := by
    intro s
    obtain ⟨k, hk⟩ := enumeratedString_surjective s
    refine ⟨(stage k).2.length + 1, fun i => ?_⟩
    have hlen : (stage k).2.length + 1 + i.val < (stage (k + 1)).2.length := by
      have h := (hprefix k).length_le
      simp only [List.length_append, List.length_cons, hk] at h
      omega
    have ha := hagree (k + 1) ⟨_, hlen⟩
    have hb := (hprefix k).getElem
      (i := (stage k).2.length + 1 + i.val) (by simp [hk]; omega)
    change w ((stage k).2.length + 1 + i.val) = _ at ha
    rw [ha, ← hb]
    rw [List.getElem_append_right (by omega)]
    have hidx : (stage k).2.length + 1 + i.val - (stage k).2.length = i.val + 1 := by omega
    simp only [hidx, List.getElem_cons_succ, hk]
  refine ⟨w, huniv, not_eventuallyPeriodic_of_containsAllStrings huniv,
    fun k => (stage (k + 1)).1, ?_, fun k => ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    rw [hstage (k + 1)]
    exact hlt _ _
  · refine ⟨(stage (k + 1)).2, ?_, hagree (k + 1)⟩
    rw [hstage]
    exact hgood _ _

end

end DleenMath.LatticeSkewness
