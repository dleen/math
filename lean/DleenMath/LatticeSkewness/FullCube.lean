import DleenMath.LatticeSkewness.CyclicMatching

/-!
# Proposition 1.3, including existence

The de Bruijn transition relation has a cyclic permutation matching. Reading
the first bit along that cycle gives every binary window exactly once.
-/

namespace DleenMath.LatticeSkewness

open Equiv Equiv.Perm

noncomputable section

/-- Consecutive windows agree in their overlapping coordinates. -/
def windowTransition {m : ℕ} (a b : Fin m → Bool) : Prop :=
  ∀ i j : Fin m, i.val + 1 = j.val → b i = a j

private def interpolateWindow {m : ℕ} (a b : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    Fin m → Bool :=
  fun i => if h : i.val + k < m then a ⟨i.val + k, h⟩
    else b ⟨i.val + k - m, by omega⟩

private theorem interpolateWindow_zero {m : ℕ} (a b : Fin m → Bool) :
    interpolateWindow a b 0 (Nat.zero_le _) = a := by
  funext i
  simp [interpolateWindow, i.isLt]

private theorem interpolateWindow_last {m : ℕ} (a b : Fin m → Bool) :
    interpolateWindow a b m le_rfl = b := by
  funext i
  have h : ¬i.val + m < m := by omega
  simp [interpolateWindow, h]

private theorem interpolateWindow_step {m : ℕ} (a b : Fin m → Bool)
    (k : ℕ) (hk : k < m) :
    windowTransition (interpolateWindow a b k hk.le)
      (interpolateWindow a b (k + 1) hk) := by
  intro i j hij
  have hidx : i.val + (k + 1) = j.val + k := by omega
  simp only [interpolateWindow, hidx]

/-- Appending the letters of a target window gives a path to it. -/
theorem windowTransition_reachable {m : ℕ} (a b : Fin m → Bool) :
    Relation.ReflTransGen windowTransition a b := by
  have hpath (k : ℕ) (hk : k ≤ m) :
      Relation.ReflTransGen windowTransition a (interpolateWindow a b k hk) := by
    induction k with
    | zero => rw [interpolateWindow_zero]
    | succ k ih =>
      exact (ih (by omega)).tail (interpolateWindow_step a b k (by omega))
  simpa only [interpolateWindow_last] using hpath m le_rfl

/-- A single permutation cycle can follow all window overlaps. -/
theorem exists_cyclic_window_permutation (n : ℕ) :
    ∃ f : Perm (Fin (n + 1) → Bool),
      (∀ a, windowTransition a (f a)) ∧ ∀ a b, f.SameCycle a b := by
  classical
  apply exists_cyclic_matching
  · intro a b c d hac hbc hbd i j hij
    exact (hbd i j hij).trans ((hbc i j hij).symm.trans (hac i j hij))
  · exact windowTransition_reachable
  · let f : Perm (Fin (n + 1) → Bool) :=
      (Equiv.piCongrLeft' (fun _ : Fin (n + 1) => Bool) (finRotate (n + 1))).symm
    refine ⟨f, fun a i j hij => ?_⟩
    simp only [f, Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply]
    change a (finRotate (n + 1) i) = a j
    congr 1
    apply Fin.ext
    have h := congrArg Fin.val (finRotate_of_lt (n := n) (k := i.val) (by omega))
    change (finRotate (n + 1) i).val = i.val + 1 at h
    exact h.trans hij

private theorem firstBit_pow_eq_coordinate {n : ℕ}
    (f : Perm (Fin (n + 1) → Bool)) (hf : ∀ a, windowTransition a (f a))
    (k : ℕ) (hk : k < n + 1) (a : Fin (n + 1) → Bool) :
    ((f ^ k) a) 0 = a ⟨k, hk⟩ := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, ih (by omega)]
    exact hf a ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl

/-- Full-cube words exist at every width. No existence hypothesis is required. -/
theorem fullCube_word_exists (m : ℕ) : ∃ w : ℕ → Bool, DistinctWindows w m (2 ^ m) := by
  classical
  cases m with
  | zero =>
    refine ⟨fun _ => false, ?_⟩
    intro a b _
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    norm_num at ha hb
    omega
  | succ n =>
    obtain ⟨f, hf, hcycle⟩ := exists_cyclic_window_permutation n
    let a₀ : Fin (n + 1) → Bool := fun _ => false
    let w : ℕ → Bool := fun u => ((f ^ u) a₀) 0
    have hread (u : ℕ) (i : Fin (n + 1)) : w (u + i.val) = ((f ^ u) a₀) i := by
      change ((f ^ (u + i.val)) a₀) 0 = _
      rw [Nat.add_comm u i.val, pow_add, Perm.mul_apply]
      exact firstBit_pow_eq_coordinate f hf i.val i.isLt _
    have hcyclic : f.IsCycleOn (Finset.univ : Finset (Fin (n + 1) → Bool)) := by
      rw [Finset.coe_univ]
      refine ⟨?_, fun _ _ _ _ => hcycle _ _⟩
      exact ⟨fun _ _ => Set.mem_univ _, fun _ _ _ _ h => f.injective h,
        fun b _ => ⟨f.symm b, Set.mem_univ _, f.apply_symm_apply b⟩⟩
    refine ⟨w, fun u v huv => ?_⟩
    have heq : (f ^ u.val) a₀ = (f ^ v.val) a₀ := by
      funext i
      have hmem := congrArg (fun s : Finset (Fin (n + 1)) => i ∈ s) huv
      change (i ∈ window w (n + 1) u.val) = (i ∈ window w (n + 1) v.val) at hmem
      simp only [window, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hbits : w (u.val + i.val) = w (v.val + i.val) := by
        cases h₁ : w (u.val + i.val) <;> cases h₂ : w (v.val + i.val) <;> simp_all
      rwa [hread, hread] at hbits
    apply Fin.ext
    exact hcyclic.injOn_pow_apply (Finset.mem_univ a₀)
      (by simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Set.mem_Iio] using u.isLt)
      (by simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Set.mem_Iio] using v.isLt) heq

/-- Proposition 1.3: existence, the full-cube bound, and the sharp counting limit. -/
theorem full_cube (m : ℕ) :
    (∃ w : ℕ → Bool, DistinctWindows w m (2 ^ m)) ∧
    ENNReal.ofReal ((1 : ℝ) / 2) ≤ distinctExtremalDistance m (2 ^ m) ∧
    ∀ (N : ℕ) (w : ℕ → Bool), DistinctWindows w m N → N ≤ 2 ^ m :=
  ⟨fullCube_word_exists m, fullCube_distinctExtremalDistance_ge_half m,
    fun _ _ h => distinctWindows_card_le h⟩

end

end DleenMath.LatticeSkewness
