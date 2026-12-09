import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! Every one-dimensional character of the integral modular group is trivial
on the principal subgroup of level 12. The residue tables below encode the
exponent of T in the abelian quotient at 3 and 4. Only their two generator
translations are needed, and those finite identities are checked by the kernel.
-/
namespace Langlands.SLTwoCharacters
open Matrix Matrix.SpecialLinearGroup ModularGroup
set_option autoImplicit false
open scoped MatrixGroups

private def f3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ZMod 3 :=
  ![![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 2, 1]], ![![0, 0, 0], ![0, 1, 2], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 2, 0], ![0, 1, 0]], ![![0, 1, 0], ![0, 0, 0], ![2, 0, 0]], ![![0, 2, 0], ![1, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 1], ![0, 0, 2]], ![![0, 0, 2], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 1], ![2, 0, 0], ![0, 0, 0]]]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem f3_s : ∀ a b c d : ZMod 3, a*d-b*c=1 →
    f3 b (-a) d (-c) = f3 a b c d - 3 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem f3_t : ∀ a b c d : ZMod 3, a*d-b*c=1 →
    f3 a (a+b) c (c+d) = f3 a b c d + 1 := by decide

private def f4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ZMod 4 :=
  ![![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![3, 2, 1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![1, 2, 3, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 3, 0, 0], ![0, 2, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 3], ![2, 0, 0, 0]], ![![0, 2, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 3]], ![![0, 3, 0, 0], ![2, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, 0, 0], ![1, 0, 3, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![3, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 2]]], ![![![0, 0, 0, 2], ![0, 0, 0, 3], ![0, 0, 0, 0], ![0, 0, 0, 1]], ![![0, 0, 0, 1], ![0, 0, 2, 0], ![0, 3, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 2], ![0, 3, 0, 0]], ![![0, 0, 0, 3], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 2, 0]]]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem f4_s : ∀ a b c d : ZMod 4, a*d-b*c=1 →
    f4 b (-a) d (-c) = f4 a b c d - 3 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem f4_t : ∀ a b c d : ZMod 4, a*d-b*c=1 →
    f4 a (a+b) c (c+d) = f4 a b c d + 1 := by decide

private def label (M : SL(2,ℤ)) : ℕ :=
  4 * (f3 (M 0 0 : ZMod 3) (M 0 1 : ZMod 3) (M 1 0 : ZMod 3) (M 1 1 : ZMod 3)).val +
  9 * (f4 (M 0 0 : ZMod 4) (M 0 1 : ZMod 4) (M 1 0 : ZMod 4) (M 1 1 : ZMod 4)).val

private theorem det_mod (n : ℕ) (M : SL(2,ℤ)) :
    (M 0 0 : ZMod n) * M 1 1 - (M 0 1 : ZMod n)*M 1 0=1 := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using M.property
  simpa using congrArg (Int.cast : ℤ → ZMod n) h

private theorem label_mul_t (M : SL(2,ℤ)) :
    (label (M*T)) % 12 = (label M + 1) % 12 := by
  have cr : ∀ (a : ZMod 3) (b : ZMod 4),
      (4*(a+1).val +9*(b+1).val)%12=(4*a.val+9*b.val+1)%12 := by decide
  simp [label, Matrix.SpecialLinearGroup.coe_mul, coe_T, Matrix.mul_apply, Fin.sum_univ_two,
    f3_t _ _ _ _ (det_mod 3 M), f4_t _ _ _ _ (det_mod 4 M), cr]

private theorem label_mul_s (M : SL(2,ℤ)) :
    (label (M*S)) % 12 = (label M + 9) % 12 := by
  have cr : ∀ (a : ZMod 3) (b : ZMod 4),
      (4*(a-3).val +9*(b-3).val)%12=(4*a.val+9*b.val+9)%12 := by decide
  simp [label, Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two,
    f3_s _ _ _ _ (det_mod 3 M), f4_s _ _ _ _ (det_mod 4 M), cr]


private theorem label_of_gamma {M : SL(2,ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma 12) :
    label M = 0 := by
  have h := CongruenceSubgroup.Gamma_mem.mp hM
  have reduce (n : ℕ) (hd : n ∣ 12) :
      (M 0 0 : ZMod n) = 1 ∧ (M 0 1 : ZMod n)=0 ∧
      (M 1 0 : ZMod n) = 0 ∧ (M 1 1 : ZMod n)=1 := by
    let f := ZMod.castHom hd (ZMod n)
    exact ⟨by simpa using congrArg f h.1, by simpa using congrArg f h.2.1,
           by simpa using congrArg f h.2.2.1, by simpa using congrArg f h.2.2.2⟩
  obtain ⟨a,b,c,d⟩ := reduce 3 (by decide)
  obtain ⟨a',b',c',d'⟩ := reduce 4 (by decide)
  simp only [label,a,b,c,d,a',b',c',d']
  decide

/-- Every one-dimensional character is blind to Γ(12); this works in any
commutative target group, without finiteness or continuity assumptions on it. -/
theorem char_gamma12 {G : Type*} [CommGroup G] (χ : SL(2,ℤ) →* G)
    {γ : SL(2,ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 12) : χ γ = 1 := by
  classical
  have hs4 : χ S ^ 4 = 1 := by
    simpa only [map_pow, map_one] using congrArg χ (show S^4=1 by decide)
  have hr : χ S ^ 3 * χ T ^ 3 = χ S ^ 2 := by
    simpa only [map_pow, map_mul, mul_pow] using congrArg χ (show (S*T)^3=S^2 by decide)
  have hr' : χ S * χ T^3 = 1 := by
    apply mul_left_cancel (a := χ S^2)
    calc _ = χ S^3 * χ T^3 := by group
         _ = χ S^2 := hr
         _ = _ := by rw [mul_one]
  have ht12 : χ T^12=1 := by
    simpa only [mul_pow,hs4,one_mul,←pow_mul,one_pow] using congrArg (· ^ (4:ℕ)) hr'
  have hs9 : χ S = χ T^9 := by
    calc χ S = χ S * (χ T)^12 := by rw [ht12,mul_one]
         _ = (χ S*χ T^3)*χ T^9 := by group
         _ = _ := by rw [hr',one_mul]
  have red (a : ℕ) : χ T ^ a = χ T ^ (a%12) := by
    calc _ = χ T ^ (a%12+12*(a/12)) := by rw [Nat.mod_add_div]
         _ = _ := by rw [pow_add,pow_mul,ht12,one_pow,mul_one]
  let P : SL(2,ℤ) → Prop := fun g => ∀ x : SL(2,ℤ),
    χ T ^ label (x*g) = χ T ^ label x * χ g
  have mem : γ ∈ Subgroup.closure ({S,T} : Set SL(2,ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  have hg : P γ := by
    clear hγ
    induction mem using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      rcases hg with rfl|rfl
      · intro x
        rw [red (label (x*S)), label_mul_s, ←red, pow_add, hs9]
      · intro x
        rw [red (label (x*T)), label_mul_t, ←red, pow_add, pow_one]
    | one => intro x; simp
    | mul g h _ _ ig ih =>
      intro x
      rw [←mul_assoc x g h,ih,ig,map_mul,mul_assoc]
    | inv g _ ig =>
      intro x
      apply mul_right_cancel (b := χ g)
      have h := ig (x*g⁻¹)
      simpa only [mul_assoc, inv_mul_cancel, mul_one, map_inv] using h.symm
  have h := hg 1
  have hid : label 1 = 0 := by decide
  simpa only [one_mul,label_of_gamma hγ,hid,pow_zero,one_mul] using h.symm
end Langlands.SLTwoCharacters
