import Langlands.EisensteinThetaCoefficients
import Langlands.EisensteinIntegralBasis
import Mathlib.FieldTheory.Finite.Basic

/-! The inert good-prime Hecke relation from the actual norm lattice. -/
noncomputable section
namespace Langlands.EisensteinHecke
open EisensteinThetaSeries EisensteinThetaCoefficients EisensteinIntegralBasis

theorem inert_no_cube_root {p : ℕ} [Fact p.Prime] (h : p%3=2)
    (x : ZMod p) (hx : x^3=1) : x=1 := by
  have hn : x≠0 := by intro e; rw [e] at hx; norm_num at hx
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he : 3*(2*(p/3)+1)=2*(p-1)+1 := by omega
  calc x = x^(2*(p-1)+1) := by
         rw [pow_succ,mul_comm 2, pow_mul,ZMod.pow_card_sub_one_eq_one hn, one_pow, one_mul]
       _ = (x^3)^(2*(p/3)+1) := by rw [←pow_mul,he]
       _ = 1 := by rw [hx,one_pow]

theorem inert_norm_zero {p : ℕ} [Fact p.Prime] (h : p%3=2) {a b : ZMod p}
    (he : a^2-a*b+b^2=0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · subst b
    simp only [mul_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      add_zero,pow_eq_zero_iff] at he
    exact ⟨he,rfl⟩
  · exfalso
    have ht : (-a/b)^2+(-a/b)+1=0 := by
      field_simp [hb]; linear_combination he
    have hc : (-a/b)^3=1 := by linear_combination ((-a/b)-1)*ht
    have h1 := inert_no_cube_root h _ hc
    rw [h1] at ht
    have h3 : (3:ZMod p)=0 := by linear_combination ht
    have dvd := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have hp : p.Prime := Fact.out
    rcases (Nat.dvd_prime Nat.prime_three).mp dvd with hp1|hp3
    · exact hp.ne_one hp1
    · omega

def scalePoint (p : ℕ) (z : ℤ×ℤ) : ℤ×ℤ := ((p:ℤ)*z.1,(p:ℤ)*z.2)

theorem scale_injective {p : ℕ} (h : p≠0) : Function.Injective (scalePoint p) := by
  have hp : (p:ℤ)≠0 := by exact_mod_cast h
  intro a b he
  exact Prod.ext (mul_left_cancel₀ hp (congrArg Prod.fst he)) (mul_left_cancel₀ hp (congrArg Prod.snd he))

theorem norm_scale (p : ℕ) (z : ℤ×ℤ) : binaryNorm (scalePoint p z) = (p:ℤ)^2 * binaryNorm z := by
  simp [scalePoint,binaryNorm]; ring

theorem inert_division {p n : ℕ} [Fact p.Prime] (hp : p%3=2) {z : ℤ×ℤ} (hz : z ∈ shell (p*n)) :
    ∃ v : ℤ×ℤ, z=scalePoint p v ∧ p*normIndex v=n := by
  have H : binaryNorm z = (p:ℤ)*n := by
    rw [←normIndex_cast,mem_shell.mp hz,Nat.cast_mul]
  have he : (z.1:ZMod p)^2 - z.1 * (z.2:ZMod p) + (z.2:ZMod p)^2=0 := by
    simpa [binaryNorm] using congrArg (Int.cast : ℤ → ZMod p) H
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (inert_norm_zero hp he).1
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (inert_norm_zero hp he).2
  have hzv : z=scalePoint p (a,b) := Prod.ext ha hb
  refine ⟨(a,b),hzv,?_⟩
  rw [hzv,norm_scale,←normIndex_cast] at H
  have hn : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p:ℤ)*(p*normIndex (a,b))=p*n := by linear_combination H
  exact_mod_cast mul_left_cancel₀ hn e

theorem inert_shell {p n : ℕ} [Fact p.Prime] (hp : p%3=2) :
    shell (p*n) = if p ∣ n then (shell (n/p)).image (scalePoint p) else ∅ := by
  classical
  ext z
  split_ifs with hd
  · constructor
    · intro hz
      obtain ⟨v,rfl,hv⟩ := inert_division hp hz
      have H := (Fact.out : p.Prime).pos
      exact Finset.mem_image.mpr ⟨v,mem_shell.mpr (by rw [←hv,mul_comm,Nat.mul_div_cancel _ H]),rfl⟩
    · intro hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      apply mem_shell.mpr
      apply Int.ofNat_inj.mp
      rw [normIndex_cast,norm_scale, ←normIndex_cast,mem_shell.mp hv]
      have he := Nat.mul_div_cancel' hd
      rw [Nat.cast_mul]; push_cast at *
      exact_mod_cast (by rw [pow_two,mul_assoc,he] : p^2 * (n/p)=p*n)
  · simp only [Finset.notMem_empty,iff_false]
    intro hz
    obtain ⟨v,_,hv⟩ := inert_division hp hz
    exact hd ⟨_,hv.symm⟩

theorem inert_shell_sum {q : ℚ} {hq : q≠0} (D : CubicResidueDatum q hq)
    {p : ℕ} [Fact p.Prime] (hp : p%3=2) (n : ℕ) :
    shellSum D.liftedWeight (p*n) =
      if p ∣ n then D.liftedWeight (p,0) * shellSum D.liftedWeight (n/p) else 0 := by
  classical
  unfold shellSum
  rw [inert_shell hp]
  split_ifs
  · rw [Finset.sum_image (fun _ _ _ _ h => scale_injective (Fact.out : p.Prime).ne_zero h),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have h : scalePoint p z = coordinateMul (p,0) z := by
      simp [scalePoint,coordinateMul]
    rw [h]
    exact D.weight_mul _ _
  · simp

end Langlands.EisensteinHecke
