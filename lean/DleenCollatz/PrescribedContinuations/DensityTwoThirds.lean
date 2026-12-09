import DleenCollatz.PrescribedContinuations.CanonicalEncoder
import Mathlib

/-! # An exact encoder budget through `0.32m`

The finite threshold below is deliberately conservative. No logarithmic
approximation or asymptotic hypothesis is used.
-/
namespace Collatz.PrescribedContinuations

open SeamAffineWord Finset

/-- Three eight-gap groups per rounded block of 38 continuation bits. -/
def densityEncoderBlocks (t : ℕ) : ℕ := 3 * ((t+38)/38)

theorem density_encoder_budget (t : ℕ) :
    (2 : ℕ)^(t+1) ≤ 3^(8*densityEncoderBlocks t) := by
  have h := Nat.mod_lt (t+38) (by decide : 0 < 38)
  have he := Nat.mod_add_div (t+38) 38
  have ht : t+1 ≤ 38*((t+38)/38) := by omega
  calc
    _ ≤ 2^(38*((t+38)/38)) := Nat.pow_le_pow_right (by decide) ht
    _ = (2^38)^((t+38)/38) := pow_mul _ _ _
    _ ≤ (3^24)^((t+38)/38) := Nat.pow_le_pow_left (by norm_num : (2 : ℕ)^38 ≤ 3^24) _
    _ = _ := by rw [← pow_mul]; congr 1; simp [densityEncoderBlocks]; omega

/-- Exact density `k = floor(2m/3)`, with linear slack in each suffix count. -/
theorem density_two_thirds_slack {m k t : ℕ} (hm : 10000 ≤ m)
    (hk : 3*k ≤ 2*m) (hk' : 2*m < 3*(k+1)) (ht : 25*t ≤ 8*m) :
    8*densityEncoderBlocks t + m/1000 ≤ k ∧
      13*densityEncoderBlocks t + m/1000 ≤ m-k := by
  unfold densityEncoderBlocks
  have hq := Nat.div_mul_le_self (t+38) 38
  have hr := Nat.mod_lt m (by decide : 0 < 1000)
  have he := Nat.mod_add_div m 1000
  constructor <;> omega

/-- This is the suffix supply; the occurrence theorem below uses every word
in this binomial slice separately. -/
theorem density_two_thirds_suffix_supply {m k t : ℕ} (hm : 10000 ≤ m)
    (hk : 3*k ≤ 2*m) (hk' : 2*m < 3*(k+1)) (ht : 25*t ≤ 8*m) :
    m/1000 ≤ k-8*densityEncoderBlocks t ∧
      m/1000 ≤ (m-21*densityEncoderBlocks t)-(k-8*densityEncoderBlocks t) := by
  obtain ⟨h₀,h₁⟩ := density_two_thirds_slack hm hk hk' ht
  constructor <;> omega

/-- Counting all choices of a fixed-weight suffix is exponentially large as
soon as both its ones and zeros have linear slack. -/
theorem two_pow_le_binomial {N K a : ℕ} (ha : a ≤ K) (hb : a ≤ N-K)
    (hK : K ≤ N) : 2^a ≤ N.choose K := by
  have hgen : ∀ a b : ℕ, 2^(min a b) ≤ (a+b).choose a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro b
      cases b with
      | zero => simp
      | succ b =>
        rw [show a+1+(b+1) = (a+(b+1))+1 by omega, Nat.choose_succ_succ]
        have h₀ := ih (b+1)
        have h₁ : 2^(min a b) ≤ (a+(b+1)).choose (a+1) := by
          calc
            _ ≤ (a+b).choose a := ih b
            _ = (a+b).choose b := by
              rw [← Nat.choose_symm (show a ≤ a+b by omega)]
              congr 1
              omega
            _ ≤ (a+(b+1)).choose b := Nat.choose_le_choose b (by omega)
            _ = (a+(b+1)).choose (a+1) := by
              rw [← Nat.choose_symm (show b ≤ a+(b+1) by omega)]
              congr 1
              omega
        have h₂ : 2^(min a b) ≤ (a+(b+1)).choose a :=
          (Nat.pow_le_pow_right (by decide) (by omega : min a b ≤ min a (b+1))).trans h₀
        rw [show min (a+1) (b+1) = min a b+1 by omega, pow_succ]
        change 2^(min a b)*2 ≤ _ + (a+(b+1)).choose (a+1)
        omega
  have h := hgen K (N-K)
  rw [Nat.add_sub_of_le hK] at h
  exact (Nat.pow_le_pow_right (by decide) (le_min ha hb)).trans h

theorem density_two_thirds_binomial_lower {m k t : ℕ} (hm : 10000 ≤ m)
    (hk : 3*k ≤ 2*m) (hk' : 2*m < 3*(k+1)) (ht : 25*t ≤ 8*m) :
    2^(m/1000) ≤ (m-21*densityEncoderBlocks t).choose (k-8*densityEncoderBlocks t) := by
  obtain ⟨h₀,h₁⟩ := density_two_thirds_suffix_supply hm hk hk' ht
  obtain ⟨h₂,h₃⟩ := density_two_thirds_slack hm hk hk' ht
  exact two_pow_le_binomial h₀ h₁ (by omega)

/-- All canonical starts in the exact slice that realize a fixed continuation. -/
noncomputable def continuationStarts (σ : ℤ) (m k : ℕ) (w : List Bool) : Finset ℤ := by
  classical
  exact (Ico 0 ((2 : ℤ)^m)).filter fun z =>
    ∃ u : List Bool, u.length = m ∧ oddCount u = k ∧ Follows σ (u++w) z

theorem oddCount_ofFn {n : ℕ} (v : Fin n → Bool) :
    oddCount (List.ofFn v) = ∑ i, if v i then 1 else 0 := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    have hi := ih (fun i => v i.succ)
    unfold oddCount at hi ⊢
    cases h : v 0 <;> simpa [FirstReturn.ones,h] using hi

theorem characteristic_word_weight {N : ℕ} (S : Finset (Fin N)) :
    oddCount (List.ofFn fun i : Fin N => decide (i ∈ S)) = S.card := by
  classical
  rw [oddCount_ofFn]
  simp

/-- Each fixed-weight suffix contributes a distinct canonical integer.
This supplies the binomial lower count, not just existence of one word. -/
theorem signed_encoded_continuation_count {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (B N R : ℕ) (w : List Bool)
    (hbudget : (2 : ℕ)^(w.length+1) ≤ 3^(8*B)) :
    N.choose R ≤ (continuationStarts σ (21*B+N) (8*B+R) w).card := by
  classical
  let P := (univ : Finset (Fin N)).powersetCard R
  have hex (S : {S // S ∈ P}) := signed_encoded_suffix_occurs hσ B
    (List.ofFn fun i : Fin N => decide (i ∈ S.val)) w hbudget
  choose u huL huK z hz₀ hz₁ hf using hex
  let f : {S // S ∈ P} → {z // z ∈ continuationStarts σ (21*B+N) (8*B+R) w} :=
    fun S => ⟨z S, by
      simp only [continuationStarts,mem_filter,mem_Ico]
      refine ⟨⟨hz₀ S,by simpa using hz₁ S⟩,u S ++
        (List.ofFn fun i : Fin N => decide (i ∈ S.val)),?_,?_,?_⟩
      · simp [huL]
      · rw [oddCount_append,huK,characteristic_word_weight]
        have hR := (mem_powersetCard.mp S.property).2
        exact congrArg (8*B+·) hR
      · simpa only [List.append_assoc] using hf S⟩
  have hinj : Function.Injective f := by
    intro S T he
    have hez : z S = z T := congrArg Subtype.val he
    have hS := (follows_append σ _ w (z S)).mp (hf S)
    have hT := (follows_append σ _ w (z T)).mp (hf T)
    have hlenS : (u S ++ List.ofFn (fun i : Fin N => decide (i ∈ S.val))).length = 21*B+N := by
      simp [huL]
    have hlenT : (u T ++ List.ofFn (fun i : Fin N => decide (i ∈ T.val))).length = 21*B+N := by
      simp [huL]
    have hwS := (follows_iff_word σ _ _).mp hS.1
    have hwT := (follows_iff_word σ _ _).mp hT.1
    rw [hlenS] at hwS
    rw [hlenT,← hez] at hwT
    have hew := hwS.symm.trans hwT
    have hd := congrArg (List.drop (21*B)) hew
    simp only [← huL S, List.drop_left] at hd
    rw [huL S] at hd
    have hdT : (u T ++ List.ofFn (fun i : Fin N => decide (i ∈ T.val))).drop (21*B) =
        List.ofFn (fun i : Fin N => decide (i ∈ T.val)) := by rw [← huL T,List.drop_left]
    rw [hdT] at hd
    have hfun := List.ofFn_injective hd
    apply Subtype.ext
    ext i
    have := congrFun hfun i
    simpa using this
  have hc := Fintype.card_le_of_injective f hinj
  simpa [P] using hc

/-- Explicit finite occurrence and exponential multiplicity at density `2/3`:
all horizons `m ≥ 10000`, every continuation of length at most `0.32m`. -/
theorem density_two_thirds_occurrence_count {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {m k : ℕ} (hm : 10000 ≤ m)
    (hk : 3*k ≤ 2*m) (hk' : 2*m < 3*(k+1)) (w : List Bool)
    (ht : 25*w.length ≤ 8*m) :
    2^(m/1000) ≤ (continuationStarts σ m k w).card := by
  let B := densityEncoderBlocks w.length
  obtain ⟨h₀,h₁⟩ := density_two_thirds_slack hm hk hk' ht
  have hc := signed_encoded_continuation_count hσ B (m-21*B) (k-8*B) w
    (density_encoder_budget w.length)
  have hL : 21*B+(m-21*B) = m := by dsimp [B]; omega
  have hK : 8*B+(k-8*B) = k := by dsimp [B]; omega
  rw [hL,hK] at hc
  exact (density_two_thirds_binomial_lower hm hk hk' ht).trans hc

/-- Uniform finite slack on a fixed neighborhood of density `2/3`.
Consequently this applies eventually to every sequence `k/m → 2/3`. -/
theorem density_two_thirds_band_slack {m k t : ℕ} (hm : 20000 ≤ m)
    (hk : 3*k ≤ 2*m+m/1000) (hk' : 2*m ≤ 3*k+m/1000) (ht : 25*t ≤ 8*m) :
    8*densityEncoderBlocks t + m/1000 ≤ k ∧
      13*densityEncoderBlocks t + m/1000 ≤ m-k := by
  unfold densityEncoderBlocks
  have hq := Nat.div_mul_le_self (t+38) 38
  have hr := Nat.mod_lt m (by decide : 0 < 1000)
  have he := Nat.mod_add_div m 1000
  constructor <;> omega

theorem density_two_thirds_band_occurrence_count {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {m k : ℕ} (hm : 20000 ≤ m) (hk : 3*k ≤ 2*m+m/1000)
    (hk' : 2*m ≤ 3*k+m/1000) (w : List Bool) (ht : 25*w.length ≤ 8*m) :
    2^(m/1000) ≤ (continuationStarts σ m k w).card := by
  let B := densityEncoderBlocks w.length
  obtain ⟨h₀,h₁⟩ := density_two_thirds_band_slack hm hk hk' ht
  have hL : 21*B+(m-21*B) = m := by dsimp [B]; omega
  have hK : 8*B+(k-8*B) = k := by dsimp [B]; omega
  have hc := signed_encoded_continuation_count hσ B (m-21*B) (k-8*B) w
    (density_encoder_budget w.length)
  rw [hL,hK] at hc
  apply le_trans ?_ hc
  exact two_pow_le_binomial (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)

end Collatz.PrescribedContinuations
