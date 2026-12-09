import Mathlib
import DleenCollatz.FlatCycles.PrefixCount

/-!
# Paper 20: counting `G`-separated defect blocks

Source: `artifacts/cycle-pe-1012/working-argument.md` §4.4 (unit cycle-pe-1012,
unreviewed), the count `f_G(m)` of binary strings of length `m` whose ones are
pairwise at least `G` apart, its recurrence, and the bound
`f_G(m) ≤ c_G λ_G^m` with `λ_G^G = λ_G^{G-1} + 1`.

* `fG G m` : `fG G 0 = 1`, `fG G (m + 1) = fG G m + fG G (m - (G - 1))`.  For
  `G ≥ 1` this is the source's `f_G` (`fG G m = m + 1` for `m ≤ G`,
  `fG_of_le`, and `f_G(m) = f_G(m - 1) + f_G(m - G)` above); for `G ≤ 1` it is
  `2^m`, the count with no constraint.
* `card_dblock_le` : if `d s ≤ 1` and any two defects `d i = d j = 1`, `i < j`,
  satisfy `G ≤ j - i`, then for every finite index set `T` the length-`m`
  defect blocks at `s ∈ T` number at most `fG G m`.  No periodicity is needed:
  separation is stated for all pairs of indices, including periodic
  translates when `d` is `R`-periodic. Transfer from distinct-defect spacing
  within one period uses a threshold `G₀ ≤ R`; singleton defects at `R < G`
  must not be assumed separated from their own translate.
* `fG_mul_pow_le` : **the exponential bound**, in natural numbers with a
  rational growth rate `λ = a / b`: if `b a^(G-1) + b^G ≤ a^G`
  (`λ^G ≥ λ^{G-1} + 1`) and `(m + 1) b^m ≤ C a^m` for `m ≤ G`, then
  `fG G m · b^m ≤ C a^m` for every `m`.

All declarations are proved by the standard kernel.
-/

namespace Collatz.FlatCycles.Spacing

open Collatz.FlatCycles.PrefixCount

open Finset

/-- The number of binary strings of length `m` whose ones are pairwise at
least `G` apart (for `G ≥ 1`), by the last-letter recurrence. -/
def fG (G : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => fG G m + fG G (m - (G - 1))
termination_by m => m
decreasing_by all_goals omega

theorem fG_zero (G : ℕ) : fG G 0 = 1 := by
  rw [fG]

theorem fG_succ (G m : ℕ) : fG G (m + 1) = fG G m + fG G (m - (G - 1)) := by
  rw [fG]

/-- `fG G m = m + 1` for `m ≤ G`: at most one defect fits. -/
theorem fG_of_le {G : ℕ} : ∀ {m : ℕ}, m ≤ G → fG G m = m + 1
  | 0, _ => fG_zero G
  | m + 1, h => by
      rw [fG_succ, fG_of_le (m := m) (by omega), show m - (G - 1) = 0 by omega, fG_zero]

/-- **The separated-block count.**  Defect blocks of length `m` with defects
pairwise at least `G` apart number at most `fG G m`. -/
theorem card_dblock_le {G : ℕ} {d : ℕ → ℕ} (hd : ∀ s, d s ≤ 1)
    (hsep : ∀ i j, i < j → d i = 1 → d j = 1 → G ≤ j - i) :
    ∀ (m : ℕ) (T : Finset ℕ), (T.image fun s => dblock d s m).card ≤ fG G m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T
    rcases m with _ | m
    · rw [fG_zero]
      calc (T.image fun s => dblock d s 0).card ≤ ({[]} : Finset (List ℕ)).card := by
            apply card_le_card
            intro u hu
            rw [mem_image] at hu
            obtain ⟨s, _, rfl⟩ := hu
            simp [dblock]
        _ = 1 := card_singleton _
    · have hzero : ∀ s ∈ T.filter (fun s => ¬ d (s + m) = 0), ∀ i,
          m - (G - 1) ≤ i → i < m → d (s + i) = 0 := by
        intro s hs i hi1 hi2
        have hs0 := (mem_filter.mp hs).2
        have hs1 : d (s + m) = 1 := by
          have := hd (s + m)
          omega
        by_contra hne
        have hi : d (s + i) = 1 := by
          have := hd (s + i)
          omega
        have := hsep (s + i) (s + m) (by omega) hi hs1
        omega
      have hT : T = T.filter (fun s => d (s + m) = 0) ∪ T.filter (fun s => ¬ d (s + m) = 0) := by
        ext s
        simp only [mem_union, mem_filter]
        tauto
      calc (T.image fun s => dblock d s (m + 1)).card
          ≤ ((T.filter fun s => d (s + m) = 0).image fun s => dblock d s (m + 1)).card
            + ((T.filter fun s => ¬ d (s + m) = 0).image fun s => dblock d s (m + 1)).card := by
            conv_lhs => rw [hT, image_union]
            exact card_union_le _ _
        _ ≤ ((T.filter fun s => d (s + m) = 0).image fun s => dblock d s m).card
            + ((T.filter fun s => ¬ d (s + m) = 0).image
                fun s => dblock d s (m - (G - 1))).card := by
            apply add_le_add
            · apply card_image_le_of_determined
              intro a ha b hb hab
              rw [dblock_eq_iff] at hab ⊢
              intro j hj
              by_cases hjm : j < m
              · exact hab j hjm
              · obtain rfl : j = m := by omega
                rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
            · apply card_image_le_of_determined
              intro a ha b hb hab
              rw [dblock_eq_iff] at hab ⊢
              intro j hj
              by_cases h1 : j < m - (G - 1)
              · exact hab j h1
              · by_cases h2 : j < m
                · rw [hzero a ha j (by omega) h2, hzero b hb j (by omega) h2]
                · obtain rfl : j = m := by omega
                  have := (mem_filter.mp ha).2
                  have := (mem_filter.mp hb).2
                  have := hd (a + j)
                  have := hd (b + j)
                  omega
        _ ≤ fG G m + fG G (m - (G - 1)) :=
            add_le_add (ih m (by omega) _) (ih _ (by omega) _)
        _ = fG G (m + 1) := (fG_succ G m).symm

/-- **The exponential bound** `f_G(m) ≤ C λ^m` with `λ = a / b`, in natural
numbers: `fG G m · b^m ≤ C · a^m`, from `λ^G ≥ λ^{G-1} + 1` and the base range
`m ≤ G`. -/
theorem fG_mul_pow_le {G a b C : ℕ} (hG : 1 ≤ G)
    (hlam : b * a ^ (G - 1) + b ^ G ≤ a ^ G)
    (hbase : ∀ m ≤ G, (m + 1) * b ^ m ≤ C * a ^ m) :
    ∀ m, fG G m * b ^ m ≤ C * a ^ m := by
  obtain ⟨g, rfl⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlam
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ g + 1
    · rw [fG_of_le hm]
      exact hbase m hm
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + g + 1 := ⟨m - g - 1, by omega⟩
      have h1 := ih (k + g) (by omega)
      have h2 := ih k (by omega)
      rw [fG_succ, show k + g - (g + 1 - 1) = k by omega]
      calc (fG (g + 1) (k + g) + fG (g + 1) k) * b ^ (k + g + 1)
          = fG (g + 1) (k + g) * b ^ (k + g) * b + fG (g + 1) k * b ^ k * b ^ (g + 1) := by
            ring
        _ ≤ C * a ^ (k + g) * b + C * a ^ k * b ^ (g + 1) :=
            add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
        _ = C * a ^ k * (b * a ^ g + b ^ (g + 1)) := by ring
        _ ≤ C * a ^ k * a ^ (g + 1) := Nat.mul_le_mul_left _ hlam
        _ = C * a ^ (k + g + 1) := by ring

end Collatz.FlatCycles.Spacing

namespace Collatz.FlatCycles.Spacing

/-- One step of the table: prepend `fG (m+1) = fG m + fG (m - (G - 1))`. -/
def fGstep (G m : ℕ) (l : List ℕ) : List ℕ :=
  (l.headD 0 + l.getD (min (G - 1) m) 0) :: l

/-- The table `[fG G m, fG G (m-1), …, fG G 0]`, by structural recursion. -/
def fGv (G : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => fGstep G m (fGv G m)

/-- A kernel-computable `fG`. -/
def fGc (G m : ℕ) : ℕ := (fGv G m).headD 0

theorem headD_eq_getD_zero (l : List ℕ) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

theorem fGv_spec (G : ℕ) :
    ∀ m, (fGv G m).length = m + 1 ∧ ∀ i ≤ m, (fGv G m).getD i 0 = fG G (m - i) := by
  intro m
  induction m with
  | zero =>
      refine ⟨rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      show [1].getD 0 0 = fG G 0
      simp [fG_zero]
  | succ m ih =>
      obtain ⟨hlen, hget⟩ := ih
      refine ⟨?_, fun i hi => ?_⟩
      · show (fGstep G m (fGv G m)).length = m + 1 + 1
        simp [fGstep, hlen]
      · rcases i with _ | i
        · show (((fGv G m).headD 0 + (fGv G m).getD (min (G - 1) m) 0) :: fGv G m).getD 0 0
              = fG G (m + 1 - 0)
          rw [List.getD_cons_zero, headD_eq_getD_zero, hget 0 (Nat.zero_le _),
            hget (min (G - 1) m) (min_le_right _ _), Nat.sub_zero, Nat.sub_zero, fG_succ,
            show m - min (G - 1) m = m - (G - 1) by omega]
        · show (((fGv G m).headD 0 + (fGv G m).getD (min (G - 1) m) 0) :: fGv G m).getD (i + 1) 0
              = fG G (m + 1 - (i + 1))
          rw [List.getD_cons_succ, hget i (by omega), show m + 1 - (i + 1) = m - i by omega]

theorem fGc_eq (G m : ℕ) : fGc G m = fG G m := by
  unfold fGc
  rw [headD_eq_getD_zero, (fGv_spec G m).2 0 (Nat.zero_le _), Nat.sub_zero]

end Collatz.FlatCycles.Spacing

namespace Collatz.FlatCycles.Spacing

open Collatz.FlatCycles.PrefixCount

/-- A separated support becomes no more numerous when its window shrinks. -/
theorem fG_monotone (G : ℕ) : Monotone (fG G) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [fG_succ]
  omega

/-- Stronger separation decreases the recurrence count. -/
theorem fG_antitone_gap {G H : ℕ} (hGH : G ≤ H) (m : ℕ) : fG H m ≤ fG G m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [fG_zero]
    | succ m =>
      rw [fG_succ, fG_succ]
      exact Nat.add_le_add (ih m (by omega))
        ((ih (m-(H-1)) (by omega)).trans (fG_monotone G (by omega)))

set_option maxRecDepth 10000 in
/-- The seven base cases for the far-level induction in Section 5. -/
theorem seven_dilation_bases :
    ∀ t : Fin 14, 7 ≤ t.val → 3*fGc 7 (t.val-6) ≤ fGc 7 t.val := by decide +kernel

/-- The far-level six-position dilation propagates to every length. -/
theorem seven_dilation {t : ℕ} (ht : 7 ≤ t) : 3*fG 7 (t-6) ≤ fG 7 t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht13 : t < 14
    · simpa only [fGc_eq] using seven_dilation_bases ⟨t, ht13⟩ ht
    · have h1 := ih (t-1) (by omega) (by omega)
      have h2 := ih (t-7) (by omega) (by omega)
      have he : fG 7 t = fG 7 (t-1)+fG 7 (t-7) := by
        have hh := fG_succ 7 (t-1)
        simpa only [show t-1+1 = t by omega, show t-1-(7-1) = t-7 by omega] using hh
      have he2 : fG 7 (t-6) = fG 7 (t-7)+fG 7 (t-13) := by
        have hh := fG_succ 7 (t-7)
        simpa only [show t-7+1 = t-6 by omega, show t-7-(7-1) = t-13 by omega] using hh
      have hs : t-1-6 = t-7 := by omega
      have hs2 : t-7-6 = t-13 := by omega
      rw [hs] at h1
      rw [hs2] at h2
      omega

/-- One more candidate position increases the far-level count by at most `4/3`. -/
theorem seven_growth {t : ℕ} (ht : 7 ≤ t) : 3*fG 7 (t+1) ≤ 4*fG 7 t := by
  rw [fG_succ]
  have hh := seven_dilation ht
  norm_num only at *
  omega

/-- Section 5: the rational characteristic-root bound, at every length. -/
theorem four_majorant (t : ℕ) : fG 4 t*500^t ≤ 2*691^t := by
  apply fG_mul_pow_le (by decide : 1 ≤ 4)
    (by decide : 500*691^(4-1)+500^4 ≤ 691^4)
    (fun m hm => ?_) t
  interval_cases m <;> decide

/-- Lemma `lem:spacing`, the uncompressed separated-support bound for actual positions. -/
theorem separated_prefix_count {K R M n c₀ G : ℕ} {d p : ℕ → ℕ} {w : ℕ → Bool}
    (hR : 0 < R) (hd : ∀ s, d s ≤ 1)
    (hsep : ∀ i j, i < j → d i = 1 → d j = 1 → G ≤ j-i)
    (hp : ∀ s, p s+d s = s*K/R+c₀) (hmono : StrictMono p)
    (hw : ∀ t, w t = true ↔ ∃ s, p s = t) (hM : (n+1)*R ≤ M*K) (S : Finset ℕ) :
    (S.image fun s => fac w (p s) n).card ≤ M*fG G M :=
  (factor_count_sharp hR hd hp hmono hw hM S).trans
    (Nat.mul_le_mul_left M (card_dblock_le hd hsep M S))

/-- The unrestricted binary-support count. -/
theorem fG_one (t : ℕ) : fG 1 t = 2^t := by
  induction t with
  | zero => simp [fG_zero]
  | succ t ih =>
    rw [fG_succ, show t-(1-1) = t by omega, ih, pow_succ]
    omega

/-- Lemma `lem:phase`, the unrestricted `J 2^J` bound on distinct forward factors. -/
theorem unrestricted_prefix_count {K R M n c₀ : ℕ} {d p : ℕ → ℕ} {w : ℕ → Bool}
    (hR : 0 < R) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s, p s+d s = s*K/R+c₀) (hmono : StrictMono p)
    (hw : ∀ t, w t = true ↔ ∃ s, p s = t) (hM : (n+1)*R ≤ M*K) (S : Finset ℕ) :
    (S.image fun s => fac w (p s) n).card ≤ M*2^M := by
  simpa only [fG_one] using separated_prefix_count (G := 1) hR hd
    (fun i j hij _ _ => by omega) hp hmono hw hM S

/-- A unit defect with an undefected predecessor can only lower a double step. -/
theorem defect_requires_double_step {K R c₀ : ℕ} {d p : ℕ → ℕ}
    (hp : ∀ s, p s+d s = s*K/R+c₀) (hmono : StrictMono p)
    (s : ℕ) (hs : d s = 0) (hs1 : d (s+1) = 1) :
    s*K/R+2 ≤ (s+1)*K/R := by
  have h0 := hp s
  have h1 := hp (s+1)
  have hm := hmono (show s < s+1 by omega)
  omega

/-- Cyclic separation is imposed only on distinct residues, as in `thm:spacing`. -/
def CyclicSeparated {R : ℕ} [NeZero R] (G : ℕ) (d : ZMod R → ℕ) : Prop :=
  ∀ a b, a ≠ b → d a = 1 → d b = 1 → G ≤ (b-a).val

/-- Once `R≥G`, periodic translates of singleton defects also obey the line separation. -/
theorem cyclic_to_linear_separation {R G : ℕ} [NeZero R] (hRG : G ≤ R)
    {d : ZMod R → ℕ} (hsep : CyclicSeparated G d) {i j : ℕ}
    (hij : i < j) (hi : d i = 1) (hj : d j = 1) : G ≤ j-i := by
  by_cases he : (i : ZMod R) = (j : ZMod R)
  · have hz : ((j-i : ℕ) : ZMod R) = 0 := by
      rw [Nat.cast_sub hij.le, ← he, sub_self]
    have hmod : (j-i)%R = 0 := by
      have hh := congrArg ZMod.val hz
      simpa using hh
    have hRdiff : R ≤ j-i := by
      by_contra h
      have hh : j-i < R := by omega
      rw [Nat.mod_eq_of_lt hh] at hmod
      omega
    exact hRG.trans hRdiff
  · have hh := hsep (i : ZMod R) (j : ZMod R) he hi hj
    have heq : ((j : ZMod R)-(i : ZMod R)).val = (j-i)%R := by
      rw [← Nat.cast_sub hij.le]
      simp
    rw [heq] at hh
    exact hh.trans (Nat.mod_le _ _)

end Collatz.FlatCycles.Spacing
