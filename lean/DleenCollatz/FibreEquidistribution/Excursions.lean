import DleenCollatz.FibreEquidistribution.Constants
import DleenCollatz.FibreEquidistribution.Words

/-!
# Paper 24: scheduled actual excursions and symbolic early crossings

Excursion statements below exhibit a finite shortcut iterate. Consequently they
also lower-bound the orbit maximum whenever that maximum is defined on the basin.
Density and endpoint-cylinder counts are separate from the deterministic bound.
-/

namespace Collatz.FibreEquidistribution

noncomputable section
open Real FirstReturn

theorem Δ_pos : 0 < Δ := by
  unfold Δ rStar
  exact mul_pos (div_pos bStar_pos (by linarith [bStar_pos])) (sub_pos.mpr L₃_gt_one)

theorem geometric_threshold {X : ℝ} (hX : 0 < X) :
    (3/2 : ℝ) ^ (rStar * (log X / log 2)) = X ^ Δ := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 3/2), rpow_def_of_pos hX]
  congr 1
  rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  apply (mul_right_cancel₀ (ne_of_gt (log_pos (by norm_num : (1:ℝ) < 2))))
  have he := endpoint_excursion_identity
  have hlog : log X / log 2 * log 2 = log X := div_mul_cancel₀ _
    (ne_of_gt (log_pos (by norm_num : (1:ℝ) < 2)))
  linear_combination rStar * (log 3 - log 2) * hlog + log X * he

/-- Scheduled excess, conditional only on the displayed cylinder and depth.
This includes the exact endpoint exponent, rather than a rounded surrogate. -/
theorem scheduled_excursion {n u s : ℕ} {X : ℝ} (hn : 0 < n) (hX : 0 < X)
    (hupper : (n : ℝ) ≤ 2*X) (hcyl : 2 ^ u ∣ n+1)
    (hdepth : rStar * (log (2*X) / log 2) + s ≤ (u : ℝ)) :
    (n : ℝ) ^ (1+Δ) * (3/2 : ℝ)^s ≤ (shortcutStep^[u] n : ℝ) := by
  obtain ⟨t,ht⟩ := hcyl
  have htpos : 0 < t := by
    have : 0 < 2 ^ u * t := by omega
    by_contra h
    have htzero : t = 0 := by omega
    simp_all
  have hnform : n = 2 ^ u * t - 1 := by omega
  have hg := all_odd_growth u t htpos
  rw [← hnform] at hg
  have hpow : (3/2 : ℝ) ^ (rStar * (log (2*X) / log 2) + s) ≤ (3/2 : ℝ) ^ (u : ℝ) :=
    rpow_le_rpow_of_exponent_le (by norm_num) hdepth
  rw [rpow_add (by norm_num), geometric_threshold (by positivity : 0 < 2*X),
    rpow_natCast, rpow_natCast] at hpow
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmono := rpow_le_rpow hnR.le hupper Δ_pos.le
  have h₁ := mul_le_mul_of_nonneg_right hmono (pow_nonneg (by norm_num : (0:ℝ) ≤ 3/2) s)
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans hpow) hnR.le
  rw [rpow_add hnR, rpow_one]
  nlinarith only [h₂,hg]

/-- A root-node visit and the same finite excursion transfer together. -/
theorem scheduled_excursion_and_visit {n u s v k : ℕ} {X : ℝ}
    (hn : 0 < n) (hX : 0 < X) (hupper : (n:ℝ) ≤ 2*X)
    (hcyl : 2^u ∣ n+1) (hdepth : rStar*(log (2*X)/log 2)+s ≤ (u:ℝ))
    (hheight : v*2^k < n) (hvisit : Visits v (shortcutStep^[k] n)) :
    Visits v n ∧ (n:ℝ)^(1+Δ)*(3/2:ℝ)^s ≤ (shortcutStep^[u] n:ℝ) :=
  ⟨(visits_iff_landing_of_height hheight).mpr hvisit,
    scheduled_excursion hn hX hupper hcyl hdepth⟩

/-- The exact nonnegative affine correction to the symbolic growth. -/
theorem affine_growth_lower (n k : ℕ) :
    (n:ℝ) * ((3:ℝ)^J (parityWord n k) / (2:ℝ)^k) ≤ (shortcutStep^[k] n:ℝ) := by
  have h := actual_affine n k
  have hr : (2:ℝ)^k * (shortcutStep^[k] n:ℝ) =
      (3:ℝ)^J (parityWord n k) * n + C (parityWord n k) := by exact_mod_cast h
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
  have hc : (0:ℝ) ≤ C (parityWord n k) := Nat.cast_nonneg _
  nlinarith only [hr,hc]

/-- The finite-horizon fair-bit probability of ever crossing a multiplicative
threshold. The factors 1/2 and 3/2 have mean one. -/
def crossingMass : ℕ → ℝ → ℝ → ℝ
  | 0, z, c => if z ≤ c then 1 else 0
  | k+1, z, c => if z ≤ c then 1 else
      (crossingMass k z (c/2) + crossingMass k z (3*c/2))/2

/-- Ville's maximal inequality for this precise Collatz symbolic walk. -/
theorem crossingMass_le (k : ℕ) {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    crossingMass k z c ≤ c/z := by
  induction k generalizing c with
  | zero =>
    unfold crossingMass
    split_ifs with h
    · exact (le_div_iff₀ hz).mpr (by linarith)
    · exact div_nonneg hc hz.le
  | succ k ih =>
    rw [crossingMass]
    split_ifs with h
    · exact (le_div_iff₀ hz).mpr (by linarith)
    · have h₁ := ih (c := c/2) (by positivity)
      have h₂ := ih (c := 3*c/2) (by positivity)
      calc
        _ ≤ (c/2/z + (3*c/2)/z)/2 := by linarith only [h₁,h₂]
        _ = c/z := by ring

theorem crossingMass_nonneg (k : ℕ) (z c : ℝ) : 0 ≤ crossingMass k z c := by
  induction k generalizing c with
  | zero => simp only [crossingMass]; split_ifs <;> norm_num
  | succ k ih =>
    rw [crossingMass]
    split_ifs
    · norm_num
    · exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

/-- At a symbolic power crossing the fair mass is at most X^{-delta}. -/
theorem early_symbolic_upper (u : ℕ) {X δ : ℝ} (hX : 0 < X) :
    crossingMass u (X^δ) 1 ≤ X^(-δ) := by
  have h := crossingMass_le u (rpow_pos_of_pos hX δ) (by norm_num : (0:ℝ) ≤ 1)
  simpa [rpow_neg hX.le, one_div] using h

/-- Propagating a uniform cylinder count over disjoint successful words is
an exact finite argument; no independence of basin membership is assumed. -/
theorem forced_cylinder_count_lower {α : Type*} (words : Finset α) (count : α → ℝ)
    {h ε scale : ℝ} (hcount : ∀ w ∈ words, (h-ε)*scale ≤ count w) :
    (words.card : ℝ) * (h-ε)*scale ≤ ∑ w ∈ words, count w := by
  calc
    _ = ∑ _w ∈ words, (h-ε)*scale := by simp; ring
    _ ≤ _ := Finset.sum_le_sum hcount

/-- The positive shortcut cycle at 1 consists of 1 and 2. -/
theorem orbit_one_or_two (k : ℕ) : shortcutStep^[k] 1 = 1 ∨ shortcutStep^[k] 1 = 2 := by
  have h1 : shortcutStep 1 = 2 := by norm_num [shortcutStep, even_iff_two_dvd]
  have h2 : shortcutStep 2 = 1 := by norm_num [shortcutStep, even_iff_two_dvd]
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · exact Or.inr (by rwa [h])
    · exact Or.inl (by rwa [h])

/-- Convergence to 1 implies boundedness of the whole actual orbit. -/
theorem basin_orbit_bdd {n : ℕ} (hn : Visits 1 n) :
    BddAbove (Set.range fun k : ℕ => shortcutStep^[k] n) := by
  obtain ⟨l,hl⟩ := hn
  let K := (Finset.range (l+1)).sup (fun k => shortcutStep^[k] n)
  refine ⟨K+2, ?_⟩
  rintro _ ⟨k,rfl⟩
  change shortcutStep^[k] n ≤ K+2
  by_cases hk : k ≤ l
  · have hb : shortcutStep^[k] n ≤ K := Finset.le_sup (f := fun k => shortcutStep^[k] n)
      (Finset.mem_range.mpr (by omega))
    omega
  · have he : shortcutStep^[k] n = shortcutStep^[k-l] 1 := by
      rw [← hl, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : l ≤ k)]
    rw [he]
    rcases orbit_one_or_two (k-l) with h | h <;> omega

/-- The actual maximum in the basin. Outside the basin no maximum claim is made. -/
def maximum (n : ℕ) : ℕ := sSup (Set.range fun k : ℕ => shortcutStep^[k] n)

theorem iterate_le_maximum {n : ℕ} (hn : Visits 1 n) (k : ℕ) :
    shortcutStep^[k] n ≤ maximum n := le_csSup (basin_orbit_bdd hn) ⟨k,rfl⟩

/-- The paper's M(n) inequality, on actual basin starts. -/
theorem scheduled_basin_maximum {n u s : ℕ} {X : ℝ}
    (hn : n ∈ basin) (hX : 0 < X) (hupper : (n:ℝ) ≤ 2*X)
    (hcyl : 2^u ∣ n+1) (hdepth : rStar*(log (2*X)/log 2)+s ≤ (u:ℝ)) :
    (n:ℝ)^(1+Δ)*(3/2:ℝ)^s ≤ (maximum n : ℝ) :=
  (scheduled_excursion hn.1 hX hupper hcyl hdepth).trans (Nat.cast_le.mpr (iterate_le_maximum hn.2 u))

end
end Collatz.FibreEquidistribution
