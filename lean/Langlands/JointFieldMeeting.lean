import Langlands.HistoryClassification
import Langlands.JointPeriodicHistories
import Langlands.JointRigidity
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Actual history fields meet exactly when positive shortcut orbits meet

The field-theoretic bridges below retain the literal embeddings into Laurent
series. No history classification is postulated.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.History

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- Two independent elements generate simple fields with trivial intersection. -/
theorem independent_pair_adjoin_inf_eq_bot
    {K L : Type*} [Field K] [Field L] [Algebra K L] (x y : L)
    (h : AlgebraicIndependent K ![x, y]) :
    IntermediateField.adjoin K {x} ⊓ IntermediateField.adjoin K {y} = ⊥ := by
  have hy : Transcendental (IntermediateField.adjoin K {x}) y := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have ht := h.transcendental_adjoin (s := ({0} : Set (Fin 2))) (i := 1) (by simp)
    have hset : ![x, y] '' ({0} : Set (Fin 2)) = {x} := by simp
    rw [hset] at ht
    exact ht
  apply le_antisymm ?_ bot_le
  intro z hz
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz.2
  by_cases hQ : Polynomial.aeval y Q = 0
  · apply IntermediateField.mem_bot.mpr
    exact ⟨0, by simpa [hQ] using hPQ.symm⟩
  let S := IntermediateField.adjoin K {x}
  let zs : S := ⟨z, hz.1⟩
  let T : Polynomial S := P.map (algebraMap K S) -
    Polynomial.C zs * Q.map (algebraMap K S)
  have hT : Polynomial.aeval y T = 0 := by
    simp only [T, map_sub, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_map_algebraMap, IntermediateField.algebraMap_apply]
    apply sub_eq_zero.mpr
    change Polynomial.aeval y P = z * Polynomial.aeval y Q
    rw [hPQ, div_mul_cancel₀ _ hQ]
  have hzero : T = 0 := by
    exact (transcendental_iff_injective.mp hy) (by simpa using hT)
  have hQzero : Q ≠ 0 := by intro he; apply hQ; simp [he]
  let d := Q.natDegree
  have hcoeff : algebraMap K L (P.coeff d) = z * algebraMap K L (Q.coeff d) := by
    have hc := congrArg (fun f : Polynomial S => ((f.coeff d : S) : L)) hzero
    simpa [T, zs, sub_eq_zero] using hc
  apply IntermediateField.mem_bot.mpr
  refine ⟨P.coeff d / Q.coeff d, ?_⟩
  rw [map_div₀, hcoeff, mul_div_cancel_right₀]
  exact (map_ne_zero (algebraMap K L)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hQzero)

/-- A positive shortcut history is never rational, whether periodic or aperiodic. -/
theorem positive_history_not_in_base (n : ℕ) (hn : 0 < n) :
    laurentHistory shortcut n ∉ Set.range (algebraMap Base Laurent) := by
  intro hx
  by_cases hp : EventuallyPeriodic shortcut n
  · obtain ⟨t, p, hpos, hc, hl⟩ := exists_least_eventual_lag hp
    have hbot : historyField shortcut n = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.mem_bot.mpr hx)
    have hd := historyField_finrank_of_leastLag n t p hn hpos hc hl
    rw [hbot] at hd
    have hpow := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hpos.ne'
    simp at hd
    omega
  · obtain ⟨a, ha⟩ := hx
    apply actual_aperiodic_transcendence n hn hp
    rw [← ha]
    exact isAlgebraic_algebraMap a

/-- Mixed algebraic and transcendental history fields share only the base. -/
theorem mixed_history_inf_eq_bot (n m : ℕ) (hm : 0 < m)
    (hnperiodic : EventuallyPeriodic shortcut n)
    (hmaperiodic : ¬ EventuallyPeriodic shortcut m) :
    historyField shortcut n ⊓ historyField shortcut m = ⊥ := by
  obtain ⟨t, p, hp, hc⟩ := hnperiodic
  have hmem_int : ∀ y ∈ historyField shortcut n, IsIntegral Base y := by
    intro y hy
    have hgen : IsIntegral Base (laurentHistory shortcut n) :=
      (eventually_periodic_algebraic shortcut n t p hp hc).isIntegral
    have hsub : (historyField shortcut n).toSubalgebra ≤ integralClosure Base Laurent := by
      rw [historyField, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hgen.isAlgebraic)]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hgen)
    exact hsub hy
  apply le_antisymm ?_ bot_le
  intro x hx
  apply IntermediateField.mem_bot.mpr
  apply HistoryDetector.algebraic_mem_transcendental_adjoin_is_base
    (actual_aperiodic_transcendence m hm hmaperiodic) hx.2
  exact (hmem_int x hx.1).isAlgebraic

/-- At a common future, the source with the longer clock has the smaller field. -/
theorem historyField_le_of_meeting_clocks (f : ℕ → ℕ) (n m i j : ℕ)
    (hji : j ≤ i) (he : (f^[i]) n = (f^[j]) m) :
    historyField f n ≤ historyField f m := by
  let K := historyField f m
  have hhead (a t : ℕ) : (head f a t : Laurent) ∈ K := by
    have hh : algebraMap Base Laurent (headPolynomial f a t : Base) =
        (head f a t : Laurent) := by
      rw [← RatFunc.coe_coe, coe_headPolynomial]
    rw [← hh]
    exact K.algebraMap_mem _
  have hm : laurentHistory f m ∈ K :=
    IntermediateField.subset_adjoin Base _ (Set.mem_singleton _)
  have hfuture : laurentHistory f ((f^[j]) m) ^ (2 ^ j) ∈ K := by
    have hh := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (history_head f m j)
    simp only [map_add, map_pow] at hh
    change laurentHistory f m = (head f m j : Laurent) +
      laurentHistory f ((f^[j]) m) ^ (2 ^ j) at hh
    have hh' : laurentHistory f ((f^[j]) m) ^ (2 ^ j) =
        laurentHistory f m - (head f m j : Laurent) := by rw [hh]; ring
    rw [hh']
    exact K.sub_mem hm (hhead m j)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (rfl : _ = laurentHistory f n)
  have hh := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (history_head f n i)
  simp only [map_add, map_pow] at hh
  change laurentHistory f n = (head f n i : Laurent) +
    laurentHistory f ((f^[i]) n) ^ (2 ^ i) at hh
  rw [hh, he]
  apply K.add_mem (hhead n i)
  have hi : 2 ^ i = 2 ^ j * 2 ^ (i-j) := by
    rw [← pow_add, Nat.add_sub_of_le hji]
  rw [hi, pow_mul]
  exact K.pow_mem hfuture ((2 : ℕ) ^ (i-j))

/-- Sources with a common future have comparable literal embedded fields. -/
theorem historyField_comparable_of_meet (n m : ℕ) (h : HistoryDetector.Meet n m) :
    historyField shortcut n ≤ historyField shortcut m ∨
      historyField shortcut m ≤ historyField shortcut n := by
  obtain ⟨i, j, he⟩ := h
  rcases le_total j i with hji | hij
  · exact Or.inl (historyField_le_of_meeting_clocks shortcut n m i j hji he)
  · exact Or.inr (historyField_le_of_meeting_clocks shortcut m n j i hij he.symm)

/-- Meeting positive histories share the nonrational generator of the smaller field. -/
theorem exists_common_nonrational_of_meet (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (h : HistoryDetector.Meet n m) :
    ∃ x : Laurent, x ∈ historyField shortcut n ∧ x ∈ historyField shortcut m ∧
      x ∉ Set.range (algebraMap Base Laurent) := by
  have hnmem : laurentHistory shortcut n ∈ historyField shortcut n :=
    IntermediateField.subset_adjoin Base _ (Set.mem_singleton _)
  have hmmem : laurentHistory shortcut m ∈ historyField shortcut m :=
    IntermediateField.subset_adjoin Base _ (Set.mem_singleton _)
  rcases historyField_comparable_of_meet n m h with hnm | hmn
  · exact ⟨laurentHistory shortcut n, hnmem, hnm hnmem, positive_history_not_in_base n hn⟩
  · exact ⟨laurentHistory shortcut m, hmn hmmem, hmmem, positive_history_not_in_base m hm⟩

/-- Disjoint positive shortcut components have no common nonrational history element. -/
theorem disjoint_history_inf_eq_bot (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hdisjoint : ∀ i j, (shortcut^[i]) n ≠ (shortcut^[j]) m) :
    historyField shortcut n ⊓ historyField shortcut m = ⊥ := by
  by_cases hnperiodic : EventuallyPeriodic shortcut n
  · by_cases hmperiodic : EventuallyPeriodic shortcut m
    · exact disjoint_periodic_history_inf_eq_bot n m hn hm hnperiodic hmperiodic hdisjoint
    · exact mixed_history_inf_eq_bot n m hm hnperiodic hmperiodic
  · by_cases hmperiodic : EventuallyPeriodic shortcut m
    · rw [inf_comm]
      exact mixed_history_inf_eq_bot m n hn hmperiodic hnperiodic
    · exact independent_pair_adjoin_inf_eq_bot _ _
        (disjoint_aperiodic_pair_independent n m hn hm hdisjoint hnperiodic hmperiodic)

/-- The full meeting interface is a theorem of the actual positive histories. -/
theorem actual_history_field_meeting : HistoryDetector.HistoryFieldMeetingImport := by
  intro n m hn hm
  constructor
  · rintro ⟨x, hxn, hxm, hbase⟩
    by_contra hmeet
    have hdisjoint : ∀ i j, (shortcut^[i]) n ≠ (shortcut^[j]) m := by
      intro i j he
      exact hmeet ⟨i, j, he⟩
    have hbot := disjoint_history_inf_eq_bot n m hn hm hdisjoint
    apply hbase
    apply IntermediateField.mem_bot.mp
    rw [← hbot]
    exact ⟨hxn, hxm⟩
  · exact exists_common_nonrational_of_meet n m hn hm

/-- Nontrivial intersection of the literal embedded fields detects a common future. -/
theorem historyField_inf_ne_bot_iff_meet (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    historyField shortcut n ⊓ historyField shortcut m ≠ ⊥ ↔ HistoryDetector.Meet n m := by
  constructor
  · intro h
    by_contra hmeet
    apply h
    apply disjoint_history_inf_eq_bot n m hn hm
    intro i j he
    exact hmeet ⟨i, j, he⟩
  · intro hmeet hbot
    obtain ⟨x, hxn, hxm, hbase⟩ := exists_common_nonrational_of_meet n m hn hm hmeet
    apply hbase
    apply IntermediateField.mem_bot.mp
    rw [← hbot]
    exact ⟨hxn, hxm⟩

end Langlands.History
