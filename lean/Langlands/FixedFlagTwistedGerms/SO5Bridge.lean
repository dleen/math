import Langlands.FixedFlagTwistedGerms.SO5Flags

/-!
# Bridge: `SO5Flags` statistics in the `verify.py` vocabulary

The chunked checks of `SO5Flags` use fixed-width predicates `isoV`, `bothV`, `prodV` and
`isomV`.  This file proves that on every enumerated plane of `𝔽_q^5` they coincide with
the list-based predicates `isotropic`, `bothFixed`, `productFixed` and
`unipotentIsometric` of `FiniteFieldChecks` (literal transcriptions of `verify.py`), and
restates the `𝔽_5` and `𝔽_7` results as `flagCheck q = true`,
`countIsotropic q 5 symmetric5 = (q+1)(q^2+1)` and `fixedCount q` (`31`, `57`).
-/

namespace FixedFlagTwistedGerms.FiniteField

theorem length_buildRowAux (p o : ℕ) (js f : List ℕ) : (buildRowAux p o js f).length = js.length := by
  induction js generalizing f with
  | nil => rfl
  | cons j js ih =>
    simp only [buildRowAux]
    split_ifs <;> simp [ih]

theorem plane_shape {q : ℕ} {P : Plane} (hP : P ∈ planes q 5) :
    P.p0 < 5 ∧ P.p1 < 5 ∧ P.r0.length = 5 ∧ P.r1.length = 5 := by
  simp only [planes, List.mem_flatMap, List.mem_map] at hP
  obtain ⟨pp, hpp, f, -, rfl⟩ := hP
  simp only [pivotPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hpp
  obtain ⟨a, ha, b, ⟨hb, -⟩, rfl⟩ := hpp
  simp [mkPlane, buildRow, length_buildRowAux, ha, hb]

theorem ofList_unipotent (q : ℕ) (v : List ℕ) : V5.ofList (unipotent q v) = uni q (V5.ofList v) :=
  rfl

theorem get_ofList {v : List ℕ} {i : ℕ} (hi : i < 5) : (V5.ofList v).get i = g v i := by
  interval_cases i <;> rfl

theorem cont_eq_contains (q : ℕ) (P : Plane) (hp0 : P.p0 < 5) (hp1 : P.p1 < 5)
    (v : List ℕ) (hv : v.length = 5) :
    cont q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) (V5.ofList v) = contains q P v := by
  simp only [cont, get_ofList hp0, get_ofList hp1, contains, hv]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
  rfl

theorem length_unipotent (q : ℕ) (v : List ℕ) : (unipotent q v).length = 5 := rfl

theorem isoV_eq_isotropic (q : ℕ) (P : Plane) :
    isoV q (V5.ofList P.r0) (V5.ofList P.r1) = isotropic q symmetric5 P := by
  simp only [isoV, isotropic, Plane.rows, List.all_cons, List.all_nil, Bool.and_true, s5_ofList,
    Bool.and_assoc]

theorem bothV_eq_bothFixed {q : ℕ} {P : Plane} (hP : P ∈ planes q 5) :
    bothV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) = bothFixed q P := by
  obtain ⟨hp0, hp1, -, -⟩ := plane_shape hP
  simp only [bothV, bothFixed, isoV_eq_isotropic, ← ofList_unipotent,
    cont_eq_contains q P hp0 hp1 _ (length_unipotent _ _), Plane.rows, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc]

theorem prodV_eq_productFixed {q : ℕ} {P : Plane} (hP : P ∈ planes q 5) :
    prodV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) = productFixed q P := by
  obtain ⟨hp0, hp1, -, -⟩ := plane_shape hP
  simp only [prodV, productFixed, ← ofList_unipotent,
    cont_eq_contains q P hp0 hp1 _ (length_unipotent _ _), Plane.rows, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc, s5_ofList]

theorem isomV_eq_unipotentIsometric (q : ℕ) (P : Plane) :
    isomV q (V5.ofList P.r0) (V5.ofList P.r1) = unipotentIsometric q P := by
  simp only [isomV, unipotentIsometric, ← ofList_unipotent, Plane.rows, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc, s5_ofList]

/-- Converting the chunked statistics into the `verify.py` statements. -/
theorem verify_form {q iso fix : ℕ}
    (h1 : (planes q 5).countP (fun P => isoV q (V5.ofList P.r0) (V5.ofList P.r1)) = iso)
    (h2 : (planes q 5).countP (fun P => bothV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1)) = fix)
    (h3 : ∀ P ∈ planes q 5,
        prodV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) =
            bothV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) ∧
          isomV q (V5.ofList P.r0) (V5.ofList P.r1) = true) :
    countIsotropic q 5 symmetric5 = iso ∧ fixedCount q = fix ∧ flagCheck q = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [countIsotropic, ← List.countP_eq_length_filter, ← h1]
    congr 1; funext P; rw [isoV_eq_isotropic]
  · rw [fixedCount, ← List.countP_eq_length_filter, ← h2]
    apply List.countP_congr
    intro P hP
    rw [bothV_eq_bothFixed hP]
  · rw [flagCheck, List.all_eq_true]
    intro P hP
    obtain ⟨hpb, hiso⟩ := h3 P hP
    rw [prodV_eq_productFixed hP, bothV_eq_bothFixed hP] at hpb
    rw [isomV_eq_unipotentIsometric] at hiso
    simp [hpb, hiso]

/-- **`𝔽_5` (verify.py form).** `SO_5`: `156` isotropic two-planes; the fixed flags of
`hθ` are exactly those fixed by `h` and `θ` (`31` of them); `h` is an isometry. -/
theorem verify_five : countIsotropic 5 5 symmetric5 = 156 ∧ fixedCount 5 = 31 ∧
    flagCheck 5 = true :=
  verify_form so5_flags_five.1 so5_flags_five.2.1 so5_flags_five.2.2

/-- **`𝔽_7` (verify.py form).** `SO_5`: `400` isotropic two-planes; the fixed flags of
`hθ` are exactly those fixed by `h` and `θ` (`57` of them); `h` is an isometry. -/
theorem verify_seven : countIsotropic 7 5 symmetric5 = 400 ∧ fixedCount 7 = 57 ∧
    flagCheck 7 = true :=
  verify_form so5_flags_seven.1 so5_flags_seven.2.1 so5_flags_seven.2.2

/-- The full `check_flags` dimension-five statement over `𝔽_3, 𝔽_5, 𝔽_7`, including
`SO_5 = Sp_4` counts `(q+1)(q^2+1)`. -/
theorem check_flags_dimension_five :
    (countIsotropic 3 5 symmetric5 = 40 ∧ fixedCount 3 = 13 ∧ flagCheck 3 = true) ∧
      (countIsotropic 5 5 symmetric5 = 156 ∧ fixedCount 5 = 31 ∧ flagCheck 5 = true) ∧
      (countIsotropic 7 5 symmetric5 = 400 ∧ fixedCount 7 = 57 ∧ flagCheck 7 = true) :=
  ⟨⟨so5_count_three, fixed_flag_check_three.2, fixed_flag_check_three.1⟩, verify_five,
    verify_seven⟩

end FixedFlagTwistedGerms.FiniteField

