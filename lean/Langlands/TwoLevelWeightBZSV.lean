import Langlands.TwoLevelWeightBZSV.SlTwoString
import Langlands.TwoLevelWeightBZSV.Connectivity
import Langlands.TwoLevelWeightBZSV.Extremal
import Langlands.TwoLevelWeightBZSV.ColorCut
import Langlands.TwoLevelWeightBZSV.BZSV
import Langlands.TwoLevelWeightBZSV.ABV
import Langlands.TwoLevelWeightBZSV.KVSChecks

/-!
# Paper 29: two-level weight connectivity, BZSV Conjecture 4.3.16, Vogan varieties

Formalization of `preprints/29-two-level-weight-structure-bzsv/paper.tex`.

| Paper | Lean |
|---|---|
| Lemma 2.1 (string ranks) | `SlTwoString.finrank_map_F`, `finrank_map_E`; `WeightRep.finrank_map_f`, `finrank_map_e` |
| Theorem A (two-level connectivity) | `WeightRep.twoLevel_connected` (and the stronger `graph_connected`) |
| Lemma 3.1, Lemma 3.2 (geometric inputs) | fields of `ColorDatum` (hypotheses, proved in the paper from Luna/BZSV/Knop–Schalke) |
| Prop. 3.4 (the cut) | `Cut.top_level`, `bot_level`, `crossing_iff`, `upper_form`, `lower_form`, `p_pos_above`, `p_neg_below`, `color_on_cut` |
| Thm. B, maximality | `Cut.cut_maximal` |
| Thm. B (1) | `Cut.color_mult_le_one`, `color_summand`, `color_occurs_in_own_summand` |
| Thm. B (2) | `Cut.part2_split`, `part2_monoid` |
| Thm. B (3) | `Cut.part3_positive_preserved`, `part3_crossing_source`, `part3_color_lines`, `WeightRep.part3_surjective`, `part3_lowering_bijective` |
| Thm. B, symplecticity | `Cut.dual_summand`, `selfDual_t`, `selfDual_two_ht_odd`, `selfDual_symplectic` (+ hypothesis `FrobeniusSchurSign`), `evalForm_alt`, `evalForm_nondeg` |
| Thm. C, orbit dimension / WH 13.4(a2) | `AdjParam.orbitDim`, `orbitDim_add_stab`, `Iso.map_fixed`, `Iso.map_eigen`, `Iso.orbitDim_eq` |
| Thm. C, strict Pyasetskii (SO6, SO5) | `PyasetskiiSO.so6_*`, `so5_*`, `so6_strict`, `so5_strict` |
| §5 KVS checks | `KVS.K8_ok`, `K17_ok`, `K21_ok` |

Classical inputs carried as explicit hypotheses (never axioms):
`WeightRep.MultRefl` (Weyl invariance of weight multiplicities) and
`Cut.FrobeniusSchurSign` (Steinberg's sign of the invariant form).
-/
