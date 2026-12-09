import DleenCollatz.FlatCycles.FiniteSpacing

/-! # Paper 20: all 65230 individual near-level spacing checks -/

namespace Collatz.FlatCycles.FiniteSpacing

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def blockState : ℕ → Mantissa
  | 0 => ⟨1, 170141183460469231731687303715884105728, 170141183460469231731687303715884105728⟩
  | 1 => ⟨3247, 170519162090067236646621546039776752160, 170519162090067236646621546039776753100⟩
  | 2 => ⟨6493, 170897980421385466047071010612215779441, 170897980421385466047071010612215781368⟩
  | 3 => ⟨9739, 171277640319870597957823878085160572488, 171277640319870597957823878085160575385⟩
  | 4 => ⟨12985, 171658143655113509736287780003365592781, 171658143655113509736287780003365596666⟩
  | 5 => ⟨16231, 172039492300858484654650950926979318963, 172039492300858484654650950926979323844⟩
  | 6 => ⟨19477, 172421688135012438935006253956508336963, 172421688135012438935006253956508342831⟩
  | 7 => ⟨22723, 172804733039654169282875537663391728608, 172804733039654169282875537663391735482⟩
  | 8 => ⟨25969, 173188628901043620964672724410432667107, 173188628901043620964672724410432675008⟩
  | 9 => ⟨29215, 173573377609631176474745196275873906171, 173573377609631176474745196275873915099⟩
  | 10 => ⟨32461, 173958981060066964837734435771162943290, 173958981060066964837734435771162953246⟩
  | 11 => ⟨35707, 174345441151210191592098494764719079614, 174345441151210191592098494764719090605⟩
  | 12 => ⟨38953, 174732759786138489500740706992685620477, 174732759786138489500740706992685632501⟩
  | 13 => ⟨42199, 175120938872157290034791127754234956696, 175120938872157290034791127754234969771⟩
  | 14 => ⟨45445, 175509980320809215676689479356115259938, 175509980320809215676689479356115274053⟩
  | 15 => ⟨48691, 175899886047883493088820903092524649103, 175899886047883493088820903092524664243⟩
  | 16 => ⟨51937, 176290657973425387194058568526930656711, 176290657973425387194058568526930672899⟩
  | 17 => ⟨55183, 176682298021745656214670169088099936101, 176682298021745656214670169088099953332⟩
  | 18 => ⟨58429, 177074808121430027716148540010469759284, 177074808121430027716148540010469777563⟩
  | 19 => ⟨61675, 177468190205348695702630070947309880475, 177468190205348695702630070947309899805⟩
  | 20 => ⟨64921, 177862446210665838810668251673250764715, 177862446210665838810668251673250785133⟩
  | 21 => ⟨68167, 178257578078849159648233585681183562877, 178257578078849159648233585681183584367⟩
  | 22 => ⟨71413, 178653587755679445325915233678894194916, 178653587755679445325915233678894217486⟩
  | 23 => ⟨74659, 179050477191260149227404107515840736521, 179050477191260149227404107515840760177⟩
  | 24 => ⟨77905, 179448248340026994066441725434121368074, 179448248340026994066441725434121392827⟩
  | 25 => ⟨81151, 179846903160757596277523962254952485888, 179846903160757596277523962254952511730⟩
  | 26 => ⟨84397, 180246443616581111787753883699070434157, 180246443616581111787753883699070461085⟩
  | 27 => ⟨87643, 180646871674987903217343143013719675658, 180646871674987903217343143013719703684⟩
  | 28 => ⟨90889, 181048189307839228556366940958778349675, 181048189307839228556366940958778378787⟩
  | 29 => ⟨94135, 181450398491376951365483307509734177815, 181450398491376951365483307509734208052⟩
  | 30 => ⟨97381, 181853501206233272548433455886449084416, 181853501206233272548433455886449115788⟩
  | 31 => ⟨100627, 182257499437440483744246187235886172401, 182257499437440483744246187235886204859⟩
  | _ => initial

/-- The outward enclosures at every block boundary are checked directly in the kernel. -/
theorem block_encloses (b : Fin 32) : Encloses (2048*b.val) (blockState b.val) := by
  fin_cases b <;> decide +kernel

private theorem block_0 : scan 0 (blockState 0) 2048 = true := by decide +kernel
private theorem block_1 : scan 2048 (blockState 1) 2048 = true := by decide +kernel
private theorem block_2 : scan 4096 (blockState 2) 2048 = true := by decide +kernel
private theorem block_3 : scan 6144 (blockState 3) 2048 = true := by decide +kernel
private theorem block_4 : scan 8192 (blockState 4) 2048 = true := by decide +kernel
private theorem block_5 : scan 10240 (blockState 5) 2048 = true := by decide +kernel
private theorem block_6 : scan 12288 (blockState 6) 2048 = true := by decide +kernel
private theorem block_7 : scan 14336 (blockState 7) 2048 = true := by decide +kernel
private theorem block_8 : scan 16384 (blockState 8) 2048 = true := by decide +kernel
private theorem block_9 : scan 18432 (blockState 9) 2048 = true := by decide +kernel
private theorem block_10 : scan 20480 (blockState 10) 2048 = true := by decide +kernel
private theorem block_11 : scan 22528 (blockState 11) 2048 = true := by decide +kernel
private theorem block_12 : scan 24576 (blockState 12) 2048 = true := by decide +kernel
private theorem block_13 : scan 26624 (blockState 13) 2048 = true := by decide +kernel
private theorem block_14 : scan 28672 (blockState 14) 2048 = true := by decide +kernel
private theorem block_15 : scan 30720 (blockState 15) 2048 = true := by decide +kernel
private theorem block_16 : scan 32768 (blockState 16) 2048 = true := by decide +kernel
private theorem block_17 : scan 34816 (blockState 17) 2048 = true := by decide +kernel
private theorem block_18 : scan 36864 (blockState 18) 2048 = true := by decide +kernel
private theorem block_19 : scan 38912 (blockState 19) 2048 = true := by decide +kernel
private theorem block_20 : scan 40960 (blockState 20) 2048 = true := by decide +kernel
private theorem block_21 : scan 43008 (blockState 21) 2048 = true := by decide +kernel
private theorem block_22 : scan 45056 (blockState 22) 2048 = true := by decide +kernel
private theorem block_23 : scan 47104 (blockState 23) 2048 = true := by decide +kernel
private theorem block_24 : scan 49152 (blockState 24) 2048 = true := by decide +kernel
private theorem block_25 : scan 51200 (blockState 25) 2048 = true := by decide +kernel
private theorem block_26 : scan 53248 (blockState 26) 2048 = true := by decide +kernel
private theorem block_27 : scan 55296 (blockState 27) 2048 = true := by decide +kernel
private theorem block_28 : scan 57344 (blockState 28) 2048 = true := by decide +kernel
private theorem block_29 : scan 59392 (blockState 29) 2048 = true := by decide +kernel
private theorem block_30 : scan 61440 (blockState 30) 2048 = true := by decide +kernel
private theorem block_31 : scan 63488 (blockState 31) 2048 = true := by decide +kernel

theorem all_blocks (b : Fin 32) : scan (2048*b.val) (blockState b.val) 2048 = true := by
  fin_cases b
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31

/-- Every individual near-level spacing-seven period `307..65536` is excluded. -/
theorem near_spacing_excluded {R : ℕ} [NeZero R] (C : OddCycle R)
    (hLo : 307 ≤ R) (hHi : R ≤ 65536) {i : ZMod R} {d : ZMod R → ℕ}
    (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) (hnear : 2^C.period < 2*3^R) : False := by
  let b := (R-1)/2048
  have hb : b < 32 := by dsimp [b]; omega
  have hE := block_encloses ⟨b, hb⟩
  have hC := all_blocks ⟨b, hb⟩
  exact scan_excludes hE hC R inferInstance (by dsimp [b]; omega)
    (by dsimp [b]; omega) hLo C i d h0 hd hp hsep hnear

end Collatz.FlatCycles.FiniteSpacing
