import DleenMath.ExceptionalUnitarity.E8A7Systems

/-!
# `E₈/A₇` Root-Line Permutation Exclusions (All 27 Reflection-Bypass Faces)

Formalizes:
1. All 27 off-target inner (`δ = +1`) faces whose reflection form is positive semidefinite,
   showing each fails unitarity in the active root-line permutation representation via
   exact integer replay (`negative_of_replayLineFin`).
2. The flagship reflection-bypass showcase `c = diag(1⁶, q^{1/3}, q^{-1/3})`: exact PSD
   reflection form of rank 5 on `ℚ⁹` (inertia `(4, 0, 4)` on `SL₉`) via `psd_of_rankOne_sum`
   paired with a negative witness on the 120 unoriented `E₈` root lines.
-/

namespace DleenMath.ExceptionalUnitarity

set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

/-- Computes the permutation of unoriented active roots induced by reflection across `α`. -/
def linePermList (pos : List Z9) (α : Z9) : Option (List ℕ) :=
  pos.mapM fun r =>
    let d := dotI9 r α
    if d % 9 ≠ 0 then none
    else
      let ref := combine9 1 r (-(d / 9)) α
      match pos.findIdx? (fun x => x == ref || x == neg9 ref) with
      | some idx => some idx
      | none => none

def listToFinPerm (m : ℕ) (l : List ℕ) : Fin m → Fin m :=
  fun i =>
    let j := l.getD i.val 0
    if h : j < m then ⟨j, h⟩ else i

def listToFinVec (m : ℕ) (l : List ℤ) : Fin m → ℤ :=
  fun i => l.getD i.val 0

/-- Extracts exact nonnegative step numerators along `word` from `p_dom` and verifies
Hermitianity (`p_final = -p_dom`). -/
def extractSteps9 : List Z9 → Z9 → Option (Z9 × List ℤ)
  | [], p => some (p, [])
  | a :: as, p =>
    let d := dotI9 a p
    if d < 0 || d % 9 ≠ 0 then none
    else
      let n := d / 9
      match extractSteps9 as (nextP9 a p n) with
      | none => none
      | some (p', ns) => some (p', n :: ns)

private def replayLineList (D : ℕ) (perms : List (List ℕ)) (ns : List ℤ) (w : List ℤ) : Option (List ℤ) :=
  match perms, ns with
  | [], [] => some w
  | perm :: ps, n :: nrest =>
    if n < 0 then none
    else
      let w' := if n = 0 then w else
        (List.range w.length).map fun i =>
          (D : ℤ) * w.getD i 0 + n * w.getD (perm.getD i 0) 0
      replayLineList D ps nrest w'
  | _, _ => none

private def dotList : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

/-- Bridge between list replay and `replayLineFin` for kernel-verified soundness. -/
private theorem dotList_eq_sum {m : ℕ} (u v : List ℤ) (hu : u.length = m) (hv : v.length = m) :
    (dotList u v : ℤ) = ∑ i : Fin m, listToFinVec m u i * listToFinVec m v i := by
  induction m generalizing u v with
  | zero =>
    cases u <;> cases v <;> simp at hu hv ⊢
    rfl
  | succ m ih =>
    cases u with
    | nil => simp at hu
    | cons x xs =>
      cases v with
      | nil => simp at hv
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        rw [Fin.sum_univ_succ]
        simp only [dotList, listToFinVec, Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [ih xs ys hu hv]
        rfl

private theorem lineStep_list_eq_fin {m : ℕ} (D : ℕ) (n : ℤ) (perm : List ℕ) (w : List ℤ)
    (hw : w.length = m) (hp : perm.length = m) (hpb : ∀ x ∈ perm, x < m) :
    let w' := if n = 0 then w else
      (List.range w.length).map fun i => (D : ℤ) * w.getD i 0 + n * w.getD (perm.getD i 0) 0
    w'.length = m ∧ listToFinVec m w' = lineStepFin D n (listToFinPerm m perm) (listToFinVec m w) := by
  by_cases h0 : n = 0
  · simp [h0, hw, lineStepFin]
  · refine ⟨by simp [h0, hw], ?_⟩
    funext i
    have hget : perm.getD i.val 0 < m := by
      have hi : i.val < perm.length := hp ▸ i.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hpb _ (List.getElem_mem hi)
    simp only [h0, ↓reduceIte, lineStepFin, listToFinVec, listToFinPerm, hget, ↓reduceDIte]
    have hi' : i.val < ((List.range w.length).map fun k => (D : ℤ) * w.getD k 0 + n * w.getD (perm.getD k 0) 0).length := by
      simp [hw]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    simp

theorem replayLineList_sound {m : ℕ} (D : ℕ) (perms : List (List ℕ)) (ns : List ℤ) (w w' : List ℤ)
    (hw : w.length = m)
    (hpl : ∀ p ∈ perms, p.length = m ∧ ∀ x ∈ p, x < m)
    (h : replayLineList D perms ns w = some w') :
    w'.length = m ∧
    replayLineFin D (perms.map (listToFinPerm m)) ns (listToFinVec m w) = some (listToFinVec m w') := by
  induction perms generalizing ns w with
  | nil =>
    cases ns with
    | nil =>
      simp only [replayLineList, Option.some.injEq] at h
      subst h
      exact ⟨hw, rfl⟩
    | cons _ _ => simp [replayLineList] at h
  | cons perm ps ih =>
    cases ns with
    | nil => simp [replayLineList] at h
    | cons n nrest =>
      simp only [replayLineList] at h
      split at h
      · contradiction
      · rename_i hnotlt
        rcases hpl perm (List.mem_cons_self ..) with ⟨hplen, hpbound⟩
        rcases lineStep_list_eq_fin D n perm w hw hplen hpbound with ⟨hw'len, hw'eq⟩
        have hpl' : ∀ p ∈ ps, p.length = m ∧ ∀ x ∈ p, x < m := fun p hp => hpl p (List.mem_cons_of_mem _ hp)
        rcases ih nrest _ hw'len hpl' h with ⟨hfinal_len, hfinal_eq⟩
        refine ⟨hfinal_len, ?_⟩
        simp only [List.map_cons, replayLineFin, hnotlt, ↓reduceIte, ← hw'eq]
        exact hfinal_eq

structure RootLineWitness where
  sid : ℕ
  D : ℕ
  domP : Z9
  negW : List ℤ
  deriving DecidableEq, Repr

def wordPermsViaSimple (pos simple word : List Z9) : Option (List (List ℕ)) :=
  match simple.mapM (linePermList pos) with
  | none => none
  | some sPerms =>
    word.mapM fun α =>
      match simple.findIdx? (· == α) with
      | none => none
      | some idx => sPerms[idx]?

def checkRootLine (rw : RootLineWitness) : Bool :=
  let pos := sysPosRoots rw.sid
  let simpR := sysSimpleRoots rw.sid
  let wordR := sysWordRoots rw.sid
  let m := pos.length
  rw.D > 0 &&
  decide (rw.sid < activeSystems.size) &&
  decide (rw.negW.length = m) &&
  match extractSteps9 wordR rw.domP with
  | none => false
  | some (p', ns) =>
    decide (p' = neg9 rw.domP) &&
    match wordPermsViaSimple pos simpR wordR with
    | none => false
    | some perms =>
      perms.all (fun p => decide (p.length = m) && p.all (fun x => decide (x < m))) &&
      match replayLineList rw.D perms ns rw.negW with
      | none => false
      | some w' => decide (dotList rw.negW w' < 0)

theorem checkRootLine_sound (rw : RootLineWitness) (h : checkRootLine rw = true) :
    let pos := sysPosRoots rw.sid
    let wordR := sysWordRoots rw.sid
    let m := pos.length
    ∃ (p' : Z9) (ns : List ℤ) (perms : List (List ℕ)),
      extractSteps9 wordR rw.domP = some (p', ns) ∧
      p' = neg9 rw.domP ∧
      wordPermsViaSimple pos (sysSimpleRoots rw.sid) wordR = some perms ∧
      dotFin (fun i : Fin m => (listToFinVec m rw.negW i : ℚ))
        (longLine (perms.map (listToFinPerm m))
          (ns.map (fun (k : ℤ) => (k : ℚ) / (rw.D : ℚ)))
          (fun i : Fin m => (listToFinVec m rw.negW i : ℚ))) < 0 := by
  simp only [checkRootLine, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hD, _⟩, hwlen⟩, hrest⟩
  cases hext : extractSteps9 (sysWordRoots rw.sid) rw.domP with
  | none => rw [hext] at hrest; simp at hrest
  | some pns =>
    rcases pns with ⟨p', ns⟩
    rw [hext] at hrest
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
    rcases hrest with ⟨hp', hrest2⟩
    cases hmp : wordPermsViaSimple (sysPosRoots rw.sid) (sysSimpleRoots rw.sid) (sysWordRoots rw.sid) with
    | none => rw [hmp] at hrest2; simp at hrest2
    | some perms =>
      rw [hmp] at hrest2
      simp only [Bool.and_eq_true] at hrest2
      rcases hrest2 with ⟨hpvalid, hrep⟩
      cases hrl : replayLineList rw.D perms ns rw.negW with
      | none => rw [hrl] at hrep; simp at hrep
      | some w' =>
        rw [hrl] at hrep
        simp only [decide_eq_true_eq] at hrep
        have hpl : ∀ p ∈ perms, p.length = (sysPosRoots rw.sid).length ∧ ∀ x ∈ p, x < (sysPosRoots rw.sid).length := by
          intro p hp
          have h1 := List.all_eq_true.mp hpvalid p hp
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
          exact h1
        rcases replayLineList_sound rw.D perms ns rw.negW w' hwlen hpl hrl with ⟨hw'len, hfin⟩
        refine ⟨p', ns, perms, hext, hp', hmp, ?_⟩
        apply negative_of_replayLineFin rw.D hD _ ns _ _ hfin
        rwa [← dotList_eq_sum rw.negW w' hwlen hw'len]

def rootLineW0 : RootLineWitness := ⟨2, 3, ⟨6, 3, 3, 0, 3, 3, 3, 3, -24⟩, [-47, 15, 13, -26, -28, 34, -20, 15, -5, -5, 15, -20, 34, 36, -26, 12, -23, -3, -3, -23, 12, 15, -29, -64, -44, -44, -64, -29, 33, -2, 18, 18, -2, 33, 31, -4, 16, 16, -4, 31, 34, -28, -26, 13, 15, -47, 33, -2, 18, 18, -2, 33, 15, -26, 36, 34]⟩
private theorem check_rootLineW0 : checkRootLine rootLineW0 = true := by decide +kernel

def rootLineW1 : RootLineWitness := ⟨2, 7, ⟨16, 7, 7, -2, 10, 10, 4, 4, -56⟩, [-101, 31, 24, -43, -51, 81, -34, 18, -30, -30, 18, -34, 79, 86, -45, -2, -54, -6, -6, -54, -2, 29, -76, -128, -80, -80, -128, -76, 55, 3, 51, 51, 3, 55, 48, -4, 44, 44, -4, 48, 81, -51, -43, 24, 31, -101, 53, 2, 50, 50, 2, 53, 29, -45, 86, 79]⟩
private theorem check_rootLineW1 : checkRootLine rootLineW1 = true := by decide +kernel

def rootLineW2 : RootLineWitness := ⟨4, 3, ⟨6, 3, 3, 3, 3, 3, 3, 0, -24⟩, [5259, -713, -8200, -9322, -8558, -3287, 2971, 4736, 940, -222, -188, 2219, 4503, 5043, 3515, 2735, 2778, 2060, 1156, 283, -553, -1491, -1839, -2459, -675, -4414, 20, 4691, -2816, -722, -1235, -2694, -5959, -9387, 1995, 1847, 1202, 302, -124, 2504, 1952, 1932, 1726, 2399, 2162, -766, 2691, -2887, -8414, 2667, 2559, 2644, 4609, 8156, -474, -296, 2548, 6316, 191, 2818, 3864, 4077, 2474, -190, -7467, -6475, -1266, 5504, -5622, -630, 3417, 1443, 2841, 2542, -10000, -4129, 140, -1962, -344, 237, -732, -1836, -1471, -874, -7507, -323, 2565, 2258, 702, -2463, -5845, 2801, 1998, 1731, 905, 604, 1196, -893, -794, -806, 1258, 4851, -3035, -2954, -11, 3803, -2260, 466, 1558, 1629, 71, -2493, -3056, 3633, 3268, -1320, -2690, -2559, -251, 1987]⟩
private theorem check_rootLineW2 : checkRootLine rootLineW2 = true := by decide +kernel

def rootLineW3 : RootLineWitness := ⟨4, 7, ⟨16, 10, 10, 7, 7, 4, 4, -2, -56⟩, [-1855744785858772581066250899957323589478550023255613295119280169669824903602485311482454501455028172101557140214584464609265295235172005490980511261588206487502526065741104421367562766301246630, 8079021902474997863623453615426680156650027074621373974550638233921300817132117869537056035194879059497897962956131755189926936750955918199226722332716826682392836328205097942450175678788001241, -8977308213061685792592703251115818160365450017583423493763007323063231609753801517007378737402411393771990484720505584032008328625595754478502062824200074733458485419933030163775485294698382943, 2019047453641314199346296004618622855735204454480066886791579557604281543772023470070497048195349637090275216761869298811860990828248578078209638440327308780045647965017603242634393357828627172, 2146135240463198822402254596320810970365240079234236923833349935466812080681975252099060653154782864768684718183553313719854860242250188400921086650657189007735467990228600118162804683814545988, -2186306534916491825449008065708695227679689090576431038396976424841560019392918541501842106762976944633300957900074410365027810174248753544773183783978599257612474061142348185415626365788600552, 803172470169832383483312956654892789250777758187491041492779231036276485202109483026641446216342277090534110479646083191289139197494255862228140087738251059278999403001543261947592607044822064, -5913113006183789578023171818497334490418614444013784578316321160189479968212900945349836079896560398593701676528934376731931665793615725325137018001271012461894470726644025034497845806908611742, 11357698226370567766527286527472695904323586269323285903341577338481626117489266504230832357728479126577003794140232793567924458326660565302503520910771391554083078954303146391033993241125638530, -3504097983564688183691442330434200949230280891746684020089352870405295785268000059298939325645405981489190190145443760154826952604774010679245753801407377675018538248053597540128060964574722929, -1364987634468501717987563026693770536365889511678880904520110927504325008391981449255553948613422050616154284703569958930684621910211482778725934973774901157260101946205274967306231012239983177, 1863299118361989177439587498848923741454458824722863220598190663736803862345429220674017238887227620117286764839571747228872567020532575883845904855090451842476974568194762616375399717859337922, -752819671699582563390637675970271480826120334575562222139520016317640662969473171166838660206736975858137808078003098694897095863137144759000997059462448381111748372829108867867668613178584604, -2657810114683942077597388966166236684171017490050416647471386768665701848362557503600023414591028680618777008543470032615467735618415461723437524952044311607065289559727047882067155365027938080, 943813742191431889199737069719759599758374370846845105695316620744074681938720309958734611417503156984336418433186166005862905422470023105263316560114937158357181989131437236439561435037908000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW3 : checkRootLine rootLineW3 = true := by decide +kernel

def rootLineW4 : RootLineWitness := ⟨14, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW4 : checkRootLine rootLineW4 = true := by decide +kernel

def rootLineW5 : RootLineWitness := ⟨14, 5, ⟨11, -1, 8, 8, 2, 2, 5, 5, -40⟩, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW5 : checkRootLine rootLineW5 = true := by decide +kernel

def rootLineW6 : RootLineWitness := ⟨14, 7, ⟨16, -2, 10, 10, 4, 4, 7, 7, -56⟩, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW6 : checkRootLine rootLineW6 = true := by decide +kernel

def rootLineW7 : RootLineWitness := ⟨16, 3, ⟨6, 0, 6, 6, 3, 3, 0, 0, -24⟩, [16, 9, 2, 9, 2, -6, -6, -7, -4, -3, -4, -3, -2, 0, 0, 4, -11, -6, -2, -6, -2, -3, -2, -2, 1, 0, 0, 0, 1, 1, 3, 1, 3, 4, 8, 8, 8, -8, -3]⟩
private theorem check_rootLineW7 : checkRootLine rootLineW7 = true := by decide +kernel

def rootLineW8 : RootLineWitness := ⟨16, 4, ⟨7, 1, 7, 7, 4, 4, 1, 1, -32⟩, [-10, -6, -1, -6, -1, 4, 4, 4, 2, 2, 2, 2, 0, 0, 0, -4, 9, 4, 1, 4, 1, 2, 2, 2, 0, 0, 0, 0, -1, 0, -2, 0, -2, -2, -6, -6, -5, 6, 1]⟩
private theorem check_rootLineW8 : checkRootLine rootLineW8 = true := by decide +kernel

def rootLineW9 : RootLineWitness := ⟨16, 5, ⟨10, 1, 10, 10, 4, 4, 1, 1, -41⟩, [-8, -5, -1, -5, -1, 3, 3, 3, 2, 2, 2, 2, 1, 0, 0, -3, 5, 3, 1, 3, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, -2, 0, -2, -1, -4, -4, -4, 4, 1]⟩
private theorem check_rootLineW9 : checkRootLine rootLineW9 = true := by decide +kernel

def rootLineW10 : RootLineWitness := ⟨16, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [-13, -8, -1, -8, -1, 8, 8, 8, 3, 2, 3, 2, -2, 2, 2, -8, 14, 4, 0, 4, 0, -1, 5, 5, -4, 0, 0, 0, -4, 1, -1, 1, -1, 1, -16, -16, -3, 8, 4]⟩
private theorem check_rootLineW10 : checkRootLine rootLineW10 = true := by decide +kernel

def rootLineW11 : RootLineWitness := ⟨16, 5, ⟨11, -1, 8, 8, 5, 5, 2, 2, -40⟩, [-8, -5, -1, -5, -1, 4, 4, 5, 2, 1, 2, 1, 0, 1, 1, -3, 7, 3, 1, 3, 1, 1, 1, 1, -1, 0, 0, 0, -2, 0, -1, 0, -1, -2, -6, -6, -4, 4, 2]⟩
private theorem check_rootLineW11 : checkRootLine rootLineW11 = true := by decide +kernel

def rootLineW12 : RootLineWitness := ⟨16, 7, ⟨16, -2, 10, 10, 7, 7, 4, 4, -56⟩, [-3, -2, 0, -2, 0, 2, 2, 2, 1, 0, 1, 0, 0, 0, 0, -1, 3, 1, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -3, -3, -2, 2, 1]⟩
private theorem check_rootLineW12 : checkRootLine rootLineW12 = true := by decide +kernel

def rootLineW13 : RootLineWitness := ⟨19, 3, ⟨6, 3, 3, 0, 3, 3, 3, 3, -24⟩, [12, -4, -3, 7, 7, -8, 1, 1, -9, -9, 7, -3, 5, 5, -3, -4, 8, 16, 16, 8, -8, 1, 1, -8, -8, 1, 1, -8, -8, 7, 7, -3, -4, 12, -9, 0, 0, -9, -4, 7, -9, -9]⟩
private theorem check_rootLineW13 : checkRootLine rootLineW13 = true := by decide +kernel

def rootLineW14 : RootLineWitness := ⟨19, 7, ⟨16, 7, 7, -2, 10, 10, 4, 4, -56⟩, [4, 2, 1, -1, -3, -8, 0, 0, 3, 4, 0, 0, 0, 0, 0, -5, 3, 0, 0, -3, 4, 0, 0, -4, 2, 0, 0, -2, 8, 3, 1, -1, -2, -4, 2, 0, 0, -2, 5, 0, -4, -3]⟩
private theorem check_rootLineW14 : checkRootLine rootLineW14 = true := by decide +kernel

def rootLineW15 : RootLineWitness := ⟨45, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩
private theorem check_rootLineW15 : checkRootLine rootLineW15 = true := by decide +kernel

def rootLineW16 : RootLineWitness := ⟨47, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩
private theorem check_rootLineW16 : checkRootLine rootLineW16 = true := by decide +kernel

def rootLineW17 : RootLineWitness := ⟨47, 5, ⟨11, -1, 5, 5, 8, 8, 2, 2, -40⟩, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩
private theorem check_rootLineW17 : checkRootLine rootLineW17 = true := by decide +kernel

def rootLineW18 : RootLineWitness := ⟨47, 7, ⟨16, -2, 7, 7, 10, 10, 4, 4, -56⟩, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩
private theorem check_rootLineW18 : checkRootLine rootLineW18 = true := by decide +kernel

def rootLineW19 : RootLineWitness := ⟨49, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW19 : checkRootLine rootLineW19 = true := by decide +kernel

def rootLineW20 : RootLineWitness := ⟨49, 5, ⟨11, -1, 8, 8, 2, 2, 5, 5, -40⟩, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW20 : checkRootLine rootLineW20 = true := by decide +kernel

def rootLineW21 : RootLineWitness := ⟨49, 7, ⟨16, -2, 10, 10, 4, 4, 7, 7, -56⟩, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW21 : checkRootLine rootLineW21 = true := by decide +kernel

def rootLineW22 : RootLineWitness := ⟨50, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW22 : checkRootLine rootLineW22 = true := by decide +kernel

def rootLineW23 : RootLineWitness := ⟨50, 5, ⟨11, -1, 8, 8, 2, 2, 5, 5, -40⟩, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW23 : checkRootLine rootLineW23 = true := by decide +kernel

def rootLineW24 : RootLineWitness := ⟨50, 7, ⟨16, -2, 10, 10, 4, 4, 7, 7, -56⟩, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
private theorem check_rootLineW24 : checkRootLine rootLineW24 = true := by decide +kernel

def rootLineW25 : RootLineWitness := ⟨85, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩
private theorem check_rootLineW25 : checkRootLine rootLineW25 = true := by decide +kernel

def rootLineW26 : RootLineWitness := ⟨86, 3, ⟨6, 0, 3, 3, 3, 3, 3, 3, -24⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩
private theorem check_rootLineW26 : checkRootLine rootLineW26 = true := by decide +kernel

def all27RootLineWitnesses : List RootLineWitness := [rootLineW0, rootLineW1, rootLineW2, rootLineW3, rootLineW4, rootLineW5, rootLineW6, rootLineW7, rootLineW8, rootLineW9, rootLineW10, rootLineW11, rootLineW12, rootLineW13, rootLineW14, rootLineW15, rootLineW16, rootLineW17, rootLineW18, rootLineW19, rootLineW20, rootLineW21, rootLineW22, rootLineW23, rootLineW24, rootLineW25, rootLineW26]

theorem e8_a7_all_27_root_line_exclusions :
    all27RootLineWitnesses.length = 27 ∧
    (∀ rw ∈ all27RootLineWitnesses, checkRootLine rw = true) := by
  refine ⟨rfl, ?_⟩
  intro rw hrw
  simp only [all27RootLineWitnesses, List.mem_cons, List.not_mem_nil, or_false] at hrw
  rcases hrw with rfl | hrw
  · exact check_rootLineW0
  rcases hrw with rfl | hrw
  · exact check_rootLineW1
  rcases hrw with rfl | hrw
  · exact check_rootLineW2
  rcases hrw with rfl | hrw
  · exact check_rootLineW3
  rcases hrw with rfl | hrw
  · exact check_rootLineW4
  rcases hrw with rfl | hrw
  · exact check_rootLineW5
  rcases hrw with rfl | hrw
  · exact check_rootLineW6
  rcases hrw with rfl | hrw
  · exact check_rootLineW7
  rcases hrw with rfl | hrw
  · exact check_rootLineW8
  rcases hrw with rfl | hrw
  · exact check_rootLineW9
  rcases hrw with rfl | hrw
  · exact check_rootLineW10
  rcases hrw with rfl | hrw
  · exact check_rootLineW11
  rcases hrw with rfl | hrw
  · exact check_rootLineW12
  rcases hrw with rfl | hrw
  · exact check_rootLineW13
  rcases hrw with rfl | hrw
  · exact check_rootLineW14
  rcases hrw with rfl | hrw
  · exact check_rootLineW15
  rcases hrw with rfl | hrw
  · exact check_rootLineW16
  rcases hrw with rfl | hrw
  · exact check_rootLineW17
  rcases hrw with rfl | hrw
  · exact check_rootLineW18
  rcases hrw with rfl | hrw
  · exact check_rootLineW19
  rcases hrw with rfl | hrw
  · exact check_rootLineW20
  rcases hrw with rfl | hrw
  · exact check_rootLineW21
  rcases hrw with rfl | hrw
  · exact check_rootLineW22
  rcases hrw with rfl | hrw
  · exact check_rootLineW23
  rcases hrw with rfl | hrw
  · exact check_rootLineW24
  rcases hrw with rfl | hrw
  · exact check_rootLineW25
  subst hrw
  exact check_rootLineW26

/-- Exact rational reflection matrix of the flagship bypass witness
`c = diag(1⁶, q^{1/3}, q^{-1/3})` at its dominant parameter. -/
def bypassReflMatrix : Fin 9 → Fin 9 → ℚ := ![
  ![(1536154997230936231 / 9373409869824000000 : ℚ), (10334326131419847841 / 65613869088768000000 : ℚ), (9714634134666549859 / 65613869088768000000 : ℚ), (4551858447513773093 / 32806934544384000000 : ℚ), (1062221536691586863 / 8201733636096000000 : ℚ), (15786757313180929337 / 131227738177536000000 : ℚ), (58319941781421773837 / 524910952710144000000 : ℚ), (7873541833463322617 / 74987278958592000000 : ℚ), (-972477166008757219 / 13122773817753600000 : ℚ)],
  ![(10334326131419847841 / 65613869088768000000 : ℚ), (69811748860315133911 / 459297083621376000000 : ℚ), (66035113089877217029 / 459297083621376000000 : ℚ), (31137636087734078003 / 229648541810688000000 : ℚ), (7315618739648302553 / 57412135452672000000 : ℚ), (109555192563460871807 / 918594167242752000000 : ℚ), (408257379008449165067 / 3674376668971008000000 : ℚ), (55472357185342838207 / 524910952710144000000 : ℚ), (-961534581454857089 / 18371883344855040000 : ℚ)],
  ![(9714634134666549859 / 65613869088768000000 : ℚ), (66035113089877217029 / 459297083621376000000 : ℚ), (63062556857565410191 / 459297083621376000000 : ℚ), (30033797411975713817 / 229648541810688000000 : ℚ), (7132492007526590987 / 57412135452672000000 : ℚ), (108096634071709028093 / 918594167242752000000 : ℚ), (408273004013301376673 / 3674376668971008000000 : ℚ), (56023479520115600573 / 524910952710144000000 : ℚ), (-1806708654102993679 / 91859416724275200000 : ℚ)],
  ![(4551858447513773093 / 32806934544384000000 : ℚ), (31137636087734078003 / 229648541810688000000 : ℚ), (30033797411975713817 / 229648541810688000000 : ℚ), (14456782835278430719 / 114824270905344000000 : ℚ), (3473005452496286269 / 28706067726336000000 : ℚ), (53303248040315730811 / 459297083621376000000 : ℚ), (204138571531979905591 / 1837188334485504000000 : ℚ), (28294976823536711611 / 262455476355072000000 : ℚ), (119577588224186747 / 9185941672427520000 : ℚ)],
  ![(1062221536691586863 / 8201733636096000000 : ℚ), (7315618739648302553 / 57412135452672000000 : ℚ), (7132492007526590987 / 57412135452672000000 : ℚ), (3473005452496286269 / 28706067726336000000 : ℚ), (844703594509571959 / 7176516931584000000 : ℚ), (13137307408076103601 / 114824270905344000000 : ℚ), (51034346425176210661 / 459297083621376000000 : ℚ), (7145641209629262961 / 65613869088768000000 : ℚ), (524890244395233397 / 11482427090534400000 : ℚ)],
  ![(15786757313180929337 / 131227738177536000000 : ℚ), (109555192563460871807 / 918594167242752000000 : ℚ), (108096634071709028093 / 918594167242752000000 : ℚ), (53303248040315730811 / 459297083621376000000 : ℚ), (13137307408076103601 / 114824270905344000000 : ℚ), (207169681109612781799 / 1837188334485504000000 : ℚ), (816540738922888241299 / 7348753337942016000000 : ℚ), (115486038532700024359 / 1049821905420288000000 : ℚ), (14405473486759072387 / 183718833448550400000 : ℚ)],
  ![(58319941781421773837 / 524910952710144000000 : ℚ), (408257379008449165067 / 3674376668971008000000 : ℚ), (408273004013301376673 / 3674376668971008000000 : ℚ), (204138571531979905591 / 1837188334485504000000 : ℚ), (51034346425176210661 / 459297083621376000000 : ℚ), (816540738922888241299 / 7348753337942016000000 : ℚ), (3266117174700623078959 / 29395013351768064000000 : ℚ), (466581392111773920979 / 4199287621681152000000 : ℚ), (81652208923422271711 / 734875333794201600000 : ℚ)],
  ![(7873541833463322617 / 74987278958592000000 : ℚ), (55472357185342838207 / 524910952710144000000 : ℚ), (56023479520115600573 / 524910952710144000000 : ℚ), (28294976823536711611 / 262455476355072000000 : ℚ), (7145641209629262961 / 65613869088768000000 : ℚ), (115486038532700024359 / 1049821905420288000000 : ℚ), (466581392111773920979 / 4199287621681152000000 : ℚ), (67099354853303053159 / 599898231668736000000 : ℚ), (2790704442774914087 / 20996438108405760000 : ℚ)],
  ![(-972477166008757219 / 13122773817753600000 : ℚ), (-961534581454857089 / 18371883344855040000 : ℚ), (-1806708654102993679 / 91859416724275200000 : ℚ), (119577588224186747 / 9185941672427520000 : ℚ), (524890244395233397 / 11482427090534400000 : ℚ), (14405473486759072387 / 183718833448550400000 : ℚ), (81652208923422271711 / 734875333794201600000 : ℚ), (2790704442774914087 / 20996438108405760000 : ℚ), (70267645814362475723 / 91859416724275200000 : ℚ)]
]

def bypassReflD : Fin 5 → ℚ := ![(1536154997230936231 / 9373409869824000000 : ℚ), (148997688393632908822871 / 237105523822595007254850000 : ℚ), (6790354206733096286 / 148997688393632908822871 : ℚ), (89621760391 / 33951771033665481430 : ℚ), (100 / 89621760391 : ℚ)]
def bypassReflU : Fin 5 → Fin 9 → ℚ := ![
  ![(1 : ℚ), (10334326131419847841 / 10753084980616553617 : ℚ), (9714634134666549859 / 10753084980616553617 : ℚ), (9103716895027546186 / 10753084980616553617 : ℚ), (8497772293532694904 / 10753084980616553617 : ℚ), (15786757313180929337 / 21506169961233107234 : ℚ), (58319941781421773837 / 86024679844932428936 : ℚ), (7873541833463322617 / 12289239977847489848 : ℚ), (-4862385830043786095 / 10753084980616553617 : ℚ)],
  ![(0 : ℚ), (1 : ℚ), (351506068050753451299143 / 148997688393632908822871 : ℚ), (532210498347163069258226 / 148997688393632908822871 : ℚ), (2802236842431048041177307 / 595990753574531635291484 : ℚ), (13840864829913937402568775 / 2383963014298126541165936 : ℚ), (65730906480540589587858663 / 9535852057192506164663744 : ℚ), (72385944037194089821711437 / 9535852057192506164663744 : ℚ), (4477229318178825467690352 / 148997688393632908822871 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (20634621904731756829 / 6790354206733096286 : ℚ), (38475723520946594375 / 6790354206733096286 : ℚ), (28781786559947185736 / 3395177103366548143 : ℚ), (22131696779793725193 / 1940101201923741796 : ℚ), (184045114620495617781 / 13580708413466192572 : ℚ), (203681397922838284611 / 3395177103366548143 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (316135611334 / 89621760391 : ℚ), (2277160181591 / 358487041564 : ℚ), (14484864788191 / 1433948166256 : ℚ), (19422817847925 / 1433948166256 : ℚ), (5214737471620 / 89621760391 : ℚ)],
  ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (19 / 10 : ℚ), (83 / 20 : ℚ), (133 / 20 : ℚ), (25 : ℚ)]
]

private def bypassScale : ℤ := 6744506124258816599224036918415164038178204776510042979774650739077374239442879282438848367501774366452762579030545846815821009597297592201224623494580174821743656960000000000000000000000
private def checkBypassCols : Bool :=
  (List.finRange 9).all fun j =>
    let ej : Z9 := Z9.ofFn fun i => if i = j then 1 else 0
    match replay9 3 (sysWordRoots 4) ⟨6, 3, 3, 3, 3, 3, 3, 0, -24⟩ ej with
    | none => false
    | some (p', w') =>
      decide (p' = neg9 ⟨6, 3, 3, 3, 3, 3, 3, 0, -24⟩) &&
      (List.finRange 9).all fun i => decide ((w'.atFin i : ℚ) = (bypassScale : ℚ) * bypassReflMatrix i j)

private theorem check_bypass_cols : checkBypassCols = true := by decide +kernel

/-- Flagship reflection-bypass showcase `c = diag(1⁶, q^{1/3}, q^{-1/3})`:
its reflection form matches `long9` (verified via `replay9`) and is positive semidefinite
(rank 5 on `ℚ⁹`, i.e., inertia `(4, 0, 4)` on `SL₉`), while `rootLineW2` certifies
non-unitarity on the 120 unoriented `E₈` root lines. -/
theorem e8_a7_bypass_showcase :
    checkBypassCols = true ∧
    (∀ v : Fin 9 → ℚ, 0 ≤ ∑ i : Fin 9, ∑ j : Fin 9, v i * bypassReflMatrix i j * v j) ∧
    checkRootLine rootLineW2 = true := by
  refine ⟨check_bypass_cols, psd_of_rankOne_sum bypassReflMatrix bypassReflD bypassReflU (by decide +kernel) (by decide +kernel), check_rootLineW2⟩

end DleenMath.ExceptionalUnitarity
