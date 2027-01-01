import ThreeRepairTerminal
import FreshThreeRepair
namespace NexoQ19ThreeRepairH3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨6534521182705824900589921426365398890688414247497,433380071010753586430976859239157537202811055374336⟩
def B : Prog := ⟨6534521182705824900589921426365398890688414247499,433380071010753586430976859239157537202811055374336⟩
def S : Prog := ⟨1962569891955547355931265616381075231405945703644,130160826686167340724501304937810330272871856734208⟩
def SM : Prog := ⟨1962569891955547355931265616381075231405945703638,130160826686167340724501304937810330272871856734208⟩
def idx (q : Nat) := 530511299650+35184372088832*q
def v (q : Nat) := 66313912456+4398046511104*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
def b (q : Nat) := 1655918346337493081567005363821532226498766687452+109823197516453693736297976041277466167735629119488*q
def c (q : Nat) := 1397181104722259787572160775724417816108334392540+92663322904507804090001417284827862079026937069568*q
def e (q : Nat) := 1178871557109406695764010654517477532341407143708+78184678700678459700938695834073508629178978152448*q
def parameter (q : Nat) := 4874095052370298296042446336103169201329+323257909929174534292273980721360271853387*q
theorem local_mid (q : Nat) (get : Get (org (idx q))) :
    Converges (S.at q-6) → Converges (S.at q) := by
  let d := NexoThreeRepair.All28.D (parameter q)
  have tr1 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (S.at q) (b q) (by dsimp [S,Prog.at];omega) (by dsimp [S,Prog.at,b];omega))
  have tr2 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (b q) (c q) (by dsimp [b];omega) (by dsimp [b,c];omega))
  have tr3 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (c q) (e q) (by dsimp [c];omega) (by dsimp [c,e];omega))
  have tr4 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (e q) (48*d+2) (by dsimp [e];omega) (by dsimp [e,d,NexoThreeRepair.All28.D,parameter];omega))
  have hp : 15000*d≤org (idx q) := by
    unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
    dsimp [d,NexoThreeRepair.All28.D,parameter];omega
  have pay := NexoThreeRepair.All28.terminal (parameter q) (org (idx q)) hp get
  intro start
  have endL := tr4.1.mp (tr3.1.mp (tr2.1.mp (tr1.1.mp ((Third29.cv _).mpr start))))
  have endR := (Third29.cv _).mpr (pay ((Third29.cv _).mp endL))
  exact (Third29.cv _).mp (tr1.2.mpr (tr2.2.mpr (tr3.2.mpr (tr4.2.mpr endR))))
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 66313912456 4398046511104) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 66313912456 4398046511104)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 66313912456 4398046511104)) 8 (cut high 66313912456 4398046511104) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have mid := local_mid q (by rw [←tv]; exact get)
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19Third29Union.Candidate (org (idx 0)) := NexoThreeRepairFresh.witness3
#print axioms local_mid
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19ThreeRepairH3

namespace NexoQ19ThreeRepairH5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨138108266483591250397864039061652039613354208722919,433380071010753586430976859239157537202811055374336⟩
def B : Prog := ⟨138108266483591250397864039061652039613354208722921,433380071010753586430976859239157537202811055374336⟩
def S : Prog := ⟨373313371013927295444189772455665189535321930124508,1171447440175506066520511744440292972455846710607872⟩
def SM : Prog := ⟨373313371013927295444189772455665189535321930124502,1171447440175506066520511744440292972455846710607872⟩
def idx (q : Nat) := 11212450598314+35184372088832*q
def v (q : Nat) := 1401556324789+4398046511104*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
def b (q : Nat) := 314983156793001155531035120509467503670427878542556+988408777648083243626681784371497195509620662075392*q
def c (q : Nat) := 265767038544094724979310882929863206221923522520284+833969906140570236810012755563450758711242433626112*q
def e (q : Nat) := 224240938771579924201293557472072080249747972126492+703662108306106137308448262506661577662610803372032*q
def parameter (q : Nat) := 927133786216197648257488440612120403685475+2909321189362570808630465826492242446680483*q
theorem local_mid (q : Nat) (get : Get (org (idx q))) :
    Converges (S.at q-6) → Converges (S.at q) := by
  let d := NexoThreeRepair.All28.D (parameter q)
  have tr1 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (S.at q) (b q) (by dsimp [S,Prog.at];omega) (by dsimp [S,Prog.at,b];omega))
  have tr2 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (b q) (c q) (by dsimp [b];omega) (by dsimp [b,c];omega))
  have tr3 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (c q) (e q) (by dsimp [c];omega) (by dsimp [c,e];omega))
  have tr4 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (e q) (48*d+2) (by dsimp [e];omega) (by dsimp [e,d,NexoThreeRepair.All28.D,parameter];omega))
  have hp : 15000*d≤org (idx q) := by
    unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
    dsimp [d,NexoThreeRepair.All28.D,parameter];omega
  have pay := NexoThreeRepair.All28.terminal (parameter q) (org (idx q)) hp get
  intro start
  have endL := tr4.1.mp (tr3.1.mp (tr2.1.mp (tr1.1.mp ((Third29.cv _).mpr start))))
  have endR := (Third29.cv _).mpr (pay ((Third29.cv _).mp endL))
  exact (Third29.cv _).mp (tr1.2.mpr (tr2.2.mpr (tr3.2.mpr (tr4.2.mpr endR))))
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 1401556324789 4398046511104) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 1401556324789 4398046511104)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 1401556324789 4398046511104)) 8 (cut high 1401556324789 4398046511104) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have mid := local_mid q (by rw [←tv]; exact get)
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19Third29Union.Candidate (org (idx 0)) := NexoThreeRepairFresh.witness5
#print axioms local_mid
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19ThreeRepairH5

namespace NexoQ19ThreeRepairH4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨150797717246668111292856671587008100820271620536307,216690035505376793215488429619578768601405527687168⟩
def B : Prog := ⟨150797717246668111292856671587008100820271620536309,216690035505376793215488429619578768601405527687168⟩
def S : Prog := ⟨90580794328801526934121639002901625013592721771741,130160826686167340724501304937810330272871856734208⟩
def SM : Prog := ⟨90580794328801526934121639002901625013592721771735,130160826686167340724501304937810330272871856734208⟩
def idx (q : Nat) := 12242655693370+17592186044416*q
def v (q : Nat) := 1530331961671+2199023255552*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
def b (q : Nat) := 76427545214926288350665132908698246105218858994908+109823197516453693736297976041277466167735629119488*q
def c (q : Nat) := 64485741275094055795873705891714145151278412276956+92663322904507804090001417284827862079026937069568*q
def e (q : Nat) := 54409844200860609577768439346133809971391160358684+78184678700678459700938695834073508629178978152448*q
def parameter (q : Nat) := 224959836226705528632108467327807409101706+323257909929174534292273980721360271853387*q
theorem local_mid (q : Nat) (get : Get (org (idx q))) :
    Converges (S.at q-6) → Converges (S.at q) := by
  let d := NexoThreeRepair.One29.D (parameter q)
  have tr1 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one29 (S.at q) (b q) (by dsimp [S,Prog.at];omega) (by dsimp [S,Prog.at,b];omega))
  have tr2 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (b q) (c q) (by dsimp [b];omega) (by dsimp [b,c];omega))
  have tr3 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (c q) (e q) (by dsimp [c];omega) (by dsimp [c,e];omega))
  have tr4 := NexoGapSixSmall.trail_sound (NexoGapSixSmall.one28 (e q) (48*d+2) (by dsimp [e];omega) (by dsimp [e,d,NexoThreeRepair.One29.D,parameter];omega))
  have hp : 15000*d≤org (idx q) := by
    unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
    dsimp [d,NexoThreeRepair.One29.D,parameter];omega
  have pay := NexoThreeRepair.One29.terminal (parameter q) (org (idx q)) hp get
  intro start
  have endL := tr4.1.mp (tr3.1.mp (tr2.1.mp (tr1.1.mp ((Third29.cv _).mpr start))))
  have endR := (Third29.cv _).mpr (pay ((Third29.cv _).mp endL))
  exact (Third29.cv _).mp (tr1.2.mpr (tr2.2.mpr (tr3.2.mpr (tr4.2.mpr endR))))
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 1530331961671 2199023255552) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 15 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 15 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 1530331961671 2199023255552)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 1530331961671 2199023255552)) 8 (cut high 1530331961671 2199023255552) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have mid := local_mid q (by rw [←tv]; exact get)
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19Third29Union.Candidate (org (idx 0)) := NexoThreeRepairFresh.witness4
#print axioms local_mid
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19ThreeRepairH4



