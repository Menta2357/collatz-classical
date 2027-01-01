import ThreeRepairFull
import FreshThreeFull
namespace NexoQ19ThreeFullH3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨331569574440771014723822565855733551792796705778249,54172508876344198303872107404894692150351381921792⟩
def B : Prog := ⟨331569574440771014723822565855733551792796705778251,54172508876344198303872107404894692150351381921792⟩
def S : Prog := ⟨99583189906581052899307244319738822936059838254300,16270103335770917590562663117226291284108982091776⟩
def SM : Prog := ⟨99583189906581052899307244319738822936059838254294,16270103335770917590562663117226291284108982091776⟩
def idx (q : Nat) := 26918790366274+4398046511104*q
def v (q : Nat) := 3364848795784+549755813888*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : ThreeRepairFull.All28.Guard (S.at q) := by
  refine ⟨_, 84023316483677763383790487394779631852300488527068+13727899689556711717037247005159683270966953639936*q, 70894673283103112855073223739345314375378537194716+11582915363063475511250177160603482759878367133696*q, 59817380582618251471468032530072609004225640758044+9773084837584807462617336979259188578647372269056*q, 1051477393053836451646899009317682580152403841450+171792506910670443678820376588540424234035840667*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 3364848795784 549755813888) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 3364848795784 549755813888)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 3364848795784 549755813888)) 8 (cut high 3364848795784 549755813888) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := ThreeRepairFull.All28.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19Third29Union.Candidate (org (idx 0)) := NexoThreeFullFresh.witness3
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19ThreeFullH3

namespace NexoQ19ThreeFullH4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨33995707845906495241418111081391688891602106488083,54172508876344198303872107404894692150351381921792⟩
def B : Prog := ⟨33995707845906495241418111081391688891602106488085,54172508876344198303872107404894692150351381921792⟩
def S : Prog := ⟨3403409411270027393782718304519819195828268747997,5423367778590305863520887705742097094702994030592⟩
def SM : Prog := ⟨3403409411270027393782718304519819195828268747991,5423367778590305863520887705742097094702994030592⟩
def idx (q : Nat) := 2759973783482+4398046511104*q
def v (q : Nat) := 344996722935+549755813888*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : ThreeRepairFull.One29.Guard (S.at q) := by
  refine ⟨_, 2871626690759085613504168569438597446480101756124+4575966563185570572345749001719894423655651213312*q, 2422935020327978486394142230463816595467585856732+3860971787687825170416725720201160919959455711232*q, 2044351423401731847895057506953845252425775566620+3257694945861602487539112326419729526215790756352*q, 35935864864483567638780307739423061077796836132+57264168970223481226273458862846808078011946889*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 344996722935 549755813888) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 344996722935 549755813888)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 344996722935 549755813888)) 8 (cut high 344996722935 549755813888) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := ThreeRepairFull.One29.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19Third29Union.Candidate (org (idx 0)) := NexoThreeFullFresh.witness4
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19ThreeFullH4

namespace NexoQ19ThreeFullH5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨9396457228368750647540866959422003097180144429911,54172508876344198303872107404894692150351381921792⟩
def B : Prog := ⟨9396457228368750647540866959422003097180144429913,54172508876344198303872107404894692150351381921792⟩
def S : Prog := ⟨2822120172515596298149824285313465682400463604957,16270103335770917590562663117226291284108982091776⟩
def SM : Prog := ⟨2822120172515596298149824285313465682400463604951,16270103335770917590562663117226291284108982091776⟩
def idx (q : Nat) := 762860291818+4398046511104*q
def v (q : Nat) := 95357536477+549755813888*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : ThreeRepairFull.One29.Guard (S.at q) := by
  refine ⟨_, 2381163895560034376563914240733236669525391166684+13727899689556711717037247005159683270966953639936*q, 2009107036878779005225802640618668439912048796892+11582915363063475511250177160603482759878367133696*q, 1695184062366469785659270978022001496175791172380+9773084837584807462617336979259188578647372269056*q, 29798157346285601701041872660542995049965079202+171792506910670443678820376588540424234035840667*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 95357536477 549755813888) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 95357536477 549755813888)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 95357536477 549755813888)) 8 (cut high 95357536477 549755813888) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := ThreeRepairFull.One29.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19Third29Union.Candidate (org (idx 0)) := NexoThreeFullFresh.witness5
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19ThreeFullH5


