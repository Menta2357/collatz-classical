import SmallLocal
import FreshSmall

namespace NexoQ19GapSixSmallH3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨11587543264641905188398908659160739141858861097337,54172508876344198303872107404894692150351381921792⟩
def B : Prog := ⟨11587543264641905188398908659160739141858861097339,54172508876344198303872107404894692150351381921792⟩
def S : Prog := ⟨27841505624749343240143520402619730045069331418332,130160826686167340724501304937810330272871856734208⟩
def SM : Prog := ⟨27841505624749343240143520402619730045069331418326,130160826686167340724501304937810330272871856734208⟩
def idx (q : Nat) := 940745689730+4398046511104*q
def v (q : Nat) := 117593211216+549755813888*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixSmallLocal.Guard (S.at q) := by
  refine ⟨_, 23491270370882258358871095339710397225527248384220+109823197516453693736297976041277466167735629119488*q, 19820759375431905490297486692880647659038615824188+92663322904507804090001417284827862079026937069568*q, 16723765723020670257438504397118046462313832101661+78184678700678459700938695834073508629178978152448*q, 293972444349972719369036210105590660470360329912+1374340055285363549430563012708323393872286725336*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 117593211216 549755813888) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 13 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 13 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 117593211216 549755813888)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 117593211216 549755813888)) 8 (cut high 117593211216 549755813888) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixSmallLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19GapSixUnion.Candidate (org (idx 0)) := NexoGapSixSmallFresh.witness3
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixSmallH3

namespace NexoQ19GapSixSmallH4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨15892512020278981491173904451785331887056305080947,108345017752688396607744214809789384300702763843584⟩
def B : Prog := ⟨15892512020278981491173904451785331887056305080949,108345017752688396607744214809789384300702763843584⟩
def S : Prog := ⟨6364182822573876804418456244394748688414087990492,43386942228722446908167101645936776757623952244736⟩
def SM : Prog := ⟨6364182822573876804418456244394748688414087990486,43386942228722446908167101645936776757623952244736⟩
def idx (q : Nat) := 1290248661050+8796093022208*q
def v (q : Nat) := 161281082631+1099511627776*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixSmallLocal.Guard (S.at q) := by
  refine ⟨_, 5369779256546708553728072456208069205849386741980+36607732505484564578765992013759155389245209706496*q, 4530751247711285342208061134925558392435420063548+30887774301502601363333805761609287359675645689856*q, 3822821365256397007488051582593439893617385678621+26061559566892819900312898611357836209726326050816*q, 67198031811147603647250906725275310629993107632+458113351761787849810187670902774464624095575112*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 161281082631 1099511627776) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 14 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 14 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 161281082631 1099511627776)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 161281082631 1099511627776)) 8 (cut high 161281082631 1099511627776) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixSmallLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19GapSixUnion.Candidate (org (idx 0)) := NexoGapSixSmallFresh.witness4
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixSmallH4

namespace NexoQ19GapSixSmallH5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨454482828402876826140027799693365207231553490217815,433380071010753586430976859239157537202811055374336⟩
def B : Prog := ⟨454482828402876826140027799693365207231553490217817,433380071010753586430976859239157537202811055374336⟩
def S : Prog := ⟨136498802359830086805941271688301198943155934874844,130160826686167340724501304937810330272871856734208⟩
def SM : Prog := ⟨136498802359830086805941271688301198943155934874838,130160826686167340724501304937810330272871856734208⟩
def idx (q : Nat) := 36897619461866+35184372088832*q
def v (q : Nat) := 4612202432733+4398046511104*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixSmallLocal.Guard (S.at q) := by
  refine ⟨_, 115170864491106635742512947987004136608287820050652+109823197516453693736297976041277466167735629119488*q, 97175416914371223907745299864034740263242848167740+92663322904507804090001417284827862079026937069568*q, 81991758021500720172160096760279312097111153141533+78184678700678459700938695834073508629178978152448*q, 1441261371471692346776251700864284782957031988816+1374340055285363549430563012708323393872286725336*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 4612202432733 4398046511104) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 4612202432733 4398046511104)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 4612202432733 4398046511104)) 8 (cut high 4612202432733 4398046511104) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixSmallLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19GapSixUnion.Candidate (org (idx 0)) := NexoGapSixSmallFresh.witness5
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixSmallH5

