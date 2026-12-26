import NexoR7
import FreshR7
namespace NexoQ19R7H3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨403205166652846695618359582188554255892899307412345,1733520284043014345723907436956630148811244221497344⟩
def B : Prog := ⟨403205166652846695618359582188554255892899307412347,1733520284043014345723907436956630148811244221497344⟩
def S : Prog := ⟨1291713426957679282203152938837453355914703298795128,5553528605276473204245389010679907424975865887326208⟩
def SM : Prog := ⟨1291713426957679282203152938837453355914703298795122,5553528605276473204245389010679907424975865887326208⟩
def endS : Prog := ⟨817412402996656420769182719108075951789773181268796,3514342320526518199561535233320878917367540131823616⟩
def ix (q : Nat) := 10091511148106869392212132334667604343083619521836+43386942228722446908167101645936776757623952244736*q
def idx (q : Nat) := 32734593860226+140737488355328*q
def v (q : Nat) := 4091824232528+17592186044416*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem scaleS (q : Nat) : NexoR7.R120.S.at (ix q)=S.at q := by dsimp [NexoR7.R120.S,ix,S,Prog.at]; omega
theorem scaleB (q : Nat) : NexoR7.R120.B.at (ix q)=endS.at q := by dsimp [NexoR7.R120.B,ix,endS,Prog.at]; omega
theorem guard (q : Nat) : LastEvenCommon.Guard (NexoR7.R120.B.at (ix q)) := by
  rw [scaleB]
  refine ⟨endS.at q, Trail.stop _, ?_, ?_⟩
  · dsimp [endS,Prog.at]; omega
  · left; dsimp [endS,Prog.at]; omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]; omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 4091824232528 17592186044416) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 11 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 11 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 4091824232528 17592186044416)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 4091824232528 17592186044416)) 8 (cut high 4091824232528 17592186044416) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*NexoR7.R120.S.at (ix q)≤org (T (v q)) := by rw [scaleS,tv]; exact budget q
  have mid := NexoR7.R120.bridge (ix q) (org (T (v q))) (guard q) hp get
  rw [scaleS] at mid
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19LastThreeOneUnion.Candidate (org (idx 0)) := NexoR7Fresh.witness3
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19R7H3

namespace NexoQ19R7H4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨307820355908193291384170172922709237480608470741827,13868162272344114765791259495653041190489953771978752⟩
def B : Prog := ⟨307820355908193291384170172922709237480608470741829,13868162272344114765791259495653041190489953771978752⟩
def S : Prog := ⟨123267172553323741746309845248162555365617198274980,5553528605276473204245389010679907424975865887326208⟩
def SM : Prog := ⟨123267172553323741746309845248162555365617198274974,5553528605276473204245389010679907424975865887326208⟩
def endS : Prog := ⟨78005007631400180323836698946102867067304633283389,3514342320526518199561535233320878917367540131823616⟩
def ix (q : Nat) := 963024785572841732393045666001269963793884361523+43386942228722446908167101645936776757623952244736*q
def idx (q : Nat) := 24990687535610+1125899906842624*q
def v (q : Nat) := 3123835941951+140737488355328*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem scaleS (q : Nat) : NexoR7.R36.S.at (ix q)=S.at q := by dsimp [NexoR7.R36.S,ix,S,Prog.at]; omega
theorem scaleB (q : Nat) : NexoR7.R36.B.at (ix q)=endS.at q := by dsimp [NexoR7.R36.B,ix,endS,Prog.at]; omega
theorem guard (q : Nat) : LastEvenCommon.Guard (NexoR7.R36.B.at (ix q)) := by
  rw [scaleB]
  refine ⟨endS.at q, Trail.stop _, ?_, ?_⟩
  · dsimp [endS,Prog.at]; omega
  · right; dsimp [endS,Prog.at]; omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]; omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 3123835941951 140737488355328) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 14 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 14 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 3123835941951 140737488355328)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 3123835941951 140737488355328)) 8 (cut high 3123835941951 140737488355328) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*NexoR7.R36.S.at (ix q)≤org (T (v q)) := by rw [scaleS,tv]; exact budget q
  have mid := NexoR7.R36.bridge (ix q) (org (T (v q))) (guard q) hp get
  rw [scaleS] at mid
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19LastThreeOneUnion.Candidate (org (idx 0)) := NexoR7Fresh.witness4
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19R7H4

namespace NexoQ19R7H5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨289469556441878641717417701144046501482529538119991,866760142021507172861953718478315074405622110748672⟩
def B : Prog := ⟨289469556441878641717417701144046501482529538119993,866760142021507172861953718478315074405622110748672⟩
def S : Prog := ⟨618232343689832606871086437892607127678019628777764,1851176201758824401415129670226635808325288629108736⟩
def SM : Prog := ⟨618232343689832606871086437892607127678019628777758,1851176201758824401415129670226635808325288629108736⟩
def endS : Prog := ⟨391225154991222196535609386478915447983746796335932,1171447440175506066520511744440292972455846710607872⟩
def ix (q : Nat) := 4829940185076817241180362796035993184984528349826+14462314076240815636055700548645592252541317414912*q
def idx (q : Nat) := 23500860476778+70368744177664*q
def v (q : Nat) := 2937607559597+8796093022208*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem scaleS (q : Nat) : NexoR7.R36.S.at (ix q)=S.at q := by dsimp [NexoR7.R36.S,ix,S,Prog.at]; omega
theorem scaleB (q : Nat) : NexoR7.R36.B.at (ix q)=endS.at q := by dsimp [NexoR7.R36.B,ix,endS,Prog.at]; omega
theorem guard (q : Nat) : LastEvenCommon.Guard (NexoR7.R36.B.at (ix q)) := by
  rw [scaleB]
  refine ⟨endS.at q, Trail.stop _, ?_, ?_⟩
  · dsimp [endS,Prog.at]; omega
  · left; dsimp [endS,Prog.at]; omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]; omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 2937607559597 8796093022208) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 10 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 10 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 2937607559597 8796093022208)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 2937607559597 8796093022208)) 8 (cut high 2937607559597 8796093022208) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*NexoR7.R36.S.at (ix q)≤org (T (v q)) := by rw [scaleS,tv]; exact budget q
  have mid := NexoR7.R36.bridge (ix q) (org (T (v q))) (guard q) hp get
  rw [scaleS] at mid
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19LastThreeOneUnion.Candidate (org (idx 0)) := NexoR7Fresh.witness5
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19R7H5

