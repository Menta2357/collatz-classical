import LastThreeOneRestricted
import FreshLastThreeAgainstRepair
namespace NexoQ19LastThreeH3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨1354706919498675762621410951009384205708612416633,1692890902385756196996003356402959129698480685056⟩
def B : Prog := ⟨1354706919498675762621410951009384205708612416635,1692890902385756196996003356402959129698480685056⟩
def S : Prog := ⟨2441225857222818149018301246525669188320552203068,3050644375457047048230499334479929615770434142208⟩
def SM : Prog := ⟨2441225857222818149018301246525669188320552203062,3050644375457047048230499334479929615770434142208⟩
def idx (q : Nat) := 109983166082+137438953472*q
def v (q : Nat) := 13747895760+17179869184*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : NexoLastThreeOne.R28A.Guard (S.at q) := by
  refine ⟨_, 2059784317031752813234191676756033377645465921341+2573981191791883446944483813467440613306303807488*q, 1737943017495541436166349227262903162388361871133+2171796630574401658359408217613153017477193837568*q, 30549779604413814307611607510480719651357923516+38176112646815654150848972575231205385341297926*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 13747895760 17179869184) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 15 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 15 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 13747895760 17179869184)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 13747895760 17179869184)) 8 (cut high 13747895760 17179869184) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := NexoLastThreeOne.R28A.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19ThreeRepairUnion.Candidate (org (idx 0)) := NexoLastThreeRepairFresh.witness3
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19LastThreeH3

namespace NexoQ19LastThreeH5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨3079967487760498230223571209482875377780702960391,3385781804771512393992006712805918259396961370112⟩
def B : Prog := ⟨3079967487760498230223571209482875377780702960393,3385781804771512393992006712805918259396961370112⟩
def S : Prog := ⟨8325302132481521301108016495456892769587985036092,9151933126371141144691498003439788847311302426624⟩
def SM : Prog := ⟨8325302132481521301108016495456892769587985036086,9151933126371141144691498003439788847311302426624⟩
def idx (q : Nat) := 250050081578+274877906944*q
def v (q : Nat) := 31256260197+34359738368*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : NexoLastThreeOne.R28A.Guard (S.at q) := by
  refine ⟨_, 7024473674281283597809888918041753274339862374205+7721943575375650340833451440402321839918911422464*q, 5926899662674833035652093774597729325224258878237+6515389891723204975078224652839459052431581512704*q, 104183783132956049454821960881600710794957675594+114528337940446962452546917725693616156023893778*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 31256260197 34359738368) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 31256260197 34359738368)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 31256260197 34359738368)) 8 (cut high 31256260197 34359738368) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := NexoLastThreeOne.R28A.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19ThreeRepairUnion.Candidate (org (idx 0)) := NexoLastThreeRepairFresh.witness5
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19LastThreeH5

namespace NexoQ19LastThreeH4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨412933552685315657684560833180529639053326914835,3385781804771512393992006712805918259396961370112⟩
def B : Prog := ⟨412933552685315657684560833180529639053326914837,3385781804771512393992006712805918259396961370112⟩
def S : Prog := ⟨41339981676763245087713678382834700955640836924,338960486161894116470055481608881068418937126912⟩
def SM : Prog := ⟨41339981676763245087713678382834700955640836918,338960486161894116470055481608881068418937126912⟩
def idx (q : Nat) := 33524402106+274877906944*q
def v (q : Nat) := 4190550263+34359738368*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : NexoLastThreeOne.R28B.Guard (S.at q) := by
  refine ⟨_, 34880609539768988042758416135516778931321956157+285997910199098160771609312607493401478478200832*q, 29430514299180083661077413614342282223302900509+241310736730489073151045357512572557497465981952*q, 517333259165274908104876411189610429706496298+4241790294090628238983219175025689487260144214*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 4190550263 34359738368) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 4190550263 34359738368)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 4190550263 34359738368)) 8 (cut high 4190550263 34359738368) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := NexoLastThreeOne.R28B.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19ThreeRepairUnion.Candidate (org (idx 0)) := NexoLastThreeRepairFresh.witness4
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19LastThreeH4


