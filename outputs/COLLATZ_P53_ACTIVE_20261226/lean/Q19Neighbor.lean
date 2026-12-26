import NeighborLocal
import FreshNeighbor

namespace NexoQ19GapSixNeighborH3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixNeighbor (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨64865470158037007332010601754748842008398040072569,54172508876344198303872107404894692150351381921792⟩
def B : Prog := ⟨64865470158037007332010601754748842008398040072571,54172508876344198303872107404894692150351381921792⟩
def S : Prog := ⟨155852911269609669838374594035488459137121413909725,130160826686167340724501304937810330272871856734208⟩
def SM : Prog := ⟨155852911269609669838374594035488459137121413909719,130160826686167340724501304937810330272871856734208⟩
def idx (q : Nat) := 5266164714114+4398046511104*q
def v (q : Nat) := 658270589264+549755813888*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixNeighborLocal.Guard (S.at q) := by
  refine ⟨_, 131500893883733158926128563717443387396946192986332+109823197516453693736297976041277466167735629119488*q, 110953879214399852843920975636592858116173350332220+92663322904507804090001417284827862079026937069568*q, 93617335587149875837058323193375224035521264342813+78184678700678459700938695834073508629178978152448*q, 1645617227117868911198290837383548859999397224776+1374340055285363549430563012708323393872286725336*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 658270589264 549755813888) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 13 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 13 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 658270589264 549755813888)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 658270589264 549755813888)) 8 (cut high 658270589264 549755813888) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixNeighborLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19GapSixSmallUnion.Candidate (org (idx 0)) := NexoGapSixNeighborFresh.witness3
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixNeighborH3

namespace NexoQ19GapSixNeighborH4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixNeighbor (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨131730205259522638783681078895162316469250263214459,433380071010753586430976859239157537202811055374336⟩
def B : Prog := ⟨131730205259522638783681078895162316469250263214461,433380071010753586430976859239157537202811055374336⟩
def S : Prog := ⟨118691053625023686180688232844244989398082867317981,390482480058502022173503914813430990818615570202624⟩
def SM : Prog := ⟨118691053625023686180688232844244989398082867317975,390482480058502022173503914813430990818615570202624⟩
def idx (q : Nat) := 10694641648794+35184372088832*q
def v (q : Nat) := 1336830206099+4398046511104*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixNeighborLocal.Guard (S.at q) := by
  refine ⟨_, 100145576496113735214955696462331709804632419299548+329469592549361081208893928123832398503206887358464*q, 84497830168595964087618868890092380147658603783996+277989968713523412270004251854483586237080811208704*q, 71295044204752844698928420626015445749586946942749+234554036102035379102816087502220525887536934457344*q, 1253233198911671098223351143816677757316958051728+4123020165856090648291689038124970181616860176008*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 1336830206099 4398046511104) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 1336830206099 4398046511104)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 1336830206099 4398046511104)) 8 (cut high 1336830206099 4398046511104) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixNeighborLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19GapSixSmallUnion.Candidate (org (idx 0)) := NexoGapSixNeighborFresh.witness4
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixNeighborH4

namespace NexoQ19GapSixNeighborH5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixNeighbor (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨219643180330138185451478787650557027944187711197911,433380071010753586430976859239157537202811055374336⟩
def B : Prog := ⟨219643180330138185451478787650557027944187711197913,433380071010753586430976859239157537202811055374336⟩
def S : Prog := ⟨65967357153901823490012466084684966751486918937821,130160826686167340724501304937810330272871856734208⟩
def SM : Prog := ⟨65967357153901823490012466084684966751486918937815,130160826686167340724501304937810330272871856734208⟩
def idx (q : Nat) := 17831939907818+35184372088832*q
def v (q : Nat) := 2228992488477+4398046511104*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixNeighborLocal.Guard (S.at q) := by
  refine ⟨_, 55659957598604663569698018258952940696567087853788+109823197516453693736297976041277466167735629119488*q, 46963089223822684886932702905991543712728480376636+92663322904507804090001417284827862079026937069568*q, 39625106532600390373349468076930365007614655317789+78184678700678459700938695834073508629178978152448*q, 696535075768366237031533618539791572399476363008+1374340055285363549430563012708323393872286725336*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 2228992488477 4398046511104) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 2228992488477 4398046511104)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 2228992488477 4398046511104)) 8 (cut high 2228992488477 4398046511104) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixNeighborLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19GapSixSmallUnion.Candidate (org (idx 0)) := NexoGapSixNeighborFresh.witness5
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixNeighborH5

