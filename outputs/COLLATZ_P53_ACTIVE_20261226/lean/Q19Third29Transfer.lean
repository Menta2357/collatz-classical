import Third29
import K16Rest28Q19GapSixNeighborUnion
namespace NexoQ19Third29H3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨3672240157245938466437357036616890200639670766857,3385781804771512393992006712805918259396961370112⟩
def B : Prog := ⟨3672240157245938466437357036616890200639670766859,3385781804771512393992006712805918259396961370112⟩
def S : Prog := ⟨3308748001788565376352836542590190879174376207165,3050644375457047048230499334479929615770434142208⟩
def SM : Prog := ⟨3308748001788565376352836542590190879174376207159,3050644375457047048230499334479929615770434142208⟩
def idx (q : Nat) := 298134299970+274877906944*q
def v (q : Nat) := 37266787496+34359738368*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : Third29.Guard (S.at q) := by
  refine ⟨_, 2791756126509102036297705832810473554303379924797+2573981191791883446944483813467440613306303807488*q, 2355544231742054843126189296433837061443476811549+2171796630574401658359408217613153017477193837568*q, 41406050948590807789327546226376042095686115828+38176112646815654150848972575231205385341297926*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 37266787496 34359738368) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 37266787496 34359738368)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 37266787496 34359738368)) 8 (cut high 37266787496 34359738368) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := Third29.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
#print axioms guard
#print axioms bridge
#print axioms result
end NexoQ19Third29H3

namespace NexoQ19Third29H5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨2624465261743259273182479205494994389683375706839,3385781804771512393992006712805918259396961370112⟩
def B : Prog := ⟨2624465261743259273182479205494994389683375706841,3385781804771512393992006712805918259396961370112⟩
def S : Prog := ⟨788228603315621525177776156643035500673490662205,1016881458485682349410166444826643205256811380736⟩
def SM : Prog := ⟨788228603315621525177776156643035500673490662199,1016881458485682349410166444826643205256811380736⟩
def idx (q : Nat) := 213069701354+274877906944*q
def v (q : Nat) := 26633712669+34359738368*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : Third29.Guard (S.at q) := by
  refine ⟨_, 665067884047555661868748632167561203693257746237+857993730597294482314827937822480204435434602496*q, 561151027165125089701756658391379765616186223389+723932210191467219453136072537717672492397945856*q, 9863982899386964467413691260785972442472023458+12725370882271884716949657525077068461780432642*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 26633712669 34359738368) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 26633712669 34359738368)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 26633712669 34359738368)) 8 (cut high 26633712669 34359738368) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := Third29.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
#print axioms guard
#print axioms bridge
#print axioms result
end NexoQ19Third29H5

namespace NexoQ19Third29H4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixSmall (Trail)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨2665860715434986665026666882832966693686351134003,1692890902385756196996003356402959129698480685056⟩
def B : Prog := ⟨2665860715434986665026666882832966693686351134005,1692890902385756196996003356402959129698480685056⟩
def S : Prog := ⟨533774174620634384437254681953951857827030938429,338960486161894116470055481608881068418937126912⟩
def SM : Prog := ⟨533774174620634384437254681953951857827030938423,338960486161894116470055481608881068418937126912⟩
def idx (q : Nat) := 216430430522+137438953472*q
def v (q : Nat) := 27053803815+17179869184*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : Third29.Guard (S.at q) := by
  refine ⟨_, 450371959836160261868933637898646880041557354301+285997910199098160771609312607493401478478200832*q, 380001341111760220951912756976983305035064017693+241310736730489073151045357512572557497465981952*q, 6679711074230160133920341431236034658819484686+4241790294090628238983219175025689487260144214*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 27053803815 17179869184) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 15 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 15 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 27053803815 17179869184)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 27053803815 17179869184)) 8 (cut high 27053803815 17179869184) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := Third29.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
#print axioms guard
#print axioms bridge
#print axioms result
end NexoQ19Third29H4


