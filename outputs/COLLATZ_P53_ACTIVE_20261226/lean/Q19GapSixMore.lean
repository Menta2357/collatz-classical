import GapSixLocal
import FreshMore

namespace NexoQ19GapSixLiveH5
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixPortable (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨571700063322122130051027071286741676753779815688136151,887562385430023345010640607721794636191357041406640128⟩
def B : Prog := ⟨571700063322122130051027071286741676753779815688136153,887562385430023345010640607721794636191357041406640128⟩
def S : Prog := ⟨228938239468777056595751258222187020335787925459586268,355425830737694285071704896683514075198455416788877312⟩
def SM : Prog := ⟨228938239468777056595751258222187020335787925459586262,355425830737694285071704896683514075198455416788877312⟩
def idx (q : Nat) := 46414011849278698+72057594037927936*q
def v (q : Nat) := 5801751481159837+9007199254740992*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixLocal.Guard (S.at q) := by
  refine ⟨_, 193166639551780641502665124124970298408321062106525916+299890544684929553029251006576715000948696757915615232*q, 162984352121814916267873698480443689282020896152381244+253032647077909310368430536799103282050462889491300352*q, 137518047102781335601018433092874362831705131128571677+213496295971985980623363265424243394230078063008284672*q, 2417309421728578164861652144210682159151066758119424+3752864577632566065645057400035528414200590951317504*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 5801751481159837 9007199254740992) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 14 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 14 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 5801751481159837 9007199254740992)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 5801751481159837 9007199254740992)) 8 (cut high 5801751481159837 9007199254740992) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19HighThreeUnion.Candidate (org (idx 0)) := NexoGapSixFreshMore.witness5
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixLiveH5

namespace NexoQ19GapSixLiveH3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixPortable (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨3652072491886087033959049753839873593463678770008590281,3550249541720093380042562430887178544765428165626560512⟩
def B : Prog := ⟨3652072491886087033959049753839873593463678770008590283,3550249541720093380042562430887178544765428165626560512⟩
def S : Prog := ⟨1096858869290067307882934208752902709047631671601548508,1066277492213082855215114690050542225595366250366631936⟩
def SM : Prog := ⟨1096858869290067307882934208752902709047631671601548502,1066277492213082855215114690050542225595366250366631936⟩
def idx (q : Nat) := 296496968931272258+288230376151711744*q
def v (q : Nat) := 37062121116409032+36028797018963968*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixLocal.Guard (S.at q) := by
  refine ⟨_, 925474670963494291026225738635261660758939222913806556+899671634054788659087753019730145002846090273746845696*q, 780869253625448308053377966973502026265354969333524284+759097941233727931105291610397309846151388668473901056*q, 658858432746472009920037659633892334661393255375161117+640488887915957941870089796272730182690234189024854016*q, 11581495888121578299375661985752013695219803317141504+11258593732897698196935172200106585242601772853952512*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 37062121116409032 36028797018963968) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 16 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 16 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 37062121116409032 36028797018963968)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 37062121116409032 36028797018963968)) 8 (cut high 37062121116409032 36028797018963968) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c f i
  have eq : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  rw [eq] at b
  have hp : 174*S.at q≤org (T (v q)) := by rw [tv]; exact budget q
  have mid := GapSixLocal.bridge (S.at q) (org (T (v q))) (guard q) hp get
  intro start
  exact i (Q19AsyncRestore.restore _ get (f (c (mid (b (a start))))))
theorem transfer (q : Nat) (get : Get (org (idx q))) : Transfer (org (idx q)) := by
  rw [←tv] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)
theorem result (q : Nat) : LiveNow (org (idx q)) ∧ ¬K17FirstTwo.Candidate (org (idx q)) ∧ (Get (org (idx q)) → Transfer (org (idx q))) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2,transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19HighThreeUnion.Candidate (org (idx 0)) := NexoGapSixFreshMore.witness3
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixLiveH3

