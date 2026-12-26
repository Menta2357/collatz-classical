import GapSixLocal
import Fresh
namespace NexoQ19GapSixLive
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Q19Second (org)
open Rest28Triple (Get)
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high)
open NexoGapSixPortable (Trail DP)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def A : Prog := ⟨1389649090208001653872418473054810428372700705362889331,887562385430023345010640607721794636191357041406640128⟩
def B : Prog := ⟨1389649090208001653872418473054810428372700705362889333,887562385430023345010640607721794636191357041406640128⟩
def S : Prog := ⟨556487285208416677920955664167029493441973225578974428,355425830737694285071704896683514075198455416788877312⟩
def SM : Prog := ⟨556487285208416677920955664167029493441973225578974422,355425830737694285071704896683514075198455416788877312⟩
def idx (q : Nat) := 112819979351500858+72057594037927936*q
def v (q : Nat) := 14102497418937607+9007199254740992*q
theorem tv (q : Nat) : T (v q) = idx q := by unfold T v idx; omega
theorem guard (q : Nat) : GapSixLocal.Guard (S.at q) := by
  refine ⟨_, 469536146894601571995806341640931135091664909082259676+299890544684929553029251006576715000948696757915615232*q, 396171123942320076371461600759535645233592267038156604+253032647077909310368430536799103282050462889491300352*q, 334269385826332564438420725640858200665843475313444637+213496295971985980623363265424243394230078063008284672*q, 5875829047728502109269114317905710558579279839494144+3752864577632566065645057400035528414200590951317504*q, Trail.stop _, ?_⟩
  dsimp [S,Prog.at]
  repeat' constructor <;> omega
theorem budget (q : Nat) : 174*S.at q≤org (idx q) := by
  unfold org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad idx
  dsimp [S,Prog.at]
  omega
theorem bridge (q : Nat) (get : Get (org (T (v q)))) :
    Converges (low.at (v q)) → Converges (high.at (v q)) := by
  have a := shift_meet (cut low 14102497418937607 9007199254740992) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 14 SM 0 (by decide +kernel) q
  have c := shift_meet S 0 B 14 (by decide +kernel) q
  have f := shift_meet B 0 (xp (cut W 14102497418937607 9007199254740992)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 14102497418937607 9007199254740992)) 8 (cut high 14102497418937607 9007199254740992) 0 (by decide +kernel) q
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
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).1,(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u (idx q)))).2, transfer q⟩
theorem actual_new : LiveNow (org (idx 0)) ∧ ¬K16Rest28Q19HighThreeUnion.Candidate (org (idx 0)) := NexoGapSixFresh.witness
#print axioms guard
#print axioms bridge
#print axioms result
#print axioms actual_new
end NexoQ19GapSixLive

