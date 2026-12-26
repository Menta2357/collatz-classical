import LastEvenCommon
namespace NexoR7
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace R36
def S : Prog := ⟨36,128⟩
def SM : Prog := ⟨30,128⟩
def B : Prog := ⟨26,81⟩
def BM : Prog := ⟨20,81⟩
theorem smaller (q : Nat) : B.at q < S.at q := by dsimp [B,S,Prog.at]; omega
theorem bridge (q org : Nat) (g : LastEvenCommon.Guard (B.at q))
    (h : 174*S.at q≤org) (get : Get org) :
    Converges (S.at q-6) → Converges (S.at q) := by
  have a := shift_meet SM 7 BM 0 (by decide +kernel) q
  have b := shift_meet B 0 S 7 (by decide +kernel) q
  have hb : 174*B.at q≤org := by dsimp [B,S,Prog.at] at h ⊢; omega
  have eq1 : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  have eq2 : BM.at q=B.at q-6 := by dsimp [BM,B,Prog.at]; omega
  rw [eq1,eq2] at a
  exact fun hs => b (LastEvenCommon.bridge (B.at q) org g hb get (a hs))
#print axioms bridge
end R36

namespace R120
def S : Prog := ⟨120,128⟩
def SM : Prog := ⟨114,128⟩
def B : Prog := ⟨80,81⟩
def BM : Prog := ⟨74,81⟩
theorem smaller (q : Nat) : B.at q < S.at q := by dsimp [B,S,Prog.at]; omega
theorem bridge (q org : Nat) (g : LastEvenCommon.Guard (B.at q))
    (h : 174*S.at q≤org) (get : Get org) :
    Converges (S.at q-6) → Converges (S.at q) := by
  have a := shift_meet SM 7 BM 0 (by decide +kernel) q
  have b := shift_meet B 0 S 7 (by decide +kernel) q
  have hb : 174*B.at q≤org := by dsimp [B,S,Prog.at] at h ⊢; omega
  have eq1 : SM.at q=S.at q-6 := by dsimp [SM,S,Prog.at]; omega
  have eq2 : BM.at q=B.at q-6 := by dsimp [BM,B,Prog.at]; omega
  rw [eq1,eq2] at a
  exact fun hs => b (LastEvenCommon.bridge (B.at q) org g hb get (a hs))
#print axioms bridge
end R120
end NexoR7
