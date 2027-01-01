import Shadow1175DifferenceFourProgression

namespace Shadow1175DifferenceFourSelectorV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175Cut19BarrierV2 (root)
open Shadow1175Inverse1607 (z)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def param (w : Nat) : Nat := 7350593136+50031545098999707*w

def leftClass (r : Nat) : Prog :=
  ⟨27*param r+22,27*50031545098999707*65536⟩

def rightClass (r : Nat) : Prog :=
  ⟨27*param r+26,27*50031545098999707*65536⟩

def Guard (w : Nat) : Prop :=
  meet (leftClass (w%65536)) 16 (rightClass (w%65536)) 16 = true

theorem guardPeriodic {w w' : Nat} (eq : w%65536=w'%65536) :
    Guard w ↔ Guard w' := by
  unfold Guard
  rw [eq]

private theorem leftAt (r q : Nat) :
    (leftClass r).at q = 27*param (r+65536*q)+22 := by
  dsimp [leftClass,Prog.at,param]
  omega

private theorem rightAt (r q : Nat) :
    (rightClass r).at q = 27*param (r+65536*q)+26 := by
  dsimp [rightClass,Prog.at,param]
  omega

theorem cutMeet (w : Nat) (g : Guard w) :
    orbit (27*param w+22) 16 = orbit (27*param w+26) 16 := by
  have H := meet_sound (leftClass (w%65536)) 16 (rightClass (w%65536)) 16 g (w/65536)
  rwa [leftAt,rightAt,Nat.mod_add_div] at H

def index (w : Nat) : Nat := 1803397266583+2507653251072*(19+256*(65536*(8*w)))

theorem transfer (w : Nat) (g : Guard w) : Transfer (index w) := by
  have inv := Shadow1175DifferenceFourProgression.inverseOfMeet (param w) 16 (cutMeet w g)
  have e : z.at (8*w)=8*param w+7 := by
    dsimp [z,Prog.at,param]
    omega
  rw [←e] at inv
  have eq : root.at (65536*(8*w))=index w := by
    dsimp [root,Prog.at,index]
    omega
  rw [←eq]
  exact Shadow1175DifferenceFourProgression.bridge _ inv

theorem witness (q : Nat) : Guard (137+65536*q) := by
  have H : Guard 137 := by
    unfold Guard
    decide +kernel
  exact (guardPeriodic (w:=137) (w':=137+65536*q) (by omega)).mp H

theorem zeroVeto : ¬Guard 0 := by
  unfold Guard
  decide +kernel

end Shadow1175DifferenceFourSelectorV2
