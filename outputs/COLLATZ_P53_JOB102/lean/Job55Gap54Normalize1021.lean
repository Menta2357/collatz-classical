import Job54Offset17Delta1021
namespace Gap54Normalize1021
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def t (u : Nat) := 1044+2048*u
def Z : Prog := ⟨Q19Second.z.at 1044,Q19Second.z.d*2048⟩
def V : Prog := ⟨Q19Second.highZ.at 1044,Q19Second.highZ.d*2048⟩
def W : Prog := ⟨6107926523040768758107271448631170712203,11972515182562019788602740026717047105681⟩
def L : Prog := ⟨27*W.a-1,27*W.d⟩
def R : Prog := ⟨27*W.a-55,27*W.d⟩
theorem Zat (u : Nat) : Z.at u=Q19Second.z.at (t u) := by
  dsimp [Z,Prog.at,Q19Second.z,t];omega
theorem Vat (u : Nat) : V.at u=Q19Second.highZ.at (t u) := by
  dsimp [V,Prog.at,Q19Second.highZ,Q19Second.z,t];omega
theorem diff54 (u : Nat) : L.at u=R.at u+54 := by dsimp [L,R,W,Prog.at];omega
theorem left (u : Nat) : Converges (Q19Second.z.at (t u)) ↔ Converges (L.at u) := by
  have a := shift_meet Z 11 L 0 (by decide +kernel) u
  have b := shift_meet L 0 Z 11 (by decide +kernel) u
  rw [Zat] at a b
  exact ⟨a,b⟩
theorem right (u : Nat) : Converges (Q19Second.highZ.at (t u)) ↔ Converges (R.at u) := by
  have a := shift_meet V 11 R 0 (by decide +kernel) u
  have b := shift_meet R 0 V 11 (by decide +kernel) u
  rw [Vat] at a b
  exact ⟨a,b⟩
theorem reformulation (u : Nat) :
    (Converges (Q19Second.z.at (t u)) → Converges (Q19Second.highZ.at (t u))) ↔
    (Converges (R.at u+54) → Converges (R.at u)) := by
  rw [←diff54]
  exact ⟨fun h a => (right u).mp (h ((left u).mpr a)),
         fun h a => (right u).mpr (h ((left u).mp a))⟩

theorem paid (u : Nat) (h : Converges (R.at u+54) → Converges (R.at u)) (get : Get (Q19Second.org (t u))) :
    Transfer (Q19Second.org (t u)) := by
  have l := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t u)
  have r := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t u)
  exact Q19Last.transfer_of_bridge _ get (fun x => r ((reformulation u).mpr h (l x)))
end Gap54Normalize1021
