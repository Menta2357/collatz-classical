import TailVecinos6D1
namespace TailVecinos6D1Direct
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem r126 (u outer : Nat) (slack : Slack 1048576 outer ((⟨145214,147456⟩ : Prog).at u)) (get : Get outer) :
    Transfer ((⟨145214,147456⟩ : Prog).at u) := by
  let p : Prog := ⟨774478,786432⟩
  have pm := shift_meet (xp p) 18 (yp p) 18 (by decide +kernel) u
  rw [xp_at,yp_at] at pm
  have h : p.at u = (⟨334,6144⟩ : Prog).at (126+128*u) := by
    unfold p Prog.at
    dsimp only
    omega
  rw [h] at pm
  have eq : (⟨145214,147456⟩ : Prog).at u = (⟨62,1152⟩ : Prog).at (126+128*u) := by unfold Prog.at; dsimp only; omega
  rw [eq] at slack ⊢
  exact TailVecinos6D1.branch (126+128*u) outer slack get pm

#print axioms r126

theorem r222 (u outer : Nat) (slack : Slack 1048576 outer ((⟨255806,294912⟩ : Prog).at u)) (get : Get outer) :
    Transfer ((⟨255806,294912⟩ : Prog).at u) := by
  let p : Prog := ⟨1364302,1572864⟩
  have pm := shift_meet (xp p) 19 (yp p) 19 (by decide +kernel) u
  rw [xp_at,yp_at] at pm
  have h : p.at u = (⟨334,6144⟩ : Prog).at (222+256*u) := by
    unfold p Prog.at
    dsimp only
    omega
  rw [h] at pm
  have eq : (⟨255806,294912⟩ : Prog).at u = (⟨62,1152⟩ : Prog).at (222+256*u) := by unfold Prog.at; dsimp only; omega
  rw [eq] at slack ⊢
  exact TailVecinos6D1.branch (222+256*u) outer slack get pm

#print axioms r222

theorem r242 (u outer : Nat) (slack : Slack 1048576 outer ((⟨278846,589824⟩ : Prog).at u)) (get : Get outer) :
    Transfer ((⟨278846,589824⟩ : Prog).at u) := by
  let p : Prog := ⟨1487182,3145728⟩
  have pm := shift_meet (xp p) 20 (yp p) 20 (by decide +kernel) u
  rw [xp_at,yp_at] at pm
  have h : p.at u = (⟨334,6144⟩ : Prog).at (242+512*u) := by
    unfold p Prog.at
    dsimp only
    omega
  rw [h] at pm
  have eq : (⟨278846,589824⟩ : Prog).at u = (⟨62,1152⟩ : Prog).at (242+512*u) := by unfold Prog.at; dsimp only; omega
  rw [eq] at slack ⊢
  exact TailVecinos6D1.branch (242+512*u) outer slack get pm

#print axioms r242

theorem r286 (u outer : Nat) (slack : Slack 1048576 outer ((⟨329534,589824⟩ : Prog).at u)) (get : Get outer) :
    Transfer ((⟨329534,589824⟩ : Prog).at u) := by
  let p : Prog := ⟨1757518,3145728⟩
  have pm := shift_meet (xp p) 20 (yp p) 20 (by decide +kernel) u
  rw [xp_at,yp_at] at pm
  have h : p.at u = (⟨334,6144⟩ : Prog).at (286+512*u) := by
    unfold p Prog.at
    dsimp only
    omega
  rw [h] at pm
  have eq : (⟨329534,589824⟩ : Prog).at u = (⟨62,1152⟩ : Prog).at (286+512*u) := by unfold Prog.at; dsimp only; omega
  rw [eq] at slack ⊢
  exact TailVecinos6D1.branch (286+512*u) outer slack get pm

#print axioms r286
end TailVecinos6D1Direct
