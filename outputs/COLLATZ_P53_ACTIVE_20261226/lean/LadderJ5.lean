import TailJ3Full
import TailJ5
namespace LadderJ5
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
set_option maxHeartbeats 600000

private def j3 : Prog := ⟨177,1152⟩
private def j5 : Prog := ⟨1599,10368⟩

theorem link (d : Nat) (hd : d%512=79)
    (a : Transfer (TailJ3.J d)) (b : Transfer (TailJ5.J d)) :
    Converges d → Converges (2187*d-1) := by
  let u := d/512
  have rep : d=79+512*u := by dsimp [u];omega
  have eq3 : TailJ3.J d=j3.at u := by dsimp [TailJ3.J,j3,Prog.at];omega
  have eq5 : TailJ5.J d=j5.at u := by dsimp [TailJ5.J,j5,Prog.at];omega
  have first := shift_meet ⟨79,512⟩ 9 (xp j3) 7 (by decide +kernel) u
  have last := shift_meet (yp j5) 0 ⟨172772,1119744⟩ 2 (by decide +kernel) u
  rw [xp_at] at first
  rw [yp_at] at last
  rw [show (Prog.mk 79 512).at u=d by dsimp [Prog.at];omega,
      ←eq3] at first
  rw [←eq5,show (Prog.mk 172772 1119744).at u=2187*d-1 by dsimp [Prog.at];omega] at last
  have mid : 27*TailJ3.J d+20=3*TailJ5.J d+2 := by
    rw [eq3,eq5]
    dsimp [j3,j5,Prog.at]
    omega
  change Converges (3*TailJ3.J d+2) →
    Converges (27*TailJ3.J d+20) at a
  rw [mid] at a
  exact fun h => last (b (a (first h)))

theorem through7 (d org : Nat) (hd : d%512=79) (tern : d%3=2)
    (budget : 24000*TailJ5.J d≤org) (get : Get org) :
    Converges d → Converges (2187*d-1) := by
  let u := d/512
  have rep : d=79+512*u := by dsimp [u]; omega
  have eq3 : TailJ3.J d=j3.at u := by dsimp [TailJ3.J,j3,Prog.at]; omega
  have eq5 : TailJ5.J d=j5.at u := by dsimp [TailJ5.J,j5,Prog.at]; omega
  have bd3 : 24000*TailJ3.J d≤org := by
    rw [eq5] at budget
    rw [eq3]
    dsimp [j3,j5,Prog.at] at *
    omega
  exact link d hd (TailJ3Full.restore d org hd tern bd3 get)
    (TailJ5.restore d org hd tern budget get)
end LadderJ5
