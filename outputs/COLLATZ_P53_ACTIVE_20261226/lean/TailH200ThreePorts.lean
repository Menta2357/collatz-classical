import TailH200TernaryFinalFrontier
namespace TailH200ThreePorts
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
open TailH200JointTernary (root0 root1 z p91 p92)
open TailH200TernaryZeroOne (last)
set_option maxHeartbeats 1500000
def u (w : Nat) := 7927+69984*w
def d (v : Nat) := 5945+17496*v
def k (w : Nat) := 8792+19683*w
theorem physicalZero (w : Nat) :
    orbit (3*last.at w+2) 12=81*u w+1 ∧ orbit (27*last.at w+20) 12=u w := by
  constructor
  · have e := meet_sound ⟨1202555,10616832⟩ 12 ⟨642088,5668704⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at e
    rw [show 3*last.at w+2=1202555+10616832*w by dsimp [last, TailH200TernaryZeroOne.last,Prog.at];omega,
        show 81*u w+1=642088+5668704*w by unfold u;omega]
    exact e
  · have e := meet_sound ⟨10822997,95551488⟩ 12 ⟨7927,69984⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at e
    rw [show 27*last.at w+20=10822997+95551488*w by dsimp [last,TailH200TernaryZeroOne.last,Prog.at];omega]
    exact e
theorem physicalNine (v : Nat) :
    orbit (3*p9.at v+2) 16=81*d v+2 ∧ orbit (27*p9.at v+20) 16=d v := by
  constructor
  · have e := meet_sound ⟨14430056,42467328⟩ 16 ⟨481547,1417176⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at e
    rw [show 3*p9.at v+2=14430056+42467328*v by dsimp [p9,Prog.at];omega,
        show 81*d v+2=481547+1417176*v by unfold d;omega]
    exact e
  · have e := meet_sound ⟨129870506,382205952⟩ 16 ⟨5945,17496⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at e
    rw [show 27*p9.at v+20=129870506+382205952*v by dsimp [p9,Prog.at];omega]
    exact e
theorem physicalOne (w : Nat) :
    orbit (3*z.at w+2) 16=k w ∧ orbit (27*z.at w+20) 16=27*k w-43 := by
  constructor
  · have e := meet_sound ⟨2370728,5308416⟩ 16 ⟨8792,19683⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at e
    rw [show 3*z.at w+2=2370728+5308416*w by dsimp [z,TailH200JointTernary.z,Prog.at];omega]
    exact e
  · have e := meet_sound ⟨21336554,47775744⟩ 16 ⟨237341,531441⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at e
    rw [show 27*z.at w+20=21336554+47775744*w by dsimp [z,TailH200JointTernary.z,Prog.at];omega,
        show 27*k w-43=237341+531441*w by unfold k;omega]
    exact e
private theorem port {a k x y : Nat}
    (hx : orbit (3*a+2) k=x) (hy : orbit (27*a+20) k=y) :
    Transfer a ↔ (Converges x → Converges y) := by
  have l := converges_shift (3*a+2) k
  have r := converges_shift (27*a+20) k
  rw [hx] at l
  rw [hy] at r
  change (Converges (3*a+2) → Converges (27*a+20)) ↔ _
  exact ⟨fun h c => r.mpr (h (l.mp c)),fun h c => r.mp (h (l.mpr c))⟩
theorem zeroPort (w : Nat) : Transfer (last.at w) ↔ (Converges (81*u w+1) → Converges (u w)) :=
  port (physicalZero w).1 (physicalZero w).2
theorem ninePort (v : Nat) : Transfer (p9.at v) ↔ (Converges (81*d v+2) → Converges (d v)) :=
  port (physicalNine v).1 (physicalNine v).2
theorem onePort (w : Nat) : Transfer (z.at w) ↔ (Converges (k w) → Converges (27*k w-43)) :=
  port (physicalOne w).1 (physicalOne w).2
end TailH200ThreePorts
