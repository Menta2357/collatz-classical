import TailH200ThreePorts
namespace TailH200ZeroDyadic
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailH200ThreePorts (u)
open TailH200TernaryZeroOne (last)
set_option maxHeartbeats 1500000
def A (j : Nat) := 10034+177147*j
theorem physical (j : Nat) :
    orbit (u (2*j)) 6=A j ∧ orbit (81*u (2*j)+1) 6=3*A j-4 := by
  constructor
  · have e := meet_sound ⟨7927,139968⟩ 6 ⟨10034,177147⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at e
    rw [show u (2*j)=7927+139968*j by unfold u;omega]
    exact e
  · have e := meet_sound ⟨642088,11337408⟩ 6 ⟨30098,531441⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at e
    rw [show 81*u (2*j)+1=642088+11337408*j by unfold u;omega,
        show 3*A j-4=30098+531441*j by unfold A;omega]
    exact e
theorem jump (h d : Nat) :
    orbit (2+4^h*d) (2*h)=2+3^h*d ∧
    orbit (3*(2+4^h*d)-4) (2*h)=3*(2+3^h*d)-4 := by
  induction h generalizing d with
  | zero =>
    simp [TerrasClock.orbit]
  | succ h ih =>
    let m := 4^h*d
    have e : 4^(h+1)*d=4*m := by unfold m;rw [Nat.pow_succ];ac_rfl
    have e' : 3^(h+1)*d=3^h*(3*d) := by rw [Nat.pow_succ,Nat.mul_assoc]
    have eq : 3*m=4^h*(3*d) := by unfold m;ac_rfl
    obtain ⟨L,R⟩ := TailTerminalShapeComplete.r2 m
    obtain ⟨U,V⟩ := ih (3*d)
    rw [show 2*(h+1)=2+2*h by omega,e,e']
    constructor
    · rw [orbit_add,L,eq,U]
    · rw [show 3*(2+4*m)-4=2+12*m by omega,orbit_add,R,
        show 2+9*m=3*(2+4^h*(3*d))-4 by rw [←eq];omega,V]
theorem direct64 (t : Nat) :
    orbit (12+64*t) 6=orbit (3*(12+64*t)-4) 6 := by
  have E := meet_sound ⟨12,64⟩ 6 ⟨32,192⟩ 6 (by decide +kernel) t
  dsimp only [Prog.at] at E
  rwa [show 3*(12+64*t)-4=32+192*t by omega]
theorem zeroHit (j h d : Nat) (eq : A j=2+4^h*d) (ok : (2+3^h*d)%64=12) :
    Transfer (last.at (2*j)) := by
  apply (TailH200ThreePorts.zeroPort (2*j)).mpr
  intro c
  obtain ⟨L,R⟩ := physical j
  have hx := (converges_shift (81*u (2*j)+1) 6).mpr c
  rw [R,eq] at hx
  obtain ⟨U,V⟩ := jump h d
  have hx' := (converges_shift _ (2*h)).mpr hx
  rw [V] at hx'
  have e : 2+3^h*d=12+64*((2+3^h*d)/64) := by omega
  have cm := (shift_meet ⟨32,192⟩ 6 ⟨12,64⟩ 6 (by decide +kernel) ((2+3^h*d)/64))
  dsimp only [Prog.at] at cm
  have hy : Converges (2+3^h*d) := by
    rw [e]
    apply cm
    rwa [e,show 3*(12+64*((2+3^h*d)/64))-4=32+192*((2+3^h*d)/64) by omega] at hx'
  have hy' : Converges (2+4^h*d) := (converges_shift _ (2*h)).mp (by rwa [U])
  exact (converges_shift _ 6).mp (by rwa [L,eq])
end TailH200ZeroDyadic
