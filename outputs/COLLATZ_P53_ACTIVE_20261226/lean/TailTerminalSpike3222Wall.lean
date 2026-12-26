import TailTerminalSpikeHoldout
namespace TailTerminalSpike3222Wall
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def A : Prog := ⟨1900914302,1236950581248⟩
def S : Prog := ⟨595378,387420489⟩
def H : Prog := ⟨2187*S.a-1,2187*S.d⟩
theorem prefixPair (t : Nat) :
    orbit (3*A.at t+2) 37=2187*S.at t-1 ∧ orbit (27*A.at t+20) 37=S.at t := by
  have x := meet_sound (xp A) 37 H 0 (by decide +kernel) t
  have y := meet_sound (yp A) 37 S 0 (by decide +kernel) t
  rw [xp_at] at x
  rw [yp_at] at y
  have eq : H.at t=2187*S.at t-1 := by dsimp [H,S,Prog.at]; omega
  rw [eq] at x
  exact ⟨x,y⟩
private theorem evenPeel (h d : Nat) : orbit (2^h*d) h=d := by
  induction h with
  | zero => simp [orbit]
  | succ h ih =>
    have step := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) (2^h*d)
    change orbit (0+2*(2^h*d)) 1=0+1*(2^h*d) at step
    simp only [Nat.zero_add,Nat.one_mul] at step
    rw [show 2^(h+1)*d=2*(2^h*d) by rw [Nat.pow_succ]; ac_rfl,
      show h+1=1+h by omega,orbit_add,step,ih]
theorem normalize (t h d : Nat) (hd : 0<d) (eq : S.at t=2^h*d) :
    orbit (3*A.at t+2) (37+h)=3^(h+7)*d-1 ∧
    orbit (27*A.at t+20) (37+h)=d := by
  have E := prefixPair t
  have O := (Base0Direct27.oddPrefix h (2187*d) (by omega)).1
  constructor
  · rw [orbit_add,E.1,eq,show 2187*(2^h*d)=2^h*(2187*d) by ac_rfl,O,Nat.pow_add,
      show (3:Nat)^7=2187 by decide,Nat.mul_assoc]
  · rw [orbit_add,E.2,eq,evenPeel]
theorem reverseIff (t h d : Nat) (hd : 0<d) (eq : S.at t=2^h*d) :
    Transfer (A.at t) ↔ (Converges (3^(h+7)*d-1) → Converges d) := by
  have E := normalize t h d hd eq
  have x := converges_shift (3*A.at t+2) (37+h)
  have y := converges_shift (27*A.at t+20) (37+h)
  rw [E.1] at x
  rw [E.2] at y
  exact ⟨fun h s => y.mpr (h (x.mp s)), fun h s => y.mp (h (x.mpr s))⟩
theorem heights (h : Nat) : ∃ t d, t<2^(h+1) ∧ 0<d ∧ d%2=1 ∧ S.at t=2^h*d := by
  obtain ⟨t,ht,eq⟩ := DyadicSelector.existsAffine 595378 387420489 (2^h) (h+1) (by decide)
  have e : S.at t%2^(h+1)=2^h := by
    have pos : 0<(2:Nat)^h := Nat.pow_pos (by decide)
    have small : 2^h<2^(h+1) := by rw [Nat.pow_succ]; omega
    simpa [S,Prog.at,Nat.mod_eq_of_lt small] using eq
  let d := 1+2*(S.at t/2^(h+1))
  refine ⟨t,d,ht,by dsimp [d];omega,by dsimp [d];omega,?_⟩
  have rep := Nat.mod_add_div (S.at t) (2^(h+1))
  rw [e] at rep
  calc
    S.at t = 2^h+2^(h+1)*(S.at t/2^(h+1)) := rep.symm
    _ = 2^h*d := by simp only [d,Nat.pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
#print axioms prefixPair
#print axioms normalize
#print axioms reverseIff
#print axioms heights
end TailTerminalSpike3222Wall
