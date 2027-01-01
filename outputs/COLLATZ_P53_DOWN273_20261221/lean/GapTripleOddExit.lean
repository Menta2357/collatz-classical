import Phase85UnweightedChains
namespace GapTripleOddExit
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut)
open Phase85Unweighted

theorem oddRun (h d : Nat) (hd : 0<d) :
    orbit (2^h*d-1) h=3^h*d-1 := by
  induction h generalizing d with
  | zero => simp [orbit]
  | succ h ih =>
    have hpos : 0<2^h*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
    have e : 2^(h+1)*d-1=2*(2^h*d)-1 := by rw [Nat.pow_succ]; ac_rfl
    have step : orbit (2*(2^h*d)-1) 1=3*(2^h*d)-1 := by
      change shortcut (2*(2^h*d)-1)=3*(2^h*d)-1
      unfold shortcut
      rw [if_pos (show (2*(2^h*d)-1)%2=1 by omega)]
      omega
    rw [e,show h+1=1+h by omega,orbit_add,step,
        show 3*(2^h*d)=2^h*(3*d) by ac_rfl,
        ih (3*d) (by omega),show 3^h*(3*d)=3^(h+1)*d by rw [Nat.pow_succ,Nat.mul_assoc]]
    rw [Nat.add_comm 1 h]

theorem normalize (h d : Nat) (hd : 0<d) :
    orbit (3*(2^h*d-1)+2) h=3*(3^h*d-1)+2 ∧
      orbit (2^h*d-1) h=3^h*d-1 := by
  have p : 0<2^h*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have q : 0<3^h*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  refine ⟨?_,oddRun h d hd⟩
  have H := oddRun h (3*d) (by omega)
  rw [show 2^h*(3*d)=3*(2^h*d) by ac_rfl,
      show 3^h*(3*d)=3*(3^h*d) by ac_rfl] at H
  rw [show 3*(2^h*d-1)+2=3*(2^h*d)-1 by omega,
      show 3*(3^h*d-1)+2=3*(3^h*d)-1 by omega]
  exact H

theorem direct (h d z : Nat) (hd : 0<d) (hz : 3^h*d-1=4*z+2) :
    orbit (3*(2^h*d-1)+2) (h+2)=orbit (2^h*d-1) (h+2) := by
  have h0 := normalize h d hd
  rw [orbit_add,orbit_add,h0.1,h0.2,hz,
      show 3*(4*z+2)+2=8+12*z by omega,
      show 4*z+2=2+4*z by omega]
  exact meet_sound ⟨8,12⟩ 2 ⟨2,4⟩ 2 (by decide +kernel) z

theorem reversed (h d z : Nat) (hd : 0<d) (hz : 3^h*d-1=4*z) :
    orbit (3*(2^h*d-1)+2) (h+2)=9*z+2 ∧
      orbit (2^h*d-1) (h+2)=z := by
  have h0 := normalize h d hd
  rw [orbit_add,orbit_add,h0.1,h0.2,hz,
      show 3*(4*z)+2=2+12*z by omega]
  refine ⟨?_,?_⟩
  · have H := meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) z
    change orbit (2+12*z) 2=2+9*z at H
    simpa [Nat.add_comm] using H
  · have H := meet_sound ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) z
    change orbit (0+4*z) 2=0+1*z at H
    simpa using H

#print axioms oddRun
#print axioms direct
#print axioms reversed
end GapTripleOddExit
