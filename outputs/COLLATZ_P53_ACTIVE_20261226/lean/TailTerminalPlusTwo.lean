import TailTerminalNormalize
namespace TailTerminalPlusTwo
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem prefixPair (k d : Nat) (hd : 0<d) :
    orbit (2^k*d-1) k=3^k*d-1 ∧
    orbit (3*(2^k*d-1)+2) k=3*(3^k*d)-1 := by
  constructor
  · exact (oddPrefix k d hd).1
  · have e := (oddPrefix k (3*d) (by omega)).1
    have pos : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
    have x : 3*(2^k*d-1)+2=2^k*(3*d)-1 := by
      rw [show 2^k*(3*d)=3*(2^k*d) by ac_rfl]
      omega
    rw [x,e,show 3^k*(3*d)=3*(3^k*d) by ac_rfl]
theorem direct (k d q : Nat) (hd : 0<d) (hq : 3^k*d=4*q+3) :
    orbit (2^k*d-1) (k+2)=3*q+2 ∧
    orbit (3*(2^k*d-1)+2) (k+2)=3*q+2 := by
  have E  := prefixPair k d hd
  rw [orbit_add,orbit_add,E.1,E.2,hq,
    show 4*q+3-1=2+4*q by omega,show 3*(4*q+3)-1=8+12*q by omega]
  constructor
  · rw [show 3*q+2=2+3*q by omega]
    exact meet_sound ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) q
  · rw [show 3*q+2=2+3*q by omega]
    exact meet_sound ⟨8,12⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) q
theorem ret (k d q : Nat) (hd : 0<d) (hq : 3^k*d=4*q+1) :
    orbit (2^k*d-1) (k+2)=q ∧
    orbit (3*(2^k*d-1)+2) (k+2)=9*q+2 := by
  have E  := prefixPair k d hd
  rw [orbit_add,orbit_add,E.1,E.2,hq,
    show 4*q+1-1=4*q by omega,show 3*(4*q+1)-1=2+12*q by omega]
  constructor
  · have e := meet_sound ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) q
    change orbit (0+4*q) 2=0+1*q at e
    simpa only [Nat.zero_add,Nat.one_mul] using e
  · rw [show 9*q+2=2+9*q by omega]
    exact meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) q
theorem returnIff (k d q : Nat) (hd : 0<d) (hq : 3^k*d=4*q+1) :
    (Converges (2^k*d-1) ↔ Converges (3*(2^k*d-1)+2)) ↔
    (Converges q ↔ Converges (9*q+2)) := by
  have E := ret k d q hd hq
  have a := (converges_shift (2^k*d-1) (k+2)).symm
  have b := (converges_shift (3*(2^k*d-1)+2) (k+2)).symm
  rw [E.1] at a
  rw [E.2] at b
  constructor
  · intro ih
    exact a.symm.trans (ih.trans b)
  · intro ih
    exact a.trans (ih.trans b.symm)
#print axioms prefixPair
#print axioms direct
#print axioms ret
#print axioms returnIff
end TailTerminalPlusTwo
