import Shadow17RegionalAdapter
namespace Shadow17Books
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def A (i : Nat) : Nat := match i with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 6 | _ => 7
def c (i : Nat) : Nat := match i with
  | 0 => 17 | 1 => 25 | 2 => 37 | 3 => 55 | 4 => 41 | 5 => 61 | _ => 91

theorem block (u : Nat) (hu : 0<u) :
    orbit (2^11*u-17) 11=3^7*u-17 := by
  let v := u-1
  have E : u=v+1 := by unfold v;omega
  have H := meet_sound ⟨2031,2048⟩ 11 ⟨2170,2187⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at H
  rw [E]
  rw [show (2:Nat)^11*(v+1)-17=2031+2048*v by omega,
    show (3:Nat)^7*(v+1)-17=2170+2187*v by omega]
  exact H

theorem cycles (q u : Nat) (hu : 18≤u) :
    orbit (2^(11*q)*u-17) (11*q)=3^(7*q)*u-17 := by
  induction q generalizing u with
  | zero => simp [orbit]
  | succ q ih =>
    have E : 11*(q+1)=11+11*q := by omega
    rw [E,Nat.pow_add, Nat.mul_assoc,orbit_add]
    rw [block _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))]
    have P : 3^7*(2^(11*q)*u)=2^(11*q)*(3^7*u) := by ac_rfl
    rw [P,ih _ (by omega)]
    rw [show 7*(q+1)=7*q+7 by omega,Nat.pow_add,Nat.mul_assoc]

theorem startPrefix (i u : Nat) (hi : i<7) (hu : 18≤u) :
    orbit (2^(A i)*u-17) (A i)=3^i*u-c i := by
  let v := u-18
  have E : u=18+v := by unfold v;omega
  have cases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst i
  · simp [A,c,orbit]
  · have H := meet_sound ⟨19,2⟩ 1 ⟨29,3⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E]
    change orbit (2^1*(18+v)-17) 1=3^1*(18+v)-25
    rw [show (2:Nat)^1*(18+v)-17=19+2*v by omega,
      show (3:Nat)^1*(18+v)-25=29+3*v by omega]
    exact H
  · have H := meet_sound ⟨55,4⟩ 2 ⟨125,9⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E]
    change orbit (2^2*(18+v)-17) 2=3^2*(18+v)-37
    rw [show (2:Nat)^2*(18+v)-17=55+4*v by omega,
      show (3:Nat)^2*(18+v)-37=125+9*v by omega]
    exact H
  · have H := meet_sound ⟨127,8⟩ 3 ⟨431,27⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E]
    change orbit (2^3*(18+v)-17) 3=3^3*(18+v)-55
    rw [show (2:Nat)^3*(18+v)-17=127+8*v by omega,
      show (3:Nat)^3*(18+v)-55=431+27*v by omega]
    exact H
  · have H := meet_sound ⟨559,32⟩ 5 ⟨1417,81⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E]
    change orbit (2^5*(18+v)-17) 5=3^4*(18+v)-41
    rw [show (2:Nat)^5*(18+v)-17=559+32*v by omega,
      show (3:Nat)^4*(18+v)-41=1417+81*v by omega]
    exact H
  · have H := meet_sound ⟨1135,64⟩ 6 ⟨4313,243⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E]
    change orbit (2^6*(18+v)-17) 6=3^5*(18+v)-61
    rw [show (2:Nat)^6*(18+v)-17=1135+64*v by omega,
      show (3:Nat)^5*(18+v)-61=4313+243*v by omega]
    exact H
  · have H := meet_sound ⟨2287,128⟩ 7 ⟨13031,729⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E]
    change orbit (2^7*(18+v)-17) 7=3^6*(18+v)-91
    rw [show (2:Nat)^7*(18+v)-17=2287+128*v by omega,
      show (3:Nat)^6*(18+v)-91=13031+729*v by omega]
    exact H

theorem main (q i u : Nat) (hi : i<7) (hu : 18≤u) :
    orbit (2^(11*q+A i)*u-17) (11*q+A i)=3^(7*q+i)*u-c i := by
  rw [Nat.pow_add,Nat.mul_assoc,orbit_add,cycles _ _ (by
    have H := Nat.mul_le_mul_right u (Nat.pow_pos (by decide : 0<2) : 1≤2^(A i))
    simp only [Nat.one_mul] at H
    exact Nat.le_trans hu H)]
  rw [show 3^(7*q)*(2^(A i)*u)=2^(A i)*(3^(7*q)*u) by ac_rfl]
  rw [startPrefix i _ hi (by
    have H := Nat.mul_le_mul_right u (Nat.pow_pos (by decide : 0<3) : 1≤3^(7*q))
    simp only [Nat.one_mul] at H
    exact Nat.le_trans hu H)]
  rw [Nat.pow_add]
  congr 1
  ac_rfl
end Shadow17Books
