import Mer399Renew

namespace Mer510
open Mer273 (q)
open Mer272R (A B)
open CollatzCharacterBridge.CoberturaInverted (X Y Transfer)
open TerrasClock (orbit orbit_add oddCount)
open Mer399Renew (enter renewal)

set_option maxHeartbeats 1500000
def Inner22 (g w : Nat) : Prop := ∃ b, w=1+2^(2*g+1)*b ∧ 3^g*b%32=22
def Guard22 (d g t : Nat) : Prop := ∃ z, q t=1+2^(2*d)*z ∧ Inner22 g (3^d*z)

theorem seeds : orbit 23 5=20 ∧ orbit 68 5=20 ∧
    oddCount 23 5=3 ∧ oddCount 68 5=2 := by decide +kernel

theorem close5 (v : Nat) :
    orbit (1+(22+32*v)) 5=20+27*v ∧ orbit (2+3*(22+32*v)) 5=20+27*v := by
  obtain ⟨p,r,l,m⟩ := seeds
  rw [show 1+(22+32*v)=23+2^5*v by omega,show 2+3*(22+32*v)=68+2^5*(3*v) by omega,
    Power261.liftOrbit,Power261.liftOrbit,p,r,l,m]
  constructor <;> omega

theorem center {g w : Nat} (a : Inner22 g w) :
    orbit (1+w) (2*g+6)=orbit (1+3*w) (2*g+6) := by
  obtain ⟨b,e,h⟩ := a
  have v := Nat.mod_add_div (3^g*b) 32
  rw [h] at v
  have st := close5 (3^g*b/32)
  rw [v] at st
  rw [e,show (2:Nat)^(2*g+1)=2*2^(2*g) from Nat.pow_succ',Nat.mul_assoc 2 (2^(2*g)) b,
    show 2*g+6=1+(2*g+5) by omega,orbit_add _ 1,orbit_add _ 1,(enter _).1,(enter _).2,
    orbit_add _ (2*g),orbit_add _ (2*g),(renewal g b).1,(renewal g b).2]
  exact st.1.trans st.2.symm

def steps (d g : Nat) := 2*d+(2*g+6)

theorem meet {d g t : Nat} (hd : 5≤d) (a : Guard22 d g t) :
    orbit (q t) (steps d g)=orbit (Mer273.Rest.F (q t)) (steps d g) := by
  obtain ⟨z,e,h⟩ := a
  obtain ⟨p,r,l,m⟩ := Mer399OE.seeds d hd
  have slope : 3^(oddCount 11 (2*d))*(9*z)=3*(3^d*z) := by
    calc
      _ = 3*(3^(oddCount 11 (2*d)+1)*z) := by rw [Nat.pow_succ]; ring
      _ = _ := by rw [m]
  rw [steps,e,Mer273.Rest.Fshift,show Mer273.Rest.F 1=11 by decide,
    orbit_add _ (2*d),orbit_add _ (2*d),Power261.liftOrbit,Power261.liftOrbit,p,r,l,slope]
  exact center h

theorem books {d g t : Nat} (hd : 5≤d) (a : Guard22 d g t) :
    orbit (X (A t)) (399+steps d g)=orbit (X (B t)) (849+steps d g) ∧
    orbit (Y (B t)) 450=Y (A t) := by
  refine ⟨?_,Mer273.yContact _⟩
  rw [A,B,orbit_add _ 399,orbit_add _ 849,(Mer273.highHit t).1,(Mer273.highHit t).2]
  exact meet hd a

theorem route {d g t : Nat} (hd : 5≤d) (a : Guard22 d g t) :
    Transfer (B t) → Transfer (A t) := Mer273.Rest.pay (meet hd a)


theorem contact {d g t : Nat} (hd : 5≤d) (_hg : 1≤g) (a : Guard22 d g t) :
    orbit (q t) (2*d+2*g+6)=orbit (9*q t+2) (2*d+2*g+6) := by
  rw [show 2*d+2*g+6=steps d g by unfold steps; omega]
  exact meet hd a

end Mer510
