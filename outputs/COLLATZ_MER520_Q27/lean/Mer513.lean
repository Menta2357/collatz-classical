import Mer511
import Mer512

namespace Mer513
open Mer273 (q)
open Mer272R (A B)
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted (X Y Transfer)
open P53Balance (NewDown weights522)
open TerrasClock (orbit orbit_add oddCount)
open Mer399Renew (enter renewal)

set_option maxHeartbeats 1500000

def GuardLang (d g t l : Nat) : Prop := ∃ z b, q t=1+2^(2*d)*z ∧
  3^d*z=1+2^(2*g+1)*b ∧ (3^g*b)%4=2 ∧ Mer512.Accept (3^g*b) l

def steps (d g l : Nat) := 2*d+1+2*g+l

variable {d g t l : Nat}

theorem inclusion (a : Mer510.Guard22 d g t) : GuardLang d g t 5 := by
  obtain ⟨z,e,b,h,m⟩ := a
  refine ⟨z,b,e,h,by omega,?_⟩
  have eq := Nat.mod_add_div (3^g*b) 32
  rw [m] at eq
  have acc := Mer512.Accept.leaf5 (3^g*b/32)
  rw [eq] at acc
  exact acc

theorem guard6 (a : GuardLang d g t l) : Mer511.Guard6 d g t := by
  obtain ⟨z,b,e,h,m,acc⟩ := a
  exact ⟨z,b,e,h,Mer512.phase acc m⟩

theorem fresh (hd : 5≤d) (hg : 1≤g) (a : GuardLang d g t l) :
    LiveNow (A t) ∧ ¬Mer399Renew.Updated (A t) :=
  Mer511.fresh hd hg (guard6 a)

theorem center {w b : Nat} (e : w=1+2^(2*g+1)*b) (a : Mer512.Accept (3^g*b) l) :
    orbit (1+w) (1+(2*g+l))=orbit (1+3*w) (1+(2*g+l)) := by
  rw [e,show (2:Nat)^(2*g+1)=2*2^(2*g) from Nat.pow_succ',Nat.mul_assoc 2 (2^(2*g)) b,
    orbit_add _ 1,orbit_add _ 1,(enter _).1,(enter _).2,
    orbit_add _ (2*g),orbit_add _ (2*g),(renewal g b).1,(renewal g b).2]
  exact Mer512.sound a

theorem meet (hd : 5≤d) (a : GuardLang d g t l) :
    orbit (q t) (steps d g l)=orbit (Mer273.Rest.F (q t)) (steps d g l) := by
  obtain ⟨z,b,e,h,_,acc⟩ := a
  obtain ⟨p,r,u,m⟩ := Mer399OE.seeds d hd
  have slope : 3^(oddCount 11 (2*d))*(9*z)=3*(3^d*z) := by
    calc
      _ = 3*(3^(oddCount 11 (2*d)+1)*z) := by rw [Nat.pow_succ]; ring
      _ = _ := by rw [m]
  rw [show steps d g l=2*d+(1+(2*g+l)) by unfold steps; omega,
    e,Mer273.Rest.Fshift,show Mer273.Rest.F 1=11 by decide,
    orbit_add _ (2*d),orbit_add _ (2*d),Power261.liftOrbit,Power261.liftOrbit,p,r,u,slope]
  exact center h acc

theorem books (hd : 5≤d) (a : GuardLang d g t l) :
    orbit (X (A t)) (399+steps d g l)=orbit (X (B t)) (849+steps d g l) ∧
    orbit (Y (B t)) 450=Y (A t) := by
  refine ⟨?_,Mer273.yContact _⟩
  rw [A,B,orbit_add _ 399,orbit_add _ 849,(Mer273.highHit t).1,(Mer273.highHit t).2]
  exact meet hd a

theorem route (hd : 5≤d) (a : GuardLang d g t l) :
    Transfer (B t) → Transfer (A t) := Mer273.Rest.pay (meet hd a)

theorem package (hd : 5≤d) (hg : 1≤g) (a : GuardLang d g t l) :
    (LiveNow (A t) ∧ ¬Mer399Renew.Updated (A t)) ∧
    (LiveNow (B t) ∧ ¬Mer399Renew.Updated (B t) ∧ NewDown (A t) (B t) ∧
      AutoRank.wt weights522 (A t)=1 ∧ AutoRank.wt weights522 (B t)=1) ∧
    (Transfer (B t) → Transfer (A t)) :=
  ⟨fresh hd hg a,Mer508.source t,route hd a⟩

end Mer513
