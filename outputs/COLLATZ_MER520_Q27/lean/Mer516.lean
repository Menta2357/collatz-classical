import Mer515

namespace Mer516
open Mer512 (Accept)
open Mer513 (GuardLang steps)
open Mer273 (q)
open TerrasClock (orbit orbit_add oddCount)
open Mer399Renew (enter renewal)

set_option maxHeartbeats 1500000

theorem clocks (s : Nat) (hs : 30≤s) :
    ∃ d≥5, ∃ l r, s=2*d+3+l ∧ Accept r l ∧ r%4=2 := by
  by_cases even : s%2=0
  · exact ⟨s/2-4,by omega,5,22,by omega,Accept.leaf5 0,by decide⟩
  · exact ⟨s/2-10,by omega,18,13702,by omega,
      Accept.step13 1 5 (Accept.leaf5 12),by decide⟩

theorem before5 (v : Nat) :
    orbit (1+(22+32*v)) 4=40+54*v ∧ orbit (2+3*(22+32*v)) 4=13+18*v := by
  rw [show 1+(22+32*v)=23+2^4*(2*v) by omega,
      show 2+3*(22+32*v)=68+2^4*(6*v) by omega,
      Power261.liftOrbit,Power261.liftOrbit,show orbit 23 4=40 by decide,
      show orbit 68 4=13 by decide,show oddCount 23 4=3 by decide,
      show oddCount 68 4=1 by decide]
  constructor <;> omega

theorem before11 (v : Nat) :
    orbit (1+(390+2048*v)) 10=31+162*v ∧
    orbit (2+3*(390+2048*v)) 10=94+486*v := by
  rw [show 1+(390+2048*v)=391+2^10*(2*v) by omega,
      show 2+3*(390+2048*v)=1172+2^10*(6*v) by omega,
      Power261.liftOrbit,Power261.liftOrbit,show orbit 391 10=31 by decide,
      show orbit 1172 10=94 by decide,show oddCount 391 10=4 by decide,
      show oddCount 1172 10=4 by decide]
  constructor <;> omega

theorem prior {r l : Nat} (a : Accept r l) :
    orbit (1+r) (l-1) ≠ orbit (2+3*r) (l-1) := by
  induction a with
  | leaf5 v =>
    change orbit _ 4 ≠ orbit _ 4
    rw [(before5 v).1,(before5 v).2]
    omega
  | leaf11 v =>
    change orbit _ 10 ≠ orbit _ 10
    rw [(before11 v).1,(before11 v).2]
    omega
  | step2 s n c ih =>
    have := Mer515.length c
    rw [show 2+n-1=2+(n-1) by omega,orbit_add _ 2,orbit_add _ 2,
      (Mer399Renew.block s).1,(Mer399Renew.block s).2]
    exact ih
  | step13 s n c ih =>
    have := Mer515.length c
    rw [show 13+n-1=13+(n-1) by omega,orbit_add _ 13,orbit_add _ 13,
      (Mer512.return13 s).1,(Mer512.return13 s).2]
    exact ih
  | step14 s n c ih =>
    have := Mer515.length c
    rw [show 14+n-1=14+(n-1) by omega,orbit_add _ 14,orbit_add _ 14,
      (Mer512.return14 s).1,(Mer512.return14 s).2]
    exact ih

theorem predecessor {d g t l : Nat} (hd : 5≤d) (a : GuardLang d g t l) :
    orbit (q t) (steps d g l-1) ≠ orbit (Mer273.Rest.F (q t)) (steps d g l-1) := by
  obtain ⟨z,b,e,h,_,acc⟩ := a
  obtain ⟨p,r,u,m⟩ := Mer399OE.seeds d hd
  have len := Mer515.length acc
  have slope : 3^(oddCount 11 (2*d))*(9*z)=3*(3^d*z) := by
    calc
      _ = 3*(3^(oddCount 11 (2*d)+1)*z) := by rw [Nat.pow_succ]; ring
      _ = _ := by rw [m]
  rw [show steps d g l-1=2*d+(1+(2*g+(l-1))) by unfold steps; omega,
    e,Mer273.Rest.Fshift,show Mer273.Rest.F 1=11 by decide,
    orbit_add _ (2*d),orbit_add _ (2*d),Power261.liftOrbit,Power261.liftOrbit,p,r,u,slope,
    h,show (2:Nat)^(2*g+1)=2*2^(2*g) from Nat.pow_succ',Nat.mul_assoc 2 (2^(2*g)) b,
    orbit_add _ 1,orbit_add _ 1,(enter _).1,(enter _).2,
    orbit_add _ (2*g),orbit_add _ (2*g),(renewal g b).1,(renewal g b).2]
  exact prior acc

theorem progression (s : Nat) (hs : 30≤s) :
    ∃ d≥5, ∃ l, s=steps d 1 l ∧ ∃ T<2^s, ∀ j : Nat,
      let t := T+2^s*j
      GuardLang d 1 t l ∧ orbit (q t) s=orbit (Mer273.Rest.F (q t)) s ∧
      orbit (q t) (s-1)≠orbit (Mer273.Rest.F (q t)) (s-1) := by
  obtain ⟨d,hd,l,r,e,a,ph⟩ := clocks s hs
  have eq : s=steps d 1 l := by unfold steps; omega
  obtain ⟨T,lt,h⟩ := Mer515.progression a ph hd (by decide : 1≤1)
  rw [eq]
  refine ⟨d,hd,l,rfl,T,lt,?_⟩
  intro j
  exact ⟨h j,Mer513.meet hd (h j),predecessor hd (h j)⟩

end Mer516
