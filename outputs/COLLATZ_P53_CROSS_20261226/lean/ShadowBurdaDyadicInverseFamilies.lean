import ShadowBurdaDyadicAffineLift
namespace ShadowBurdaDyadicInverseFamilies
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 500000
theorem uniform (r : Row) (rm : r∈entries) (h : Nat) :
    ∃ t0 : Nat, t0<2^(r.sep+h+18) ∧ ∀ w : Nat, ∃ p c : Nat,
      r.e.base.at (t0+2^(r.sep+h+18)*w)+1=2^r.sep*(2*p) ∧
      p+1=2^h*c ∧ c%2=1 ∧ (3^(h-1)*c)%131072=16387 := by
  obtain ⟨c0,pc,lc,oc,ph⟩ := ShadowBurdaDyadicInversePayoff.choose (h-1)
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  let k := r.sep+h+1
  let N := (2:Nat)^(r.sep+1)
  obtain ⟨t0,lt,F⟩ := ShadowBurdaDyadicAffineLift.lift (r.e.base.a+1+N) r.e.base.d k 17 c0 od lc
  have ex : k+17=r.sep+h+18 := by unfold k; omega
  rw [ex] at lt F
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨z,Z⟩ := F w
  let c:=c0+131072*z
  let t:=t0+2^(r.sep+h+18)*w
  have Z' : r.e.base.a+1+N+r.e.base.d*t=2^k*c := Z
  have cp : 0<c := by unfold c; omega
  have co : c%2=1 := by unfold c; omega
  have M : (3^(h-1)*c)%131072=16387 := by
    unfold c
    rw [Nat.mul_add,show 3^(h-1)*(131072*z)=131072*(3^(h-1)*z) by ac_rfl,Nat.add_mul_mod_self_left]
    exact ph
  let p:=2^h*c-1
  have pos : 0<2^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  have P : p+1=2^h*c := by unfold p; omega
  have K : 2^k=N*2^h := by unfold k N; rw [←Nat.pow_add]; congr 1; omega
  have EE : r.e.base.at t+1+N=N*(p+1) := by
    rw [P,←Nat.mul_assoc,←K]
    exact (by change r.e.base.a+r.e.base.d*t+1+N=2^k*c; calc
      _=r.e.base.a+1+N+r.e.base.d*t := by ac_rfl
      _=_ := Z')
  rw [Nat.mul_add,Nat.mul_one] at EE
  have G := Nat.add_right_cancel EE
  have R : r.e.base.at t+1=2^r.sep*(2*p) := by rw [G,show N=2^r.sep*2 by unfold N; rw [Nat.pow_succ],Nat.mul_assoc]
  exact ⟨p,c,R,P,co,M⟩
theorem families (r : Row) (rm : r∈entries) (h : Nat) (hh : 13≤h) :
    ∃ t0 : Nat, t0<2^(r.sep+h+18) ∧ ∀ w : Nat, Transfer (r.e.root.at (t0+2^(r.sep+h+18)*w)) := by
  obtain ⟨t0,lt,H⟩ := uniform r rm h
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨p,c,E,P,_,C⟩ := H w
  exact ShadowBurdaDyadicInversePayoff.payoff r rm _ p h c E P hh C
end ShadowBurdaDyadicInverseFamilies
