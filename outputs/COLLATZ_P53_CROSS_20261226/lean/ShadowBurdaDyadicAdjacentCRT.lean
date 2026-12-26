import ShadowBurdaDyadicAdjacentNet
namespace ShadowBurdaDyadicAdjacentCRT
open Phase85Unweighted ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniform (r : Row) (rm : r∈entries) (h : Nat) :
    ∃ t0 : Nat, t0<2^(r.sep+h+3) ∧ ∀ w : Nat, ∃ p c : Nat,
      r.e.base.at (t0+2^(r.sep+h+3)*w)+1=2^r.sep*(2*p) ∧
      p+1=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3 := by
  obtain ⟨c0,pc,lc,oc,ph⟩ := ShadowBurdaAdjacentCRTV3.choose h
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  let m := (2:Nat)^(r.sep+h+3)
  let a := (2:Nat)^(r.sep+h+1)
  let N := (2:Nat)^(r.sep+1)
  have f : m=4*a := by unfold m a; rw [show r.sep+h+3=r.sep+h+1+2 by omega,Nat.pow_add]; ac_rfl
  have al : a*c0<m := by rw [f,Nat.mul_comm 4 a]; exact Nat.mul_lt_mul_of_pos_left lc (Nat.pow_pos (by decide))
  obtain ⟨t0,lt,cong⟩ := DyadicSelector.existsAffine (r.e.base.a+1+N) r.e.base.d (a*c0) (r.sep+h+3) od
  refine ⟨t0,lt,?_⟩
  intro w
  let t:=t0+m*w
  let x:=r.e.base.at t+1+N
  let v:=x/m
  have initial : (r.e.base.a+1+N+r.e.base.d*t0)%m=a*c0 := cong.trans (Nat.mod_eq_of_lt al)
  have rem : x%m=a*c0 := by
    have H : x=(r.e.base.a+1+N+r.e.base.d*t0)+m*(r.e.base.d*w) := by
      simp only [x,t,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [H,Nat.add_mul_mod_self_left,initial]
  have E : x=a*(c0+4*v) := by
    have D := Nat.mod_add_div x m
    rw [rem] at D
    change a*c0+m*v=x at D
    calc
      x = a*c0+m*v := D.symm
      _ = a*(c0+4*v) := by rw [f,Nat.mul_add]; ac_rfl
  let c:=c0+4*v
  have cp : 0<c := by unfold c; omega
  have C : c%2=1 := by unfold c; omega
  have M : (3^h*c)%4=3 := by
    unfold c
    rw [Nat.mul_add,show 3^h*(4*v)=4*(3^h*v) by ac_rfl,Nat.add_mul_mod_self_left]
    exact ph
  have pos : 0<2^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  let p:=2^h*c-1
  have P : p+1=2^h*c := by unfold p; omega
  have Nform : a=N*2^h := by unfold N a; rw [←Nat.pow_add]; congr 1; omega
  have EE : r.e.base.at t+1+N=N*(p+1) := by
    change x=N*(p+1)
    rw [P,←Nat.mul_assoc,←Nform]
    exact E
  rw [Nat.mul_add,Nat.mul_one] at EE
  have F : r.e.base.at t+1=N*p := Nat.add_right_cancel EE
  have R : r.e.base.at t+1=2^r.sep*(2*p) := by
    rw [F,show N=2^r.sep*2 by unfold N; rw [Nat.pow_succ],Nat.mul_assoc]
  exact ⟨p,c,R,P,C,M⟩
end ShadowBurdaDyadicAdjacentCRT
