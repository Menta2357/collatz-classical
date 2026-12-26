import ShadowBurdaDyadicOddOneNet
namespace ShadowBurdaDyadicOddOneCRTV2
open Phase85Unweighted ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniform (e : Row) (em : e∈entries) (h : Nat) :
    ∃ n0 : Nat, n0<2^(e.sep+h+6) ∧ ∀ w : Nat, ∃ v c : Nat,
      e.e.base.at (n0+2^(e.sep+h+6)*w)+1=2^(e.sep-1)*(17+32*v) ∧
      6+9*v=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3 := by
  obtain ⟨c0,pc,lc,oc,ph⟩ := ShadowBurdaAdjacentCRTV3.choose h
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have hk := (of_decide_eq_true H.1.2).2.2.2.1
  let m := (2:Nat)^(h+2)
  let a := (2:Nat)^h
  have ma : m=4*a := by unfold m a; rw [Nat.pow_add]; change 2^h*4=4*2^h; ac_rfl
  have al : a*c0<m := by rw [ma,Nat.mul_comm 4 a]; exact Nat.mul_lt_mul_of_pos_left lc (Nat.pow_pos (by decide))
  obtain ⟨v0,vl,vc⟩ := DyadicSelector.existsAffine 6 9 (a*c0) (h+2) (by decide)
  have V : (6+9*v0)%m=a*c0 := vc.trans (Nat.mod_eq_of_lt al)
  let N := (2:Nat)^(e.sep-1)
  let M := (2:Nat)^(e.sep+h+6)
  have MF : M=N*32*m := by
    unfold M N m
    rw [show e.sep+h+6=(e.sep-1)+5+(h+2) by omega,Nat.pow_add,Nat.pow_add]
  have lt0 : N*(17+32*v0)<M := by
    rw [MF,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  obtain ⟨n0,nl,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (N*(17+32*v0)) (e.sep+h+6) od
  refine ⟨n0,nl,?_⟩
  intro w
  let n:=n0+M*w
  let x:=e.e.base.at n+1
  let j:=x/M
  let v:=v0+m*j
  have C : (e.e.base.a+1+e.e.base.d*n0)%M=N*(17+32*v0) := cong.trans (Nat.mod_eq_of_lt lt0)
  have Rem : x%M=N*(17+32*v0) := by
    have H : x=(e.e.base.a+1+e.e.base.d*n0)+M*(e.e.base.d*w) := by
      simp only [x,n,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [H,Nat.add_mul_mod_self_left,C]
  have E : x=N*(17+32*v) := by
    have Q := Nat.mod_add_div x M
    rw [Rem] at Q
    change N*(17+32*v0)+M*j=x at Q
    calc
      x = N*(17+32*v0)+M*j := Q.symm
      _ = N*(17+32*v) := by unfold v; rw [MF]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  have VR : (6+9*v)%m=a*c0 := by
    unfold v
    rw [show 6+9*(v0+m*j)=(6+9*v0)+m*(9*j) by rw [Nat.mul_add]; ac_rfl,Nat.add_mul_mod_self_left,V]
  let d:=(6+9*v)/m
  let c:=c0+4*d
  have P : 6+9*v=a*c := by
    have Q := Nat.mod_add_div (6+9*v) m
    rw [VR] at Q
    change a*c0+m*d=6+9*v at Q
    calc
      6+9*v = a*c0+m*d := Q.symm
      _ = a*c := by unfold c; rw [ma,Nat.mul_add]; ac_rfl
  have CM : (3^h*c)%4=3 := by
    unfold c
    rw [Nat.mul_add,show 3^h*(4*d)=4*(3^h*d) by ac_rfl,Nat.add_mul_mod_self_left]
    exact ph
  exact ⟨v,c,E,P,by unfold c; omega,CM⟩
end ShadowBurdaDyadicOddOneCRTV2
