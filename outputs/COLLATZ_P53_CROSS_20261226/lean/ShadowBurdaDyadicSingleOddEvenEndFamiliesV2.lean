import ShadowBurdaDyadicSingleOddEvenEndCRTV2
namespace ShadowBurdaDyadicSingleOddEvenEndFamiliesV2
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaAdjacentEvenCRTV3 (bits rowOK odd3)
open ShadowBurdaDyadicSingleOddEvenEndNet (Guard Paid)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem oddUniform (e : Row) (em : e∈entries) (j h : Nat) (hj : j+1<e.sep) :
    ∃ n0 : Nat, n0<2^(e.sep+h+6) ∧ ∀ w : Nat,
      ∃ u v c : Nat, e.e.base.at (n0+2^(e.sep+h+6)*w)+1=2^j*u ∧
        u%2=1 ∧ 3*u+1=2^(e.sep-j)*(16*v+10) ∧
        3*v+3=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3 := by
  obtain ⟨c0,pc,lc,oc,ph⟩ := ShadowBurdaAdjacentCRTV3.choose h
  let m := (2:Nat)^(h+2)
  let a := (2:Nat)^h
  have ma : m=4*a := by unfold m a; rw [Nat.pow_add]; change 2^h*4=4*2^h; ac_rfl
  have al : a*c0<m := by rw [ma,Nat.mul_comm 4 a]; exact Nat.mul_lt_mul_of_pos_left lc (Nat.pow_pos (by decide))
  obtain ⟨v0,vl,vc⟩ := DyadicSelector.existsAffine 3 3 (a*c0) (h+2) (by decide)
  have V : (3*v0+3)%m=a*c0 := by
    rw [Nat.add_comm]
    exact vc.trans (Nat.mod_eq_of_lt al)
  obtain ⟨n0,nl,H⟩ := ShadowBurdaDyadicSingleOddEvenEndCRTV2.uniform e em j 10 v0 (h+2) hj (by decide) vl
  rw [show e.sep+4+(h+2)=e.sep+h+6 by omega] at nl H
  refine ⟨n0,nl,?_⟩
  intro w
  obtain ⟨u,v,s,E,od,P,R⟩ := H w
  have VR : (3*v+3)%m=a*c0 := by
    rw [R,show 3*(v0+m*s)+3=(3*v0+3)+m*(3*s) by rw [Nat.mul_add]; ac_rfl,
       Nat.add_mul_mod_self_left,V]
  let d:=(3*v+3)/m
  let c:=c0+4*d
  have Q : 3*v+3=a*c := by
    have Q := Nat.mod_add_div (3*v+3) m
    rw [VR] at Q
    change a*c0+m*d=3*v+3 at Q
    calc
      3*v+3 = a*c0+m*d := Q.symm
      _ = a*c := by unfold c; rw [ma,Nat.mul_add]; ac_rfl
  have CM : (3^h*c)%4=3 := by
    unfold c
    rw [Nat.mul_add,show 3^h*(4*d)=4*(3^h*d) by ac_rfl,Nat.add_mul_mod_self_left]
    exact ph
  exact ⟨u,v,c,E,od,P,Q,by unfold c; omega,CM⟩
theorem evenUniform (e : Row) (em : e∈entries) (j h : Nat) (hj : j+1<e.sep)
    (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈ShadowBurdaAdjacentEvenV2.rows) :
    ∃ n0 : Nat, n0<2^(e.sep+4+2*h+bits r.root.d) ∧ ∀ w : Nat,
      ∃ u v b s : Nat, e.e.base.at (n0+2^(e.sep+4+2*h+bits r.root.d)*w)+1=2^j*u ∧
        u%2=1 ∧ 3*u+1=2^(e.sep-j)*(16*v+2) ∧ 3*v=4^h*b ∧ 3^h*b=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp rowOK r rm)
  let k := bits r.root.d
  let d := r.root.d
  have D : d=2^k := ro.1
  obtain ⟨b0,blt,bc⟩ := DyadicSelector.existsAffine 0 (3^(h+1)) r.root.a k (odd3 (h+1))
  have br : (3^(h+1)*b0)%d=r.root.a := by
    have ar : r.root.a < 2^k := by rw [←D]; exact ro.2.1
    rw [D]
    simpa [Nat.zero_add,Nat.mod_eq_of_lt ar] using bc
  have blt' : b0<d := by rw [D]; exact blt
  have Mform : (2:Nat)^(2*h+k)=4^h*d := by
    rw [D,Nat.pow_add,Nat.pow_mul]
  have cl : 4^h*b0<2^(2*h+k) := by
    rw [Mform]
    exact Nat.mul_lt_mul_of_pos_left blt' (Nat.pow_pos (by decide))
  obtain ⟨n0,nl,H⟩ := ShadowBurdaDyadicSingleOddEvenEndCRTV2.uniform e em j 2 (4^h*b0) (2*h+k) hj (by decide) cl
  change n0<2^(e.sep+4+(2*h+k)) at nl
  rw [show e.sep+4+(2*h+k)=e.sep+4+2*h+k by omega] at nl H
  refine ⟨n0,nl,?_⟩
  intro w
  obtain ⟨u,v,s,E,od,P,R⟩ := H w
  let z:=b0+d*s
  let b:=3*z
  have V : v=4^h*z := by rw [R,Mform]; unfold z; rw [Nat.mul_add,Nat.mul_assoc]
  have F : 3*v=4^h*b := by rw [V]; unfold b; ac_rfl
  have B : (3^h*b)%d=r.root.a := by
    unfold b z
    rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.mul_add,
      show 3^(h+1)*(d*s)=d*(3^(h+1)*s) by ac_rfl,Nat.add_mul_mod_self_left,br]
  have S := ShadowBurdaGenericCheck.affineOfMod r.root (3^h*b) B
  exact ⟨u,v,b,_,E,od,P,F,S⟩
end ShadowBurdaDyadicSingleOddEvenEndFamiliesV2
