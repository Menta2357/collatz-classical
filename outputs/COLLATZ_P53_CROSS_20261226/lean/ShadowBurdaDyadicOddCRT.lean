import ShadowBurdaDyadicOddNet
namespace ShadowBurdaDyadicOddCRT
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicOddPort (rows)
open ShadowBurdaAdjacentEvenCRTV3 (bits)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem rowOK : rows.all (fun r => decide (r.root.d=2^(bits r.root.d) ∧ r.root.a<r.root.d))=true := by
  decide +kernel
theorem uniform (e : Row) (em : e∈entries) (r : PairRow) (rm : r∈rows) :
    ∃ t0 : Nat, t0<2^(e.sep+1+bits r.root.d) ∧ ∀ w : Nat,
      ∃ t s : Nat, e.e.base.at (t0+2^(e.sep+1+bits r.root.d)*w)+1=2^(e.sep-1)*(4*t+3) ∧
        3*t+2=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp rowOK r rm)
  let k := bits r.root.d
  let d := r.root.d
  let N := (2:Nat)^(e.sep-1)
  let M := (2:Nat)^(e.sep+1+k)
  have D : d=2^k := ro.1
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have hk := (of_decide_eq_true H.1.2).2.2.2.1
  have Mform : M=N*4*d := by
    unfold M N
    rw [D,show e.sep+1+k=(e.sep-1)+2+k by omega,Nat.pow_add,Nat.pow_add]
  obtain ⟨b0,blt,bc⟩ := DyadicSelector.existsAffine 2 3 r.root.a k (by decide)
  have br : (3*b0+2)%d=r.root.a := by
    have ar : r.root.a<2^k := by rw [←D]; exact ro.2
    rw [D,show 3*b0+2=2+3*b0 by omega]
    exact bc.trans (Nat.mod_eq_of_lt ar)
  have blt' : b0<d := by rw [D]; exact blt
  have lt0 : N*(4*b0+3)<M := by
    rw [Mform,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  obtain ⟨t0,lt,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (N*(4*b0+3)) (e.sep+1+k) od
  refine ⟨t0,lt,?_⟩
  intro w
  let n:=t0+M*w
  let x:=e.e.base.at n+1
  let v:=x/M
  let b:=b0+d*v
  have C : (e.e.base.a+1+e.e.base.d*t0)%M=N*(4*b0+3) := cong.trans (Nat.mod_eq_of_lt lt0)
  have Rem : x%M=N*(4*b0+3) := by
    have ex : x=(e.e.base.a+1+e.e.base.d*t0)+M*(e.e.base.d*w) := by
      simp only [x,n,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [ex,Nat.add_mul_mod_self_left,C]
  have E : x=N*(4*b+3) := by
    have Q := Nat.mod_add_div x M
    rw [Rem] at Q
    change N*(4*b0+3)+M*v=x at Q
    calc
      x = N*(4*b0+3)+M*v := Q.symm
      _ = N*(4*b+3) := by unfold b; rw [Mform]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  have B : (3*b+2)%d=r.root.a := by
    unfold b
    rw [Nat.mul_add,show 3*(d*v)=d*(3*v) by ac_rfl,
        show 3*b0+d*(3*v)+2=(3*b0+2)+d*(3*v) by ac_rfl,
        Nat.add_mul_mod_self_left,br]
  have s := ShadowBurdaGenericCheck.affineOfMod r.root (3*b+2) B
  exact ⟨b,_,E,s⟩
end ShadowBurdaDyadicOddCRT
