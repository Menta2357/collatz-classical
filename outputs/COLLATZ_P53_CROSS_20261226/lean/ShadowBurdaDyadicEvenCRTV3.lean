import ShadowBurdaDyadicEvenNet
namespace ShadowBurdaDyadicEvenCRTV3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaDyadicAdjacent
open ShadowBurdaAdjacentEvenCRTV3 (bits rowOK odd3)
open ShadowBurdaAdjacentEvenV2 (rows)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniform (e : Row) (em : e∈entries) (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈rows) (h : Nat) :
    ∃ t0 : Nat, t0<2^(e.sep+2*h+1+bits r.root.d) ∧ ∀ w : Nat,
      ∃ b s : Nat, e.e.base.at (t0+2^(e.sep+2*h+1+bits r.root.d)*w)+1=2^e.sep*(1+2*(4^h*b)) ∧
        3^h*b=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp rowOK r rm)
  let k := bits r.root.d
  let d := r.root.d
  let N := (2:Nat)^e.sep
  let F := N*(2*4^h)
  let M := (2:Nat)^(e.sep+2*h+1+k)
  have D : d=2^k := ro.1
  have Mform : M=F*d := by
    unfold M F N
    rw [D,Nat.pow_add,Nat.pow_succ,Nat.pow_add,Nat.pow_mul]
    ac_rfl
  obtain ⟨b0,blt,bc⟩ := DyadicSelector.existsAffine 0 (3^h) r.root.a k (odd3 h)
  have br : (3^h*b0)%d=r.root.a := by
    have ar : r.root.a < 2^k := by rw [←D]; exact ro.2.1
    rw [D]
    simpa [Nat.zero_add,Nat.mod_eq_of_lt ar] using bc
  have blt' : b0<d := by rw [D]; exact blt
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have Npos : 0<N := Nat.pow_pos (by decide)
  have Fgt : N<F := by
    have V : 1<2*4^h := by have P : 0<4^h := Nat.pow_pos (by decide); omega
    unfold F
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left V Npos
  have lt0 : N+F*b0<M := by
    have P := Nat.mul_le_mul_left F (show b0+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one,←Mform] at P
    omega
  obtain ⟨t0,lt,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (N+F*b0) (e.sep+2*h+1+k) od
  refine ⟨t0,lt,?_⟩
  intro w
  let t:=t0+M*w
  let x:=e.e.base.at t+1
  let v:=x/M
  let b:=b0+d*v
  have C : (e.e.base.a+1+e.e.base.d*t0)%M=N+F*b0 := cong.trans (Nat.mod_eq_of_lt lt0)
  have Rem : x%M=N+F*b0 := by
    have ex : x=(e.e.base.a+1+e.e.base.d*t0)+M*(e.e.base.d*w) := by
      simp only [x,t,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [ex,Nat.add_mul_mod_self_left,C]
  have E : x=N+F*b := by
    have Q := Nat.mod_add_div x M
    rw [Rem] at Q
    change N+F*b0+M*v=x at Q
    calc
      x = N+F*b0+M*v := Q.symm
      _ = N+F*b := by unfold b; rw [Mform,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]; ac_rfl
  have B : (3^h*b)%d=r.root.a := by
    unfold b
    rw [Nat.mul_add,show 3^h*(d*v)=d*(3^h*v) by ac_rfl,Nat.add_mul_mod_self_left,br]
  have s := ShadowBurdaGenericCheck.affineOfMod r.root (3^h*b) B
  have NN : N+F*b=2^e.sep*(1+2*(4^h*b)) := by
    unfold F
    change N+N*(2*4^h)*b=N*(1+2*(4^h*b))
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  exact ⟨b,_,E.trans NN,s⟩
end ShadowBurdaDyadicEvenCRTV3
