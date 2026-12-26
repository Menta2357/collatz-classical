import ShadowBurdaDyadicSingleOddEvenEndNet
namespace ShadowBurdaDyadicSingleOddEvenEndCRTV2
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaAdjacentEvenCRTV3 (bits rowOK odd3)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniform (e : Row) (em : e∈entries) (j c a k : Nat) (hj : j+1<e.sep)
    (cl : c<16) (al : a<2^k) :
    ∃ n0 : Nat, n0<2^(e.sep+4+k) ∧ ∀ w : Nat,
      ∃ u v s : Nat, e.e.base.at (n0+2^(e.sep+4+k)*w)+1=2^j*u ∧
        u%2=1 ∧ 3*u+1=2^(e.sep-j)*(16*v+c) ∧ v=a+2^k*s := by
  let d := (2:Nat)^k
  let N := (2:Nat)^(e.sep-j)
  let L := (2:Nat)^(e.sep-j+4+k)
  let M := (2:Nat)^(e.sep+4+k)
  have LF : L=N*(16*d) := by unfold L N d; rw [Nat.pow_add,Nat.pow_add,show (2:Nat)^4=16 by decide]; ac_rfl
  have MF : M=2^j*L := by unfold M L; rw [←Nat.pow_add]; congr 1; omega
  have Npos : 0<N := Nat.pow_pos (by decide)
  have lt0 : N*(16*a+c)<L := by
    rw [LF]
    exact Nat.mul_lt_mul_of_pos_left (by omega) Npos
  obtain ⟨u0,ul,uc⟩ := DyadicSelector.existsAffine 1 3 (N*(16*a+c)) (e.sep-j+4+k) (by decide)
  have U : (3*u0+1)%L=N*(16*a+c) := by
    rw [Nat.add_comm]
    exact uc.trans (Nat.mod_eq_of_lt lt0)
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have lt1 : 2^j*u0<M := by rw [MF]; exact Nat.mul_lt_mul_of_pos_left ul (Nat.pow_pos (by decide))
  obtain ⟨n0,nl,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (2^j*u0) (e.sep+4+k) od
  refine ⟨n0,nl,?_⟩
  intro w
  let n:=n0+M*w
  let x:=e.e.base.at n+1
  let v:=x/M
  let u:=u0+L*v
  have C : (e.e.base.a+1+e.e.base.d*n0)%M=2^j*u0 := cong.trans (Nat.mod_eq_of_lt lt1)
  have Rem : x%M=2^j*u0 := by
    have H : x=(e.e.base.a+1+e.e.base.d*n0)+M*(e.e.base.d*w) := by
      simp only [x,n,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [H,Nat.add_mul_mod_self_left,C]
  have E : x=2^j*u := by
    have Q := Nat.mod_add_div x M
    rw [Rem] at Q
    change 2^j*u0+M*v=x at Q
    calc
      x = 2^j*u0+M*v := Q.symm
      _ = 2^j*u := by unfold u; rw [MF,Nat.mul_add,Nat.mul_assoc]
  have UR : (3*u+1)%L=N*(16*a+c) := by
    unfold u
    rw [show 3*(u0+L*v)+1=(3*u0+1)+L*(3*v) by rw [Nat.mul_add]; ac_rfl,
      Nat.add_mul_mod_self_left,U]
  let z:=(3*u+1)/L
  let t:=a+d*z
  have Q := Nat.mod_add_div (3*u+1) L
  rw [UR] at Q
  change N*(16*a+c)+L*z=3*u+1 at Q
  have P : 3*u+1=N*(16*t+c) := by
    calc
      3*u+1 = N*(16*a+c)+L*z := Q.symm
      _ = N*(16*t+c) := by unfold t; rw [LF]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  have odd : u%2=1 := by
    have NN : N=2^((e.sep-j)-1)*2 := by unfold N; rw [←Nat.pow_succ]; congr 1; omega
    rw [NN,Nat.mul_assoc,show 2^((e.sep-j)-1)*(2*(16*t+c))=2*(2^((e.sep-j)-1)*(16*t+c)) by ac_rfl] at P
    omega
  exact ⟨u,t,z,E,odd,P,rfl⟩
end ShadowBurdaDyadicSingleOddEvenEndCRTV2
