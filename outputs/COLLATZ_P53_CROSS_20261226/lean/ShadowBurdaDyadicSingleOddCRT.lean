import ShadowBurdaDyadicSingleOddNet
namespace ShadowBurdaDyadicSingleOddCRT
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicOddPort (rows)
open ShadowBurdaAdjacentEvenCRTV3 (bits)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniform (e : Row) (em : e∈entries) (j : Nat) (hj : j+1<e.sep)
    (r : PairRow) (rm : r∈rows) :
    ∃ n0 : Nat, n0<2^(e.sep+1+bits r.root.d) ∧ ∀ w : Nat,
      ∃ u t s : Nat, e.e.base.at (n0+2^(e.sep+1+bits r.root.d)*w)+1=2^j*u ∧
        u%2=1 ∧ 3*u+1=2^(e.sep-j)*(2*t+1) ∧ t=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicOddCRT.rowOK r rm)
  let d := r.root.d
  let k := bits d
  let N := (2:Nat)^(e.sep-j)
  let L := (2:Nat)^(e.sep-j+1+k)
  let M := (2:Nat)^(e.sep+1+k)
  have D : d=2^k := ro.1
  have LF : L=N*2*d := by unfold L N; rw [D,Nat.pow_add,Nat.pow_succ]
  have MF : M=2^j*L := by unfold M L; rw [←Nat.pow_add]; congr 1; omega
  have Npos : 0<N := Nat.pow_pos (by decide)
  have lt0 : N*(2*r.root.a+1)<L := by
    rw [LF,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) Npos
  obtain ⟨u0,ul,uc⟩ := DyadicSelector.existsAffine 1 3 (N*(2*r.root.a+1)) (e.sep-j+1+k) (by decide)
  have U : (3*u0+1)%L=N*(2*r.root.a+1) := by
    rw [Nat.add_comm]
    exact uc.trans (Nat.mod_eq_of_lt lt0)
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have lt1 : 2^j*u0<M := by rw [MF]; exact Nat.mul_lt_mul_of_pos_left ul (Nat.pow_pos (by decide))
  obtain ⟨n0,nl,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (2^j*u0) (e.sep+1+k) od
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
  have UR : (3*u+1)%L=N*(2*r.root.a+1) := by
    unfold u
    rw [show 3*(u0+L*v)+1=(3*u0+1)+L*(3*v) by rw [Nat.mul_add]; ac_rfl,
      Nat.add_mul_mod_self_left,U]
  let z:=(3*u+1)/L
  let t:=r.root.a+d*z
  have Q := Nat.mod_add_div (3*u+1) L
  rw [UR] at Q
  change N*(2*r.root.a+1)+L*z=3*u+1 at Q
  have P : 3*u+1=N*(2*t+1) := by
    calc
      3*u+1 = N*(2*r.root.a+1)+L*z := Q.symm
      _ = N*(2*t+1) := by unfold t; rw [LF]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  have odd : u%2=1 := by
    have NN : N=2^((e.sep-j)-1)*2 := by unfold N; rw [←Nat.pow_succ]; congr 1; omega
    rw [NN,Nat.mul_assoc,show 2^((e.sep-j)-1)*(2*(2*t+1))=2*(2^((e.sep-j)-1)*(2*t+1)) by ac_rfl] at P
    omega
  exact ⟨u,t,z,E,odd,P,rfl⟩
end ShadowBurdaDyadicSingleOddCRT
