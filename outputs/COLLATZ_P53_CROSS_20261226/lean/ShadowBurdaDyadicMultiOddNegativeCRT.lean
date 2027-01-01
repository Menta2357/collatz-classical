import ShadowBurdaDyadicMultiOddNegativeNet
namespace ShadowBurdaDyadicMultiOddNegativeCRT
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicOddPort (rows)
open ShadowBurdaAdjacentEvenCRTV3 (bits)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
open ShadowBurdaDyadicMultiOddCRT (lift)
theorem uniform (e : Row) (em : e∈entries) (j b : Nat) (hj : j+1+b<e.sep)
    (r : PairRow) (rm : r∈rows) :
    ∃ n0 : Nat, n0<2^(e.sep+6+bits r.root.d) ∧ ∀ w : Nat,
      ∃ u v t s : Nat, e.e.base.at (n0+2^(e.sep+6+bits r.root.d)*w)+1=2^j*u ∧
        u%2=1 ∧ v%2=1 ∧ 3*u+1=2^(1+b)*v ∧
        3*v+1=2^(e.sep-j-1-b)*(64*t+25) ∧ 9*t+3=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicOddCRT.rowOK r rm)
  let d := r.root.d
  let k := bits d
  let l := e.sep-j-1-b
  let K := l+6+k
  let U := 1+b+K
  let M := (2:Nat)^(e.sep+6+k)
  have D : d=2^k := ro.1
  obtain ⟨t0,tl,tc⟩ := DyadicSelector.existsAffine 3 9 r.root.a k (by decide)
  have tr : (9*t0+3)%d=r.root.a := by
    have ar : r.root.a<2^k := by rw [←D]; exact ro.2
    rw [D,show 9*t0+3=3+9*t0 by omega]
    exact tc.trans (Nat.mod_eq_of_lt ar)
  have tlt : 64*t0+25<2^(6+k) := by
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide]; omega
  obtain ⟨v0,vl,V⟩ := lift l (6+k) (64*t0+25) (by unfold l; omega) tlt
  have vl' : v0<2^K := by unfold K; rwa [Nat.add_assoc]
  obtain ⟨u0,ul,Q⟩ := lift (1+b) K v0 (by omega) vl'
  have MF : M=2^j*2^U := by
    unfold M U K l
    rw [←Nat.pow_add]; congr 1; omega
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have lt1 : 2^j*u0<M := by rw [MF]; exact Nat.mul_lt_mul_of_pos_left ul (Nat.pow_pos (by decide))
  obtain ⟨n0,nl,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (2^j*u0) (e.sep+6+k) od
  refine ⟨n0,nl,?_⟩
  intro w
  let n:=n0+M*w
  let x:=e.e.base.at n+1
  let a:=x/M
  let u:=u0+2^U*a
  have C : (e.e.base.a+1+e.e.base.d*n0)%M=2^j*u0 := cong.trans (Nat.mod_eq_of_lt lt1)
  have Rem : x%M=2^j*u0 := by
    have H : x=(e.e.base.a+1+e.e.base.d*n0)+M*(e.e.base.d*w) := by
      simp only [x,n,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [H,Nat.add_mul_mod_self_left,C]
  have E : x=2^j*u := by
    have Q := Nat.mod_add_div x M
    rw [Rem] at Q
    change 2^j*u0+M*a=x at Q
    calc
      x = 2^j*u0+M*a := Q.symm
      _ = 2^j*u := by unfold u; rw [MF,Nat.mul_add,Nat.mul_assoc]
  obtain ⟨v,s,ou,F,ve⟩ := Q a
  change u%2=1 at ou
  change 3*u+1=2^(1+b)*v at F
  obtain ⟨p,z,ov,G,pe⟩ := V s
  rw [←Nat.add_assoc,←ve] at ov G
  let t:=t0+d*z
  have pe' : p=64*t+25 := by
    rw [pe,Nat.pow_add,show (2:Nat)^6=64 by decide,←D]
    unfold t
    rw [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  rw [pe'] at G
  have T : (9*t+3)%d=r.root.a := by
    unfold t
    rw [show 9*(t0+d*z)+3=(9*t0+3)+d*(9*z) by rw [Nat.mul_add]; ac_rfl,Nat.add_mul_mod_self_left,tr]
  have S := ShadowBurdaGenericCheck.affineOfMod r.root (9*t+3) T
  exact ⟨u,v,t,_,E,ou,ov,F,G,S⟩
end ShadowBurdaDyadicMultiOddNegativeCRT
