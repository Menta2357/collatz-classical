import ShadowBurdaDyadicQuadOddNegativeNetV4
namespace ShadowBurdaDyadicQuadOddNegativeCRT
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicOddPort (rows)
open ShadowBurdaAdjacentEvenCRTV3 (bits)
open ShadowBurdaDyadicMultiOddCRT (lift)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniform (e : Row) (em : e∈entries) (r : PairRow) (rm : r∈rows) :
    ∃ n0 : Nat, n0<2^(13+bits r.root.d) ∧ ∀ x : Nat,
      ∃ u v w z t s : Nat, e.e.base.at (n0+2^(13+bits r.root.d)*x)+1=u ∧
        u%2=1 ∧ v%2=1 ∧ w%2=1 ∧ z%2=1 ∧ 3*u+1=2*v ∧ 3*v+1=2*w ∧
        3*w+1=2*z ∧ 3*z+1=2*(512*t+483) ∧ 9*t+8=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicOddCRT.rowOK r rm)
  let m := r.root.d
  let k := bits m
  let K := 9+k
  let Z := 1+K
  let W := 1+Z
  let V := 1+W
  let U := 1+V
  let M := (2:Nat)^(13+k)
  have D : m=2^k := ro.1
  obtain ⟨t0,tl,tc⟩ := DyadicSelector.existsAffine 8 9 r.root.a k (by decide)
  have tr : (9*t0+8)%m=r.root.a := by
    have ar : r.root.a<2^k := by rw [←D]; exact ro.2
    rw [D,show 9*t0+8=8+9*t0 by omega]
    exact tc.trans (Nat.mod_eq_of_lt ar)
  have tlt : 512*t0+483<2^K := by
    unfold K
    rw [Nat.pow_add,show (2:Nat)^9=512 by decide]; omega
  obtain ⟨z0,zl,Pz⟩ := lift 1 K (512*t0+483) (by decide) tlt
  obtain ⟨w0,wl,Pw⟩ := lift 1 Z z0 (by decide) zl
  obtain ⟨v0,vl,Pv⟩ := lift 1 W w0 (by decide) wl
  obtain ⟨u0,ul,Pu⟩ := lift 1 V v0 (by decide) vl
  have MF : M=2^U := by unfold M U V W Z K; congr 1; omega
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have ult : u0<M := by rw [MF]; exact ul
  obtain ⟨n0,nl,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d u0 (13+k) od
  refine ⟨n0,nl,?_⟩
  intro x
  let n:=n0+M*x
  let y:=e.e.base.at n+1
  let q:=y/M
  let u:=u0+2^U*q
  have C : (e.e.base.a+1+e.e.base.d*n0)%M=u0 := cong.trans (Nat.mod_eq_of_lt ult)
  have Rem : y%M=u0 := by
    have H : y=(e.e.base.a+1+e.e.base.d*n0)+M*(e.e.base.d*x) := by
      simp only [y,n,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [H,Nat.add_mul_mod_self_left,C]
  have E : y=u := by
    have Q := Nat.mod_add_div y M
    rw [Rem,MF] at Q
    unfold u q
    rw [MF]
    exact Q.symm
  obtain ⟨v,s,ou,F,ve⟩ := Pu q
  change u%2=1 at ou
  change 3*u+1=2*v at F
  obtain ⟨w,s',ov,G,we⟩ := Pv s
  rw [←ve] at ov G
  obtain ⟨z,s'',ow,J,ze⟩ := Pw s'
  rw [←we] at ow J
  obtain ⟨p,s''',oz,P,pe⟩ := Pz s''
  rw [←ze] at oz P
  let t:=t0+m*s'''
  have pe' : p=512*t+483 := by
    rw [pe]
    unfold K
    rw [Nat.pow_add,show (2:Nat)^9=512 by decide,←D]
    unfold t
    rw [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  rw [pe'] at P
  have T : (9*t+8)%m=r.root.a := by
    unfold t
    rw [show 9*(t0+m*s''')+8=(9*t0+8)+m*(9*s''') by rw [Nat.mul_add]; ac_rfl,Nat.add_mul_mod_self_left,tr]
  have S := ShadowBurdaGenericCheck.affineOfMod r.root (9*t+8) T
  exact ⟨u,v,w,z,t,_,E,ou,ov,ow,oz,F,G,J,P,S⟩
end ShadowBurdaDyadicQuadOddNegativeCRT
