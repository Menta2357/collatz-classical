import ShadowBurdaDyadicTripleOddNegativeNet
namespace ShadowBurdaDyadicTripleOddNegativeCRT
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaDyadicMultiOddCRT (lift)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
open ShadowBurdaDyadicOddPort (rows)
open ShadowBurdaAdjacentEvenCRTV3 (bits)
theorem uniform (e : Row) (em : e∈entries) (j b d : Nat) (hj : j+1+b+1+d<e.sep)
    (r : PairRow) (rm : r∈rows) :
    ∃ n0 : Nat, n0<2^(e.sep+6+bits r.root.d) ∧ ∀ x : Nat,
      ∃ u v w t s : Nat, e.e.base.at (n0+2^(e.sep+6+bits r.root.d)*x)+1=2^j*u ∧
        u%2=1 ∧ v%2=1 ∧ w%2=1 ∧ 3*u+1=2^(1+b)*v ∧ 3*v+1=2^(1+d)*w ∧
        3*w+1=2^(e.sep-j-2-b-d)*(64*t+53) ∧ 3*t+2=r.root.at s := by
  have ro := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicOddCRT.rowOK r rm)
  let m := r.root.d
  let k := bits m
  let l := e.sep-j-2-b-d
  let K := l+6+k
  let V := 1+d+K
  let U := 1+b+V
  let M := (2:Nat)^(e.sep+6+k)
  have D : m=2^k := ro.1
  obtain ⟨t0,tl,tc⟩ := DyadicSelector.existsAffine 2 3 r.root.a k (by decide)
  have tr : (3*t0+2)%m=r.root.a := by
    have ar : r.root.a<2^k := by rw [←D]; exact ro.2
    rw [D,show 3*t0+2=2+3*t0 by omega]
    exact tc.trans (Nat.mod_eq_of_lt ar)
  have tlt : 64*t0+53<2^(6+k) := by
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide]; omega
  obtain ⟨w0,wl,W⟩ := lift l (6+k) (64*t0+53) (by unfold l; omega) tlt
  have wl' : w0<2^K := by unfold K; rwa [Nat.add_assoc]
  obtain ⟨v0,vl,R⟩ := lift (1+d) K w0 (by omega) wl'
  obtain ⟨u0,ul,Q⟩ := lift (1+b) V v0 (by omega) vl
  have MF : M=2^j*2^U := by
    unfold M U V K l
    rw [←Nat.pow_add]; congr 1; omega
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have lt1 : 2^j*u0<M := by rw [MF]; exact Nat.mul_lt_mul_of_pos_left ul (Nat.pow_pos (by decide))
  obtain ⟨n0,nl,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (2^j*u0) (e.sep+6+k) od
  refine ⟨n0,nl,?_⟩
  intro x
  let n:=n0+M*x
  let y:=e.e.base.at n+1
  let q:=y/M
  let u:=u0+2^U*q
  have C : (e.e.base.a+1+e.e.base.d*n0)%M=2^j*u0 := cong.trans (Nat.mod_eq_of_lt lt1)
  have Rem : y%M=2^j*u0 := by
    have H : y=(e.e.base.a+1+e.e.base.d*n0)+M*(e.e.base.d*x) := by
      simp only [y,n,Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
    rw [H,Nat.add_mul_mod_self_left,C]
  have E : y=2^j*u := by
    have Q := Nat.mod_add_div y M
    rw [Rem] at Q
    change 2^j*u0+M*q=y at Q
    calc
      y = 2^j*u0+M*q := Q.symm
      _ = 2^j*u := by unfold u; rw [MF,Nat.mul_add,Nat.mul_assoc]
  obtain ⟨v,s,ou,F,ve⟩ := Q q
  change u%2=1 at ou
  change 3*u+1=2^(1+b)*v at F
  obtain ⟨w,z,ov,G,we⟩ := R s
  rw [←ve] at ov G
  obtain ⟨p,z',ow,J,pe⟩ := W z
  rw [←Nat.add_assoc,←we] at ow J
  let t:=t0+m*z'
  have pe' : p=64*t+53 := by
    rw [pe,Nat.pow_add,show (2:Nat)^6=64 by decide]
    unfold t; rw [D]
    rw [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  rw [pe'] at J
  have T : (3*t+2)%m=r.root.a := by
    unfold t
    rw [show 3*(t0+m*z')+2=(3*t0+2)+m*(3*z') by rw [Nat.mul_add]; ac_rfl,Nat.add_mul_mod_self_left,tr]
  have S := ShadowBurdaGenericCheck.affineOfMod r.root (3*t+2) T
  exact ⟨u,v,w,t,_,E,ou,ov,ow,F,G,J,S⟩
end ShadowBurdaDyadicTripleOddNegativeCRT
