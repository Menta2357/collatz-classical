import ShadowBurdaDyadicTripleOddNet
namespace ShadowBurdaDyadicTripleOddCRT
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaDyadicMultiOddCRT (lift)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem uniform (e : Row) (em : e∈entries) (j b d h : Nat) (hj : j+1+b+1+d<e.sep) :
    ∃ n0 : Nat, n0<2^(e.sep+h+11) ∧ ∀ x : Nat,
      ∃ u v w t c : Nat, e.e.base.at (n0+2^(e.sep+h+11)*x)+1=2^j*u ∧
        u%2=1 ∧ v%2=1 ∧ w%2=1 ∧ 3*u+1=2^(1+b)*v ∧ 3*v+1=2^(1+d)*w ∧
        3*w+1=2^(e.sep-j-2-b-d)*(512*t+282) ∧
        9*t+6=2^h*c ∧ c%2=1 ∧ (3^h*c)%4=3 := by
  obtain ⟨c0,pc,lc,oc,ph⟩ := ShadowBurdaAdjacentCRTV3.choose h
  let k := h+2
  let a := (2:Nat)^h
  let m := (2:Nat)^k
  let l := e.sep-j-2-b-d
  let K := l+9+k
  let V := 1+d+K
  let U := 1+b+V
  let M := (2:Nat)^(e.sep+h+11)
  have ma : m=4*a := by unfold m k a; rw [Nat.pow_add]; change 2^h*4=4*2^h; ac_rfl
  have al : a*c0<m := by rw [ma,Nat.mul_comm 4 a]; exact Nat.mul_lt_mul_of_pos_left lc (Nat.pow_pos (by decide))
  obtain ⟨t0,tl,tc⟩ := DyadicSelector.existsAffine 6 9 (a*c0) k (by decide)
  have tr : (9*t0+6)%m=a*c0 := by
    rw [Nat.add_comm]
    exact tc.trans (Nat.mod_eq_of_lt al)
  have tlt : 512*t0+282<2^(9+k) := by
    rw [Nat.pow_add,show (2:Nat)^9=512 by decide]; omega
  obtain ⟨w0,wl,W⟩ := lift l (9+k) (512*t0+282) (by unfold l; omega) tlt
  have wl' : w0<2^K := by unfold K; rwa [Nat.add_assoc]
  obtain ⟨v0,vl,R⟩ := lift (1+d) K w0 (by omega) wl'
  obtain ⟨u0,ul,Q⟩ := lift (1+b) V v0 (by omega) vl
  have MF : M=2^j*2^U := by
    unfold M U V K l k
    rw [←Nat.pow_add]; congr 1; omega
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have lt1 : 2^j*u0<M := by rw [MF]; exact Nat.mul_lt_mul_of_pos_left ul (Nat.pow_pos (by decide))
  obtain ⟨n0,nl,cong⟩ := DyadicSelector.existsAffine (e.e.base.a+1) e.e.base.d (2^j*u0) (e.sep+h+11) od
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
  have pe' : p=512*t+282 := by
    rw [pe,Nat.pow_add,show (2:Nat)^9=512 by decide]
    unfold t m
    rw [Nat.mul_add,Nat.mul_assoc]; ac_rfl
  rw [pe'] at J
  have T : (9*t+6)%m=a*c0 := by
    unfold t
    rw [show 9*(t0+m*z')+6=(9*t0+6)+m*(9*z') by rw [Nat.mul_add]; ac_rfl,Nat.add_mul_mod_self_left,tr]
  let g:=(9*t+6)/m
  let c:=c0+4*g
  have P : 9*t+6=a*c := by
    have Q := Nat.mod_add_div (9*t+6) m
    rw [T] at Q
    change a*c0+m*g=9*t+6 at Q
    calc
      9*t+6 = a*c0+m*g := Q.symm
      _ = a*c := by unfold c; rw [ma,Nat.mul_add]; ac_rfl
  have CM : (3^h*c)%4=3 := by
    unfold c
    rw [Nat.mul_add,show 3^h*(4*g)=4*(3^h*g) by ac_rfl,Nat.add_mul_mod_self_left]
    exact ph
  exact ⟨u,v,w,t,c,E,ou,ov,ow,F,G,J,P,by unfold c; omega,CM⟩
end ShadowBurdaDyadicTripleOddCRT
