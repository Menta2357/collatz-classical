import RedV45ForcedAffine
import AdaptiveLeft
namespace RedV45
open AdaptiveOddRun
set_option maxHeartbeats 1500000
theorem forcedSecond (m d c a b e f : Nat) (hd:2≤d) (hc:0<c) (hb:b%2=1)
    (R:∀ t : Nat, e+4*(f*t)+c=3^d*(a+4*(b*t))) :
    ∃ n r : Nat, r<2^(n+m+6) ∧ ∀ t : Nat,
      orbit (a+4*(b*(r+2^(n+m+6)*t))) (2+(n+m+6)) =
      orbit (e+4*(f*(r+2^(n+m+6)*t))) (2+(n+m+6)) := by
  obtain ⟨D,C,A,B,E,G,hC,hB,H⟩:=twoForced d c a b e f hd hc hb R
  obtain ⟨n,r,hr,J⟩:=secondHeight m D C A B E G hC hB (fun t=>(H t).2.2)
  refine ⟨n,r,hr,?_⟩
  intro t
  rw [add (a+4*(b*(r+2^(n+m+6)*t))) 2 _,add (e+4*(f*(r+2^(n+m+6)*t))) 2 _,(H _).1,(H _).2.1,matchOrbit,matchOrbit]
  exact J t

theorem normalizedFamily (m d p z b delta : Nat) (hd:2≤d) (hp:p%2=1) (hz:0<z) (hb:b%2=1) :
    ∃ n r : Nat, r<2^(n+m+6) ∧ ∀ t : Nat,
      orbit (p*(z+4*(b*(r+2^(n+m+6)*t)))+delta) (2+(n+m+6)) =
      orbit (3^d*p*(z+4*(b*(r+2^(n+m+6)*t)))-1) (2+(n+m+6)) := by
  let a:=p*z+delta
  let B:=p*b
  let e:=3^d*p*z-1
  let G:=3^d*p*b
  have pq:0<p*z := Nat.mul_pos (by omega) hz
  have P:0<3^d*p*z := by rw [Nat.mul_assoc];exact Nat.mul_pos (Nat.pow_pos (by decide)) pq
  have hB:B%2=1 := by dsimp [B];rw [Nat.mul_mod,hp,hb]
  have EX : ∀ t : Nat, p*(z+4*(b*t))+delta=a+4*(B*t) := by
    intro t;dsimp [a,B];rw [Nat.mul_add];ac_rfl
  have EY : ∀ t : Nat, 3^d*p*(z+4*(b*t))-1=e+4*(G*t) := by
    intro t;dsimp [e,G];rw [Nat.mul_add,show 3^d*p*(4*(b*t))=4*(3^d*p*b*t) by ac_rfl];omega
  have R : ∀ t : Nat, e+4*(G*t)+(3^d*delta+1)=3^d*(a+4*(B*t)) := by
    intro t
    rw [←EX,←EY,Nat.mul_add (3^d) (p*(z+4*(b*t))) delta]
    have U : (3^d*p)*(z+4*(b*t))=3^d*(p*(z+4*(b*t))) := by ac_rfl
    have UP : 0<3^d*p*(z+4*(b*t)) := by rw [Nat.mul_add];omega
    rw [←U]
    omega
  obtain ⟨n,r,hr,H⟩:=forcedSecond m d (3^d*delta+1) a B e G hd (by omega) hB R
  exact ⟨n,r,hr,fun t=>by rw [EX,EY];exact H t⟩

theorem evenHeight (k u : Nat) (hu:0<u) :
    orbit (27*2^(2*k)*u+1) (2*k)=3^(k+3)*u+1 ∧
    orbit (243*2^(2*k)*u-1) (2*k)=3^(2*k+5)*u-1 := by
  constructor
  · have E:27*2^(2*k)*u+1=4^k*(27*u)+1 := by rw [Nat.pow_mul];congr 1;ac_rfl
    rw [E,AdaptiveLeft.pairRun,show 3^(k+3)=3^k*27 by rw [Nat.pow_add]]
    ac_rfl
  · rw [show 243*2^(2*k)*u-1=2^(2*k)*(243*u)-1 by congr 1;ac_rfl,
       oddRun _ _ (by omega),show 3^(2*k+5)=3^(2*k)*243 by rw [Nat.pow_add],Nat.mul_assoc]

theorem oddHeight (k u : Nat) (hu:0<u) :
    orbit (27*2^(2*k+1)*u+1) (2*k+1)=3^(k+4)*u+2 ∧
    orbit (243*2^(2*k+1)*u-1) (2*k+1)=3^(2*k+6)*u-1 := by
  constructor
  · rw [show 27*2^(2*k+1)*u+1=27*2^(2*k)*(2*u)+1 by rw [Nat.pow_succ];ac_rfl,
       add,(evenHeight k (2*u) (by omega)).1]
    change F (3^(k+3)*(2*u)+1)=3^(k+4)*u+2
    rw [show 3^(k+3)*(2*u)=2*(3^(k+3)*u) by ac_rfl,
      show 3^(k+4)=3^(k+3)*3 by rw [show k+4=k+3+1 by omega,Nat.pow_succ],
      show 3^(k+3)*3*u=3*(3^(k+3)*u) by ac_rfl]
    unfold F;rw [if_pos (by omega)];omega
  · rw [show 243*2^(2*k+1)*u-1=2^(2*k+1)*(243*u)-1 by congr 1;ac_rfl,
       oddRun _ _ (by omega),show 3^(2*k+6)=3^(2*k+1)*243 by rw [show 2*k+6=2*k+1+5 by omega,Nat.pow_add],Nat.mul_assoc]

theorem everyHeight (h m z b : Nat) (hz:0<z) (hb:b%2=1) :
    ∃ n r : Nat, r<2^(n+m+6) ∧ ∀ t : Nat,
      let u:=z+4*(b*(r+2^(n+m+6)*t))
      TerrasClock.orbit (27*2^h*u+1) (h+2+(n+m+6)) =
      TerrasClock.orbit (243*2^h*u-1) (h+2+(n+m+6)) := by
  let k:=h/2
  have cases:h=2*k ∨ h=2*k+1 := by dsimp [k];omega
  rcases cases with H|H
  · obtain ⟨n,r,hr,J⟩:=normalizedFamily m (k+2) (3^(k+3)) z b 1 (by omega) (powOdd _) hz hb
    refine ⟨n,r,hr,?_⟩
    intro t
    let u:=z+4*(b*(r+2^(n+m+6)*t))
    have hu:0<u := by dsimp [u];omega
    change TerrasClock.orbit _ _=TerrasClock.orbit _ _
    rw [H,←matchOrbit,←matchOrbit,show 2*k+2+(n+m+6)=2*k+(2+(n+m+6)) by omega,
      add (27*2^(2*k)*u+1) (2*k) _,add (243*2^(2*k)*u-1) (2*k) _,(evenHeight k u hu).1,(evenHeight k u hu).2]
    have P:3^(k+2)*3^(k+3)=3^(2*k+5) := by rw [←Nat.pow_add];congr 1;omega
    have K:=J t;rw [P] at K;exact K
  · obtain ⟨n,r,hr,J⟩:=normalizedFamily m (k+2) (3^(k+4)) z b 2 (by omega) (powOdd _) hz hb
    refine ⟨n,r,hr,?_⟩
    intro t
    let u:=z+4*(b*(r+2^(n+m+6)*t))
    have hu:0<u := by dsimp [u];omega
    change TerrasClock.orbit _ _=TerrasClock.orbit _ _
    rw [H,←matchOrbit,←matchOrbit,show 2*k+1+2+(n+m+6)=(2*k+1)+(2+(n+m+6)) by omega,
      add (27*2^(2*k+1)*u+1) (2*k+1) _,add (243*2^(2*k+1)*u-1) (2*k+1) _,(oddHeight k u hu).1,(oddHeight k u hu).2]
    have P:3^(k+2)*3^(k+4)=3^(2*k+6) := by rw [←Nat.pow_add];congr 1;omega
    have K:=J t;rw [P] at K;exact K
#print axioms everyHeight
end RedV45
