import MinYNeighborSignedReturn
namespace MinYSignedCarry
open MinYWeight1075 MinYNeighborTransition

def Obligation (C : Nat → Prop) (x y : Nat) : Prop := C x → C y
theorem physical (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (x y : Nat) :
    Obligation C x y ↔ Obligation C (F x) (F y) := by
  unfold Obligation
  rw [I x,I y]

theorem evenEven (p b u v : Nat) (E : 2*v+2*b=p*(2*u)) :
    F (2*v)+b=p*F (2*u) := by
  have U : F (2*u)=u := by unfold F; rw [if_pos (by omega)]; omega
  have V : F (2*v)=v := by unfold F; rw [if_pos (by omega)]; omega
  rw [U,V]
  rw [show p*(2*u)=2*(p*u) by ac_rfl] at E
  omega

theorem evenOdd (p b u v : Nat) (E : 2*v+1+b=p*(2*u)) (B : b%2=1) :
    F (2*v+1)+(3*b-1)/2=(3*p)*F (2*u) := by
  have U : F (2*u)=u := by unfold F; rw [if_pos (by omega)]; omega
  have V : F (2*v+1)=3*v+2 := by unfold F; rw [if_neg (by omega)]; omega
  rw [U,V,show (3*p)*u=3*(p*u) by ac_rfl]
  rw [show p*(2*u)=2*(p*u) by ac_rfl] at E
  omega

theorem oddEven (d b u v : Nat) (E : 2*v+b=(3*d)*(2*u+1)) (B : (d+b)%2=0) :
    F (2*v)+(d+b)/2=d*F (2*u+1) := by
  have U : F (2*u+1)=3*u+2 := by unfold F; rw [if_neg (by omega)]; omega
  have V : F (2*v)=v := by unfold F; rw [if_pos (by omega)]; omega
  rw [U,V,show d*(3*u+2)=3*(d*u)+2*d by rw [Nat.mul_add]; congr 1 <;> ac_rfl]
  rw [show (3*d)*(2*u+1)=6*(d*u)+3*d by rw [Nat.mul_add,Nat.mul_one]; congr 1; ac_rfl] at E
  omega

theorem oddOdd (p b u v : Nat) (E : 2*v+1+b=p*(2*u+1)) (B : (3*b+p-1)%2=0)
    (P : 0<p) :
    F (2*v+1)+(3*b+p-1)/2=p*F (2*u+1) := by
  have U : F (2*u+1)=3*u+2 := by unfold F; rw [if_neg (by omega)]; omega
  have V : F (2*v+1)=3*v+2 := by unfold F; rw [if_neg (by omega)]; omega
  rw [U,V,show p*(3*u+2)=3*(p*u)+2*p by rw [Nat.mul_add]; congr 1 <;> ac_rfl]
  rw [show p*(2*u+1)=2*(p*u)+p by rw [Nat.mul_add,Nat.mul_one]; congr 1; ac_rfl] at E
  omega

def SignedPower (C : Nat → Prop) (e q : Nat) : Prop := C q → C (3^e*q-1)
theorem signedEven (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (e u : Nat) (U : 0<u) :
    SignedPower C e (2*u) ↔ SignedPower C (e+1) u := by
  have P : 0<3^e*u := Nat.mul_pos (Nat.pow_pos (by decide)) U
  have A : 3^e*(2*u)=2*(3^e*u) := by ac_rfl
  have B : F (3^e*(2*u)-1)=3^(e+1)*u-1 := by
    rw [A,Nat.pow_succ',Nat.mul_assoc]
    unfold F
    rw [if_neg (by omega)]
    omega
  have E : F (2*u)=u := by unfold F; rw [if_pos (by omega)]; omega
  unfold SignedPower
  rw [←I (2*u),E,←I (3^e*(2*u)-1),B]

theorem evenRun (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (r e u : Nat) (U : 0<u) :
    SignedPower C e (2^r*u) ↔ SignedPower C (e+r) u := by
  induction r generalizing e with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have K := signedEven C I e (2^r*u) (Nat.mul_pos (Nat.pow_pos (by decide)) U)
    have H := ih (e+1)
    rw [show e+(r+1)=e+1+r by omega]
    exact K.trans H

-- Pure odd/even words cannot coincide uniformly when their affine offsets have opposite signs.
theorem pureOffsetVeto (a b carry : Nat) (B : 0<b) :
    ¬ (a+carry+b=a) := by omega
end MinYSignedCarry
