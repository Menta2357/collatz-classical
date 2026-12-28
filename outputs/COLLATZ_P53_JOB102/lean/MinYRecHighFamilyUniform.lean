import MinYRecHighFamilyJoint
namespace MinYRecHighFamilyUniform
open WMinReturn911 MinYRecHighFamily MinYRecHighFamilyJoint
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def jA (n u : Nat) := 2^(209+3*n)*u-414253
def jB (n u : Nat) := 2^(1+3*n)*3^121*u-3
theorem upper (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n u : Nat) (P : 0<u) :
    C (27*jA n u+20) ↔ C (3^(188+3*n)*u-1) := by
  unfold jA
  rw [show 209+3*n=184+3*n+25 by omega,show 188+3*n=184+3*n+4 by omega]
  exact high C I _ u P
theorem middle (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n u : Nat) (P : 0<u) :
    C (3*jA n u+2) ↔ C (27*jB n u+20) := by
  let t:=2^(1+3*n)*u
  have T : 0<t := Nat.mul_pos (Nat.pow_pos (by decide)) P
  have L : 2^(209+3*n)*u=2^208*t := by unfold t; rw [show 209+3*n=208+(1+3*n) by omega,Nat.pow_add,Nat.mul_assoc]
  have K : 0<2^208 := Nat.pow_pos (by decide)
  have C0 := cross C I t T
  have A : 3*jA n u+2=3*2^208*t-1242757 := by
    unfold jA
    rw [L]
    change 3*(411376139330301510538742295639337626245683966408394965837152256*t-414253)+2=1234128417990904531616226886918012878737051899225184897511456768*t-1242757
    omega
  have B : 27*jB n u+20=3^124*t-61 := by
    unfold jB t
    have H : 0<2^(1+3*n)*3^121*u := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) P
    have Z : 2^(1+3*n)*3^121*u=3^121*(2^(1+3*n)*u) := by ac_rfl
    rw [Z]
    let x := 2^(1+3*n)*u
    change 27*(3^121*x-3)+20=3^124*x-61
    have X : 0<x := Nat.mul_pos (Nat.pow_pos (by decide)) P
    change 27*(5391030899743293631239539488528815119194426882613553319203*x-3)+20=145557834293068928043467566190278008218249525830565939618481*x-61
    omega
  rw [A,B]
  exact C0
theorem lower (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n u : Nat) (P : 0<u) :
    C (3*jB n u+2) ↔ C (3^(123+2*n)*u-10) := by
  let x:=8^n*(3^121*u)
  have X : 2≤x := by
    unfold x
    have K : 0<8^n*u := Nat.mul_pos (Nat.pow_pos (by decide : 0<8)) P
    have Q : 8^n*(3^121*u)=3^121*(8^n*u) := by ac_rfl
    rw [Q]
    change 2≤5391030899743293631239539488528815119194426882613553319203*(8^n*u)
    omega
  have Z : 2^(1+3*n)*3^121*u=2*x := by
    unfold x
    rw [Nat.pow_add,Nat.pow_mul]
    change 2*8^n*3^121*u=_
    ac_rfl
  have A : 3*jB n u+2=6*x-7 := by unfold jB;rw [Z];omega
  rw [A]
  have E : F (6*x-7)=9*x-10 := by unfold F;rw [if_neg (by omega : (6*x-7)%2≠0)];omega
  have H := I (6*x-7)
  rw [E] at H
  have A2 : 9*x=8^n*(3^123*u) := by
    unfold x
    rw [show 3^123=9*3^121 by rw [show 123=2+121 by decide,Nat.pow_add]]
    ac_rfl
  rw [A2] at H
  have Pos : 10≤3^123*u := by change 10≤48519278097689642681155855396759336072749841943521979872827*u;omega
  have K:=repeat10 C I n (3^123*u) Pos
  have B : 9^n*(3^123*u)=3^(123+2*n)*u := by rw [show 9=3^2 by decide,←Nat.pow_mul,Nat.pow_add];ac_rfl
  rw [B] at K
  exact H.symm.trans K
theorem uniform (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n u : Nat) (P : 0<u)
    (TA : C (3*jA n u+2) → C (27*jA n u+20))
    (TB : C (3*jB n u+2) → C (27*jB n u+20)) :
    C (3^(123+2*n)*u-10) → C (3^(188+3*n)*u-1) := by
  exact fun H => (upper C I n u P).mp (TA ((middle C I n u P).mpr (TB ((lower C I n u P).mpr H))))
end MinYRecHighFamilyUniform
