import MinYRecDoubleReverse
import MinYRecIngress167Link
namespace MinYRecDoubleReverseReal
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
open MinYRecIngress167Link MinYRecDoubleReverse
set_option maxHeartbeats 6000000
def u (w : Nat) := 170741226273863793826454515768027558368206305668616531064122997089276702+3533694129556768659166595001485837031654967793751237916243212402585239552*w
def q (w : Nat) := 40707880562272976357091549818045510856677605073122151151686429283+842498333348457493583344221469363458551160763204392890034487820288*w
theorem uq (w : Nat) : u w=1872670+4194304*q w := by unfold u q; omega
theorem sLink (w : Nat) : s.at (q w)=MinYRecDoubleIngress.s167.at w := by
  simp only [s,q,MinYRecDoubleIngress.s167,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem hLink (w : Nat) : hS.at (q w)=MinYRecDoubleIngress.h167.at w := by
  simp only [hS,q,MinYRecDoubleIngress.h167,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega
theorem actual (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat)
    (H1 : C (3*jA.at w+2) → C (27*jA.at w+20))
    (H2 : C (3*jB.at w+2) → C (27*jB.at w+20)) :
    C (3*Y (u w)-1) → C (Y (u w)) := by
  have B := reverse167 C I w H1 H2
  rw [←sLink,←hLink] at B
  have L := runSound C I (q w) 18 l terminal lRun
  have L' := runSound C I (q w) 3 s terminal sRun
  have R := runSound C I (q w) 15 r hS rRun
  rw [←yAt,←uq] at L
  rw [←rAt,←uq] at R
  exact fun H => L.mpr (L'.mp (B (R.mp H)))
end MinYRecDoubleReverseReal
