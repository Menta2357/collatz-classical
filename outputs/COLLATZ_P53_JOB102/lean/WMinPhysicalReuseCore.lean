import WMinOddHalf
namespace WMinPhysicalReuseCore
open WMinReturn911
structure Prog where
  a : Nat
  d : Nat
  deriving DecidableEq
def Prog.at (p : Prog) (t : Nat) : Nat := p.a+p.d*t
def stepOK (p q : Prog) : Bool :=
  p.d%2==0 && (if p.a%2==0 then p.a==2*q.a && p.d==2*q.d
    else 3*p.a+1==2*q.a && 3*p.d==2*q.d)
theorem stepSound (p q : Prog) (H : stepOK p q=true) (t : Nat) :
    F (p.at t)=q.at t := by
  simp only [stepOK,Bool.and_eq_true,beq_iff_eq] at H
  obtain ⟨D,H⟩:=H
  have E : p.d*t%2=0 := by
    have M : p.d=2*(p.d/2) := by omega
    rw [M,Nat.mul_assoc]
    omega
  by_cases P : p.a%2=0
  · have EP : (p.at t)%2=0 := by unfold Prog.at; omega
    simp [P] at H
    obtain ⟨A,B⟩:=H
    unfold F
    rw [if_pos EP]
    simp only [Prog.at,A,B,Nat.mul_assoc]
    omega
  · have EP : (p.at t)%2≠0 := by unfold Prog.at; omega
    simp [P] at H
    obtain ⟨A,B⟩:=H
    unfold F
    rw [if_neg EP]
    unfold Prog.at
    have T : 3*(p.d*t)=2*(q.d*t) := by rw [←Nat.mul_assoc,B,Nat.mul_assoc]
    omega
abbrev Edge := Bool × Prog
def pathOK (p z : Prog) (xs : List Edge) : Bool :=
  match xs with
  | [] => decide (p=z)
  | (f,q)::rest => (if f then stepOK p q else stepOK q p) && pathOK q z rest
theorem pathSound (C : Nat → Prop) (inv : ∀ n,C (F n) ↔ C n)
    (t : Nat) (xs : List Edge) (p z : Prog) (H : pathOK p z xs=true) :
    C (p.at t) ↔ C (z.at t) := by
  induction xs generalizing p with
  | nil =>
    have E : p=z := of_decide_eq_true H
    rw [E]
  | cons e rest ih =>
    obtain ⟨f,q⟩:=e
    simp only [pathOK,Bool.and_eq_true] at H
    have E := ih q H.2
    cases f
    · have P := stepSound q p H.1 t
      have K := inv (q.at t)
      rw [P] at K
      exact K.trans E
    · have P := stepSound p q H.1 t
      have K := inv (p.at t)
      rw [P] at K
      exact K.symm.trans E
structure Cert where
  a : Nat
  d : Nat
  z : Prog
  left : List Edge
  right : List Edge
def valid (c : Cert) : Bool :=
  pathOK ⟨3*c.a+2,3*c.d⟩ c.z c.left && pathOK ⟨27*c.a+20,27*c.d⟩ c.z c.right
theorem sound (c : Cert) (ok : valid c=true) (C : Nat → Prop) (inv : ∀ n,C (F n) ↔ C n) (t : Nat) :
    C (3*(c.a+c.d*t)+2) ↔ C (27*(c.a+c.d*t)+20) := by
  simp only [valid,Bool.and_eq_true] at ok
  have P := pathSound C inv t c.left ⟨3*c.a+2,3*c.d⟩ c.z ok.1
  have Q := pathSound C inv t c.right ⟨27*c.a+20,27*c.d⟩ c.z ok.2
  simp only [Prog.at] at P Q
  rw [show 3*(c.a+c.d*t)+2=3*c.a+2+3*c.d*t by rw [Nat.mul_assoc]; omega, show 27*(c.a+c.d*t)+20=27*c.a+20+27*c.d*t by rw [Nat.mul_assoc]; omega]
  exact P.trans Q.symm
end WMinPhysicalReuseCore
