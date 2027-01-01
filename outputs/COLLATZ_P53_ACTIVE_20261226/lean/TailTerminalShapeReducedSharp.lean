import TailTerminalGap1Sharp
import TailTerminalShapeReducedResidue
namespace TailTerminalShapeReducedSharp
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Exit (A x y : Nat) : Prop :=
  (x=y ∨ (x=1 ∧ y=2)) ∨
  (y=27*x-1 ∧ x<A) ∨ (x=3*y+2 ∧ y<A ∧ y%3=2 ∧ 16*y≤3*A+4) ∨
  (y=9*x-10 ∧ x<A) ∨ (y=x-4 ∧ 4*x≤9*A+5 ∧ x%3=2)

def Result (A : Nat) : Prop :=
  ∃ k x y, orbit A k=x ∧ orbit (3*A-4) k=y ∧ 0<x ∧ 0<y ∧ Exit A x y

theorem liftExit (a A x y : Nat) (h : a<A) (e : Exit a x y) : Exit A x y := by
  unfold Exit at *
  rcases e with e|e|e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e.1,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.1,by omega,e.2.2.1,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1,by omega,e.2.2⟩)))

private theorem restart (A k x : Nat) (hx : orbit A k=x)
    (hy : orbit (3*A-4) k=3*x-4) (hlt : x<A) (hp : 2<x)
    (ih : ∀ a, a<A → 2<a → Result a) : Result A := by
  obtain ⟨l,a,b,Hx,Hy,Hp,Hq,H⟩ := ih x hlt hp
  refine ⟨k+l,a,b,?_,?_,Hp,Hq,liftExit x A a b hlt H⟩
  · rw [orbit_add,hx,Hx]
  · rw [orbit_add,hy,Hy]

private theorem consume (A k x y : Nat) (ha : 4≤A) (hx : orbit A k=x)
    (hy : orbit (3*A-4) k=y) (xp : 0<x) (_yp : 0<y)
    (_small : x<A) (sharp : 8*x≤3*A+4)
    (kind : (y=3*x-1 ∧ 32*x≤3*A+8) ∨ (y=x-1 ∧ x%3=2))
    (ih : ∀ a, a<A → 2<a → Result a) : Result A := by
  have E : ∃ l a b, orbit x l=a ∧ orbit y l=b ∧ 0<a ∧ 0<b ∧
      ((a=1 ∧ b=2) ∨ (b=27*a-1 ∧ a≤x) ∨
       (a=3*b+2 ∧ b<x ∧ b%3=2 ∧ 16*b≤3*A+4) ∨ (b=3*a-4 ∧ 8*a≤9*x+10)) := by
    rcases kind with h|h
    · obtain ⟨l,a,b,L,R,ap,bp,e⟩ := TailTerminalGap3Residue.collapse x xp
      refine ⟨l,a,b,L,?_,ap,bp,?_⟩
      · rwa [h.1]
      unfold TailTerminalGap3Residue.Exit at e
      rcases e with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl ⟨e.1,e.2.1,e.2.2,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr e))
    · obtain ⟨l,a,b,L,R,ap,bp,e⟩ := TailTerminalGap1Sharp.collapse x (by omega) h.2
      refine ⟨l,a,b,L,?_,ap,bp,?_⟩
      · rwa [h.1]
      unfold TailTerminalGap1Sharp.Exit at e
      rcases e with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl ⟨e.1,e.2.1,e.2.2.1,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr e))
  obtain ⟨l,a,b,L,R,ap,bp,e⟩ := E
  have X : orbit A (k+l)=a := by rw [orbit_add,hx,L]
  have Y : orbit (3*A-4) (k+l)=b := by rw [orbit_add,hy,R]
  rcases e with e|e|e|e
  · exact ⟨k+l,a,b,X,Y,ap,bp,Or.inl (Or.inr e)⟩
  · exact ⟨k+l,a,b,X,Y,ap,bp,Or.inr (Or.inl ⟨e.1,by omega⟩)⟩
  · exact ⟨k+l,a,b,X,Y,ap,bp,Or.inr (Or.inr (Or.inl ⟨e.1,by omega,e.2.2.1,e.2.2.2⟩))⟩
  · have lt : a<A := by omega
    by_cases h : 2<a
    · rw [e.1] at Y
      exact restart A (k+l) a X Y lt h ih
    · have eq : a=b := by omega
      exact ⟨k+l,a,b,X,Y,ap,bp,Or.inl (Or.inl eq)⟩

theorem router (A : Nat) (ha : 2<A) : Result A := by
  induction A using Nat.strongRecOn with
  | ind A ih =>
    have cases : A%16=0 ∨ A%32=8 ∨ A%32=24 ∨ A%4=2 ∨ A%4=1 ∨ A%4=3 ∨ A%8=4 := by omega
    rcases cases with H|H|H|H|H|H|H
    · let v := A/16-1
      have e : A=16+16*v := by unfold v; omega
      obtain ⟨x,y⟩ := TailTerminalMultiple8.r16 v
      refine ⟨4,1+v,26+27*v,?_,?_,by omega,by omega,Or.inr (Or.inl ⟨by omega,by omega⟩)⟩
      · rwa [e]
      · rw [e,show 3*(16+16*v)-4=44+48*v by omega]; exact y
    · let v := A/32
      have e : A=8+32*v := by unfold v; omega
      obtain ⟨x,y⟩ := TailTerminalMultiple8.r8 v
      refine consume A 5 (1+3*v) (2+9*v) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega,by omega⟩) ih
      · rwa [e]
      · rw [e,show 3*(8+32*v)-4=20+96*v by omega]; exact y
    · let v := A/32
      have e : A=24+32*v := by unfold v; omega
      obtain ⟨x,y⟩ := TailTerminalMultiple8.r24 v
      refine restart A 5 (8+9*v) ?_ ?_ (by omega) (by omega) ih
      · rwa [e]
      · rw [e,show 3*(24+32*v)-4=68+96*v by omega,show 3*(8+9*v)-4=20+27*v by omega]; exact y
    · let v := A/4
      have e : A=2+4*v := by unfold v; omega
      obtain ⟨x,y⟩ := TailTerminalShapeComplete.r2 v
      refine restart A 2 (2+3*v) ?_ ?_ (by omega) (by omega) ih
      · rwa [e]
      · rw [e,show 3*(2+4*v)-4=2+12*v by omega,show 3*(2+3*v)-4=2+9*v by omega]; exact y
    · let v := A/4-1
      have e : A=5+4*v := by unfold v; omega
      obtain ⟨x,y⟩ := TailTerminalShapeRouter.r1 v
      refine ⟨2,4+3*v,26+27*v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))⟩
      · rwa [e]
      · rw [e,show 3*(5+4*v)-4=11+12*v by omega]; exact y
    · let v := A/4
      have e : A=3+4*v := by unfold v; omega
      obtain ⟨x,y⟩ := TailTerminalShapeRouter.r3 v
      refine ⟨2,8+9*v,4+9*v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)))⟩
      · rwa [e]
      · rw [e,show 3*(3+4*v)-4=5+12*v by omega]; exact y
    · let v := A/8
      have e : A=4+8*v := by unfold v; omega
      obtain ⟨x,y⟩ := TailTerminalShapeRouter.r4 v
      refine consume A 3 (2+3*v) (1+3*v) (by omega) ?_ ?_ (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨by omega,by omega⟩) ih
      · rwa [e]
      · rw [e,show 3*(4+8*v)-4=8+24*v by omega]; exact y
#print axioms router
end TailTerminalShapeReducedSharp
