import TailTerminalGap4Collapse
import TailTerminalShapeReducedSharp
namespace TailTerminalGap4CollapseSharp
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Exit (x a b : Nat) : Prop :=
  (a=b ∨ (a≤2 ∧ b≤2)) ∨
  (b=27*a-1 ∧ a<x) ∨ (a=3*b+2 ∧ b<x ∧ b%3=2 ∧ 8*b≤x) ∨
  (b=9*a-10 ∧ a<x) ∨ (a=3*b+5 ∧ b<x) ∨
  (b=3*a-13 ∧ 8*a≤9*x+5) ∨ (a=3*b+14 ∧ 8*b+31≤9*x)

def Result (x : Nat) : Prop :=
  ∃ k a b, orbit x k=a ∧ orbit (x-4) k=b ∧ 0<a ∧ 0<b ∧ Exit x a b

private theorem liftExit (a x u v : Nat) (h : a<x) (e : Exit a u v) : Exit x u v := by
  unfold Exit at *
  rcases e with e|e|e|e|e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e.1,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.1,by omega,e.2.2.1,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1,by omega⟩)))))

private theorem fromShape (x k a : Nat) (hx : 12≤x)
    (L : orbit x k=a) (R : orbit (x-4) k=3*a-4)
    (ap : 0<a) (bp : 0<3*a-4) (sharp : 8*a≤3*x+2)
    (ih : ∀ t, t<x → 4<t → t%3=2 → Result t) : Result x := by
  by_cases q : 2<a
  · obtain ⟨l,u,v,Hl,Hr,up,vp,e⟩ := TailTerminalShapeReducedSharp.router a q
    have X : orbit x (k+l)=u := by rw [orbit_add,L,Hl]
    have Y : orbit (x-4) (k+l)=v := by rw [orbit_add,R,Hr]
    unfold TailTerminalShapeReducedSharp.Exit at e
    rcases e with e|e|e|e|e
    · have Base : u=v ∨ (u≤2 ∧ v≤2) := by rcases e with e|e <;> omega
      exact ⟨k+l,u,v,X,Y,up,vp,Or.inl Base⟩
    · exact ⟨k+l,u,v,X,Y,up,vp,Or.inr (Or.inl ⟨e.1,by omega⟩)⟩
    · exact ⟨k+l,u,v,X,Y,up,vp,Or.inr (Or.inr (Or.inl ⟨e.1,by omega,e.2.2.1,by omega⟩))⟩
    · exact ⟨k+l,u,v,X,Y,up,vp,Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))⟩
    · have lt : u<x := by omega
      have hp : 4<u := by omega
      obtain ⟨m,c,d,U,V,cp,dp,H⟩ := ih u lt hp e.2.2
      refine ⟨k+l+m,c,d,?_,?_,cp,dp,liftExit u x c d lt H⟩
      · rw [orbit_add,X,U]
      · rw [orbit_add,Y,e.1,V]
  · have eq : a=3*a-4 := by omega
    exact ⟨k,a,3*a-4,L,R,ap,bp,Or.inl (Or.inl eq)⟩

private theorem fromGap1 (x k a : Nat) (hx : 12≤x) (res : x%3=2)
    (L : orbit x k=a) (R : orbit (x-4) k=a-1)
    (_ap : 0<a) (_bp : 0<a-1) (sharp : 4*a=x)
    (ih : ∀ t, t<x → 4<t → t%3=2 → Result t) : Result x := by
  obtain ⟨l,u,v,Hl,Hr,up,vp,e⟩ := TailTerminalGap1Sharp.collapse a (by omega) (by omega)
  have X : orbit x (k+l)=u := by rw [orbit_add,L,Hl]
  have Y : orbit (x-4) (k+l)=v := by rw [orbit_add,R,Hr]
  unfold TailTerminalGap1Sharp.Exit at e
  rcases e with e|e|e|e
  · exact ⟨k+l,u,v,X,Y,up,vp,Or.inl (Or.inr (by omega))⟩
  · exact ⟨k+l,u,v,X,Y,up,vp,Or.inr (Or.inl ⟨e.1,by omega⟩)⟩
  · exact ⟨k+l,u,v,X,Y,up,vp,Or.inr (Or.inr (Or.inl ⟨e.1,by omega,e.2.2.1,by omega⟩))⟩
  · rw [e.1] at Y vp
    exact fromShape x (k+l) u hx X Y up vp (by omega) ih

private theorem small (x : Nat) (hx : 4<x) (hlt : x<12) : Result x := by
  have E : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 := by omega
  have e : ∀ a b, orbit x 32=a → orbit (x-4) 32=b → 0<a → 0<b → a≤2 → b≤2 → Result x := by
    intro a b L R ap bp al bl
    exact ⟨32,a,b,L,R,ap,bp,Or.inl (Or.inr ⟨al,bl⟩)⟩
  rcases E with H|H|H|H|H|H|H <;> subst x
  all_goals
    apply e (orbit _ 32) (orbit _ 32) rfl rfl <;> decide +kernel

theorem collapse (x : Nat) (hx : 4<x) (res : x%3=2) : Result x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases H : x<12
    · exact small x hx H
    · obtain ⟨k,a,b,_,L,R,ap,bp,e⟩ := TailTerminalGap4Sharp.router x hx
      unfold TailTerminalGap4Sharp.Exit at e
      rcases e with e|e|e|e|e
      · rw [e.1] at R bp
        exact fromGap1 x k a (by omega) res L R ap bp e.2 ih
      · rw [e.1] at R bp
        exact fromShape x k a (by omega) L R ap bp e.2 ih
      · exact ⟨k,a,b,L,R,ap,bp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩
      · exact ⟨k,a,b,L,R,ap,bp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))))⟩
      · exact ⟨k,a,b,L,R,ap,bp,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1,by omega⟩)))))⟩
#print axioms collapse
end TailTerminalGap4CollapseSharp
