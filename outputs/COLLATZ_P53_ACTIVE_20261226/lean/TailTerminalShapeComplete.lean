import TailTerminalMultiple8
namespace TailTerminalShapeComplete
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem r2 (v : Nat) :
    orbit (2+4*v) 2=2+3*v ∧ orbit (2+12*v) 2=2+9*v := by
  constructor
  · exact meet_sound ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) v

def Exit (A x y : Nat) : Prop :=
  (y=27*x-1 ∧ x<A) ∨ (y=3*x-1 ∧ x<A) ∨
  (y=x-1 ∧ x<A) ∨ (y=9*x-10 ∧ x<A) ∨
  (y=x-4 ∧ 4*x≤9*A+5)

theorem liftExit (a A x y : Nat) (h : a<A) (e : Exit a x y) : Exit A x y := by
  unfold Exit at *
  rcases e with e|e|e|e|e
  · exact Or.inl ⟨e.1,by omega⟩
  · exact Or.inr (Or.inl ⟨e.1,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1,by omega⟩)))

theorem router (A : Nat) (ha : 2<A) :
    ∃ k x y, orbit A k=x ∧ orbit (3*A-4) k=y ∧ 0<x ∧ 0<y ∧ Exit A x y := by
  induction A using Nat.strongRecOn with
  | ind A ih =>
    by_cases h8 : A%8=0
    · obtain ⟨k,x,y,hx,hy,hpos,hlt,hq⟩ := TailTerminalMultiple8.first A (by omega) h8
      rcases hq with h|h|h
      · exact ⟨k,x,y,hx,hy,hpos,by omega,Or.inl ⟨h,hlt⟩⟩
      · exact ⟨k,x,y,hx,hy,hpos,by omega,Or.inr (Or.inl ⟨h,hlt⟩)⟩
      · obtain ⟨l,a,b,Hx,Hy,Hp,Hq,H⟩ := ih x hlt (by omega)
        refine ⟨k+l,a,b,?_,?_,Hp,Hq,liftExit x A a b hlt H⟩
        · rw [orbit_add,hx,Hx]
        · rw [orbit_add,hy,h.1,Hy]
    · by_cases h2 : A%4=2
      · let v := A/4
        have e : A=2+4*v := by unfold v; omega
        obtain ⟨x,y⟩ := r2 v
        have ax : orbit A 2=2+3*v := by rwa [e]
        have ay : orbit (3*A-4) 2=2+9*v := by rw [e,show 3*(2+4*v)-4=2+12*v by omega]; exact y
        have lt : 2+3*v<A := by omega
        obtain ⟨l,a,b,Hx,Hy,Hp,Hq,H⟩ := ih (2+3*v) lt (by omega)
        refine ⟨2+l,a,b,?_,?_,Hp,Hq,liftExit (2+3*v) A a b lt H⟩
        · rw [orbit_add,ax,Hx]
        · rw [orbit_add,ay,show 2+9*v=3*(2+3*v)-4 by omega,Hy]
      · have cases : A%4=1 ∨ A%4=3 ∨ A%8=4 := by omega
        rcases cases with H|H|H
        · let v := A/4-1
          have e : A=5+4*v := by unfold v; omega
          obtain ⟨x,y⟩ := TailTerminalShapeRouter.r1 v
          refine ⟨2,4+3*v,26+27*v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))⟩
          · rwa [e]
          · rw [e,show 3*(5+4*v)-4=11+12*v by omega]; exact y
        · let v := A/4
          have e : A=3+4*v := by unfold v; omega
          obtain ⟨x,y⟩ := TailTerminalShapeRouter.r3 v
          refine ⟨2,8+9*v,4+9*v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))⟩
          · rwa [e]
          · rw [e,show 3*(3+4*v)-4=5+12*v by omega]; exact y
        · let v := A/8
          have e : A=4+8*v := by unfold v; omega
          obtain ⟨x,y⟩ := TailTerminalShapeRouter.r4 v
          refine ⟨3,2+3*v,1+3*v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
          · rwa [e]
          · rw [e,show 3*(4+8*v)-4=8+24*v by omega]; exact y

open TailTerminalNormalize (src dst)
theorem bound (h d x y : Nat) (hh : 2≤h) (hd : 0<d) (extra : h=2 → 2≤d) (e : Exit (dst h d) x y) :
    x<src h d := by
  have small := TailTerminalNormalize.smaller h d hd
  unfold Exit at e
  rcases e with e|e|e|e|e
  · omega
  · omega
  · omega
  · omega
  · -- 4*x≤9*dst+5 and the outer normalization has sufficient contraction
    by_cases r : h=2
    · have dd := extra r
      subst h
      unfold dst src at *
      omega
    · let k := h-3
      have he : h=k+3 := by unfold k; omega
      have p : 0<4^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
      have le : 3^k*d≤4^k*d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide) _)
      have ea : dst h d=2+81*(3^k*d) := by
        unfold dst
        rw [he,show k+3+1=k+4 by omega,Nat.pow_add,show (3:Nat)^4=81 by decide]
        ac_rfl
      have es : src h d=2+256*(4^k*d) := by
        unfold src
        rw [he,Nat.pow_add,show (4:Nat)^3=64 by decide]
        change 2+4*(4^k*64*d)=2+(4*64)*(4^k*d)
        ac_rfl
      rw [ea] at e
      rw [es]
      omega

theorem outer (h d : Nat) (hh : 2≤h) (hd : 0<d) :
    ∃ k x y, orbit (src h d) k=x ∧ orbit (9*src h d-10) k=y ∧
       0<x ∧ 0<y ∧ x<src h d ∧ Exit (dst h d) x y := by
  by_cases special : h=2 ∧ d=1
  · obtain ⟨r,s⟩ := special
    subst h
    subst d
    exact ⟨8,22,188,by decide +kernel,by decide +kernel,by decide,by decide,by decide,Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))⟩
  have extra : h=2 → 2≤d := by
    intro he
    by_cases q : d=1
    · exact False.elim (special ⟨he,q⟩)
    · omega
  have ha : 2<dst h d := by
    unfold dst
    have p : 0<3^(h+1)*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
    omega
  obtain ⟨k,x,y,hx,hy,hp,hq,e⟩ := router (dst h d) ha
  have E := TailTerminalNormalize.normalize h d
  refine ⟨2+2*h+k,x,y,?_,?_,hp,hq,bound h d x y hh hd extra e,e⟩
  · rw [orbit_add,E.1,hx]
  · rw [orbit_add,E.2,hy]
#print axioms router
#print axioms bound
#print axioms outer
end TailTerminalShapeComplete
