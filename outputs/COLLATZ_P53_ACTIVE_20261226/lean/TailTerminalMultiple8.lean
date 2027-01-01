import TailTerminalShapeExtensions
namespace TailTerminalMultiple8
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem r16 (v : Nat) :
    orbit (16+16*v) 4=1+v ∧ orbit (44+48*v) 4=26+27*v := by
  constructor
  · have q := meet_sound ⟨16,16⟩ 4 ⟨1,1⟩ 0 (by decide +kernel) v
    change orbit (16+16*v) 4=1+1*v at q
    simpa only [Nat.one_mul] using q
  · exact meet_sound ⟨44,48⟩ 4 ⟨26,27⟩ 0 (by decide +kernel) v
theorem r8 (v : Nat) :
    orbit (8+32*v) 5=1+3*v ∧ orbit (20+96*v) 5=2+9*v := by
  exact TailTerminalShapeExtensions.entry8 v
theorem r24 (v : Nat) :
    orbit (24+32*v) 5=8+9*v ∧ orbit (68+96*v) 5=20+27*v := by
  constructor
  · exact meet_sound ⟨24,32⟩ 5 ⟨8,9⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨68,96⟩ 5 ⟨20,27⟩ 0 (by decide +kernel) v

theorem first (A : Nat) (ha : 0<A) (hm : A%8=0) :
    ∃ k x y, orbit A k=x ∧ orbit (3*A-4) k=y ∧ 0<x ∧ x<A ∧
      (y=27*x-1 ∨ y=3*x-1 ∨ (y=3*x-4 ∧ 3≤x)) := by
  have E : A%16=0 ∨ A%32=8 ∨ A%32=24 := by omega
  rcases E with H|H|H
  · let v := A/16-1
    have e : A=16+16*v := by unfold v; omega
    obtain ⟨a,b⟩ := r16 v
    refine ⟨4,1+v,26+27*v,?_,?_,by omega,by omega,Or.inl (by omega)⟩
    · rwa [e]
    · rw [e,show 3*(16+16*v)-4=44+48*v by omega]; exact b
  · let v := A/32
    have e : A=8+32*v := by unfold v; omega
    obtain ⟨a,b⟩ := r8 v
    refine ⟨5,1+3*v,2+9*v,?_,?_,by omega,by omega,Or.inr (Or.inl (by omega))⟩
    · rwa [e]
    · rw [e,show 3*(8+32*v)-4=20+96*v by omega]; exact b
  · let v := A/32
    have e : A=24+32*v := by unfold v; omega
    obtain ⟨a,b⟩ := r24 v
    refine ⟨5,8+9*v,20+27*v,?_,?_,by omega,by omega,Or.inr (Or.inr ⟨by omega,by omega⟩)⟩
    · rwa [e]
    · rw [e,show 3*(24+32*v)-4=68+96*v by omega]; exact b

theorem finish (A : Nat) (ha : 3≤A) :
    ∃ k x y, orbit A k=x ∧ orbit (3*A-4) k=y ∧ 0<x ∧ x≤A ∧
      (y=27*x-1 ∨ y=3*x-1 ∨ (y=3*x-4 ∧ x%8≠0)) := by
  induction A using Nat.strongRecOn with
  | ind A ih =>
    by_cases hm : A%8=0
    · obtain ⟨k,x,y,hx,hy,hpos,hlt,hq⟩ := first A (by omega) hm
      rcases hq with h|h|h
      · exact ⟨k,x,y,hx,hy,hpos,by omega,Or.inl h⟩
      · exact ⟨k,x,y,hx,hy,hpos,by omega,Or.inr (Or.inl h)⟩
      · obtain ⟨l,a,b,Hx,Hy,Hp,Hle,H⟩ := ih x hlt h.2
        refine ⟨k+l,a,b,?_,?_,Hp,by omega,H⟩
        · rw [orbit_add,hx,Hx]
        · rw [orbit_add,hy,h.1,Hy]
    · exact ⟨0,A,3*A-4,rfl,rfl,by omega,by omega,Or.inr (Or.inr ⟨rfl,hm⟩)⟩

theorem strictFinish (A : Nat) (ha : 0<A) (hm : A%8=0) :
    ∃ k x y, orbit A k=x ∧ orbit (3*A-4) k=y ∧ 0<x ∧ x<A ∧
      (y=27*x-1 ∨ y=3*x-1 ∨ (y=3*x-4 ∧ x%8≠0)) := by
  obtain ⟨k,x,y,hx,hy,hpos,hlt,hq⟩ := first A ha hm
  rcases hq with h|h|h
  · exact ⟨k,x,y,hx,hy,hpos,hlt,Or.inl h⟩
  · exact ⟨k,x,y,hx,hy,hpos,hlt,Or.inr (Or.inl h)⟩
  · obtain ⟨l,a,b,Hx,Hy,Hp,Hle,H⟩ := finish x h.2
    refine ⟨k+l,a,b,?_,?_,Hp,by omega,H⟩
    · rw [orbit_add,hx,Hx]
    · rw [orbit_add,hy,h.1,Hy]
#print axioms first
#print axioms finish
#print axioms strictFinish
end TailTerminalMultiple8
