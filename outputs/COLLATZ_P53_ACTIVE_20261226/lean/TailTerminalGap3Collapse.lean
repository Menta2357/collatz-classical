import TailTerminalShapeComplete
namespace TailTerminalGap3Collapse
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Exit (z a b : Nat) : Prop :=
  (a=1 ∧ b=2) ∨ (b=27*a-1 ∧ a≤z) ∨
  (a=3*b+2 ∧ b<z) ∨ (b=3*a-4 ∧ 8*a≤9*z+10)

theorem liftExit (x z a b : Nat) (h : x<z) (e : Exit x a b) : Exit z a b := by
  unfold Exit at *
  rcases e with e|e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e.1,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.1,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e.1,by omega⟩))

theorem collapse (z : Nat) (hz : 0<z) :
    ∃ k a b, orbit z k=a ∧ orbit (3*z-1) k=b ∧ 0<a ∧ 0<b ∧ Exit z a b := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases one : z=1
    · subst z
      exact ⟨0,1,2,rfl,rfl,by decide,by decide,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨h,d,hd,hn,ez,_,_,cases,le⟩ := TailTerminalGap3Normalize.router z (by omega)
      let x := TailTerminalGap3Normalize.dst h d
      have xpos : 0<x := by unfold x TailTerminalGap3Normalize.dst; omega
      have E := TailTerminalGap3Normalize.normalize h d
      have ax : orbit z (2*h)=x := by rw [ez,E.1]
      have ay : orbit (3*z-1) (2*h)=3*x-1 := by rw [ez,E.2]
      change x%2=0 ∨ x%4=3 at cases
      change x≤z at le
      rcases cases with even|odd
      · let u := x/2
        have ex : x=2*u := by unfold u; omega
        have up : 0<u := by omega
        obtain ⟨L,R⟩ := TailTerminalGap3Normalize.evenExit u
        have Lx : orbit z (2*h+1)=u := by rw [orbit_add,ax,ex,L]
        have Rx : orbit (3*z-1) (2*h+1)=9*u-1 := by rw [orbit_add,ay,ex,show 3*(2*u)-1=6*u-1 by omega,R]
        have cases : u%2=0 ∨ u%4=1 ∨ u%4=3 := by omega
        rcases cases with a|a|a
        · let v := u/2-1
          have eu : u=2+2*v := by unfold v; omega
          obtain ⟨ll,rr⟩ := TailTerminalShapeExtensions.nineEven v
          refine ⟨2*h+1+1,1+v,26+27*v,?_,?_,by omega,by omega,Or.inr (Or.inl ⟨by omega,by omega⟩)⟩
          · rw [orbit_add,Lx,eu,ll]
          · rw [orbit_add,Rx,eu,show 9*(2+2*v)-1=17+18*v by omega,rr]
        · let v := u/4
          have eu : u=1+4*v := by unfold v; omega
          obtain ⟨ll,rr⟩ := TailTerminalShapeExtensions.nineToGap3 v
          have ep : 0<1+3*v := by omega
          have elt : 1+3*v<z := by omega
          obtain ⟨k,a,b,al,br,ap,bp,e⟩ := ih (1+3*v) elt ep
          have cl : orbit z (2*h+1+2)=1+3*v := by rw [orbit_add,Lx,eu,ll]
          have cr : orbit (3*z-1) (2*h+1+2)=2+9*v := by rw [orbit_add,Rx,eu,show 9*(1+4*v)-1=8+36*v by omega,rr]
          refine ⟨2*h+1+2+k,a,b,?_,?_,ap,bp,liftExit (1+3*v) z a b elt e⟩
          · rw [orbit_add,cl,al]
          · rw [orbit_add,cr,show 2+9*v=3*(1+3*v)-1 by omega,br]
        · let v := u/4
          have eu : u=3+4*v := by unfold v; omega
          obtain ⟨ll,rr,_⟩ := TailTerminalShapeExtensions.nineToGrowth v
          refine ⟨2*h+1+2,8+9*v,20+27*v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))⟩
          · rw [orbit_add,Lx,eu,ll]
          · rw [orbit_add,Rx,eu,show 9*(3+4*v)-1=26+36*v by omega,rr]
      · let v := x/4
        have ex : x=3+4*v := by unfold v; omega
        obtain ⟨L,R⟩ := TailTerminalGap3Normalize.oddExit v
        refine ⟨2*h+2,8+9*v,2+3*v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
        · rw [orbit_add,ax,ex,L]
        · rw [orbit_add,ay,ex,show 3*(3+4*v)-1=8+12*v by omega,R]

theorem gap1Even (v : Nat) :
    orbit (2+2*v) 1=1+v ∧ orbit (1+2*v) 1=2+3*v := by
  constructor
  · have q := meet_sound ⟨2,2⟩ 1 ⟨1,1⟩ 0 (by decide +kernel) v
    change orbit (2+2*v) 1=1+1*v at q
    simpa only [Nat.one_mul] using q
  · exact meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) v
theorem gap1Odd (v : Nat) :
    orbit (3+2*v) 1=5+3*v ∧ orbit (2+2*v) 1=1+v := by
  constructor
  · exact meet_sound ⟨3,2⟩ 1 ⟨5,3⟩ 0 (by decide +kernel) v
  · have q := meet_sound ⟨2,2⟩ 1 ⟨1,1⟩ 0 (by decide +kernel) v
    change orbit (2+2*v) 1=1+1*v at q
    simpa only [Nat.one_mul] using q

theorem collapseGap1 (x : Nat) (hx : 1<x) :
    ∃ k a b, orbit x k=a ∧ orbit (x-1) k=b ∧ 0<a ∧ 0<b ∧ Exit x a b := by
  by_cases even : x%2=0
  · let v := x/2-1
    have e : x=2+2*v := by unfold v; omega
    obtain ⟨L,R⟩ := gap1Even v
    obtain ⟨k,a,b,al,br,ap,bp,ex⟩ := collapse (1+v) (by omega)
    refine ⟨1+k,a,b,?_,?_,ap,bp,liftExit (1+v) x a b (by omega) ex⟩
    · rw [orbit_add,e,L,al]
    · rw [orbit_add,e,show 2+2*v-1=1+2*v by omega,R,show 2+3*v=3*(1+v)-1 by omega,br]
  · let v := x/2-1
    have e : x=3+2*v := by unfold v; omega
    obtain ⟨L,R⟩ := gap1Odd v
    refine ⟨1,5+3*v,1+v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
    · rwa [e]
    · rw [e,show 3+2*v-1=2+2*v by omega]; exact R
#print axioms collapse
#print axioms collapseGap1
end TailTerminalGap3Collapse
