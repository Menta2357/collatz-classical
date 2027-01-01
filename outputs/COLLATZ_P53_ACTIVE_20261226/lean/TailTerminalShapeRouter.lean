import TailTerminalNormalize
namespace TailTerminalShapeRouter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailTerminalNormalize (src dst)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem r1 (u : Nat) :
    orbit (5+4*u) 2=4+3*u ∧ orbit (11+12*u) 2=26+27*u := by
  constructor
  · exact meet_sound ⟨5,4⟩ 2 ⟨4,3⟩ 0 (by decide +kernel) u
  · exact meet_sound ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) u
theorem r3 (u : Nat) :
    orbit (3+4*u) 2=8+9*u ∧ orbit (5+12*u) 2=4+9*u := by
  constructor
  · exact meet_sound ⟨3,4⟩ 2 ⟨8,9⟩ 0 (by decide +kernel) u
  · exact meet_sound ⟨5,12⟩ 2 ⟨4,9⟩ 0 (by decide +kernel) u
theorem r0 (u : Nat) :
    orbit (8+8*u) 3=1+u ∧ orbit (20+24*u) 3=8+9*u := by
  constructor
  · have e := meet_sound ⟨8,8⟩ 3 ⟨1,1⟩ 0 (by decide +kernel) u
    change orbit (8+8*u) 3=1+1*u at e
    simpa only [Nat.one_mul] using e
  · exact meet_sound ⟨20,24⟩ 3 ⟨8,9⟩ 0 (by decide +kernel) u
theorem r4 (u : Nat) :
    orbit (4+8*u) 3=2+3*u ∧ orbit (8+24*u) 3=1+3*u := by
  constructor
  · exact meet_sound ⟨4,8⟩ 3 ⟨2,3⟩ 0 (by decide +kernel) u
  · exact meet_sound ⟨8,24⟩ 3 ⟨1,3⟩ 0 (by decide +kernel) u

theorem router (A : Nat) (ha : 2<A) (h2 : A%4≠2) :
    ∃ k x y, orbit A k=x ∧ orbit (3*A-4) k=y ∧
      ((y=9*x-10 ∧ x<A) ∨ (y=x-4 ∧ 4*x=9*A+5) ∨
       (y=9*x-1 ∧ x<A) ∨ (y=x-1 ∧ x<A)) := by
  have cases : A%4=1 ∨ A%4=3 ∨ A%8=0 ∨ A%8=4 := by omega
  rcases cases with h|h|h|h
  · let u := A/4-1
    have e : A=5+4*u := by unfold u; omega
    obtain ⟨x,y⟩ := r1 u
    refine ⟨2,4+3*u,26+27*u,?_,?_,Or.inl ⟨by omega,by omega⟩⟩
    · rwa [e]
    · rw [e,show 3*(5+4*u)-4=11+12*u by omega]; exact y
  · let u := A/4
    have e : A=3+4*u := by unfold u; omega
    obtain ⟨x,y⟩ := r3 u
    refine ⟨2,8+9*u,4+9*u,?_,?_,Or.inr (Or.inl ⟨by omega,by omega⟩)⟩
    · rwa [e]
    · rw [e,show 3*(3+4*u)-4=5+12*u by omega]; exact y
  · let u := A/8-1
    have e : A=8+8*u := by unfold u; omega
    obtain ⟨x,y⟩ := r0 u
    refine ⟨3,1+u,8+9*u,?_,?_,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
    · rwa [e]
    · rw [e,show 3*(8+8*u)-4=20+24*u by omega]; exact y
  · let u := A/8
    have e : A=4+8*u := by unfold u; omega
    obtain ⟨x,y⟩ := r4 u
    refine ⟨3,2+3*u,1+3*u,?_,?_,Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))⟩
    · rwa [e]
    · rw [e,show 3*(4+8*u)-4=8+24*u by omega]; exact y

private theorem not2 (h d : Nat) (hn : d%4≠0) : dst h d%4≠2 := by
  have odd : (3:Nat)^(h+1)%2=1 := by rw [Nat.pow_mod]; simp
  have q : (3:Nat)^(h+1)%4=1 ∨ (3:Nat)^(h+1)%4=3 := by omega
  intro e
  unfold dst at e
  rw [Nat.add_mod,Nat.mul_mod] at e
  rcases q with q|q <;> rw [q] at e <;> omega
theorem gapBound (h d x : Nat) (hh : 2≤h) (hd : 0<d) (ha : dst h d%4=3)
    (hx : 4*x=9*dst h d+5) : x<src h d := by
  by_cases e : h=2
  · subst h
    unfold dst src at *
    omega
  · let k := h-3
    have he : h=k+3 := by unfold k; omega
    have p : 0<4^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
    have le : 3^k*d≤4^k*d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    have ea : dst h d=2+81*(3^k*d) := by
      unfold dst
      rw [he,show k+3+1=k+4 by omega,Nat.pow_add,show (3:Nat)^4=81 by decide]
      ac_rfl
    have es : src h d=2+256*(4^k*d) := by
      unfold src
      rw [he,Nat.pow_add,show (4:Nat)^3=64 by decide]
      change 2+4*(4^k*64*d)=2+(4*64)*(4^k*d)
      ac_rfl
    rw [ea] at hx
    rw [es]
    omega
#print axioms router
#print axioms not2
#print axioms gapBound
end TailTerminalShapeRouter
