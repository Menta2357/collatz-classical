import TailTerminalPaidActual8
namespace TailTerminalGap3Normalize
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def src (h d : Nat) : Nat := 1+4^h*d
def dst (h d : Nat) : Nat := 1+3^h*d
theorem two (v : Nat) :
    orbit (1+4*v) 2=1+3*v ∧ orbit (2+12*v) 2=2+9*v := by
  constructor
  · exact meet_sound ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) v
theorem normalize (h d : Nat) :
    orbit (src h d) (2*h)=dst h d ∧
    orbit (3*src h d-1) (2*h)=3*dst h d-1 := by
  induction h generalizing d with
  | zero => simp [src,dst]; exact ⟨rfl,rfl⟩
  | succ h ih =>
    have e : src (h+1) d=1+4*(4^h*d) := by
      unfold src; rw [Nat.pow_succ]; ac_rfl
    have e' : 3*src (h+1) d-1=2+12*(4^h*d) := by rw [e]; omega
    obtain ⟨a,b⟩ := two (4^h*d)
    have E : 1+3*(4^h*d)=src h (3*d) := by unfold src; ac_rfl
    have E' : 2+9*(4^h*d)=3*src h (3*d)-1 := by rw [←E]; omega
    have D : dst h (3*d)=dst (h+1) d := by unfold dst; rw [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨ha,hb⟩ := ih (3*d)
    constructor
    · rw [e,show 2*(h+1)=2+2*h by omega,orbit_add,a,E,ha,D]
    · rw [e',show 2*(h+1)=2+2*h by omega,orbit_add,b,E',hb,D]
theorem strictlySmaller (h d : Nat) (hh : 0<h) (hd : 0<d) :
    dst h d<src h d := by
  obtain ⟨k,e⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
  subst h
  have le : (3:Nat)^k≤4^k := Nat.pow_le_pow_left (by decide) _
  have pos : 0<(4:Nat)^k := Nat.pow_pos (by decide)
  have E : (3:Nat)^(k+1)<4^(k+1) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  unfold src dst
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right E hd) _
theorem router (z : Nat) (hz : 1<z) :
    ∃ h d, 0<d ∧ d%4≠0 ∧ z=src h d ∧
      (Converges z ↔ Converges (dst h d)) ∧
      (Converges (3*z-1) ↔ Converges (3*dst h d-1)) ∧
      (dst h d%2=0 ∨ dst h d%4=3) ∧ dst h d≤z := by
  obtain ⟨h,d,hd,hn,E⟩ := TailTerminalNormalize.factor4 (z-1) (by omega)
  have ex : z=src h d := by unfold src; omega
  have Q := normalize h d
  have a := (converges_shift z (2*h)).symm
  have b := (converges_shift (3*z-1) (2*h)).symm
  rw [ex,Q.1] at a
  rw [ex,Q.2] at b
  have odd : (3:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp
  have u : (3:Nat)^h%4=1 ∨ (3:Nat)^h%4=3 := by omega
  have not1 : dst h d%4≠1 := by
    intro w
    unfold dst at w
    rw [Nat.add_mod,Nat.mul_mod] at w
    rcases u with u|u <;> rw [u] at w <;> omega
  have le : dst h d≤z := by
    rw [ex]
    unfold src dst
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide) h)) _
  refine ⟨h,d,hd,hn,ex,?_,?_,by omega,le⟩
  · simpa only [←ex] using a
  · simpa only [←ex] using b
theorem evenExit (u : Nat) :
    orbit (2*u) 1=u ∧ orbit (6*u-1) 1=9*u-1 := by
  cases u with
  | zero => decide
  | succ v =>
    constructor
    · have h := meet_sound ⟨2,2⟩ 1 ⟨1,1⟩ 0 (by decide +kernel) v
      change orbit (2+2*v) 1=1+1*v at h
      rw [Nat.one_mul] at h
      rw [show 2*(v+1)=2+2*v by omega]
      omega
    · have h := meet_sound ⟨5,6⟩ 1 ⟨8,9⟩ 0 (by decide +kernel) v
      change orbit (5+6*v) 1=8+9*v at h
      rw [show 6*(v+1)-1=5+6*v by omega]
      omega
theorem oddExit (v : Nat) :
    orbit (3+4*v) 2=8+9*v ∧ orbit (8+12*v) 2=2+3*v := by
  constructor
  · exact meet_sound ⟨3,4⟩ 2 ⟨8,9⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨8,12⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) v
#print axioms normalize
#print axioms strictlySmaller
#print axioms router
#print axioms evenExit
#print axioms oddExit
end TailTerminalGap3Normalize
