import Base0Variable620

namespace DyadicGapMeeting
open Base0Variable620 TerrasClock

def Family (d : Nat) : Prop := ∃ b m n : Nat, 0<b ∧ ∀ j : Nat,
  orbit (b+2^m*j) n=orbit (b+2^m*j+d) n

-- Lift a solution one bit. Adding the old period changes the quotient by three.
private theorem align (b c m : Nat) : ∃ k j : Nat, c+3*k=b+2^m*j := by
  induction m with
  | zero => exact ⟨b,c+2*b,by simp; omega⟩
  | succ m ih =>
    obtain ⟨k,j,h⟩ := ih
    by_cases even : j%2=0
    · refine ⟨k,j/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(j/2)=j by omega,h]
    · refine ⟨k+2^m,(j+3)/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*((j+3)/2)=j+3 by omega,Nat.mul_add,Nat.mul_add]
      omega

-- Pull the entire meeting family through a physical two-step edge of slope three.
private theorem pull {d e a c : Nat} (pos : 0<a)
    (step : ∀ k, orbit (a+4*k) 2=c+3*k ∧ orbit (a+4*k+d) 2=c+3*k+e)
    (smaller : Family e) : Family d := by
  obtain ⟨b,m,n,_,h⟩ := smaller
  obtain ⟨k,j,eq⟩ := align b c m
  refine ⟨a+4*k,m+2,2+n,by omega,?_⟩
  intro i
  have input : a+4*k+2^(m+2)*i=a+4*(k+2^m*i) := by
    rw [Nat.pow_add,Nat.mul_add,show 2^m*2^2*i=4*(2^m*i) by change 2^m*4*i=_; ac_rfl]; omega
  obtain ⟨l,r⟩ := step (k+2^m*i)
  rw [input,orbit_add (a+_) 2,orbit_add (a+_+d) 2,l,r]
  have target : c+3*(k+2^m*i)=b+2^m*(j+3*i) := by
    rw [Nat.mul_add,Nat.mul_add (2^m),show 3*(2^m*i)=2^m*(3*i) by ac_rfl]; omega
  rw [target]; exact h _

private theorem path0 (k : Nat) : Path (0+2^1*k) 1 (0+1*k) 0 0 "E" :=
  liftPath (show Path 0 1 0 0 0 "E" by unfold Path; decide) k

private theorem path1 (k : Nat) : Path (1+2^2*k) 2 (1+3*k) 1 1 "OE" :=
  liftPath (show Path 1 2 1 1 1 "OE" by unfold Path; decide) k

private theorem path2 (k : Nat) : Path (2+2^2*k) 2 (2+3*k) 1 2 "EO" :=
  liftPath (show Path 2 2 2 1 2 "EO" by unfold Path; decide) k

private theorem path4 (k : Nat) : Path (4+2^3*k) 3 (2+3*k) 1 4 "EEO" :=
  liftPath (show Path 4 3 2 1 4 "EEO" by unfold Path; decide) k

private theorem path5 (k : Nat) : Path (5+2^3*k) 3 (2+3*k) 1 1 "OEE" :=
  liftPath (show Path 5 3 2 1 1 "OEE" by unfold Path; decide) k

theorem uniform (d : Nat) : 0<d → Family d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pos
    by_cases unit : d=1
    · subst d
      refine ⟨4,3,3,by decide,?_⟩
      intro k
      rw [show 4+2^3*k+1=5+2^3*k by omega,(path4 k).1,(path5 k).1]
    by_cases even : d%2=0
    · obtain ⟨b,m,n,p,h⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨2*b,m+1,1+n,by omega,?_⟩
      intro i
      let y := b+2^m*i
      have l : 2*b+2^(m+1)*i=0+2^1*y := by
        rw [Nat.pow_succ]; dsimp [y]; rw [Nat.mul_add]; change 2*b+2^m*2*i=_; rw [show 2^m*2*i=2*(2^m*i) by ac_rfl]; omega
      have r : 2*b+2^(m+1)*i+d=0+2^1*(y+d/2) := by omega
      rw [orbit_add (2*b+_) 1,orbit_add (2*b+_+d) 1,r,l,(path0 y).1,(path0 _).1]
      simpa using h i
    by_cases phase : d%4=1
    · apply pull (a:=1) (c:=1) (e:=(3*d+1)/4) (by decide) _ (ih _ (by omega) (by omega))
      intro k
      refine ⟨(path1 k).1,?_⟩
      rw [show 1+4*k+d=2+2^2*(k+d/4) by omega,(path2 _).1]; omega
    · apply pull (a:=2) (c:=2) (e:=(3*d-1)/4) (by decide) _ (ih _ (by omega) (by omega))
      intro k
      refine ⟨(path2 k).1,?_⟩
      rw [show 2+4*k+d=1+2^2*(k+d/4+1) by omega,(path1 _).1]; omega
end DyadicGapMeeting
