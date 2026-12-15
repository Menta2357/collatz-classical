import P53Weighted

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open A1563Clock (Live)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def A (i : Nat) : Prop := i%2048=683
def G (i : Nat) : Prop := i%2048=1365
/-- Exactly the progression 771+1179648*t. -/
def D (i : Nat) : Prop := i%1179648=771
def Removed (i : Nat) : Prop := A i ∨ G i ∨ D i

def U (i : Nat) : Prop := P53Weighted.Need i ∧ ¬Removed i

def weight (i : Nat) : Nat :=
  if i%2048=683 then 1048576 else if i%2048=1365 then 4096
  else if i%1179648=771 then 20 else 1
def rank (i : Nat) : Nat := weight i*(2*i+1)
def Down (i j : Nat) : Prop := 4096*rank j <729*rank i
def IH (i : Nat) : Prop := ∀ j, U j → Down i j → Transfer j

theorem lower {i j : Nat} (h : Down i j) : rank j < rank i := by
  unfold Down at h
  omega

theorem comp {i j k : Nat} (h : Down i j) (g : Down j k) : Down i k := by
  unfold Down at *
  omega

theorem positive (i : Nat) : 0<rank i := by
  unfold rank weight
  split <;> (try split) <;> (try split) <;> omega

theorem D_iff (i : Nat) : D i ↔ ∃ t, i=771+1179648*t := by
  unfold D
  constructor
  · intro h
    refine ⟨i/1179648,?_⟩
    omega
  · rintro ⟨t,rfl⟩
    omega

/-- A congruence obstruction is transported through every affine parameter. -/
theorem affineAvoid {b s m r t : Nat}
    (h : b%Nat.gcd s m ≠ r%Nat.gcd s m) :
    (b+s*t)%m ≠ r := by
  intro eq
  let g := Nat.gcd s m
  have hm : g ∣ m := Nat.gcd_dvd_right s m
  have hs : g ∣ s := Nat.gcd_dvd_left s m
  have hst : g ∣ s*t := by
    rcases hs with ⟨k,hk⟩
    exact ⟨k*t,by rw [hk]; ac_rfl⟩
  have hz : (s*t)%g=0 := Nat.mod_eq_zero_of_dvd hst
  have hb : (b+s*t)%g=b%g := by
    simp only [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod]
  have hmod := Nat.mod_mod_of_dvd (b+s*t) hm
  apply h
  calc
    b%g=(b+s*t)%g := hb.symm
    _ = ((b+s*t)%m)%g := hmod.symm
    _ = r%g := by rw [eq]

end P53Three
