import SignedRationalShadowCRTV3
namespace DyadicUniversalGapV3
open TerrasClock Phase85Unweighted
set_option maxHeartbeats 600000
theorem one (t : Nat) : orbit (1+4*t) 2=1+3*t :=
  meet_sound ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) t
theorem two (t : Nat) : orbit (2+4*t) 2=2+3*t :=
  meet_sound ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) t
theorem five (t : Nat) : orbit (5+4*t) 2=4+3*t :=
  meet_sound ⟨5,4⟩ 2 ⟨4,3⟩ 0 (by decide +kernel) t
theorem even (t : Nat) : orbit (2*t) 1=t := by
  have H := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) t
  simpa [Prog.at,orbit] using H
theorem unit (t : Nat) : orbit (2+16*t) 4=orbit (2+16*t+1) 4 := by
  have E := meet_sound ⟨2,16⟩ 4 ⟨3,16⟩ 4 (by decide +kernel) t
  change orbit (2+16*t) 4=orbit (3+16*t) 4 at E
  simpa only [show 2+16*t+1=3+16*t by omega] using E
-- For every additive gap, there is a dyadic class on which the two arms
-- meet physically. This does not claim that every start is in that class.
theorem universal (g : Nat) : ∃ k z : Nat, z<2^k ∧ ∀ t : Nat,
    orbit (z+2^k*t) k=orbit (z+2^k*t+g) k := by
  induction g using Nat.strongRecOn with
  | ind g rec =>
    by_cases zero : g=0
    · subst g
      exact ⟨0,0,by decide,by simp⟩
    by_cases G : g=1
    · subst g
      exact ⟨4,2,by decide,unit⟩
    by_cases E : g%2=0
    · let j:=g/2
      have J : 2*j=g := by unfold j; omega
      obtain ⟨k,z,Z,F⟩ := rec j (by unfold j; omega)
      refine ⟨1+k,2*z,?_,?_⟩
      · rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_left Z (by decide)
      · intro t
        have A : 2*z+2^(1+k)*t=2*(z+2^k*t) := by rw [Nat.pow_add,Nat.mul_add,Nat.mul_assoc]
        rw [A,←J,←Nat.mul_add,orbit_add,orbit_add,even,even,F]
    · rcases (show g%4=1 ∨ g%4=3 by omega) with R|R
      · let j:=g/4
        have J : g=4*j+1 := by unfold j; omega
        have JL : 3*j+1<g := by omega
        obtain ⟨k,z,Z,F⟩ := rec (3*j+1) JL
        obtain ⟨u0,U,L⟩ := ShadowBurdaDyadicAffineLift.lift 1 3 0 k z (by decide) Z
        rw [Nat.zero_add] at U
        refine ⟨2+k,1+4*u0,?_,?_⟩
        · rw [Nat.pow_add]
          have V := Nat.mul_le_mul_left 4 (show u0+1≤2^k by omega)
          rw [Nat.mul_add,Nat.mul_one] at V
          omega
        · intro t
          obtain ⟨w,W⟩ := L t
          simp only [Nat.zero_add,Nat.one_mul,Nat.pow_zero] at W
          let u:=u0+2^k*t
          have A : 1+4*u0+2^(2+k)*t=1+4*u := by unfold u; rw [Nat.pow_add,Nat.mul_add,Nat.mul_assoc]; omega
          have B : 1+4*u+g=2+4*(u+j) := by omega
          rw [A,B,orbit_add,orbit_add,one,two]
          change 1+3*u=z+2^k*w at W
          have C : 2+3*(u+j)=1+3*u+(3*j+1) := by omega
          rw [C,W,F]
      · let j:=g/4
        have J : g=4*j+3 := by unfold j; omega
        have JL : 3*j+2<g := by omega
        obtain ⟨k,z,Z,F⟩ := rec (3*j+2) JL
        obtain ⟨u0,U,L⟩ := ShadowBurdaDyadicAffineLift.lift 2 3 0 k z (by decide) Z
        rw [Nat.zero_add] at U
        refine ⟨2+k,2+4*u0,?_,?_⟩
        · rw [Nat.pow_add]
          have V := Nat.mul_le_mul_left 4 (show u0+1≤2^k by omega)
          rw [Nat.mul_add,Nat.mul_one] at V
          omega
        · intro t
          obtain ⟨w,W⟩ := L t
          simp only [Nat.zero_add,Nat.one_mul,Nat.pow_zero] at W
          let u:=u0+2^k*t
          have A : 2+4*u0+2^(2+k)*t=2+4*u := by unfold u; rw [Nat.pow_add,Nat.mul_add,Nat.mul_assoc]; omega
          have B : 2+4*u+g=5+4*(u+j) := by omega
          rw [A,B,orbit_add,orbit_add,two,five]
          change 2+3*u=z+2^k*w at W
          have C : 4+3*(u+j)=2+3*u+(3*j+2) := by omega
          rw [C,W,F]
end DyadicUniversalGapV3
