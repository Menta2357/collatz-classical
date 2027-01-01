import ShadowBurdaDyadicGapMeetFamiliesV2
namespace ShadowBurdaDyadicGapMinus10V2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem one (t : Nat) :
    orbit (2+12*t) 1=1+6*t ∧ orbit (2+4*t) 1=1+2*t := by
  exact ⟨meet_sound ⟨2,12⟩ 1 ⟨1,6⟩ 0 (by decide +kernel) t,
    meet_sound ⟨2,4⟩ 1 ⟨1,2⟩ 0 (by decide +kernel) t⟩
private theorem two (t : Nat) :
    orbit (2+12*t) 2=2+9*t ∧ orbit (2+4*t) 2=2+3*t := by
  exact ⟨meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) t,
    meet_sound ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) t⟩
theorem corridor (h b : Nat) (bp : 0<b) :
    (orbit (2+3*(4^h*b)) (2*h)=2+3*(3^h*b) ∧
     orbit (2+4^h*b) (2*h)=2+3^h*b) ∧
    ∀ k, k≤2*h → orbit (2+4^h*b) k < orbit (2+3*(4^h*b)) k := by
  induction h generalizing b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero]
    refine ⟨⟨rfl,rfl⟩,?_⟩
    intro k K
    have H : k=0 := by omega
    subst k
    change 2+b<2+3*b
    omega
  | succ h ih =>
    let t := 4^h*b
    have tp : 0<t := Nat.mul_pos (Nat.pow_pos (by decide)) bp
    have E : 4^(h+1)*b=4*t := by dsimp [t]; rw [Nat.pow_succ]; ac_rfl
    have F : 3*(4*t)=12*t := by omega
    have Q : 3*t=4^h*(3*b) := by dsimp [t]; ac_rfl
    have R : 9*t=3*(4^h*(3*b)) := by rw [←Q]; omega
    have I := ih (3*b) (by omega)
    have J : 3^h*(3*b)=3^(h+1)*b := by rw [Nat.pow_succ,Nat.mul_assoc]
    have L := two t
    have O := one t
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [show 2*(h+1)=2+2*h by omega,E,F,orbit_add,L.1,R,I.1.1,J]
    · rw [show 2*(h+1)=2+2*h by omega,E,orbit_add,L.2,Q,I.1.2,J]
    · intro k K
      by_cases Z : k=0
      · subst k
        change 2+4^(h+1)*b<2+3*(4^(h+1)*b)
        rw [E,F]
        omega
      · by_cases S : k=1
        · subst k
          rw [E,F,O.1,O.2]
          omega
        · rw [show k=2+(k-2) by omega,E,F,orbit_add,L.2,Q,orbit_add,L.1,R]
          exact I.2 _ (by omega)
theorem entry (w : Nat) :
    orbit (32*w+23) 5=2+9*(3*w+2) ∧ orbit (32*w+23+3) 5=2+3*(3*w+2) := by
  have A := meet_sound ⟨23,32⟩ 5 ⟨20,27⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨26,32⟩ 5 ⟨8,9⟩ 0 (by decide +kernel) w
  change orbit (23+32*w) 5=20+27*w at A
  change orbit (26+32*w) 5=8+9*w at B
  rw [show 32*w+23=23+32*w by omega,show 23+32*w+3=26+32*w by omega,
      show 2+9*(3*w+2)=20+27*w by omega,show 2+3*(3*w+2)=8+9*w by omega]
  exact ⟨A,B⟩
theorem normalize (w h b : Nat) (E : 3*w+2=4^h*b) :
    (orbit (32*w+23) (5+2*h)=2+3*(3^(h+1)*b) ∧
     orbit (32*w+23+3) (5+2*h)=2+3^(h+1)*b) ∧
    ∀ k, k≤2*h → orbit (32*w+23+3) (5+k)<orbit (32*w+23) (5+k) := by
  have bp : 0<b := by
    by_cases Z : b=0
    · rw [Z,Nat.mul_zero] at E; omega
    · omega
  have M  := corridor h (3*b) (by omega)
  have L := entry w
  have S : 3*(3*w+2)=4^h*(3*b) := by rw [E]; ac_rfl
  have T : 9*(3*w+2)=3*(4^h*(3*b)) := by rw [←S]; omega
  have D : 3^h*(3*b)=3^(h+1)*b := by rw [Nat.pow_succ,Nat.mul_assoc]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [orbit_add,L.1,T,M.1.1,D]
  · rw [orbit_add,L.2,S,M.1.2,D]
  · intro k K
    rw [orbit_add,L.2,S,orbit_add,L.1,T]
    exact M.2 k K
end ShadowBurdaDyadicGapMinus10V2
