import ShadowBurdaDyadicGapMinus10FamiliesV2
namespace ShadowBurdaDyadicGapGrowNormalize
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapReturnV2 (Gap)
set_option maxHeartbeats 5000000
theorem step (v : Nat) :
    orbit (8*v+6) 3=9*v+8 ∧ orbit (8*v+6+3) 3=9*v+8+3 := by
  have A := meet_sound ⟨6,8⟩ 3 ⟨8,9⟩ 0 (by decide +kernel) v
  have B := meet_sound ⟨9,8⟩ 3 ⟨11,9⟩ 0 (by decide +kernel) v
  change orbit (6+8*v) 3=8+9*v at A
  change orbit (9+8*v) 3=11+9*v at B
  rw [show 8*v+6=6+8*v by omega,show 6+8*v+3=9+8*v by omega,
      show 9*v+8=8+9*v by omega,show 8+9*v+3=11+9*v by omega]
  exact ⟨A,B⟩
theorem normalize (h b : Nat) (H : 10≤8^h*b) :
    orbit (8^h*b-10) (3*h)=9^h*b-10 ∧
    orbit (8^h*b-10+3) (3*h)=9^h*b-10+3 := by
  induction h generalizing b with
  | zero => simp [orbit]
  | succ h ih =>
    let t := 8^h*b
    have E : 8^(h+1)*b=8*t := by dsimp [t]; rw [Nat.pow_succ]; ac_rfl
    have ht : 2≤t := by rw [E] at H; omega
    have L := step (t-2)
    rw [show 8*(t-2)+6=8*t-10 by omega,show 9*(t-2)+8=9*t-10 by omega] at L
    rw [show 9*t=8^h*(9*b) by dsimp [t]; ac_rfl] at L
    have I := ih (9*b) (by rw [show 8^h*(9*b)=9*t by dsimp [t]; ac_rfl]; omega)
    rw [show 9^h*(9*b)=9^(h+1)*b by rw [Nat.pow_succ,Nat.mul_assoc]] at I
    constructor
    · rw [show 3*(h+1)=3+3*h by omega,E,orbit_add,L.1,I.1]
    · rw [show 3*(h+1)=3+3*h by omega,E,orbit_add,L.2,I.2]
theorem factor8 (p : Nat) (pp : 0<p) : ∃ h b, 0<b ∧ b%8≠0 ∧ p=8^h*b := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases H : p%8=0
    · obtain ⟨h,b,bp,bb,E⟩ := ih (p/8) (by omega) (by omega)
      refine ⟨h+1,b,bp,bb,?_⟩
      calc
        p=8*(p/8) := by omega
        _=8*(8^h*b) := by rw [E]
        _=8^(h+1)*b := by rw [Nat.pow_succ]; ac_rfl
    · exact ⟨0,p,pp,H,by simp⟩
private theorem pow9mod (h : Nat) : (9^h)%8=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem exit (p : Nat) :
    ∃ h b, 0<b ∧ b%8≠0 ∧ p+10=8^h*b ∧
      (9^h*b-10)%8≠6 ∧ p≤9^h*b-10 ∧
      orbit p (3*h)=9^h*b-10 ∧ orbit (p+3) (3*h)=9^h*b-10+3 := by
  obtain ⟨h,b,bp,bm,E⟩ := factor8 (p+10) (by omega)
  have L : 8^h*b≤9^h*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have M : (9^h*b)%8=b%8 := by rw [Nat.mul_mod,pow9mod]; simp
  have H := normalize h b (by omega)
  rw [show 8^h*b-10=p by omega] at H
  exact ⟨h,b,bp,bm,E,by omega,by omega,H.1,H.2⟩
theorem solve (other : ∀ p : Nat, p%8≠6 → Gap 3 p) (p : Nat) : Gap 3 p := by
  obtain ⟨h,b,_,_,_,E,_,L,R⟩ := exit p
  exact ShadowBurdaDyadicGapRouter.pay p (3*h) 3 (9^h*b-10) L R (other _ E)
end ShadowBurdaDyadicGapGrowNormalize
