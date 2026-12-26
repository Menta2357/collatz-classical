import ShadowBurdaDyadicGapCenterCycleV2
namespace ShadowBurdaDyadicGapWord
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicGapMixedGrowthV2 (M L)
set_option maxHeartbeats 5000000
def res (a : Bool) : Nat := if a then 2550 else 14838
def fin (a : Bool) : Nat := if a then 3068 else 17830
def cost (a : Bool) : Nat := if a then 74462 else 70366
def Follows (p : Nat) : List Bool → Prop
  | [] => True
  | a::w => p%M=res a ∧ Follows (orbit p 14) w
theorem step (a : Bool) (v : Nat) :
    orbit (res a+M*v) 14=fin a+L*v ∧ orbit (res a+M*v+3) 14=fin a+L*v+3 := by
  cases a
  · have H := ShadowBurdaDyadicGapMixedGrowthV2.step v
    unfold ShadowBurdaDyadicGapMixedGrowthV2.start ShadowBurdaDyadicGapMixedGrowthV2.finish at H
    simpa [res,fin,Nat.add_comm] using H
  · have H := ShadowBurdaDyadicGapCenterSwitchV2.stepB v
    unfold ShadowBurdaDyadicGapCenterSwitchV2.startB ShadowBurdaDyadicGapCenterSwitchV2.finishB at H
    simpa [res,fin,Nat.add_comm] using H
private theorem Mpow (n : Nat) : M^n=2^(14*n) := by unfold M; rw [Nat.pow_mul]
private theorem boundRes (a : Bool) : res a<M := by cases a <;> decide
theorem word (w : List Bool) :
    ∃ a b, a<M^w.length ∧ ∀ t,
      let p:=a+M^w.length*t
      Follows p w ∧ orbit p (14*w.length)=b+L^w.length*t ∧
      orbit (p+3) (14*w.length)=b+L^w.length*t+3 := by
  induction w with
  | nil => exact ⟨0,0,by decide,by intro t; simp [Follows,orbit]⟩
  | cons c w ih =>
    obtain ⟨a,b,ab,H⟩ := ih
    let N := w.length
    obtain ⟨v0,vl,C⟩ := DyadicSelector.existsAffine (fin c) L a (14*N) (by decide)
    have vl' : v0<M^N := by rw [Mpow]; exact vl
    have RR : (fin c+L*v0)%M^N=a := by
      rw [Mpow]
      have al : a<2^(14*N) := by rw [←Mpow]; exact ab
      exact C.trans (Nat.mod_eq_of_lt al)
    let s0:=(fin c+L*v0)/M^N
    have E := Nat.mod_add_div (fin c+L*v0) (M^N)
    rw [RR] at E
    let a':=res c+M*v0
    let b':=b+L^N*s0
    have al : a'<M^(N+1) := by
      have R := boundRes c
      have K := Nat.mul_lt_mul_of_pos_left vl' (by decide : 0<M)
      have V : M*v0+M≤M*M^N := by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      unfold a'
      rw [Nat.pow_succ,Nat.mul_comm (M^N) M]
      omega
    refine ⟨a',b',al,?_⟩
    intro t
    dsimp only [List.length_cons]
    let v := v0+M^N*t
    let s := s0+L*t
    let p:=res c+M*v
    have P : a'+M^(N+1)*t=p := by
      unfold a' p v
      rw [Nat.pow_succ,Nat.mul_comm (M^N) M]
      simp only [Nat.mul_add,Nat.mul_assoc]
      ac_rfl
    have Q : fin c+L*v=a+M^N*s := by
      calc
        fin c+L*v=(fin c+L*v0)+M^N*(L*t) := by unfold v; rw [Nat.mul_add]; ac_rfl
        _=(a+M^N*s0)+M^N*(L*t) := by rw [show a+M^N*s0=fin c+L*v0 from E]
        _=a+M^N*s := by unfold s; rw [Nat.mul_add]; ac_rfl
    have B : b'+L^(N+1)*t=b+L^N*s := by
      unfold b' s
      rw [Nat.pow_succ]
      simp only [Nat.mul_add,Nat.mul_assoc]
      ac_rfl
    obtain ⟨U,X,Y⟩ := H s
    have J := step c v
    have J1 : orbit p 14=fin c+L*v := J.1
    rw [Q] at J1
    have J2 : orbit (p+3) 14=fin c+L*v+3 := J.2
    rw [Q] at J2
    change Follows (a'+M^(N+1)*t) (c::w) ∧
      orbit (a'+M^(N+1)*t) (14*(N+1))=b'+L^(N+1)*t ∧
      orbit (a'+M^(N+1)*t+3) (14*(N+1))=b'+L^(N+1)*t+3
    rw [P,B]
    refine ⟨?_,?_,?_⟩
    · change p%M=res c ∧ Follows (orbit p 14) w
      rw [J1]
      refine ⟨?_,U⟩
      unfold p
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (boundRes c)]
    · rw [show 14*(N+1)=14+14*N by omega,orbit_add,J1]
      exact X
    · rw [show 14*(N+1)=14+14*N by omega,orbit_add,J2]
      exact Y
end ShadowBurdaDyadicGapWord
