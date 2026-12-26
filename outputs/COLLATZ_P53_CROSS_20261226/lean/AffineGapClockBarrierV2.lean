import AffineGapDense
namespace AffineGapClockBarrierV2
open TerrasClock AffineGapUniversalLiftV2 AffineGapUniversalV2
set_option maxHeartbeats 600000
theorem bookBound (N p a r : Nat) :
    ∃ P A, a≤A ∧ A≤a+N ∧ ∀ t, orbit (X p a (r+2^N*t)) N=X P A t := by
  induction N generalizing p a r with
  | zero =>
    exact ⟨X p a r,a,by omega,by omega,fun t=>by simp [X,orbit,Nat.mul_add,Nat.add_assoc]⟩
  | succ N ih =>
    let s:=r%2
    let j:=r/2
    obtain ⟨P,A,AL,AU,F⟩ := ih (shortcut (X p a s)) (a+delta (X p a s)) j
    have D : delta (X p a s)≤1 := by unfold delta; split <;> decide
    refine ⟨P,A,by omega,by omega,?_⟩
    intro t
    have B : r+2^(N+1)*t=s+2*(j+2^N*t) := by
      have R := Nat.mod_add_div r 2
      unfold s j
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add]
      omega
    rw [B,show N+1=1+N by omega,orbit_add]
    change orbit (shortcut (X p a (s+2*(j+2^N*t)))) N=X P A t
    rw [stepPrefix,F]
theorem clockLower (p q a b k l t0 : Nat)
    (F : ∀ t, orbit (X p a (t0+2^l*t)) k=
      orbit (X q b (t0+2^l*t)) k) : a≤b+k ∧ b≤a+k := by
  obtain ⟨P,A,AL,AU,L⟩ := bookBound k (X p a t0) a 0
  obtain ⟨Q,B,BL,BU,R⟩ := bookBound k (X q b t0) b 0
  have E (p a t : Nat) : X p a (t0+2^l*(2^k*t))=X (X p a t0) a (0+2^k*(2^l*t)) := by
    unfold X
    rw [Nat.mul_add,Nat.zero_add,Nat.add_assoc]
    ac_rfl
  have F' (t : Nat) : X P A (2^l*t)=X Q B (2^l*t) := by
    have H := F (2^k*t)
    rw [E p a t,E q b t,L,R] at H
    exact H
  have Z0 : P=Q := by simpa [X] using F' 0
  have Z1 := F' 1
  unfold X at Z1
  rw [Z0] at Z1
  simp only [Nat.mul_one] at Z1
  have eq : 3^A*2^l=3^B*2^l := Nat.add_left_cancel Z1
  have eq' : 3^A=3^B := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) eq
  have same : A=B := by
    rcases Nat.lt_trichotomy A B with h|h|h
    · have S := Nat.pow_lt_pow_right (by decide : 1<(3:Nat)) h
      omega
    · exact h
    · have S := Nat.pow_lt_pow_right (by decide : 1<(3:Nat)) h
      omega
  omega
open ShadowBurdaDyadicSignedOddRunV3
open ShadowBurdaDyadicSignedCycle41 (minusAdd evensAdd)
theorem minusSeven (h : Nat) : minusOrbit 7 (3*h)=7 ∧ evens 7 (3*h)=h := by
  induction h with
  | zero=>decide +kernel
  | succ h ih =>
    rw [show 3*(h+1)=3*h+3 by omega,minusAdd,evensAdd,ih.1,ih.2]
    have A : minusOrbit 7 3=7 := by decide +kernel
    have B : evens 7 3=1 := by decide +kernel
    rw [A,B]
    exact ⟨rfl,rfl⟩
theorem prefixThree (h t : Nat) :
    orbit (3*(2^(3*h)-1+2^(3*h)*t)+2) (3*h)=X (3^(3*h+1)-1) (3*h+1) t ∧
    orbit (27*(2^(3*h)-1+2^(3*h)*t)+20) (3*h)=X (3^(2*h+3)-7) (2*h+3) t := by
  let k:=3*h
  have Pow : 0<2^k := Nat.pow_pos (by decide)
  have L : 3*(2^k-1+2^k*t)+2+1=2^k*(3*(t+1)) := by
    calc
      _=3*2^k+3*(2^k*t) := by omega
      _=_ := by simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
  have R : 27*(2^k-1+2^k*t)+20+7=2^k*(27*(t+1)) := by
    calc
      _=27*2^k+27*(2^k*t) := by omega
      _=_ := by simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
  have A := signedBook 1 _ k (3*(t+1)) L
  have B := signedBook 7 _ k (27*(t+1)) R
  rw [(allOddOne k).1,(allOddOne k).2,Nat.sub_zero] at A
  change orbit (27*(2^k-1+2^k*t)+20) k+minusOrbit 7 (3*h)=3^(k-evens 7 (3*h))*(27*(t+1)) at B
  rw [(minusSeven h).1,(minusSeven h).2] at B
  have C : k-h=2*h := by unfold k; omega
  rw [C] at B
  have A' : 3^k*(3*(t+1))=3^(k+1)*(t+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
  have B' : 3^(2*h)*(27*(t+1))=3^(2*h+3)*(t+1) := by rw [Nat.pow_add,Nat.mul_assoc]
  rw [A'] at A
  rw [B'] at B
  have AP : 1≤(3:Nat)^(3*h+1) := Nat.pow_pos (by decide)
  have BP : 7≤(3:Nat)^(2*h+3) := by
    exact Nat.le_trans (by decide : 7≤3^3) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold X
  rw [show 3^(k+1)*(t+1)=3^(k+1)*t+3^(k+1) by simp [Nat.mul_add]] at A
  rw [show 3^(2*h+3)*(t+1)=3^(2*h+3)*t+3^(2*h+3) by simp [Nat.mul_add]] at B
  change orbit (3*(2^(3*h)-1+2^(3*h)*t)+2) (3*h)+1=3^(3*h+1)*t+3^(3*h+1) at A
  change orbit (27*(2^(3*h)-1+2^(3*h)*t)+20) (3*h)+7=3^(2*h+3)*t+3^(2*h+3) at B
  exact ⟨by omega,by omega⟩
theorem residualClock (h k l t0 : Nat)
    (F : ∀ t, orbit (X (3^(3*h+1)-1) (3*h+1) (t0+2^l*t)) k=
      orbit (X (3^(2*h+3)-7) (2*h+3) (t0+2^l*t)) k) : h≤k+2 := by
  have H := (clockLower _ _ _ _ _ _ _ F).1
  omega
end AffineGapClockBarrierV2
