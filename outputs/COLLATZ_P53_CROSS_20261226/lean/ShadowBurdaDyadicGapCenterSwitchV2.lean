import ShadowBurdaDyadicGapMixedValuationV2
namespace ShadowBurdaDyadicGapCenterSwitchV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicGapMixedGrowthV2 (M L start finish)
open ShadowBurdaDyadicGapMixedValuationV2 (center)
set_option maxHeartbeats 5000000
def startB (w : Nat) : Nat := M*w+2550
def finishB (w : Nat) : Nat := L*w+3068
def centerB (p : Nat) : Nat := 3299*p+74462
theorem stepB (w : Nat) :
    orbit (startB w) 14=finishB w ∧ orbit (startB w+3) 14=finishB w+3 := by
  have A := meet_sound ⟨2550,16384⟩ 14 ⟨3068,19683⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨2553,16384⟩ 14 ⟨3071,19683⟩ 0 (by decide +kernel) w
  change orbit (2550+16384*w) 14=3068+19683*w at A
  change orbit (2553+16384*w) 14=3071+19683*w at B
  unfold startB finishB M L
  rw [show 16384*w+2550=2550+16384*w by omega,
      show 2550+16384*w+3=2553+16384*w by omega,
      show 19683*w+3068=3068+19683*w by omega,
      show 3068+19683*w+3=3071+19683*w by omega]
  exact ⟨A,B⟩
theorem centerStepB (w : Nat) : M*centerB (finishB w)=L*centerB (startB w) := by
  unfold centerB startB finishB M L
  omega
theorem noCommon (a b : Nat) (pos : 0<a) :
    ¬((∀ v, M*(a*finish v+b)=L*(a*start v+b)) ∧
       (∀ w, M*(a*finishB w+b)=L*(a*startB w+b))) := by
  rintro ⟨A,B⟩
  have X := A 0
  have Y := B 0
  simp [M,L,start,finish,startB,finishB] at X Y
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc] at X
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc] at Y
  omega
theorem switchExact (u : Nat) :
    finish (11120+16384*u)=startB (13360+19683*u) := by
  unfold finish startB L M
  omega
theorem recharge (k : Nat) :
    ∃ p q, orbit p 14=q ∧ orbit (p+3) 14=q+3 ∧ q%M=2550 ∧
      center p%2^27=2^26 ∧ centerB p%8192=4096 ∧ 2^(14+k)∣centerB q := by
  obtain ⟨u,_,E⟩ := DyadicSelector.existsAffine 44075158 64934217 0 k (by decide)
  have D : 2^k∣44075158+64934217*u := Nat.dvd_of_mod_eq_zero (by simpa using E)
  let v:=11120+16384*u
  let w:=13360+19683*u
  let p:=start v
  let q:=startB w
  have Q : finish v=q := switchExact u
  have A := ShadowBurdaDyadicGapMixedGrowthV2.step v
  rw [Q] at A
  refine ⟨p,q,A.1,A.2,?_,?_,?_,?_⟩
  · simp [q,startB,M]
  · have Z : center p=601094094848+2^27*(6598*u) := by
      unfold p v center start M
      omega
    rw [Z,Nat.add_mul_mod_self_left]
  · have Z : centerB p=601094098944+8192*(108101632*u) := by
      unfold p v centerB start M
      omega
    rw [Z,Nat.add_mul_mod_self_left]
  · have Z : centerB q=2^14*(44075158+64934217*u) := by
      unfold q w centerB startB M
      omega
    obtain ⟨s,S⟩ := D
    refine ⟨s,?_⟩
    rw [Z,S,Nat.pow_add,Nat.mul_assoc]
end ShadowBurdaDyadicGapCenterSwitchV2
