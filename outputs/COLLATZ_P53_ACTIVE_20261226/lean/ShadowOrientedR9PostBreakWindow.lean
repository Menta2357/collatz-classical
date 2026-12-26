import ShadowOrientedR9BreakPaymentV2
namespace ShadowOrientedR9PostBreakWindow
open ShadowOrientedNegativePrefix ShadowOrientedR9FirstBreakV2 ShadowOrientedR9CyclePaymentV2 ShadowOrientedR9BreakPaymentV2 TerrasClock
set_option maxHeartbeats 2000000

theorem growthWindow (L H : Nat) (hH : 215+176*L≤H) :
    3*2^(H+L)≤3^(7*(H/11)+minusOdd 17 (H%11)) := by
  induction L generalizing H with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hH ⊢
    exact growth H hH
  | succ L ih =>
    let K := H-176
    have hK : 215+176*L≤K := by dsimp [K]; omega
    have G := Nat.mul_le_mul (ih K hK) (show (2:Nat)^177≤3^112 by decide +kernel)
    have E1 : K+L+177=H+(L+1) := by dsimp [K]; omega
    have E2 : H/11=K/11+16 := by dsimp [K]; omega
    have E3 : H%11=K%11 := by dsimp [K]; omega
    have E4 : 7*(K/11)+minusOdd 17 (K%11)+112=7*(H/11)+minusOdd 17 (H%11) := by rw [E2,E3]; omega
    rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,E1,E4] at G
    exact G

private theorem phaseBound (s : Nat) (hs : s<11) :
    minusOrbit 17 s≤136 := by
  have K : s=0∨s=1∨s=2∨s=3∨s=4∨s=5∨s=6∨s=7∨s=8∨s=9∨s=10 := by omega
  rcases K with R|R|R|R|R|R|R|R|R|R|R <;> subst s <;> decide +kernel

theorem halfBound (n H k : Nat) : orbit n H≤2^k*orbit n (H+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have S : orbit n (H+k)≤2*shortcut (orbit n (H+k)) := by
      unfold shortcut
      split <;> omega
    calc
      _ ≤ 2^k*orbit n (H+k) := ih
      _ ≤ 2^k*(2*shortcut (orbit n (H+k))) := Nat.mul_le_mul_left _ S
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]; rfl

theorem noPayWindow {n H d k : Nat}
    (sum : n+17=2^H*d) (odd : d%2=1)
    (hH : 215+176*k≤H) : NoPay (orbit n (H+k)) (6*(2^H*d)-100) := by
  have G := Nat.mul_le_mul_right d (growthWindow k H hH)
  have E := (firstBreak sum odd).1
  have P := phaseBound (H%11) (by omega)
  have Q := halfBound n H k
  have K : 0<2^k := Nat.pow_pos (by decide)
  have U : (2^k)*(3*(2^H*d))≤(2^k)*(orbit n (H+k)+136) := by
    have R : 136≤2^k*136 := by omega
    rw [Nat.pow_add] at G
    have G' : (2^k)*(3*(2^H*d))≤3^(7*(H/11)+minusOdd 17 (H%11))*d := by
      calc
        _ = (3*(2^H*2^k))*d := by ac_rfl
        _ ≤ _ := G
    rw [Nat.mul_add]
    omega
  have V := Nat.le_of_mul_le_mul_left U K
  have D : 0<d := by omega
  have A : 256≤2^H := by
    exact (show (2:Nat)^8 ≤ 2^H from Nat.pow_le_pow_right (by decide : 0<2) (show 8≤H by omega))
  have B : 256≤2^H*d := by
    calc
      256 ≤ 2^H := A
      _ = 2^H*1 := by simp
      _ ≤ 2^H*d := Nat.mul_le_mul_left _ (by omega)
  apply noLarge
  omega

end ShadowOrientedR9PostBreakWindow
