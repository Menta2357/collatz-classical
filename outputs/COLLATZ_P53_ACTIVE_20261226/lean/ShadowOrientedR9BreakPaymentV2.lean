import ShadowOrientedR9FirstBreakV2
namespace ShadowOrientedR9BreakPaymentV2
open ShadowOrientedNegativePrefix ShadowOrientedR9FirstBreakV2 ShadowOrientedR9CyclePaymentV2 TerrasClock
set_option maxHeartbeats 2000000
private theorem qGrowthAux (k : Nat) :
    3*2^(11*(19+k)) ≤ 3^(7*(19+k)) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have E1 : 11*(19+(k+1))=11*(19+k)+11 := by omega
    have E2 : 7*(19+(k+1))=7*(19+k)+7 := by omega
    rw [E1,E2,Nat.pow_add,Nat.pow_add,show (2:Nat)^11=2048 by decide,show (3:Nat)^7=2187 by decide]
    rw [←Nat.mul_assoc]
    omega

private theorem qGrowth (q : Nat) (hq : 19≤q) :
    3*2^(11*q) ≤ 3^(7*q) := by
  have E : q=19+(q-19) := by omega
  rw [E]
  exact qGrowthAux (q-19)

private theorem phaseGrowth (s : Nat) (hs : s<11) :
    2^s≤3^minusOdd 17 s ∧ minusOrbit 17 s≤136 := by
  have K : s=0∨s=1∨s=2∨s=3∨s=4∨s=5∨s=6∨s=7∨s=8∨s=9∨s=10 := by omega
  rcases K with R|R|R|R|R|R|R|R|R|R|R <;> subst s <;> decide +kernel

theorem growth (H : Nat) (hH : 215≤H) :
    3*2^H≤3^(7*(H/11)+minusOdd 17 (H%11)) := by
  have L := Nat.mul_le_mul (qGrowth (H/11) (by omega)) (phaseGrowth (H%11) (by omega)).1
  have E : 11*(H/11)+H%11=H := by omega
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,E] at L
  exact L

theorem noPayBreak {n H d : Nat} (sum : n+17=2^H*d) (odd : d%2=1)
    (hH : 215≤H) : NoPay (orbit n H) (6*(2^H*d)-100) := by
  have G := Nat.mul_le_mul_right d (growth H hH)
  rw [Nat.mul_assoc] at G
  have E := (firstBreak sum odd).1
  have P := (phaseGrowth (H%11) (by omega)).2
  have D : 0<d := by omega
  have K : 256≤2^H := by
    exact (show (2:Nat)^8 ≤ 2^H from Nat.pow_le_pow_right (by decide : 0<2) (show 8≤H by omega))
  have S : 256≤2^H*d := by
    calc
      256 ≤ 2^H := K
      _ = 2^H*1 := by simp
      _ ≤ 2^H*d := Nat.mul_le_mul_left _ (by omega)
  apply noLarge
  omega
end ShadowOrientedR9BreakPaymentV2
