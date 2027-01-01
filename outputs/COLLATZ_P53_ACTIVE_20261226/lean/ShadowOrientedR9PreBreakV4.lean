import ShadowOrientedR9PostBreakWindow
namespace ShadowOrientedR9PreBreakV4
open ShadowOrientedNegativePrefix ShadowOrientedR9FirstBreakV2 ShadowOrientedR9CyclePaymentV2 ShadowOrientedPrice43NarrowDual Phase85Unweighted TerrasClock CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 2000000

private theorem lapGrowth (q : Nat) : 2^(11*q)≤3^(7*q) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul ih (by decide)

private theorem phaseLarge (s : Nat) (hs : 2≤s) (ht : s<11) :
    8*3^minusOdd 17 s≥17*2^s ∧ minusOrbit 17 s≤136 := by
  have K : s=2∨s=3∨s=4∨s=5∨s=6∨s=7∨s=8∨s=9∨s=10 := by omega
  rcases K with R|R|R|R|R|R|R|R|R <;> subst s <;> decide +kernel

theorem afterFirstLap {n H d k : Nat} (sum : n+17=2^H*d) (odd : d%2=1)
    (hH : 215≤H) (hk : k≤H) (h11 : 11≤k) : NoPay (orbit n k) (6*(2^H*d)-100) := by
  let q:=k/11
  let s:=k%11
  let M:=2^(H-k)*(3^(7*q)*d)
  have hq : 1≤q := by dsimp [q]; omega
  have hs : s<11 := by dsimp [s]; omega
  have E := sumPrefix sum hk
  rw [orbitPeriod,oddPeriod,Nat.pow_add] at E
  change orbit n k+minusOrbit 17 s=2^(H-k)*((3^(7*q)*3^minusOdd 17 s)*d) at E
  have E' : orbit n k+minusOrbit 17 s=M*3^minusOdd 17 s := by rw [E]; unfold M; ac_rfl
  have V : 2^H*d≤2^s*M := by
    have H' : H=(H-k)+(11*q+s) := by dsimp [q,s]; omega
    calc
      _ = 2^((H-k)+(11*q+s))*d := congrArg (fun z : Nat => 2^z*d) H'
      _ = 2^(H-k)*(2^(11*q)*(2^s*d)) := by
        rw [Nat.pow_add,Nat.pow_add]
        ac_rfl
      _ ≤ 2^(H-k)*(3^(7*q)*(2^s*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lapGrowth q))
      _ = _ := by unfold M; ac_rfl
  have D : M%27=0 := by
    have K : 7*q=3+(7*q-3) := by omega
    unfold M
    rw [K,Nat.pow_add,show (3:Nat)^3=27 by decide]
    rw [show 2^(H-k)*((27*3^(7*q-3))*d)=27*(2^(H-k)*(3^(7*q-3)*d)) by ac_rfl]
    omega
  by_cases s0 : s=0
  · rw [s0,show minusOrbit 17 0=17 by decide,show 3^minusOdd 17 0=1 by decide,Nat.mul_one] at E'
    exact noMod3 (by omega)
  by_cases s1 : s=1
  · rw [s1,show minusOrbit 17 1=25 by decide,show 3^minusOdd 17 1=3 by decide] at E'
    rw [s1,show (2:Nat)^1=2 by decide] at V
    constructor
    · intro j J
      unfold X at J
      have j0 : j%3=0 := by omega
      simp only [score,if_true,j0,show (0:Nat)≠2 by decide, and_false,if_false]
      unfold X
      omega
    · intro j J
      unfold Y at J
      omega
  · have C := phaseLarge s (by omega) hs
    have P := Nat.mul_le_mul_left M C.1
    have P' : 17*(2^s*M)≤8*(M*3^minusOdd 17 s) := by
      calc
        _ = M*(17*2^s) := by ac_rfl
        _ ≤ M*(8*3^minusOdd 17 s) := P
        _ = _ := by ac_rfl
    have W := Nat.mul_le_mul_left 17 V
    have A : 4096≤2^H := by
      exact (show (2:Nat)^12≤2^H from Nat.pow_le_pow_right (by decide : 0<2) (show 12≤H by omega))
    have B : 4096≤2^H*d := by
      calc
        4096 ≤ 2^H := A
        _ = 2^H*1 := by simp
        _ ≤ 2^H*d := Nat.mul_le_mul_left _ (by omega)
    rw [←E',Nat.mul_add] at P'
    exact noLarge (by omega)
end ShadowOrientedR9PreBreakV4
