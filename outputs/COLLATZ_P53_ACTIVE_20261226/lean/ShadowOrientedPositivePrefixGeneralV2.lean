import ShadowOrientedPositiveGeneralShiftV2
namespace ShadowOrientedPositivePrefixGeneralV2
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

/-- A single authentic seed prefix to 1 determines a positive shadow
for every sufficiently high dyadic perturbation, without searching words. -/
theorem normalizePrefix {p k h m c : Nat} (hk : k≤h) (seed : orbit p k=1) :
    Converges (p+3^m*2^h*c) ↔
      Converges (2^((h-k)%2)*(3^(m+oddCount p k+(h-k)/2)*c)+1) := by
  let j:=(h-k)/2
  let b:=(h-k)%2
  let e:=m+oddCount p k
  have E : p+3^m*2^h*c=p+2^k*(2^(h-k)*(3^m*c)) := by
    have H : 2^h=2^k*2^(h-k) := by
      calc
        _ = 2^(k+(h-k)) := congrArg (fun x : Nat => 2^x) (by omega)
        _ = _ := Nat.pow_add 2 k (h-k)
    rw [H]; ac_rfl
  have C := (cylinder p k (2^(h-k)*(3^m*c))).1
  rw [←E,seed] at C
  have B : h-k=b+2*j := by unfold b j; omega
  have D : 2^(h-k)=2^b*4^j := by rw [B,Nat.pow_add,Nat.pow_mul,show (2:Nat)^2=4 by decide]
  have F : 1+3^oddCount p k*(2^(h-k)*(3^m*c))=4^j*(2^b*(3^e*c))+1 := by
    rw [D]; unfold e; rw [Nat.pow_add]; ac_rfl
  rw [F] at C
  have L := converges_shift (p+3^m*2^h*c) k
  rw [C] at L
  have R := converges_shift (4^j*(2^b*(3^e*c))+1) (2*j)
  rw [ShadowOrientedPositiveNormalizeV2.cycle,
    show 3^j*(2^b*(3^e*c))=2^b*(3^(e+j)*c) by rw [show 3^(e+j)=3^e*3^j by exact Nat.pow_add 3 e j]; ac_rfl] at R
  exact L.symm.trans R.symm

/-- Exact elementary growth inequality used once, rather than recalibrating
each pair: 3^(C+k)≤4^k once k≥4C. -/
theorem growth (C k : Nat) (hk : 4*C≤k) : 3^(C+k)≤4^k := by
  let t:=k-4*C
  have E : k=4*C+t := by unfold t; omega
  have E3 : 3^(C+k)=243^C*3^t := by
    rw [E,show C+(4*C+t)=5*C+t by omega,Nat.pow_add,Nat.pow_mul,show (3:Nat)^5=243 by decide]
  have E4 : 4^k=256^C*4^t := by
    rw [E,Nat.pow_add,Nat.pow_mul,show (4:Nat)^4=256 by decide]
  rw [E3,E4]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 243≤256) C) (ShadowOrientedPositiveCompleteV2.powerLE t)
end ShadowOrientedPositivePrefixGeneralV2
