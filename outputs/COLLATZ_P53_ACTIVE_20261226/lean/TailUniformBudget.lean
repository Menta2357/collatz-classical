import TailDirectCatalog
import OriginJ5
namespace TailUniformBudget
open Q19Second (org z)
open Phase85Unweighted
set_option maxHeartbeats 1000000
-- One common bound for all indices, not a row-dependent price.
theorem paid (t H d i : Nat) (hi : i≤101) (hh : 161≤H)
    (line : OriginJ5.RealLine t H d) :
    250000*TailDirectCatalog.J i d≤org t := by
  have hp := Nat.pow_le_pow_right (by decide : 0<3) (show i-1≤100 by omega)
  have hc := Nat.mul_le_mul_right d hp
  have hd := Nat.div_mul_le_self (3^(i-1)*d-3) 4
  have he := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  have hs := OriginJ5.scale t
  unfold OriginJ5.RealLine at line
  rw [←line] at hs
  change 3^(i-1)*d≤515377520732011331036461129765621272702107522001*d at hc
  change 2923003274661805836407369665432566039311865085952*d≤2^H*d at he
  unfold TailDirectCatalog.J
  omega
#print axioms paid
end TailUniformBudget
