import ExponentPortfolioSelector
import Q19Second
namespace ExponentPortfolioQ19
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ExponentPortfolioSelector
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem q19_congruence (t k u : Nat)
    (e : 128*4^k*u=9*Q19Second.z.at t+7) : (u*4^k)%243=206 := by
  have hm : (9*Q19Second.z.at t+7)%243=124 := by
    dsimp [Q19Second.z,Prog.at]
    omega
  have eq := congrArg (fun n : Nat => n%243) e
  change (128*4^k*u)%243=(9*Q19Second.z.at t+7)%243 at eq
  rw [hm,Nat.mul_assoc,Nat.mul_comm (4^k) u,Nat.mul_mod] at eq
  have bound := Nat.mod_lt (u*4^k) (show 0<243 by decide)
  omega

theorem q19_price (t k u : Nat)
    (e : 128*4^k*u=9*Q19Second.z.at t+7) : 11000*u≤Q19Second.org t := by
  have hk : 1≤4^k := Nat.pow_pos (by decide)
  have hl := Nat.mul_le_mul_left 128 (Nat.mul_le_mul_right u hk)
  rw [Nat.one_mul,←Nat.mul_assoc,e] at hl
  have hb : 11000*(9*Q19Second.z.at t+7)≤128*Q19Second.org t := by
    unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad
    dsimp [Q19Second.z,Prog.at]
    omega
  omega

theorem real_selector (t k u : Nat) (good : Good k) (dy : 2^27∣u)
    (e : 128*4^k*u=9*Q19Second.z.at t+7) (get : Get (Q19Second.org t)) :
    Converges (3*u-1) → Converges (27*u-1) :=
  selector k u (Q19Second.org t) good dy (q19_congruence t k u e) (q19_price t k u e) get
#print axioms q19_congruence
#print axioms q19_price
#print axioms real_selector
end ExponentPortfolioQ19
