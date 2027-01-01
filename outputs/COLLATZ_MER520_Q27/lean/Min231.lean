import Min229
import Min228
namespace Min230
open Min176 Min177
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
-- modular evaluation lemma from Principal, Boundary28
def twoMod (m : Nat) : Nat → Nat → Nat
 | 0, _ => 1%m
 | k+1, e =>
   let u := twoMod m k (e/2)
   (2^(e%2)*u*u)%m

theorem twoMod_eq (m k e : Nat) (lim : e<2^k) : twoMod m k e=2^e%m := by
  induction k generalizing e with
  | zero =>
    rw [show e=0 by omega,twoMod,Nat.pow_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at lim
    simp only [twoMod,ih (e/2) (by omega)]
    rw [Nat.mul_mod_mod,Nat.mul_right_comm (2^(e%2)),Nat.mul_mod_mod,←Nat.pow_add,←Nat.pow_add,
      show e%2+e/2+e/2=e by omega]

def seed := 33104629393929314343+3^45
theorem phase (n : Nat) :
  2^(35+162*(seed+3^47*n))%3^52=1342177277+7*3^50 := by
  have st : 2^(162*3^47)%3^52=1 := by
    rw [← twoMod_eq (3^52) 84 (162*3^47) (by decide +kernel)]
    decide +kernel
  rw [Nat.mul_add,←Nat.add_assoc,Nat.pow_add,←Nat.mul_assoc 162]
  generalize 162*3^47=b at st ⊢
  rw [Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^b),st,Nat.one_pow,
    show 1%3^52=1 by decide,Nat.mul_one,Nat.mod_mod]
  rw [← twoMod_eq (3^52) 84 (35+162*seed) (by decide +kernel)]
  decide +kernel
end Min230
