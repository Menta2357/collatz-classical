import PivotData259
import TerrasClock

namespace Power261
open Min230 (twoMod twoMod_eq)
open TerrasClock (orbit shortcut oddCount orbit_succ)
open Pivot259 (w j i)
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def x0 : Nat := 6643898172862664553987131762077594770588818
def seed : Nat := 7772229852639991539123730979736509435762281
def m (t : Nat) := seed + (2*3^92)*t

/-- Use a symbolic quotient, so that the large power is never evaluated. -/
def q (t : Nat) := 2^(m t) / 3^93
def n (t : Nat) := 24 + 27*q t

private theorem modularStep (a b t r : Nat) (ha : a<2^147) (hb : b<2^147)
    (pa : twoMod (3^93) 147 a=r) (pb : twoMod (3^93) 147 b=1) :
    2^(a+b*t)%3^93=r := by
  have st := (twoMod_eq (3^93) 147 b hb).symm.trans pb
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^b),st,Nat.one_pow,
    show 1%3^93=1 by decide,Nat.mul_one,Nat.mod_mod]
  exact (twoMod_eq (3^93) 147 a ha).symm.trans pa

theorem phase (t : Nat) : 2^(m t)%3^93=x0+24*3^90 := by
  unfold m
  apply modularStep
  all_goals decide +kernel

theorem power (t : Nat) : x0 + 3^90*n t = 2^(m t) := by
  have eq := Nat.mod_add_div (2^(m t)) (3^93)
  rw [phase] at eq
  change x0 + 24*3^90 + 3^93*q t = _ at eq
  unfold n
  rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_comm (3^90) 24,
      ←Nat.mul_assoc (3^90) 27,show 3^90*27=3^93 by decide]
  exact eq

theorem parameter (t : Nat) :
    n t=(2^(m t)-x0)/3^90 ∧ n t%27=24 ∧
    i (n t)%55296=50289 ∧ j (n t)%55296=50289 := by
  refine ⟨?_,?_,Pivot259.synchronized (q t)⟩
  · rw [←power,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<3^90)]
  · unfold n
    rw [Nat.add_mul_mod_self_left]

private theorem step (x d : Nat) :
    shortcut (x+2*d)=shortcut x+3^(if x%2=1 then 1 else 0)*d := by
  have same : (x+2*d)%2=x%2 := Nat.add_mul_mod_self_left _ _ _
  unfold shortcut
  rw [same]
  split <;> simp only [Nat.pow_one,Nat.pow_zero,Nat.one_mul] <;> omega

theorem liftOrbit (x a k : Nat) :
    orbit (x + 2^k*a) k = orbit x k + 3^(oddCount x k)*a := by
  induction k generalizing a with
  | zero => simp [orbit,oddCount]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc (2^k),orbit_succ,ih,orbit_succ,oddCount,
        Nat.mul_left_comm (3^oddCount x k) 2,step,Nat.pow_add,
        Nat.mul_comm (3^oddCount x k) (3^(if orbit x k%2=1 then 1 else 0)),Nat.mul_assoc]

theorem trace175 : orbit (w 0) 175=x0 ∧ oddCount (w 0) 175=88 := by
  decide +kernel

theorem prefix175 (a : Nat) : orbit (w a) 175=x0+3^90*a := by
  have initial : w a=w 0+2^175*(9*a) := by unfold w; omega
  rw [initial,liftOrbit,trace175.1,trace175.2,←Nat.mul_assoc,
      show 3^88*9=3^90 by decide]

theorem toPower (t : Nat) : orbit (w (n t)) 175=2^(m t) :=
  (prefix175 (n t)).trans (power t)

end Power261
