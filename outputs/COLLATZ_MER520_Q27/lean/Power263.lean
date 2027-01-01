import PowerData261
import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Nat.Basic
import Pivot259

namespace Power263
open Min230 (twoMod twoMod_eq)
open TerrasClock (orbit orbit_add oddCount)
open Pivot259 (w j i)
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 700

def N : Nat := 4398741623968362810202059907227882362242194706619547
def x : Nat := 447800975366849872613411332505137220546700485928456577626877591139179260273098029992722
def seed : Nat := 3431587903932583591847698268376511812595510311255795097050323950154223353937172694782501
def m (t : Nat) := seed + (2*3^183)*t
def r (t : Nat) := 2^(m t) / 3^184
def ap (k : Nat) := N + (81*2^169)*k
def n (t : Nat) := ap (r t)
def A (t : Nat) := i (n t)
def J (t : Nat) := j (n t)

private theorem modularStep (a b t d : Nat) (ha : a<2^300) (hb : b<2^300)
    (pa : twoMod (3^184) 300 a=d) (pb : twoMod (3^184) 300 b=1) :
    2^(a+b*t)%3^184=d := by
  have st := (twoMod_eq (3^184) 300 b hb).symm.trans pb
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^b),st,Nat.one_pow,
    show 1%3^184=1 by decide,Nat.mul_one,Nat.mod_mod]
  exact (twoMod_eq (3^184) 300 a ha).symm.trans pa

theorem phase (t : Nat) : 2^(m t)%3^184=x := by
  unfold m
  apply modularStep
  all_goals decide +kernel

theorem power (t : Nat) : x + 3^184*r t = 2^(m t) := by
  have h := Nat.mod_add_div (2^(m t)) (3^184)
  rw [phase] at h
  exact h

theorem parameter (t : Nat) : r t=(2^(m t)-x)/3^184 ∧ 0<r t := by
  constructor
  · rw [←power,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<3^184)]
  · have large : 300 ≤ m t := Nat.le_trans (by decide +kernel : 300≤seed) (Nat.le_add_right _ _)
    have gt := Nat.lt_of_lt_of_le (by decide +kernel : x<2^300)
        (Nat.pow_le_pow_right (by decide : 0<2) large)
    rw [←power] at gt
    exact Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.mul_zero,Nat.add_zero] at gt; exact Nat.lt_irrefl _ gt)

theorem indexAP (k : Nat) :
    i (ap k)%81=15 ∧ j (ap k)%81=42 ∧ 2^180 ∣ 9*i (ap k)+7 := by
  have e : i (ap k)=i N+81*(2^180*3^286*k) := by unfold i ap; omega
  have f : j (ap k)=j N+81*(2^630*k) := by unfold j ap; omega
  have g : 9*i (ap k)+7=9*i N+7+2^180*(729*3^286*k) := by rw [e]; omega
  refine ⟨?_,?_,?_⟩
  · rw [e,Nat.add_mul_mod_self_left]
    decide +kernel
  · rw [f,Nat.add_mul_mod_self_left]
    decide +kernel
  · apply Nat.dvd_of_mod_eq_zero
    rw [g,Nat.add_mul_mod_self_left]
    decide +kernel

theorem indices (t : Nat) :
    A t%81=15 ∧ J t%81=42 ∧ 2^180 ∣ 9*A t+7 := indexAP (r t)

theorem separate (t s : Nat) : J t ≠ A s := by
  intro hit
  have eq := congrArg (fun z : Nat => z%81) hit
  change J t%81=A s%81 at eq
  rw [(indices t).2.1,(indices s).1] at eq
  exact (by decide : (42:Nat) ≠ 15) eq

theorem trace344 : orbit (w N) 344=x ∧ oddCount (w N) 344=178 := by
  decide +kernel

theorem prefix344 (k : Nat) : orbit (w (ap k)) 344=x+3^184*k := by
  have initial : w (ap k)=w N+2^344*(3^6*k) := by unfold w ap; omega
  rw [initial,Power261.liftOrbit,trace344.1,trace344.2,←Nat.mul_assoc,
      show 3^178*3^6=3^184 by decide]

theorem toPower (t : Nat) : orbit (w (n t)) 344=2^(m t) :=
  (prefix344 (r t)).trans (power t)

theorem mStrict : StrictMono m := by
  intro a b h
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide : 0<2*3^183)) seed

theorem rStrict : StrictMono r := by
  intro a b h
  have hp := Nat.pow_lt_pow_right (by decide : 1<(2:Nat)) (mStrict h)
  rw [←power,←power] at hp
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hp)

theorem nStrict : StrictMono n := by
  intro a b h
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (rStrict h) (by decide : 0<81*2^169)) N

theorem aStrict : StrictMono A := by
  intro a b h
  unfold A i
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (nStrict h) (by decide : 0<2048*3^286)) _

theorem jStrict : StrictMono J := by
  intro a b h
  unfold J j
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (nStrict h) (by decide : 0<2^461)) _

open CollatzCharacterBridge.CoberturaInverted (X Y Converges converges_shift Transfer)

/-- Unconditional hit from w, with the exponent kept symbolic. -/
theorem toOne (t : Nat) : orbit (w (n t)) (344 + m t)=1 := by
  have divs := (MCMinimum.pad 1 (m t)).1
  rw [Nat.mul_one] at divs
  rw [orbit_add,toPower]
  exact divs

theorem directW (t : Nat) : Converges (w (n t)) :=
  ⟨344+m t,toOne t⟩

theorem xOne (t : Nat) : orbit (X (J t)) (630 + m t)=1 := by
  unfold J
  rw [show 630=286+344 by decide,Nat.add_assoc,orbit_add,Pivot259.xHit]
  exact toOne t

theorem directX (t : Nat) : Converges (X (J t)) :=
  ⟨630+m t,xOne t⟩

theorem yContact (t : Nat) : orbit (Y (J t)) 450=Y (A t) :=
  Pivot259.yHit (n t)

theorem viaJ (t : Nat) (atJ : Transfer (J t)) : Converges (Y (A t)) := by
  have cy := atJ (directX t)
  have contact := (converges_shift (Y (J t)) 450).mpr cy
  rw [yContact] at contact
  exact contact

/-- The only transfer used is at J t, outside the whole image of A by separate. -/
theorem route (t : Nat) : Transfer (J t) → Transfer (A t) :=
  fun atJ _ => viaJ t atJ

end Power263
