import O2Gap86

namespace R370O2Bits86
open TerrasClock (orbit)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def seed : Nat := 21434307032511378598970103
def param (r : Nat) := seed + 2^86*r
def quotient (r : Nat) := 171115250194597 + 617673396283947*r

theorem form (r : Nat) :
    3*(147104500984022+205891132094649*param r)+1=2^86*quotient r := by
  simp only [param,seed,quotient,Nat.reducePow]
  omega

-- Explicit inverse of 3^31 modulo 2^86, with a positive offset.
private theorem inverse (t : Nat) :
    28008097862928345659606147*(3*(147104500984022+205891132094649*t)+1)+seed =
    t+2^86*(159753802435193+223595410200122*t) := by
  simp only [seed,Nat.reducePow]
  omega

theorem crt (t : Nat) :
    (2^86 ∣ 3*(147104500984022+205891132094649*t)+1) ↔ ∃ r : Nat, t=param r := by
  constructor
  · rintro ⟨z,hz⟩
    have H := inverse t
    rw [hz,Nat.mul_left_comm 28008097862928345659606147 (2^86),
      Nat.add_comm _ seed] at H
    have Hm := congrArg (fun x : Nat => x%2^86) H
    dsimp only at Hm
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : seed<2^86)] at Hm
    exact ⟨t/2^86, by unfold param; rw [Hm,Nat.mod_add_div]⟩
  · rintro ⟨r,rfl⟩
    exact ⟨quotient r,form r⟩

theorem mod4 (r : Nat) : param r%4=3 := by
  unfold param
  rw [Nat.add_mod,Nat.mul_mod,show (2:Nat)^86%4=0 by decide,Nat.zero_mul]
  decide

theorem gap (r : Nat) :
    let p := 147104500984022+205891132094649*param r
    orbit p 145 ≠ orbit (3*p-4) 145 :=
  O2Gap86.mismatch145 _ (quotient r) (form r)
    (Nat.le_trans (by decide : 6≤171115250194597) (Nat.le_add_right _ _))

end R370O2Bits86
