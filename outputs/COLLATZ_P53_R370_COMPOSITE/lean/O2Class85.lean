import O2Gap85

namespace R370O2Band85
open TerrasClock (orbit)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def seed : Nat := 60119933260179512189567735
def param (r : Nat) := seed + 2^86*r
def quotient (r : Nat) := 959903896673141 + 1235346792567894*r
def center85 (t : Nat) := 147104500984022+205891132094649*t
def Exact85 (t : Nat) : Prop :=
  (2^85 ∣ 3*center85 t+1) ∧ ¬(2^86 ∣ 3*center85 t+1)

theorem form (r : Nat) :
    3*center85 (param r)+1=2^85*quotient r ∧ quotient r%2=1 ∧ 41≤quotient r := by
  simp only [center85,param,seed,quotient,Nat.reducePow]
  omega

theorem height (r : Nat) : Exact85 (param r) := by
  obtain ⟨eq,odd,_⟩ := form r
  refine ⟨⟨_,eq⟩,?_⟩
  rintro ⟨z,hz⟩
  rw [eq,show (2:Nat)^86=2^85*2 by decide,Nat.mul_assoc] at hz
  have E := Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat)^85) hz
  rw [E,Nat.mul_mod_right] at odd
  contradiction

-- 28008097862928345659606147 is the inverse of 3^31 modulo 2^86.
private theorem inverse (t z : Nat) (eq : 3*center85 t+1=2^85*(2*z+1)) :
    seed+2^86*(14004048931464172829803073+28008097862928345659606147*z) =
    t+2^86*(159753802435193+223595410200122*t) := by
  have H : 28008097862928345659606147*(3*center85 t+1)+21434307032511378598970103 =
      t+2^86*(159753802435193+223595410200122*t) := by
    clear eq
    simp only [center85,Nat.reducePow]
    omega
  rw [←H,eq]
  clear H eq
  simp only [seed,Nat.reducePow]
  omega

theorem crt (t : Nat) : Exact85 t ↔ ∃ r : Nat, t=param r := by
  constructor
  · rintro ⟨⟨u,hu⟩,no⟩
    have hu' : u=2*(u/2)+1 := by
      have decomp := Nat.mod_add_div u 2
      rcases Nat.mod_two_eq_zero_or_one u with ev|od
      · exfalso
        refine no ⟨u/2,?_⟩
        rw [hu,show (2:Nat)^86=2^85*2 by decide,Nat.mul_assoc]
        rw [ev,Nat.zero_add] at decomp
        exact congrArg (fun x : Nat => 2^85*x) decomp.symm
      · rw [od,Nat.add_comm] at decomp
        exact decomp.symm
    have H := inverse t (u/2) (hu.trans (congrArg (fun x : Nat => 2^85*x) hu'))
    have Hm := congrArg (fun x : Nat => x%2^86) H
    dsimp only at Hm
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : seed<2^86)] at Hm
    exact ⟨t/2^86, by unfold param; rw [Hm,Nat.mod_add_div]⟩
  · rintro ⟨r,rfl⟩
    exact height r

theorem mod4 (r : Nat) : param r%4=3 := by
  unfold param
  rw [Nat.add_mod,Nat.mul_mod,show (2:Nat)^86%4=0 by decide,Nat.zero_mul]
  decide

theorem gap (r : Nat) :
    orbit (center85 (param r)) 145 ≠ orbit (3*center85 (param r)-4) 145 :=
  O2Gap85.mismatch145 _ (quotient r) (form r).1 (form r).2.2

end R370O2Band85
