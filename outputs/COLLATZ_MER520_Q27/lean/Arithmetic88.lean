import Min231
namespace Review88
open Min230 (twoMod twoMod_eq)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def seed : Nat := 1624905093232352463567993
def t (n : Nat) := seed + 3^52*n
def m (n : Nat) := 4 + 162*t n

theorem refines (n : Nat) :
    t n = 33104629393929314343 + 3^45*(1+9*(61+243*n)) := by
  unfold t seed
  omega

theorem evalMod (M e r : Nat) (he : e<2^91) (h : twoMod M 91 e=r) : 2^e%M=r :=
  (twoMod_eq M 91 e he).symm.trans h

theorem progress (a b n r : Nat) (ha : a<2^91) (hb : b<2^91)
    (pa : twoMod (3^57) 91 a=r) (pb : twoMod (3^57) 91 b=1) :
    2^(a+b*n)%3^57=r := by
  have st := evalMod _ _ _ hb pb
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^b),st,Nat.one_pow,
    show 1%3^57=1 by decide,Nat.mul_one,Nat.mod_mod]
  exact evalMod _ _ _ ha pa

theorem phase (n : Nat) :
    2^(35+162*t n)%3^57=1342177277+1150*3^50 := by
  unfold t
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc 162]
  apply progress
  all_goals decide +kernel

theorem params (n i : Nat) (entry : 9*i+7=2^(m n)) :
    ∃ c, 2^28*(24*i+17)+1=3^49*(1150+3^7*c) := by
  have md := phase n
  rw [show 35+162*t n=31+m n by unfold m;omega, Nat.pow_add,←entry] at md
  have e := Nat.mod_add_div (2^31*(9*i+7)) (3^57)
  rw [md] at e
  generalize (2^31*(9*i+7))/3^57=c at e
  refine ⟨c,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  apply Nat.add_left_cancel (n:=1342177277)
  have f : 1342177277+3*(2^28*(24*i+17)+1)=2^31*(9*i+7) := by
    clear e md entry
    omega
  rw [f,←e,←Nat.mul_assoc 3,show 3*3^49=3^50 by decide,
      Nat.mul_add (3^50),←Nat.add_assoc,←Nat.mul_assoc, Nat.mul_comm (3^50) 1150]

theorem admissible {c v : Nat} (ev : v+1=2^49*(1150+3^7*c)) : 3^7 ∣ 2^1*v+1 := by
  refine ⟨(2^50*1150-1)/3^7+2^50*c,?_⟩
  omega

theorem price {i w v b y : Nat} (hi : 10000≤i)
    (dv : 2^28*(24*i+17)+1=3^49*w) (ev : v+1=2^49*w)
    (hb : 2^1*v+1=3^7*b) (ey : y+1=2^7*b) : 9*(y+1)<16*i := by
  have eq : 3^49*(v+1)=2^49*(2^28*(24*i+17)+1) := by
    rw [dv,ev,Nat.mul_left_comm (3^49)]
  have l := (Min228.ratio i v hi eq).2
  clear dv ev eq
  omega
end Review88
