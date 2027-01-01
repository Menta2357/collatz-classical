import Arithmetic88
namespace Review238
open Min230 (twoMod twoMod_eq)
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384

def seed : Nat := 12691953598467660436463294243401035154674926894783074486385317756362026
def t (n : Nat) := seed + 3^147*n
def m (n : Nat) := 4 + 162*t n

theorem progress (a b n r : Nat) (ha : a<2^241) (hb : b<2^241)
    (pa : twoMod (3^152) 241 a=r) (pb : twoMod (3^152) 241 b=1) :
    2^(a+b*n)%3^152=r := by
  have st := (twoMod_eq (3^152) 241 b hb).symm.trans pb
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^b),st,Nat.one_pow,
    show 1%3^152=1 by decide,Nat.mul_one,Nat.mod_mod]
  exact (twoMod_eq (3^152) 241 a ha).symm.trans pa

theorem phase (n : Nat) :
    2^(89+162*t n)%3^152=24178516392292583494123517+43168*3^142 := by
  unfold t
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc 162]
  apply progress
  all_goals decide +kernel

theorem params (n i : Nat) (entry : 9*i+7=2^(m n)) :
    ∃ c, 2^82*(24*i+17)+1=3^141*(43168+3^10*c) := by
  have md := phase n
  rw [show 89+162*t n=85+m n by unfold m;omega, Nat.pow_add,←entry] at md
  have e := Nat.mod_add_div (2^85*(9*i+7)) (3^152)
  rw [md] at e
  generalize (2^85*(9*i+7))/3^152=c at e
  refine ⟨c,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  apply Nat.add_left_cancel (n:=24178516392292583494123517)
  have f : 24178516392292583494123517+3*(2^82*(24*i+17)+1)=2^85*(9*i+7) := by
    clear e md entry
    omega
  rw [f,←e,←Nat.mul_assoc 3,show 3*3^141=3^142 by decide,
      Nat.mul_add (3^142),←Nat.add_assoc,←Nat.mul_assoc,Nat.mul_comm (3^142) 43168]

theorem mid {c p : Nat} (ep : p+1=2^141*(43168+3^10*c)) :
    (43168+3^10*c)%9=4 ∧ p%9=4 ∧ 3^2 ∣ 2^1*p+1 := by
  refine ⟨by omega,by omega, (2^142*43168-1)/9+2^142*3^8*c,?_⟩
  omega

theorem last {c p b y : Nat} (ep : p+1=2^141*(43168+3^10*c))
    (db : 2^1*p+1=3^2*b) (ey : y+1=2^2*b) :
    9*y+5=8*p ∧ y%6561=3280 ∧ 3^8 ∣ 2^1*y+1 := by
  have eq : 2*y+1=6561*((2^145*43168-17)/3^10+2^145*c) := by omega
  refine ⟨by omega,by omega,_,eq⟩

theorem price {i w p b y d u : Nat} (hi : 10000 ≤ i)
    (dv : 2^82*(24*i+17)+1=3^141*w) (ep : p+1=2^141*w)
    (db : 2^1*p+1=3^2*b) (ey : y+1=2^2*b)
    (dd : 2^1*y+1=3^8*d) (eu : u+1=2^8*d) :
    16*i < 9*(y+1) ∧ 9*(u+1)<16*i := by
  have eq : 3^141*(p+1)=2^141*(2^82*(24*i+17)+1) := by
    rw [dv,ep,Nat.mul_left_comm (3^141)]
  have my : 9*(y+1)+4=8*(p+1) := by clear dv ep dd eu eq hi; omega
  have mu : 3^8*(u+1)=2^8*(2*y+1) := by rw [eu,Nat.mul_left_comm (3^8),←dd]
  clear dv ep db ey dd eu
  have yy : 16*i < 9*(y+1) ∧ 9*(y+1)<150*i := by
    have e := congrArg (fun z : Nat => 3^141*z) my
    dsimp only at e
    rw [Nat.mul_left_comm (3^141) 8,eq,Nat.mul_add (3^141) (9*(y+1))] at e
    clear eq my mu
    constructor
    · apply Nat.lt_of_mul_lt_mul_left (a:=3^141)
      refine Nat.lt_of_add_lt_add_right (show _ + 3^141*4 < _ + 3^141*4 from ?_)
      rw [e]
      clear e
      omega
    · apply Nat.lt_of_mul_lt_mul_left (a:=3^141)
      refine Nat.lt_of_add_lt_add_right (show _ + 3^141*4 < _ + 3^141*4 from ?_)
      rw [e]
      clear e
      omega
  clear eq my
  exact ⟨yy.1,by omega⟩
end Review238
