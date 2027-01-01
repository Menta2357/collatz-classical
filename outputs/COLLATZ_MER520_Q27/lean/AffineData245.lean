import Arithmetic238
namespace Affine238
set_option maxHeartbeats 1500000

def i (k : Nat) := 207351783704038394990980244662258702899656926572934906261154218153505410 + 3^150*k
def w (k : Nat) := 1280211565558309481935033278043 + (2^85*3^10)*k
def p (k : Nat) := 2^141*w k-1
def b (k : Nat) := 793046442325773395861318651326873149249196828896118764975385014473355719 + (2^227*3^8)*k
def y (k : Nat) := 4*b k-1
def d (k : Nat) := 966982401860415663296837252037034780367866884799413217467319023896791 + 2^230*k
def u (k : Nat) := 247547494876266409803990336521480903774173922508649783671633670117578495 + 2^238*k

theorem crt (k : Nat) :
    (3^140*w k)%2^85=((17*2^82+1)/3)%2^85 ∧ (2^145*w k)%3^10=17 ∧
    w k%3^10=43168 := by
  unfold w
  constructor
  · rw [Nat.mul_add,←Nat.mul_assoc (3^140), Nat.mul_left_comm (3^140) (2^85),
        Nat.mul_assoc (2^85), Nat.add_mul_mod_self_left]
  constructor
  · rw [Nat.mul_add,←Nat.mul_assoc (2^145),←Nat.mul_assoc (2^145),
        Nat.mul_comm _ (3^10),Nat.mul_assoc (3^10),Nat.add_mul_mod_self_left]
  · rw [Nat.mul_comm (2^85) (3^10),Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem entry (k : Nat) : 2^82*(24*i k+17)+1=3^141*w k := by
  unfold i w
  omega

theorem first (k : Nat) : p k+1=2^141*w k := by
  unfold p w
  omega

theorem second (k : Nat) : 2^1*p k+1=3^2*b k := by
  unfold p w b
  omega

theorem third (k : Nat) : y k+1=2^2*b k := by
  unfold y b
  omega

theorem fourth (k : Nat) : 2^1*y k+1=3^8*d k := by
  unfold y b d
  omega

theorem fifth (k : Nat) : u k+1=2^8*d k := by
  unfold u d
  omega

theorem formula (k : Nat) :
    3^10*(u k+1)+256*17=256*(2^145*w k) ∧
    u k+1=256*((2^145*w k-17)/3^10) ∧
    u (k+1)=u k+2^238 := by
  have div : 2^145*w k-17=3^10*d k := by unfold w d; omega
  refine ⟨?_,?_,?_⟩
  · unfold w u; omega
  · rw [div,Nat.mul_div_cancel_left _ (by decide : 0<3^10)]
    exact fifth k
  · unfold u; omega

theorem price (k : Nat) : 16*i k<9*(y k+1) ∧ 9*(u k+1)<16*i k :=
  Review238.price (by unfold i; omega) (entry k) (first k) (second k)
    (third k) (fourth k) (fifth k)

theorem phase1137 (k : Nat) : i k%2048=1137 ↔ k%2048=1351 := by
  have inv : (1326+553*i k)%2048=k%2048 := by
    rw [show 1326+553*i k=k+2048*((1326+553*i 0)/2048+(553*3^150-1)/2048*k) by
           unfold i; omega, Nat.add_mul_mod_self_left]
  constructor
  · intro h
    rw [←inv,Nat.add_mod,Nat.mul_mod, h]
  · intro h
    unfold i
    rw [Nat.add_mod,Nat.mul_mod,h]

end Affine238
