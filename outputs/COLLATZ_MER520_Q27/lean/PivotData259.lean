import AffineData245

namespace Pivot259
set_option exponentiation.threshold 512
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def w (n : Nat) := 328096648061330156348524522198646923388443093039523971 + (9*2^175)*n
def j (n : Nat) :=
  4532502413029540653642301355938542095376555191104810091763165910146670265850315054823121824753045355102799530411658038966020893147461524593 + 2^461*n
def i (n : Nat) :=
  44618898530081210169703041186534801835426941129441598292429159443519423725807099430851273464017947673848042662147449859460413920358584222833 + (2048*3^286)*n
def bound (n : Nat) := 171*(w n+1)

theorem index (n : Nat) :
    9*j n+7=2^286*w n ∧ 2^164*(27*i n+20)+1=3^287*w n := by
  unfold i j w
  constructor <;> omega

theorem formula (n : Nat) :
    j n=(2^286*w n-7)/9 ∧ i n=(3^287*w n-1-20*2^164)/(27*2^164) := by
  obtain ⟨a,b⟩ := index n
  constructor
  · rw [←a,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<9)]
  · rw [←b,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_comm 20 (2^164),
        Nat.add_sub_cancel,←Nat.mul_assoc,Nat.mul_comm (2^164) 27,
        Nat.mul_div_cancel_left _ (by decide : 0<27*2^164)]

theorem budget (n : Nat) :
    0<w n ∧ 0<bound n ∧ bound n < j n ∧ j n < i n ∧ 4096*j n < 729*i n := by
  unfold bound w j i
  omega

theorem phase (n : Nat) :
    j n%2048=1137 ∧ i n%2048=1137 ∧ i n%27=15 ∧ (j n+4*n)%27=3 := by
  unfold j i
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 2^461=2048*2^450 by decide +kernel, Nat.mul_assoc 2048, Nat.add_mul_mod_self_left]
  · rw [Nat.mul_assoc 2048,Nat.add_mul_mod_self_left]
  · rw [show 2048*3^286=27*(2048*3^283) by decide +kernel,
        Nat.mul_assoc 27,Nat.add_mul_mod_self_left]
  · rw [Nat.add_assoc,←Nat.add_mul,show 2^461+4=27*((2^461+4)/27) by decide +kernel,
        Nat.mul_assoc 27,Nat.add_mul_mod_self_left]

theorem residue (n : Nat) : j n%27=15 ↔ n%27=24 := by
  have inv : (21+20*j n)%27=n%27 := by
    rw [show 21+20*j n=n+27*((21+20*j 0)/27+(20*2^461-1)/27*n) by
           unfold j; omega, Nat.add_mul_mod_self_left]
  constructor
  · intro h
    rw [←inv,Nat.add_mod,Nat.mul_mod,h]
  · intro h
    unfold j
    rw [Nat.add_mod,Nat.mul_mod,h]

theorem synchronized (t : Nat) :
    i (24+27*t)%55296=50289 ∧ j (24+27*t)%55296=50289 := by
  unfold i j
  constructor
  · rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc (2048*3^286),
      show 2048*3^286*27=55296*3^286 by decide +kernel,
      Nat.mul_assoc 55296,Nat.add_mul_mod_self_left]
  · rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc (2^461),
      show 2^461*27=55296*2^450 by decide +kernel,
      Nat.mul_assoc 55296,Nat.add_mul_mod_self_left]

theorem xEquation (n : Nat) :
    (3*j n+2)%2=1 ∧ 3*(3*j n+2)+1=2*(2^285*w n) := by
  unfold j w
  constructor <;> omega

theorem yEquation (n : Nat) :
    2^164*(27*i n+20)+1=3^286*(3*w n) ∧ 27*j n+20+1=2^286*(3*w n) := by
  obtain ⟨a,b⟩ := index n
  constructor
  · rw [b,←Nat.mul_assoc,show 3^286*3=3^287 by decide +kernel]
  · rw [Nat.mul_left_comm (2^286) 3,←a]
    clear a b
    omega

end Pivot259
