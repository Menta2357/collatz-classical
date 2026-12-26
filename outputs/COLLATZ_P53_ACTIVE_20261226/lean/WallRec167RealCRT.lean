import WallRec167CRT
namespace WallRec167RealCRT
set_option maxHeartbeats 1500000
def stride (n : Nat) := 8192*128^n
theorem Dshift (n e : Nat) : WallRec167CRT.D n e=WallRec167CRT.D n 0+17*8192*9*e := by
  unfold WallRec167CRT.D
  generalize WallRec167CRT.D0 n = a
  generalize (4*(9+(7*5^n)%9-a%9)) = b
  omega
theorem centerShift (n e p0 p : Nat)
    (H0 : 17*p0=1+128^n*WallRec167CRT.D n 0)
    (H : 17*p=1+128^n*WallRec167CRT.D n e) :
    p=p0+9*(stride n*e) := by
  rw [Dshift,Nat.mul_add,show 128^n*(17*8192*9*e)=17*(9*(stride n*e)) by unfold stride;ac_rfl] at H
  omega
private theorem inv128 (n : Nat) : (128^n*1589^n)%2187=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
      show 128^n*128*(1589^n*1589)=(128^n*1589^n)*(128*1589) by ac_rfl,
      Nat.mul_mod,ih]
theorem invStride (n : Nat) : (stride n*(59*1589^n))%2187=1 := by
  unfold stride
  rw [show 8192*128^n*(59*1589^n)=(8192*59)*(128^n*1589^n) by ac_rfl,Nat.mul_mod,inv128]
def offset (n v0 : Nat) := ((851+2187-v0%2187)*(59*1589^n))%2187
def chosen (n v0 extra : Nat) := offset n v0+2187*extra
theorem offsetExact (n v0 : Nat) :
    (stride n*offset n v0)%2187=(851+2187-v0%2187)%2187 := by
  unfold offset
  rw [Nat.mul_mod_mod,show stride n*((851+2187-v0%2187)*(59*1589^n))=
    (851+2187-v0%2187)*(stride n*(59*1589^n)) by ac_rfl,Nat.mul_mod,invStride]
  simp
theorem selector (n v0 extra : Nat) : (v0+stride n*chosen n v0 extra)%2187=851 := by
  unfold chosen
  rw [Nat.mul_add,←Nat.add_assoc,show stride n*(2187*extra)=2187*(stride n*extra) by ac_rfl,Nat.add_mul_mod_self_left,
    Nat.add_mod,offsetExact]
  omega
theorem realParam (n v0 extra : Nat) :
    ∃ r, extra≤r ∧ v0+stride n*chosen n v0 extra=851+2187*r := by
  let v := v0+stride n*chosen n v0 extra
  have H : v%2187=851 := selector n v0 extra
  have s : 0<stride n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have L : 2187*extra≤chosen n v0 extra := by unfold chosen;omega
  have J := Nat.le_trans L (Nat.le_mul_of_pos_left (chosen n v0 extra) s)
  have K : 2187*extra≤v := by unfold v;omega
  refine ⟨v/2187,by omega,?_⟩
  change v=851+2187*(v/2187)
  omega
end WallRec167RealCRT
