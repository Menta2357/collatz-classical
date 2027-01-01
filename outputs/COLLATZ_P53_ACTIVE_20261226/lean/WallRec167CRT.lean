import Lean
namespace WallRec167CRT
set_option maxHeartbeats 1500000
def D0 (n : Nat) := 89470*77369^n
def D (n extra : Nat) := D0 n+139264*(4*(9+(7*5^n)%9-D0 n%9)+9*(extra+1))
private theorem inv9 (n : Nat) : (9^n*77369^n)%139264=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
      show 9^n*9*(77369^n*77369)=(9^n*77369^n)*(9*77369) by ac_rfl,
      Nat.mul_mod,ih]
theorem terminalMod (n extra : Nat) : (9^n*D n extra)%139264=89470 := by
  unfold D
  rw [Nat.mul_add,show 9^n*(139264*(4*(9+(7*5^n)%9-D0 n%9)+9*(extra+1)))=
      139264*(9^n*(4*(9+(7*5^n)%9-D0 n%9)+9*(extra+1))) by ac_rfl,
      Nat.add_mul_mod_self_left]
  unfold D0
  rw [show 9^n*(89470*77369^n)=89470*(9^n*77369^n) by ac_rfl,Nat.mul_mod,inv9]
theorem startMod (n extra : Nat) : (D n extra)%9=(7*5^n)%9 := by
  unfold D
  generalize D0 n = a
  generalize (7*5^n) = b
  rw [Nat.add_mod,Nat.mul_mod]
  simp only [show 139264%9=7 by decide]
  omega
private theorem inv128 (n : Nat) : (128^n*5^n)%9=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
      show 128^n*128*(5^n*5)=(128^n*5^n)*(128*5) by ac_rfl,
      Nat.mul_mod,ih]
theorem startProduct (n extra : Nat) : (128^n*D n extra)%9=7 := by
  calc
    (128^n*D n extra)%9 = ((128^n)%9*((7*5^n)%9))%9 := by rw [Nat.mul_mod,startMod]
    _ = (128^n*(7*5^n))%9 := (Nat.mul_mod (128^n) (7*5^n) 9).symm
    _ = 7 := by rw [show 128^n*(7*5^n)=7*(128^n*5^n) by ac_rfl,Nat.mul_mod,inv128]
theorem terminalWitness (n extra : Nat) :
    ∃ w,17*(5263+8192*w)=1+9^n*D n extra := by
  let B := 9^n*D n extra
  have H : B%139264=89470 := terminalMod n extra
  have E := Nat.mod_add_div B 139264
  rw [H] at E
  refine ⟨B/139264,?_⟩
  change 17*(5263+8192*(B/139264))=1+B
  calc
    _ = 1+(89470+139264*(B/139264)) := by omega
    _ = 1+B := congrArg (fun x => 1+x) E
theorem Dlower (n extra : Nat) : 139264*(9*(extra+1))≤D n extra := by
  unfold D
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
theorem startWitness (n extra p : Nat) (eq : 17*p=1+128^n*D n extra) :
    ∃ v, p=1+9*v ∧ extra≤v := by
  have modp := startProduct n extra
  generalize h : 128^n*D n extra = z at eq modp
  have P : p%9=1 := by omega
  let v := p/9
  have ep : p=1+9*v := by unfold v;omega
  have dd := Dlower n extra
  have dd' : D n extra≤128^n*D n extra := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  rw [h] at dd'
  have bound := Nat.le_trans dd dd'
  refine ⟨v,ep,?_⟩
  rw [ep] at eq
  clear h modp P ep dd dd'
  omega
end WallRec167CRT
