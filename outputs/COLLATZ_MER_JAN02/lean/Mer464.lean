import Mer463
import Mer439

namespace Mer464
open TerrasClock Mer422

def heavy (u w : Nat) := decide (5*u ≤ oddCount w (8*u))
def E (u H : Nat) := (List.range H).filter (heavy u)

theorem member (u H w : Nat) : w ∈ E u H ↔ w<H ∧ 5*u≤oddCount w (8*u) := by
  simp [E,heavy]

theorem charge (u w : Nat) (h : heavy u w=true) :
    84375^u ≤ Mer439.weight (8*u) (oddCount w (8*u)) := by
  have cap : oddCount w (8*u)≤8*u := by
    generalize 8*u=n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [oddCount]; split <;> omega
  have low : 5*u≤oddCount w (8*u) := of_decide_eq_true h
  have bound := Mer439.weightBound (h:=1) cap (by omega)
  simp only [Nat.pow_one] at bound
  omega

def P (u a i : Nat) := heavy u (a+i)

theorem block (u a : Nat) :
    84375^u*count (2^(8*u)) (P u a) ≤ 65536^u*2^(8*u) := by
  have eq : 65536^u*2^(8*u)=8^(8*u) := by
    rw [Nat.pow_mul 2,Nat.pow_mul 8,← Nat.mul_pow]
  rw [eq,← Mer439.period (8*u) a 1 (by decide),asTotal]
  unfold tally
  simp only [Nat.one_mul]
  generalize 2^(8*u)=N
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [Mer422.succ,Mer422.succ,Nat.mul_add]
    apply Nat.add_le_add ih
    split
    next h => rw [Nat.mul_one]; exact charge u (a+N) h
    next => simp

theorem cover (u H m : Nat) (wide : H≤2^(8*u)*m) :
    (E u H).length*84375^u ≤ (2^(8*u)*m)*65536^u := by
  have all := Mer463.blocks (P u) (84375^u) (65536^u) (2^(8*u))
    (by intro a i j; simp [P,Nat.add_assoc]) (block u) m
  have eq : P u 0 = heavy u := by funext i; simp [P]
  rw [eq] at all
  have mono : count H (heavy u) ≤ count (2^(8*u)*m) (heavy u) := by
    conv => rhs; rw [← Nat.add_sub_of_le wide,Mer424.addCount]
    exact Nat.le_add_right _ _
  rw [Nat.mul_comm,Nat.mul_comm _ (65536^u)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ mono) all

theorem lengthBound (u H : Nat) :
    (E u H).length*84375^u ≤ (H+2^(8*u))*65536^u := by
  let L := 2^(8*u)
  have rem := Nat.mod_add_div H L
  have small := Nat.mod_lt H (show 0<L from Nat.pow_pos (by decide))
  have wide : H≤L*(H/L+1) := by rw [Nat.mul_succ]; omega
  have size : L*(H/L+1)≤H+L := by rw [Nat.mul_succ]; omega
  exact Nat.le_trans (cover u H _ wide) (Nat.mul_le_mul_right _ size)

theorem twice (u H : Nat) (large : 2^(8*u)≤H) :
    (E u H).length*84375^u ≤ 2*H*65536^u :=
  Nat.le_trans (lengthBound u H) (Nat.mul_le_mul_right _ (by omega))

theorem transport (u H b k a D : Nat) (hb : 6698≤b) (hk : 48*b+47≤k) (od : D%2=1) :
    let n := 48*b+47
    84375^u*(276520501248^b*count (2^k) (Mer462.land n a D (E u H))) ≤
      84375^u*(48*276520161280^b*2^k) +
      276520501248^b*((H+2^(8*u))*65536^u*Mer462.limit n) := by
  intro n
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Mer463.bound b k a D hb hk od (E u H)))
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  rw [Nat.mul_left_comm (84375^u),← Nat.mul_assoc (84375^u), Nat.mul_comm (84375^u)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lengthBound u H))

end Mer464
