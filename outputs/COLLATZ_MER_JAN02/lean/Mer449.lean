import Mer447
import TerrasClock

namespace Mer449
open Mer447 TerrasClock

def bit (z t : Nat) := decide (orbit z t % 2 = 1)
def trace (z n : Nat) : Word := (List.range n).map (bit z)

structure Book where
  t : Nat
  q : Nat
  A : Nat
  last : Bool

def push (p : Book) (d : Bool) : Book :=
  ⟨p.t+1, p.q + if d then 1 else 0, if d then 3*p.A+2^p.t else p.A, d⟩

def readWord (w : Word) := w.foldl push ⟨0,0,0,false⟩

theorem lengthTrace (z n : Nat) : (trace z n).length = n := by simp [trace]

theorem snoc (z n : Nat) :
    readWord (trace z (n+1)) = push (readWord (trace z n)) (bit z n) := by
  simp [readWord,trace,List.range_succ,List.foldl_append]

theorem tracks (z n : Nat) :
    (readWord (trace z n)).t=n ∧ (readWord (trace z n)).q=oddCount z n ∧
    (readWord (trace z n)).A=additive z n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [snoc,push,ih.1,ih.2.1,ih.2.2,oddCount,additive,bit,decide_eq_true_eq,
      and_self]

theorem lastBit (z t : Nat) : (readWord (trace z (t+1))).last=bit z t := by
  rw [snoc]
  rfl

theorem physical (z n : Nat) :
    2^n*orbit z n = 3^(readWord (trace z n)).q*z+(readWord (trace z n)).A := by
  rw [(tracks z n).2.1,(tracks z n).2.2,exact_book]

theorem residue (z n : Nat) (many : 8≤(readWord (trace z n)).q) :
    2^n*orbit z n % 6561 = (readWord (trace z n)).A % 6561 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le many
  rw [physical,hd,Nat.pow_add,show 3^8=6561 by decide,Nat.mul_assoc,
    Nat.add_comm,Nat.add_mul_mod_self_left]

abbrev Table := Nat → Bool → Nat
def Bounded (f : Table) := ∀ r<6561, ∀ d, f r d ≤ 3072

def cost (f : Table) (w : Word) :=
  let p := readWord w
  if p.q<8 then 3072 else f (p.A%6561) p.last

theorem cap {f : Table} (hf : Bounded f) (w : Word) : cost f w ≤ 3072 := by
  unfold cost
  dsimp only
  split
  · exact Nat.le_refl _
  · exact hf _ (Nat.mod_lt _ (by decide)) _

theorem exactCost (f : Table) (z t : Nat) (many : 8≤(readWord (trace z (t+1))).q) :
    cost f (trace z (t+1)) = f (2^(t+1)*orbit z (t+1)%6561) (bit z t) := by
  simp only [cost,if_neg (Nat.not_lt_of_ge many),residue z (t+1) many,lastBit]

theorem dominates {f : Table} (hf : Bounded f) (z t : Nat) :
    f (2^(t+1)*orbit z (t+1)%6561) (bit z t) ≤ cost f (trace z (t+1)) := by
  unfold cost
  dsimp only
  split
  · exact hf _ (Nat.mod_lt _ (by decide)) _
  next h =>
    rw [residue z (t+1) (by omega),lastBit]
    exact Nat.le_refl _

theorem dominates48 {f : Table} (hf : Bounded f) (z : Nat) :
    f (2^48*orbit z 48%6561) (bit z 47) ≤ cost f (trace z 48) :=
  dominates hf z 47

end Mer449
