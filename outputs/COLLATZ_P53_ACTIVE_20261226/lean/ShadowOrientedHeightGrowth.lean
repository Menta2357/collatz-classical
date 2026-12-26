import ShadowOrientedHeightInfiniteUnique
namespace ShadowOrientedHeightGrowth
open ShadowOrientedHeightPeriod ShadowOrientedHeightVariableEdge CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem tenGrow (n s : Nat) : 10*2^(n+22)≤3^(n+16+s) := by
  have H : 2^n≤3^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.pow_succ,Nat.pow_succ]; omega
  have M : 10*(2:Nat)^22≤3^16 := by decide
  have G := Nat.mul_le_mul H M
  have F : 1≤3^s := Nat.pow_pos (by decide)
  calc
    _ = 2^n*(10*2^22) := by rw [Nat.pow_add 2 n 22,← Nat.mul_assoc,Nat.mul_comm 10 (2^n),Nat.mul_assoc]
    _ ≤ 3^n*3^16 := G
    _ ≤ (3^n*3^16)*3^s := by
      have L := Nat.mul_le_mul_left (3^n*3^16) F
      simpa only [Nat.mul_one] using L
    _ = _ := by rw [Nat.pow_add 3 (n+16) s,Nat.pow_add 3 n 16]

theorem scale (n c : Nat) : 2^(n+22)*c=4*(2^(n+20)*c) := by
  have E : 2^(n+22)=2^(n+20)*4 := Nat.pow_add 2 (n+20) 2
  rw [E,Nat.mul_comm (2^(n+20)) 4,Nat.mul_assoc]

/-- Every high directed edge increases the physical index by a factor
    of at least ten, even if its height changes. It is not a paid
    NewDown and is not descent of either physical arm. -/
theorem growIndex {n m s c d : Nat} (C : Core n c) (dodd : d%2=1)
    (H : Holds (edge n m s) c d) :
    10*idx n c+7≤idx m d := by
  have G := Nat.mul_le_mul_right c (tenGrow n s)
  rw [Nat.mul_assoc,scale] at G
  have A := indexEq C
  have B := indexEq (successorCore dodd H)
  unfold X at A B
  change 2^(m+22)*d=3^(n+16+s)*c+1 at H
  rw [scale] at H
  omega

theorem growArms {n m s c d : Nat} (C : Core n c) (dodd : d%2=1)
    (H : Holds (edge n m s) c d) :
    X (idx n c)<X (idx m d) ∧ Y (idx n c)<Y (idx m d) := by
  have G := growIndex C dodd H
  unfold X Y
  omega
end ShadowOrientedHeightGrowth
