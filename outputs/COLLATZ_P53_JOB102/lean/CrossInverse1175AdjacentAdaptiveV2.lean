import CrossInverse1175AdjacentParent
namespace CrossInverse1175AdjacentAdaptiveV2
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def P (s : Nat) := Converges s → Converges (s-1)
theorem returnTwo (n : Nat) (H : P (3*n+2)) : P (4*n+2) := by
  have A := shift_meet ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) n
  have B := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) n
  dsimp [Prog.at] at A B
  unfold P at H ⊢
  intro h
  have H' := H (by simpa only [Nat.add_comm] using A (by simpa only [Nat.add_comm] using h))
  have L := B (by rwa [show 1+3*n=3*n+2-1 by omega])
  rwa [show 4*n+2-1=1+4*n by omega]
theorem lift (h b : Nat) (H : P (2+3^h*b)) : P (2+4^h*b) := by
  induction h generalizing b with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using H
  | succ h ih =>
      rw [Nat.pow_succ,Nat.mul_assoc] at H
      have L := ih (3*b) H
      have E : 4^h*(3*b)=3*(4^h*b) := by ac_rfl
      rw [E,Nat.add_comm 2] at L
      have R := returnTwo (4^h*b) L
      rw [Nat.pow_succ,show 4^h*4*b=4*(4^h*b) by ac_rfl,Nat.add_comm]
      exact R
theorem oddExit (n : Nat) (H : Converges (3*n+2) → Converges n) : P (2*n+1) := by
  have A := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) n
  have B := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) n
  dsimp [Prog.at] at A B
  simp only [Nat.zero_add,Nat.one_mul] at B
  unfold P
  intro h
  have h' := H (by simpa only [Nat.add_comm] using A (by simpa only [Nat.add_comm] using h))
  simpa only [show 2*n+1-1=2*n by omega] using B h'
theorem fourExit (n : Nat) (N : 0<n) (H : Converges n → Converges (9*n-1)) : P (4*n) := by
  have A := shift_meet ⟨4,4⟩ 2 ⟨1,1⟩ 0 (by decide +kernel) (n-1)
  have B := shift_meet ⟨8,9⟩ 0 ⟨3,4⟩ 2 (by decide +kernel) (n-1)
  dsimp [Prog.at] at A B
  rw [show 4+4*(n-1)=4*n by omega,show 1+1*(n-1)=n by omega] at A
  rw [show 8+9*(n-1)=9*n-1 by omega,show 3+4*(n-1)=4*n-1 by omega] at B
  exact fun h => B (H (A h))
theorem payOdd (v h b n : Nat)
    (E : CrossInverse1175AdjacentParent.s.at v=2+4^h*b)
    (F : 2+3^h*b=2*n+1)
    (H : Converges (3*n+2) → Converges n) :
    Transfer (Shadow1175Cut19BarrierV2.root.at v) := by
  apply CrossInverse1175AdjacentParent.adjacent v
  rw [show CrossInverse1175AdjacentParent.t.at v=CrossInverse1175AdjacentParent.s.at v-1 by have G := CrossInverse1175AdjacentParent.gap v; omega]
  change P (CrossInverse1175AdjacentParent.s.at v)
  rw [E]
  apply lift h b
  rw [F]
  exact oddExit n H
theorem payFour (v h b n : Nat)
    (E : CrossInverse1175AdjacentParent.s.at v=2+4^h*b)
    (F : 2+3^h*b=4*n) (N : 0<n)
    (H : Converges n → Converges (9*n-1)) :
    Transfer (Shadow1175Cut19BarrierV2.root.at v) := by
  apply CrossInverse1175AdjacentParent.adjacent v
  rw [show CrossInverse1175AdjacentParent.t.at v=CrossInverse1175AdjacentParent.s.at v-1 by have G := CrossInverse1175AdjacentParent.gap v; omega]
  change P (CrossInverse1175AdjacentParent.s.at v)
  rw [E]
  apply lift h b
  rw [F]
  exact fourExit n N H
end CrossInverse1175AdjacentAdaptiveV2
