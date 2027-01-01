import ShadowBurdaDyadicSignedOddRunUniformV2
namespace ShadowBurdaDyadicSignedCut19
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicSignedOddRunV3 ShadowBurdaDyadicSignedOddRunUniformV2
set_option maxHeartbeats 600000
theorem fold (a : Nat) (H : a%4=3) :
    orbit (a-1) 2=orbit (3*a-1) 2 := by
  have P : (a-1)%2≠1 := by omega
  have Q : ((a-1)/2)%2=1 := by omega
  have U : (3*a-1)%2≠1 := by omega
  have V : ((3*a-1)/2)%2≠1 := by omega
  simp only [orbit,shortcut,if_neg P,if_pos Q,if_neg U,if_neg V]
  omega
theorem foldConv (a : Nat) (H : a%4=3) : Converges (a-1) ↔ Converges (3*a-1) := by
  have L := converges_shift (a-1) 2
  rw [fold a H] at L
  exact L.symm.trans (converges_shift (3*a-1) 2)
theorem anchor19 (n : Nat) (N : n=6 ∨ n=7) :
    minusOrbit (3^n+1) 19=1 ∧ evens (3^n+1) 19=n+7 := by
  rcases N with rfl|rfl <;> decide +kernel
theorem oddBook (x k s : Nat) (E : x+1=2^k*s) :
    orbit x k+1=3^k*s := by
  have H := signedBook 1 x k s E
  obtain ⟨A,B⟩ := allOddOne k
  rw [A,B,Nat.sub_zero] at H
  exact H
theorem cut (n k d : Nat) (N : n=6 ∨ n=7) (D : 0<d) :
    orbit (c (19+k) d) (19+k)+1=3^(19+k)*d ∧
    orbit (x n (19+k) d) (19+k)+1=3^(12+k)*d := by
  have P : 0<2^(19+k)*d := Nat.mul_pos (Nat.pow_pos (by decide)) D
  have B : c (19+k) d+1=2^(19+k)*d := by unfold c; omega
  have C : 0<c (19+k) d := by
    have H : 2≤2^(19+k) := by
      have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤19+k by omega)
      simpa using this
    have J := Nat.mul_le_mul_right d H
    unfold c
    omega
  have Z : 0<3^n*c (19+k) d := Nat.mul_pos (Nat.pow_pos (by decide)) C
  have E : x n (19+k) d+(3^n+1)=2^19*(3^n*(2^k*d)) := by
    unfold x
    calc
      _=3^n*(c (19+k) d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _=_ := by rw [B,Nat.pow_add]; ac_rfl
  have H := signedBook (3^n+1) (x n (19+k) d) 19 (3^n*(2^k*d)) E
  obtain ⟨A,F⟩ := anchor19 n N
  rw [A,F,←Nat.mul_assoc,←Nat.pow_add] at H
  have J : 19-(n+7)+n=12 := by rcases N with rfl|rfl <;> decide
  rw [J] at H
  have H' : orbit (x n (19+k) d) 19+1=2^k*(3^12*d) := by rw [H]; ac_rfl
  have L := oddBook (orbit (x n (19+k) d) 19) k (3^12*d) H'
  rw [←orbit_add,←Nat.mul_assoc,←Nat.pow_add, Nat.add_comm k 12] at L
  exact ⟨oddBook _ _ _ B,L⟩
end ShadowBurdaDyadicSignedCut19
