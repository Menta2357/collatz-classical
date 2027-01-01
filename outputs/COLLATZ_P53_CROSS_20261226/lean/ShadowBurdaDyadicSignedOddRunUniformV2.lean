import ShadowBurdaDyadicSignedOddRunV3
namespace ShadowBurdaDyadicSignedOddRunUniformV2
open TerrasClock ShadowBurdaDyadicSignedOddRunV3
set_option maxHeartbeats 600000
def c (k d : Nat) := 2^k*d-1
def x (n k d : Nat) := 3^n*c k d-1
theorem pairBook (n k d : Nat) (dk : 2≤d) :
    orbit (c k d) k+1=3^k*d ∧
    orbit (x n k d) k+minusOrbit (3^n+1) k=3^(k-evens (3^n+1) k+n)*d := by
  have D : 2≤2^k*d := by
    have H := Nat.mul_le_mul_right d (Nat.pow_pos (by decide : 0<2) : 1≤2^k)
    have H' : d≤2^k*d := by simpa only [Nat.one_mul] using H
    exact Nat.le_trans dk H'
  have cp : 0<c k d := by unfold c; omega
  have C : c k d+1=2^k*d := by unfold c; omega
  have Xp : 0<3^n*c k d := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  have X : x n k d+(3^n+1)=2^k*(3^n*d) := by
    unfold x
    calc
      _=3^n*(c k d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _=_ := by rw [C]; ac_rfl
  have L := signedBook 1 (c k d) k d C
  have Q := allOddOne k
  rw [Q.1,Q.2,Nat.sub_zero] at L
  have R := signedBook (3^n+1) (x n k d) k (3^n*d) X
  rw [←Nat.mul_assoc,←Nat.pow_add] at R
  exact ⟨L,R⟩
theorem noUniformMeet (n k : Nat) (_np : 0<n) :
    ¬(orbit (c k 2) k=orbit (x n k 2) k ∧ orbit (c k 3) k=orbit (x n k 3) k) := by
  intro ⟨A,B⟩
  obtain ⟨L,R⟩ := pairBook n k 2 (by decide)
  obtain ⟨U,V⟩ := pairBook n k 3 (by decide)
  rw [←A] at R
  rw [←B] at V
  have M : 3^k=3^(k-evens (3^n+1) k+n) := by omega
  have H : k=k-evens (3^n+1) k+n := by
    rcases Nat.lt_trichotomy k (k-evens (3^n+1) k+n) with lt|eq|gt
    · have J := Nat.pow_lt_pow_right (by decide : 1<(3:Nat)) lt
      omega
    · exact eq
    · have J := Nat.pow_lt_pow_right (by decide : 1<(3:Nat)) gt
      omega
  have E : evens (3^n+1) k=n := by have := evens_le (3^n+1) k; omega
  have Q : minusOrbit (3^n+1) k=1 := by rw [←M] at R; omega
  exact noAlignedUnit n k E Q
end ShadowBurdaDyadicSignedOddRunUniformV2
