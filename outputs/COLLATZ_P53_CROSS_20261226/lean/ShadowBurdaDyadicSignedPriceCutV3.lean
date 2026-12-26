import ShadowBurdaDyadicHalfCenter
namespace ShadowBurdaDyadicSignedPriceCutV3
open TerrasClock ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaDyadicSignedCut19
set_option maxHeartbeats 1000000
theorem target (n k d : Nat) (N : n=6 ∨ n=7) (D : d%2=1) :
    2*orbit (x n (19+k) d) (20+k)+1=3^(12+k)*d := by
  have O : 3^(12+k)%2=1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [show 12+(k+1)=12+k+1 by omega,Nat.pow_succ,Nat.mul_mod,ih]
  have E := (cut n k d N (by omega)).2
  have P : (3^(12+k)*d)%2=1 := by rw [Nat.mul_mod,O,D]
  have Q : orbit (x n (19+k) d) (19+k)%2≠1 := by omega
  rw [show 20+k=(19+k)+1 by omega,orbit_add]
  simp only [orbit,shortcut,if_neg Q]
  omega
private theorem lower6 : ∀ k : Fin 18, 3^(12+(k:Nat))+1460≤1458*2^(19+(k:Nat)) := by decide +kernel
private theorem lower7 : ∀ k : Fin 21, 3^(12+(k:Nat))+4376≤4374*2^(19+(k:Nat)) := by decide +kernel
private theorem upper6 (k : Nat) : 1458*2^(37+k)<3^(30+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 37+(k+1)=37+k+1 by omega,show 30+(k+1)=30+k+1 by omega,Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
    omega
private theorem upper7 (k : Nat) : 4374*2^(40+k)<3^(33+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 40+(k+1)=40+k+1 by omega,show 33+(k+1)=33+k+1 by omega,Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
    omega
theorem cut6 (k d : Nat) (D : d%2=1) :
    orbit (x 6 (19+k) d) (20+k)<x 6 (19+k) d ↔ k<18 := by
  have E := target 6 k d (Or.inl rfl) D
  have P : 0<2^(19+k) := Nat.pow_pos (by decide)
  have C : c (19+k) d+1=2^(19+k)*d := by
    have := Nat.mul_pos P (show 0<d by omega)
    unfold c; omega
  have X : x 6 (19+k) d+730=729*(2^(19+k)*d) := by
    have H := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤19+k by omega)
    have J := Nat.mul_le_mul_right d H
    change 2*d≤2^(19+k)*d at J
    have cp : 0<c (19+k) d := by omega
    unfold x
    change 729*c (19+k) d-1+730=729*(2^(19+k)*d)
    omega
  constructor
  · intro H
    by_cases K : k<18
    · exact K
    · exfalso
      obtain ⟨l,rfl⟩ : ∃ l,k=18+l := ⟨k-18,by omega⟩
      have J := Nat.mul_le_mul_right d (Nat.le_of_lt (upper6 l))
      simp only [show 19+(18+l)=37+l by omega,show 12+(18+l)=30+l by omega] at E X H
      rw [Nat.mul_assoc] at J
      omega
  · intro K
    have J := Nat.mul_le_mul_right d (lower6 ⟨k,K⟩)
    change (3^(12+k)+1460)*d≤1458*2^(19+k)*d at J
    rw [Nat.add_mul,Nat.mul_assoc] at J
    omega
theorem cut7 (k d : Nat) (D : d%2=1) :
    orbit (x 7 (19+k) d) (20+k)<x 7 (19+k) d ↔ k<21 := by
  have E := target 7 k d (Or.inr rfl) D
  have P : 0<2^(19+k) := Nat.pow_pos (by decide)
  have C : c (19+k) d+1=2^(19+k)*d := by
    have := Nat.mul_pos P (show 0<d by omega)
    unfold c; omega
  have X : x 7 (19+k) d+2188=2187*(2^(19+k)*d) := by
    have H := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤19+k by omega)
    have J := Nat.mul_le_mul_right d H
    change 2*d≤2^(19+k)*d at J
    have cp : 0<c (19+k) d := by omega
    unfold x
    change 2187*c (19+k) d-1+2188=2187*(2^(19+k)*d)
    omega
  constructor
  · intro H
    by_cases K : k<21
    · exact K
    · exfalso
      obtain ⟨l,rfl⟩ : ∃ l,k=21+l := ⟨k-21,by omega⟩
      have J := Nat.mul_le_mul_right d (Nat.le_of_lt (upper7 l))
      simp only [show 19+(21+l)=40+l by omega,show 12+(21+l)=33+l by omega] at E X H
      rw [Nat.mul_assoc] at J
      omega
  · intro K
    have J := Nat.mul_le_mul_right d (lower7 ⟨k,K⟩)
    change (3^(12+k)+4376)*d≤4374*2^(19+k)*d at J
    rw [Nat.add_mul,Nat.mul_assoc] at J
    omega
end ShadowBurdaDyadicSignedPriceCutV3
