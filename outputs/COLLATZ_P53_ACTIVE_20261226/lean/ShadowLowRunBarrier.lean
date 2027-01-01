import Lean
namespace ShadowLowRunBarrier

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

-- The frozen decreasing-denominator grammar. We even enlarge the base set
-- from {5,7,10} to every natural number <=10.
inductive Path : Nat → Nat → Nat → Prop where
  | stop {c W : Nat} (b : c≤10) : Path c W 0
  | step {c W s b p : Nat} (h : s<W) (eq : c+2^s=3*b)
      (tail : Path b s p) : Path c W (p+1)

theorem bound {c W p : Nat} (P : Path c W p) :
    p≤W ∧ c≤3^p*10 := by
  induction P with
  | stop h => simp [h]
  | @step c W s b p hs eq tail ih =>
    refine ⟨by omega,?_⟩
    calc
      c ≤ c+2^s := Nat.le_add_right _ _
      _ = 3*b := eq
      _ ≤ 3*(3^p*10) := Nat.mul_le_mul_left 3 ih.2
      _ = 3^(p+1)*10 := by rw [Nat.pow_succ];ac_rfl

theorem first {c W p : Nat} (P : Path c W p) :
    c≤10 ∨ ∃ s b j, s<W ∧ c+2^s=3*b ∧ Path b s j := by
  cases P with
  | stop h => exact Or.inl h
  | step hs eq tail => exact Or.inr ⟨_,_,_,hs,eq,tail⟩

theorem powTwoMod (r : Nat) : 2^r%3=1∨2^r%3=2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

def C (r : Nat) := 89*3^r+2^(r+1)

theorem noOnes (r p : Nat) : ¬Path (C r) (r+1) p := by
  intro P
  obtain ⟨h,b⟩ := bound P
  have H := Nat.mul_le_mul_right 10 (Nat.pow_le_pow_right (by decide : 0<3) h)
  have E : 3^(r+1)*10=30*3^r := by rw [Nat.pow_succ]; omega
  rw [E] at H
  have V : 89*3^r≤C r := Nat.le_add_right _ _
  have pos : 0<(3:Nat)^r := Nat.pow_pos (by decide)
  omega

theorem noExitTwo (r p : Nat) : ¬Path (C (r+1)) (r+3) p := by
  intro P
  have V : 89*3^(r+1)≤C (r+1) := Nat.le_add_right _ _
  have pos : 0<(3:Nat)^(r+1) := Nat.pow_pos (by decide)
  rcases first P with small|⟨s,b,j,hs,eq,tail⟩
  · omega
  · have ex : s≠r+2 := by
      intro h
      subst s
      have H : (89*3^(r+1))%3=0 := by
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod]
        simp
      have Q : (89*3^(r+1)+2^(r+2)+2^(r+2))%3=0 := by
        change (C (r+1)+2^(r+2))%3=0
        rw [eq,Nat.mul_mod]
        simp
      rw [Nat.add_mod (89*3^(r+1)+2^(r+2)),Nat.add_mod (89*3^(r+1)),H] at Q
      have K := powTwoMod (r+2)
      rcases K with k|k <;> rw [k] at Q <;> omega
    obtain ⟨len,price⟩ := bound tail
    have hlen : j≤r+1 := by omega
    have H := Nat.mul_le_mul_right 10 (Nat.pow_le_pow_right (by decide : 0<3) hlen)
    have B : b≤3^(r+1)*10 := Nat.le_trans price H
    have E := Nat.mul_le_mul_left 3 B
    have Q : C (r+1)≤3*b := by rw [←eq];exact Nat.le_add_right _ _
    omega
end ShadowLowRunBarrier
