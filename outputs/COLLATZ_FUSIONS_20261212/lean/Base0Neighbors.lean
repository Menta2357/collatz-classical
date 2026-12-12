import TernaryBridge

namespace Base0Neighbors
open Nexo701 TernaryBridge

private theorem run_add (a b n : Nat) : run (a+b) n = run b (run a n) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change F (run (a+b) n) = F (run b (run a n))
    rw [ih]

private theorem upper_step (t : Nat) : run 2 (12*t+2) = 9*t+2 := by
  have h : F (12*t+2) = 6*t+1 := by unfold F; split <;> omega
  change F (F (12*t+2)) = _
  rw [h]
  unfold F
  split <;> omega

private theorem lower_step (t : Nat) : run 2 (12*t+1) = 9*t+1 := by
  have h : F (12*t+1) = 18*t+2 := by unfold F; split <;> omega
  change F (F (12*t+1)) = _
  rw [h]
  unfold F
  split <;> omega

private theorem upper_terminal (b : Nat) : run 3 (8*b+5) = 3*b+2 := by
  have h₁ : F (8*b+5) = 12*b+8 := by unfold F; split <;> omega
  have h₂ : F (12*b+8) = 6*b+4 := by unfold F; split <;> omega
  change F (F (F (8*b+5))) = _
  rw [h₁, h₂]
  unfold F
  split <;> omega

private theorem lower_terminal (b : Nat) : run 3 (8*b+4) = 3*b+2 := by
  have h₁ : F (8*b+4) = 4*b+2 := by unfold F; split <;> omega
  have h₂ : F (4*b+2) = 2*b+1 := by unfold F; split <;> omega
  change F (F (F (8*b+4))) = _
  rw [h₁, h₂]
  unfold F
  split <;> omega

theorem neighbors_meet (k c : Nat) (phase : (3^k*c)%8=1) :
    run (2*k+3) (3*4^k*c+2) = (3^(k+2)*c+7)/8 ∧
    run (2*k+3) (3*4^k*c+1) = (3^(k+2)*c+7)/8 := by
  induction k generalizing c with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at phase
    have hc : c = 8*(c/8)+1 := by omega
    change run 3 (3*c+2) = (9*c+7)/8 ∧ run 3 (3*c+1) = (9*c+7)/8
    have hu : 3*c+2=8*(3*(c/8))+5 := by omega
    have hl : 3*c+1=8*(3*(c/8))+4 := by omega
    rw [hu, hl, upper_terminal, lower_terminal]
    constructor <;> omega
  | succ k ih =>
    have stepFactor : 3*4^(k+1)*c = 12*(4^k*c) := by
      rw [Nat.pow_succ]
      calc
        3*(4^k*4)*c = (3*4)*(4^k*c) := by ac_rfl
        _ = 12*(4^k*c) := rfl
    have nextFactor : 3*4^k*(3*c) = 9*(4^k*c) := by
      change 3*4^k*(3*c) = (3*3)*(4^k*c)
      ac_rfl
    have phase' : (3^k*(3*c))%8=1 := by
      rw [show 3^k*(3*c)=3^(k+1)*c by rw [Nat.pow_succ, Nat.mul_assoc]]
      exact phase
    have nextBook : 3^(k+2)*(3*c) = 3^(k+1+2)*c := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    obtain ⟨hu, hl⟩ := ih (3*c) phase'
    rw [nextFactor, nextBook] at hu hl
    have clock : 2*(k+1)+3=2+(2*k+3) := by omega
    simp only [clock, stepFactor, run_add 2 (2*k+3), upper_step, lower_step]
    exact ⟨hu, hl⟩

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (stable _)

private theorem r0X (b : Nat) : run 3 (X (4*(1+2*b))) = 17+27*b := by
  have h₀ : run 0 (X (4*(1+2*b))) = 14+24*b := by unfold run X; omega
  have h₁ : run 1 (X (4*(1+2*b))) = 7+12*b := by
    change F (run 0 (X (4*(1+2*b)))) = _
    rw [h₀]
    unfold F
    split <;> omega
  have h₂ : run 2 (X (4*(1+2*b))) = 11+18*b := by
    change F (run 1 (X (4*(1+2*b)))) = _
    rw [h₁]
    unfold F
    split <;> omega
  change F (run 2 (X (4*(1+2*b)))) = _
  rw [h₂]
  unfold F
  split <;> omega

private theorem r0Y (b : Nat) : run 3 (Y (4*(1+2*b))) = 16+27*b := by
  have h₀ : run 0 (Y (4*(1+2*b))) = 128+216*b := by unfold run Y; omega
  have h₁ : run 1 (Y (4*(1+2*b))) = 64+108*b := by
    change F (run 0 (Y (4*(1+2*b)))) = _
    rw [h₀]
    unfold F
    split <;> omega
  have h₂ : run 2 (Y (4*(1+2*b))) = 32+54*b := by
    change F (run 1 (Y (4*(1+2*b)))) = _
    rw [h₁]
    unfold F
    split <;> omega
  change F (run 2 (Y (4*(1+2*b)))) = _
  rw [h₂]
  unfold F
  split <;> omega

private theorem r1X (b : Nat) : run 7 (X (4*(23+32*b)+1)) = 179+243*b := by
  have h₀ : run 0 (X (4*(23+32*b)+1)) = 281+384*b := by unfold run X; omega
  have h₁ : run 1 (X (4*(23+32*b)+1)) = 422+576*b := by
    change F (run 0 (X (4*(23+32*b)+1))) = _
    rw [h₀]
    unfold F
    split <;> omega
  have h₂ : run 2 (X (4*(23+32*b)+1)) = 211+288*b := by
    change F (run 1 (X (4*(23+32*b)+1))) = _
    rw [h₁]
    unfold F
    split <;> omega
  have h₃ : run 3 (X (4*(23+32*b)+1)) = 317+432*b := by
    change F (run 2 (X (4*(23+32*b)+1))) = _
    rw [h₂]
    unfold F
    split <;> omega
  have h₄ : run 4 (X (4*(23+32*b)+1)) = 476+648*b := by
    change F (run 3 (X (4*(23+32*b)+1))) = _
    rw [h₃]
    unfold F
    split <;> omega
  have h₅ : run 5 (X (4*(23+32*b)+1)) = 238+324*b := by
    change F (run 4 (X (4*(23+32*b)+1))) = _
    rw [h₄]
    unfold F
    split <;> omega
  have h₆ : run 6 (X (4*(23+32*b)+1)) = 119+162*b := by
    change F (run 5 (X (4*(23+32*b)+1))) = _
    rw [h₅]
    unfold F
    split <;> omega
  change F (run 6 (X (4*(23+32*b)+1))) = _
  rw [h₆]
  unfold F
  split <;> omega

private theorem r1Y (b : Nat) : run 7 (Y (4*(23+32*b)+1)) = 178+243*b := by
  have h₀ : run 0 (Y (4*(23+32*b)+1)) = 2531+3456*b := by unfold run Y; omega
  have h₁ : run 1 (Y (4*(23+32*b)+1)) = 3797+5184*b := by
    change F (run 0 (Y (4*(23+32*b)+1))) = _
    rw [h₀]
    unfold F
    split <;> omega
  have h₂ : run 2 (Y (4*(23+32*b)+1)) = 5696+7776*b := by
    change F (run 1 (Y (4*(23+32*b)+1))) = _
    rw [h₁]
    unfold F
    split <;> omega
  have h₃ : run 3 (Y (4*(23+32*b)+1)) = 2848+3888*b := by
    change F (run 2 (Y (4*(23+32*b)+1))) = _
    rw [h₂]
    unfold F
    split <;> omega
  have h₄ : run 4 (Y (4*(23+32*b)+1)) = 1424+1944*b := by
    change F (run 3 (Y (4*(23+32*b)+1))) = _
    rw [h₃]
    unfold F
    split <;> omega
  have h₅ : run 5 (Y (4*(23+32*b)+1)) = 712+972*b := by
    change F (run 4 (Y (4*(23+32*b)+1))) = _
    rw [h₄]
    unfold F
    split <;> omega
  have h₆ : run 6 (Y (4*(23+32*b)+1)) = 356+486*b := by
    change F (run 5 (Y (4*(23+32*b)+1))) = _
    rw [h₅]
    unfold F
    split <;> omega
  change F (run 6 (Y (4*(23+32*b)+1))) = _
  rw [h₆]
  unfold F
  split <;> omega

theorem base0_even_meeting (a k c : Nat)
    (reserve : 9*a+1=2*4^k*c) (phase : (3^k*c)%8=1) :
    run (6+2*k) (X (4*a)) = (3^(k+2)*c+7)/8 ∧
    run (6+2*k) (Y (4*a)) = (3^(k+2)*c+7)/8 := by
  rw [show 2*4^k*c=2*(4^k*c) by ac_rfl] at reserve
  have ha : a=1+2*(a/2) := by omega
  have hx : run 3 (X (4*a)) = 3*4^k*c+2 := by
    rw [ha, r0X, show 3*4^k*c=3*(4^k*c) by ac_rfl]
    omega
  have hy : run 3 (Y (4*a)) = 3*4^k*c+1 := by
    rw [ha, r0Y, show 3*4^k*c=3*(4^k*c) by ac_rfl]
    omega
  simp only [show 6+2*k=3+(2*k+3) by omega, run_add 3 (2*k+3), hx, hy]
  exact neighbors_meet k c phase

theorem base0_odd_meeting (a k c : Nat)
    (reserve : 81*a+25=32*4^k*c) (phase : (3^k*c)%8=1) :
    run (10+2*k) (X (4*a+1)) = (3^(k+2)*c+7)/8 ∧
    run (10+2*k) (Y (4*a+1)) = (3^(k+2)*c+7)/8 := by
  rw [show 32*4^k*c=32*(4^k*c) by ac_rfl] at reserve
  have ha : a=23+32*(a/32) := by omega
  have hx : run 7 (X (4*a+1)) = 3*4^k*c+2 := by
    rw [ha, r1X, show 3*4^k*c=3*(4^k*c) by ac_rfl]
    omega
  have hy : run 7 (Y (4*a+1)) = 3*4^k*c+1 := by
    rw [ha, r1Y, show 3*4^k*c=3*(4^k*c) by ac_rfl]
    omega
  simp only [show 10+2*k=7+(2*k+3) by omega, run_add 7 (2*k+3), hx, hy]
  exact neighbors_meet k c phase

theorem base0_even_transfer {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (a k c : Nat) (reserve : 9*a+1=2*4^k*c) (phase : (3^k*c)%8=1) :
    C (X (4*a)) ↔ C (Y (4*a)) := by
  obtain ⟨hx,hy⟩ := base0_even_meeting a k c reserve phase
  rw [along stable (6+2*k) (X (4*a)), along stable (6+2*k) (Y (4*a)), hx, hy]

theorem base0_odd_transfer {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (a k c : Nat) (reserve : 81*a+25=32*4^k*c) (phase : (3^k*c)%8=1) :
    C (X (4*a+1)) ↔ C (Y (4*a+1)) := by
  obtain ⟨hx,hy⟩ := base0_odd_meeting a k c reserve phase
  rw [along stable (10+2*k) (X (4*a+1)), along stable (10+2*k) (Y (4*a+1)), hx, hy]

end Base0Neighbors
