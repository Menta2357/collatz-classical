import R107Books

namespace R107Adaptive
open TerrasClock CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 6000000

/-- Each complete OEO moves the centre -7 by the multiplicative factor 9/8. -/
theorem periodStep (x z : Nat) (hx : x+7=8*z) :
    x%2=1 ∧ orbit x 1%2=0 ∧ orbit x 2%2=1 ∧ orbit x 3+7=9*z := by
  have a : x%2=1 := by omega
  have b : orbit x 1 + 10 = 12*z := by
    change shortcut x + 10 = _
    rw [shortcut,if_pos a]
    omega
  have c : orbit x 1%2=0 := by omega
  have d : orbit x 2 + 5 = 6*z := by
    change shortcut (orbit x 1) + 5 = _
    rw [shortcut,if_neg (by omega : orbit x 1%2≠1)]
    omega
  have e : orbit x 2%2=1 := by omega
  refine ⟨a,c,e,?_⟩
  change shortcut (orbit x 2)+7=_
  rw [shortcut,if_pos e]
  omega

theorem periods (m x z : Nat) (hx : x+7=8^m*z) :
    orbit x (3*m)+7=9^m*z := by
  induction m generalizing z with
  | zero => simpa [orbit] using hx
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at hx
    have e := ih (8*z) hx
    rw [Nat.mul_left_comm] at e
    rw [Nat.mul_succ,orbit_add,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 9]
    exact (periodStep _ _ e).2.2.2

theorem oddRun (k x z : Nat) (hx : x+1=2^k*z) :
    orbit x k+1=3^k*z := by
  induction k generalizing z with
  | zero => simpa [orbit] using hx
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at hx
    have e := ih (2*z) hx
    rw [Nat.mul_left_comm] at e
    rw [orbit_succ,shortcut,if_pos (by omega : orbit x k%2=1),
      Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 3]
    omega

/-- u=27v. The congruence 9^m*v = 37 (mod 64) gives 9^m*u = 39 (mod 64). -/
def Gate (m W v : Nat) : Prop := W+7=8^m*(27*v) ∧ (9^m*v)%64=37

theorem exactDepth {m W v : Nat} (g : Gate m W v) :
    W+7=2^(3*m)*(27*v) ∧ (27*v)%2=1 ∧ (3^(2*m)*(27*v))%64=39 := by
  obtain ⟨h,hv⟩ := g
  have odd : v%2=1 := by
    apply Decidable.byContradiction
    intro he
    have he' : v%2=0 := by omega
    have hz : (9^m*v)%2=0 := by rw [Nat.mul_mod,he',Nat.mul_zero]
    omega
  rw [Nat.pow_mul,Nat.pow_mul,show (3:Nat)^2=9 by decide,Nat.mul_left_comm (9^m) 27]
  exact ⟨h,by omega,by omega⟩

/-- Both clocks are prescribed by the depth, with no convergence assumption. -/
theorem adaptive {m W v j : Nat} (g : Gate m W v) (src : j+1=2^(2*m+1)*v) :
    orbit W (3*m+6) = orbit j (2*m+1+6) ∧
    64 * orbit W (3*m+6) = 3^(2*m+1)*(27*v)+11 := by
  obtain ⟨h,hv⟩ := g
  have l := periods m W _ h
  have r := oddRun _ j _ src
  rw [Nat.mul_left_comm] at l
  have s : (3:Nat)^(2*m+1)=3*9^m := by
    rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_comm]
  rw [s,Nat.mul_assoc] at r
  let t := 9^m*v/64
  have e : 9^m*v=37+64*t := by unfold t; omega
  have L : orbit W (3*m)=992+1728*t := by omega
  have R : orbit j (2*m+1)=110+192*t := by omega
  rw [orbit_add,orbit_add j,L,R,(tailN t).1,(tailJ t).1,s,
      Nat.mul_assoc,Nat.mul_left_comm (9^m) 27]
  exact ⟨rfl,by omega⟩

/-- On the fixed 26-odd branch, the uniform numerical decrease follows
    from the complete affine bound on W, including its constant. -/
theorem adaptiveCapture (s m v j : Nat) (hm : 13 ≤ m)
    (g : Gate m (W26 s) v) (src : j+1=2^(2*m+1)*v) :
    0 < j ∧ j < prefix26 s ∧
    orbit (prefix26 s) (90+(3*m+6)) = orbit j (2*m+1+6) := by
  have price : 27*(2^m*(j+1))=2*(W26 s+7) := by
    rw [src,g.1,← Nat.mul_assoc (2^m),← Nat.pow_add,
      show m+(2*m+1)=3*m+1 by omega,Nat.pow_succ,Nat.pow_mul]
    change 27*(8^m*2*v)=2*(8^m*(27*v))
    ac_rfl
  have floor : 8192*(j+1) ≤ 2^m*(j+1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hm)
  have small : j < prefix26 s := by unfold W26 prefix26 at *; omega
  have pos : 0 < j := by
    rw [Nat.pow_succ,Nat.mul_right_comm] at src
    omega
  refine ⟨pos,small,?_⟩
  rw [orbit_add,show orbit (prefix26 s) 90=W26 s from (prefixBook s).1]
  exact (adaptive g src).1

def prefixParam (t : Nat) := 29583981012331+35184372088832*t

theorem instance13 (t : Nat) :
    origin t=prefix26 (prefixParam t) ∧
    Gate 13 (W26 (prefixParam t)) (v13 t) ∧
    source t+1=2^(2*13+1)*v13 t := by
  unfold Gate prefixParam origin prefix26 W26 v13 source
  omega

theorem fromAdaptive (t : Nat) :
    0 < source t ∧ source t < origin t ∧
    orbit (origin t) 135 = orbit (source t) 33 := by
  obtain ⟨e,g,h⟩ := instance13 t
  rw [e]
  exact adaptiveCapture _ 13 _ _ (by decide) g h

end R107Adaptive
