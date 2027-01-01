import PhysicalBook
namespace MCMinimum
open TerrasClock (orbit shortcut oddCount orbit_add oddCount_add)
set_option maxHeartbeats 2600000

theorem pad (z n : Nat) :
    orbit (2^n*z) n=z ∧ oddCount (2^n*z) n=0 := by
  induction n with
  | zero => simp [orbit,oddCount]
  | succ n ih =>
    have e : 2^(n+1)*z=2*(2^n*z) := by rw [Nat.pow_succ]; ac_rfl
    have est : orbit (2*(2^n*z)) 1=2^n*z := by
      change shortcut (2*(2^n*z))=2^n*z
      unfold shortcut; split <;> omega
    have odd : oddCount (2*(2^n*z)) 1=0 := by
      rw [oddCount,orbit,if_neg (by omega)]
      rfl
    rw [e,Nat.add_comm n,orbit_add,oddCount_add,est,odd,Nat.zero_add]
    exact ih

theorem padRatio {s d : Nat} (h : s≤d ∨ (3≤s ∧ s≤d+1)) : 2^s≤3^d := by
  rcases h with lower|⟨three,lt⟩
  · exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) s)
      (Nat.pow_le_pow_right (by decide) lower)
  obtain ⟨k,rfl⟩ : ∃ k, d=k+2 := ⟨d-2, by omega⟩
  have est := Nat.pow_le_pow_right (by decide : 0<2) lt
  have diff := Nat.pow_le_pow_left (by decide : 2≤3) k
  rw [show k+2+1=k+3 by omega,Nat.pow_add] at est
  rw [Nat.pow_add]
  omega

theorem shortClock {m x z l : Nat} (shape : 2^(m+4)=9*x+13)
    (hit : orbit z l+1=3^(m+1)) (short : l≤m+4) : x≤z := by
  let s := m+4-l
  have clock : s+l=m+4 := by unfold s; omega
  have lift : orbit (2^s*z) (m+4)+1=3^(m+1) := by
    rw [←clock,orbit_add,(pad z s).1,hit]
  obtain ⟨_,d,hd,lo,_⟩ := band shape lift
  rw [←clock,oddCount_add,(pad z s).1,(pad z s).2,Nat.zero_add] at hd
  have hs : 2^s ≤ 3^d := by
    apply padRatio
    have := count_le z l
    by_cases h : oddCount z l=l
    · have := noAll hit h
      omega
    omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ hs) lo)
    (Nat.pow_pos (by decide))

/-- The extra odd budget is independent of the number of even steps. -/
theorem atTop {m x z l L D : Nat} (shape : 2^(m+4)=9*x+13)
    (form : x=1+3^L*D) (hit : orbit z l+1=3^(m+1))
    (budget : oddCount z l ≤ m+3+L) : x≤z := by
  by_cases short : l≤m+4
  · exact shortClock shape hit short
  obtain ⟨r,rfl⟩ : ∃ r, l=r+(m+4) := ⟨l-(m+4),by omega⟩
  have pos : 0<z := by
    have nz : ∀ a, orbit 0 a=0 := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => rw [orbit,ih]; rfl
    by_cases zero : z=0
    · rw [zero,nz] at hit
      have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤m+1)
      omega
    omega
  rw [orbit_add] at hit
  rw [oddCount_add] at budget
  obtain ⟨_,d,hd,lo,hi⟩ := band shape hit
  exact shifted form (reverseReal pos r) lo hi (by omega)

theorem peak {x m : Nat} (u : x+1=2^m*3) : orbit x m+1=3^(m+1) := by
  have gen : ∀ a x w : Nat, x+1=2^a*w → orbit x a+1=3^a*w := by
    intro a
    induction a with
    | zero => simp [orbit]
    | succ a ih =>
      intro v w h
      rw [Nat.pow_succ,Nat.mul_comm (2^a),Nat.mul_assoc] at h
      have step := TerrasClock.shortcut_odd (by omega : v%2=1)
      rw [Nat.add_comm a,orbit_add,Nat.add_comm 1 a,Nat.pow_succ,Nat.mul_assoc]
      apply ih
      change shortcut v+1=_
      rw [Nat.mul_left_comm]
      omega
  rw [Nat.pow_succ]
  exact gen _ _ _ u

theorem bridge {i m : Nat} (entry : 9*i+7=2^m) :
    orbit (16*i+11) (m+4)+1=3^(m+1) ∧ oddCount (16*i+11) (m+4)=m+3 := by
  have start : 27*i+20+1=2^m*3 := by omega
  rw [Nat.add_comm m 4,orbit_add,oddCount_add,(MCycle.hook i).1,(MCycle.hook i).2.2.2.2,
    MCycle.allOdd start m (Nat.le_refl _),peak start]
  omega

/-- All cuts from the actual four-step predecessor through the Mersenne
    top are covered simultaneously. No assumption of escape or minimality. -/
theorem allCuts {i m L D z l j : Nat} (entry : 9*i+7=2^m)
    (form : 16*i+11=1+3^L*D) (cut : j≤m+4)
    (hit : orbit z l=orbit (16*i+11) j)
    (budget : oddCount z l ≤ oddCount (16*i+11) j+L) : 16*i+11≤z := by
  have shape : 2^(m+4)=9*(16*i+11)+13 := by rw [Nat.pow_add]; omega
  let k := m+4-j
  have sum : j+k=m+4 := Nat.add_sub_of_le cut
  have high := bridge entry
  rw [←sum,orbit_add,oddCount_add] at high
  apply atTop (l:=l+k) shape form
  · rw [orbit_add,hit,high.1]
  · rw [oddCount_add,hit]; omega

end MCMinimum
