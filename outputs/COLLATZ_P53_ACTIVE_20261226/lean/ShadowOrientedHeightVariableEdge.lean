import ShadowOrientedHeightFiniteWords
namespace ShadowOrientedHeightVariableEdge
open ShadowOrientedHeightPeriod ShadowOrientedHeightLadder CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

def Core (n c : Nat) : Prop := c%2=1 ∧ (2^(n+20)*c)%9=7
def idx (n c : Nat) : Nat := (2^(n+20)*c-7)/9
def edge (n m s : Nat) : Book := ⟨m+22,3^(n+16+s),1⟩
def atRung (p i : Nat) : Nat := if p=0 then i else if p=1 then next i else next (next i)

theorem indexEq {n c : Nat} (C : Core n c) :
    3*X (idx n c)+1=2^(n+20)*c := by
  obtain ⟨odd,h⟩ := C
  have P := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 20≤n+20 by omega)
  have L := Nat.mul_le_mul_right c P
  rw [show (2:Nat)^20=1048576 by decide] at L
  have V : 7≤2^(n+20)*c := by omega
  unfold idx X
  omega

theorem successorCore {n m s c d : Nat} (dodd : d%2=1)
    (H : Holds (edge n m s) c d) : Core m d := by
  change 2^(m+22)*d=3^(n+16+s)*c+1 at H
  have Q : 2^(m+22)*d=4*(2^(m+20)*d) := by
    have E : 2^(m+22)=2^(m+20)*4 := Nat.pow_add 2 (m+20) 2
    rw [E,Nat.mul_comm (2^(m+20)) 4,Nat.mul_assoc]
  have P : 3^(n+16+s)*c=9*(3^(n+14+s)*c) := by
    have E : 3^(n+16+s)=3^(n+14+s)*9 := by
      calc
        _ = 3^(n+14+s+2) := congrArg (fun k : Nat => 3^k) (by omega)
        _ = _ := Nat.pow_add 3 (n+14+s) 2
    rw [E,Nat.mul_comm (3^(n+14+s)) 9,Nat.mul_assoc]
  rw [Q,P] at H
  exact ⟨dodd,by omega⟩

theorem realIndex {n m s c d : Nat} (dodd : d%2=1)
    (H : Holds (edge n m s) c d) :
    12*idx m d+9=3^s*(3^(n+15)*c) := by
  have V := indexEq (successorCore dodd H)
  change 2^(m+22)*d=3^(n+16+s)*c+1 at H
  have Q : 2^(m+22)*d=4*(2^(m+20)*d) := by
    have E : 2^(m+22)=2^(m+20)*4 := Nat.pow_add 2 (m+20) 2
    rw [E,Nat.mul_comm (2^(m+20)) 4,Nat.mul_assoc]
  have P : 3^(n+16+s)*c=3*(3^s*(3^(n+15)*c)) := by
    have E : 3^(n+16+s)=3^(n+15)*3^s*3 := by
      calc
        _ = 3^(n+15+s+1) := congrArg (fun k : Nat => 3^k) (by omega)
        _ = 3^(n+15+s)*3 := Nat.pow_succ 3 (n+15+s)
        _ = _ := by rw [Nat.pow_add 3 (n+15) s]
    rw [E,Nat.mul_comm (3^(n+15)*3^s) 3,Nat.mul_assoc,Nat.mul_comm (3^(n+15)) (3^s),Nat.mul_assoc]
  rw [Q,P] at H
  unfold X at V
  omega

theorem rungIdentity (s u a : Nat) (hs : s<6) (up : 9≤u)
    (u3 : u%3=0) (E : 12*a+9=3^s*u) :
    ∃ i, (if u%4=1 then u else 3*u)=4*X i+1 ∧ a=atRung (s/2) i := by
  let W := if s%2=0 then u else 3*u
  have hcases : s=0∨s=1∨s=2∨s=3∨s=4∨s=5 := by omega
  have W4 : W%4=1 := by
    rcases hcases with h|h|h|h|h|h <;> subst s
    · change u%4=1; change 12*a+9=1*u at E; omega
    · change (3*u)%4=1; change 12*a+9=3*u at E; omega
    · change u%4=1; change 12*a+9=9*u at E; omega
    · change (3*u)%4=1; change 12*a+9=27*u at E; omega
    · change u%4=1; change 12*a+9=81*u at E; omega
    · change (3*u)%4=1; change 12*a+9=243*u at E; omega
  have W3 : W%3=0 := by unfold W; split <;> omega
  have Wp : 9≤W := by unfold W; split <;> omega
  let i := (W-9)/12
  have I : W=12*i+9 := by unfold i; omega
  have Sel : (if u%4=1 then u else 3*u)=W := by
    by_cases h : s%2=0
    · have h1 : u%4=1 := by simpa [W,h] using W4
      simp [W,h,h1]
    · have h1 : (3*u)%4=1 := by simpa [W,h] using W4
      have h2 : u%4≠1 := by omega
      simp [W,h,h2]
  refine ⟨i,by rw [Sel,I]; unfold X; omega,?_⟩
  rcases hcases with h|h|h|h|h|h <;> subst s
  · change u=12*i+9 at I; change 12*a+9=1*u at E; change a=i; omega
  · change 3*u=12*i+9 at I; change 12*a+9=3*u at E; change a=i; omega
  · change u=12*i+9 at I; change 12*a+9=9*u at E; change a=9*i+6; omega
  · change 3*u=12*i+9 at I; change 12*a+9=27*u at E; change a=9*i+6; omega
  · change u=12*i+9 at I; change 12*a+9=81*u at E; change a=9*(9*i+6)+6; omega
  · change 3*u=12*i+9 at I; change 12*a+9=243*u at E; change a=9*(9*i+6)+6; omega

/-- The selected variable-height affine edge is exactly one of the three
    ladder rungs, preserving the integral Collatz transfer index and odd core. -/
theorem realEdge {n m s c d : Nat} (hs : s<6) (C : Core n c)
    (dodd : d%2=1) (H : Holds (edge n m s) c d) :
    Core m d ∧ 3*X (idx n c)+1=2^(n+20)*c ∧
      3*X (idx m d)+1=2^(m+20)*d ∧
        ∃ i, (if (3^(n+15)*c)%4=1 then 3^(n+15)*c else 3*(3^(n+15)*c))=4*X i+1 ∧
          idx m d=atRung (s/2) i := by
  have D := successorCore dodd H
  refine ⟨D,indexEq C,indexEq D,?_⟩
  apply rungIdentity s (3^(n+15)*c) _ hs
  · have P := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (show 15≤n+15 by omega)
    have L := Nat.mul_le_mul_right c P
    rw [show (3:Nat)^15=14348907 by decide] at L
    have := C.1
    omega
  · rw [show n+15=n+14+1 by omega,Nat.pow_succ,
        show 3^(n+14)*3*c=3*(3^(n+14)*c) by ac_rfl]
    omega
  · exact realIndex dodd H
end ShadowOrientedHeightVariableEdge
