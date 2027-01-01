import Lean

namespace Nexo701Primero

def F (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2
def run : Nat → Nat → Nat
 | 0, n => n
 | k+1, n => F (run k n)

theorem invUnknown (k : Nat) : run 6 (49+64*k) = 7+9*k := by
  have a : F (49+64*k) = 74+96*k := by unfold F; split <;> omega
  have b : F (74+96*k) = 37+48*k := by unfold F; split <;> omega
  have c : F (37+48*k) = 56+72*k := by unfold F; split <;> omega
  have d : F (56+72*k) = 28+36*k := by unfold F; split <;> omega
  have e : F (28+36*k) = 14+18*k := by unfold F; split <;> omega
  have f : F (14+18*k) = 7+9*k := by unfold F; split <;> omega
  simpa only [run,a,b,c,d,e,f]

theorem invKnown (k : Nat) : run 6 (48+64*k) = 8+9*k := by
  have a : F (48+64*k) = 24+32*k := by unfold F; split <;> omega
  have b : F (24+32*k) = 12+16*k := by unfold F; split <;> omega
  have c : F (12+16*k) = 6+8*k := by unfold F; split <;> omega
  have d : F (6+8*k) = 3+4*k := by unfold F; split <;> omega
  have e : F (3+4*k) = 5+6*k := by unfold F; split <;> omega
  have f : F (5+6*k) = 8+9*k := by unfold F; split <;> omega
  simpa only [run,a,b,c,d,e,f]

theorem rotation (k : Nat) : run 6 (49+64*k) + 1 = run 6 (48+64*k) := by
  rw [invUnknown, invKnown]
  omega

theorem meetEEO (k : Nat) : run 3 (8*k+4) = 3*k+2 := by
  have a : F (8*k+4) = 4*k+2 := by unfold F; split <;> omega
  have b : F (4*k+2) = 2*k+1 := by unfold F; split <;> omega
  have c : F (2*k+1) = 3*k+2 := by unfold F; split <;> omega
  simpa only [run,a,b,c]

theorem meetOEE (k : Nat) : run 3 (8*k+5) = 3*k+2 := by
  have a : F (8*k+5) = 12*k+8 := by unfold F; split <;> omega
  have b : F (12*k+8) = 6*k+4 := by unfold F; split <;> omega
  have c : F (6*k+4) = 3*k+2 := by unfold F; split <;> omega
  simpa only [run,a,b,c]

theorem adjacentMerge (k : Nat) : run 3 (8*k+4) = run 3 (8*k+5) := by
  rw [meetEEO, meetOEE]
end Nexo701Primero
