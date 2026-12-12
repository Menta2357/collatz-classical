import Std

namespace CollatzCharacterBridge.Q81ThreeRenewals

private theorem afterThreeBelow {N Q₀ Q₁ Q₂ Q₃ : Nat} (large : 32 ≤ N)
    (upper : Q₀<9*N) (first : 256*Q₁=243*Q₀+485)
    (second : 256*Q₂=243*Q₁+485) (third : 256*Q₃=243*Q₂+485) :
    Q₃<8*N := by
  have firstCap : 3*Q₁<26*N := by
    clear second third
    omega
  have secondCap : 3*Q₂<25*N := by
    clear first upper third
    omega
  clear first second firstCap upper
  omega

private theorem afterThreeAbove {N Q₀ Q₁ Q₂ Q₃ : Nat} (lower : 8*N≤Q₀)
    (first : 256*Q₁=243*Q₀+485) (second : 256*Q₂=243*Q₁+485)
    (third : 256*Q₃=243*Q₂+485) : N≤Q₃ := by
  have firstFloor : 4*N≤Q₁ := by
    clear second third
    omega
  have secondFloor : 2*N≤Q₂ := by
    clear first lower third
    omega
  clear first second firstFloor lower
  omega

/-- Apply to the three books of physical (2,1,2,2,1) connectors.
The B8 oddness condition is supplied by the physical terminal. -/
theorem reenters_after_three {N Q₀ Q₁ Q₂ Q₃ : Nat}
    (large : 32 ≤ N) (lower : 8*N ≤ Q₀) (upper : Q₀ < 9*N)
    (firstBook : 256*Q₁=243*Q₀+485) (secondBook : 256*Q₂=243*Q₁+485)
    (thirdBook : 256*Q₃=243*Q₂+485) :
    N ≤ Q₃ ∧ Q₃ < 8*N ∧ Q₃%9 = 2 ∧ Q₃-N < Q₀-N := by
  have above : N ≤ Q₃ := afterThreeAbove lower firstBook secondBook thirdBook
  have under : Q₃ < 8*N := afterThreeBelow large upper firstBook secondBook thirdBook
  have phase : Q₃%9 = 2 := by
    clear firstBook secondBook
    omega
  have strict : Q₃<Q₀ := Nat.lt_of_lt_of_le under lower
  exact ⟨above,under,phase,Nat.sub_lt_sub_right above strict⟩

end CollatzCharacterBridge.Q81ThreeRenewals
