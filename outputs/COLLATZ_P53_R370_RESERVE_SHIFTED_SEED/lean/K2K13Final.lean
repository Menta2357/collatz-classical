import K2K13Latest
import R370MidHeightRouterActive

namespace K2K13Final
open CentralBridge Phase85Unweighted

theorem fresh : LiveNow 381 ∧ ¬R370MidHeightRouterActive.Updated 381 := by
  refine ⟨K2K13Latest.freshOdd.1, ?_⟩
  rintro (old | ⟨p, good, v, eq⟩)
  · exact K2K13Latest.freshOdd.2 old
  · have hp : (3:Nat)^8 ≤ 3^(p.r+1) :=
      Nat.pow_le_pow_right (by decide) (by have := good.1; omega)
    have hu : 1 ≤ p.u+216*p.a := by have := good.2.2.1; omega
    have H := Nat.mul_le_mul hp hu
    change 6561 ≤ 3^(p.r+1)*(p.u+216*p.a) at H
    change 381 = (3^(p.r+1)*(p.u+216*p.a)-3)/4 + (54*3^(p.r+1)*2^p.b)*v at eq
    omega

end K2K13Final
