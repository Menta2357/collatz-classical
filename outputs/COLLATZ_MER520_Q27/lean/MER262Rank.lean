import MER262Parameters
import P53Bridge73

namespace MER262
open P53Balance (newRank weights522)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

/-- El máximo compatible con la fase de los dos índices se calcula en el núcleo. -/
theorem rankPhaseMax : AutoRank.high weights522 1137 2048 = 1 := by
  decide +kernel

/-- En toda esta clase el rango es exactamente el factor impar. -/
theorem newRank1137 (x : Nat) (phase : x % 2048 = 1137) :
    newRank x = 2*x+1 := by
  have E := Nat.mod_add_div x 2048
  rw [phase] at E
  have up := AutoRank.upper weights522 1137 2048 (x / 2048)
  rw [E, rankPhaseMax] at up
  have eq : AutoRank.wt weights522 x = 1 :=
    Nat.le_antisymm up (AutoRank.baseBound _ _)
  unfold newRank AutoRank.rank
  rw [eq, Nat.one_mul]

private theorem rankLine (a d r : Nat) (ha : a%2048=1137) (hd : d%2048=0) :
    newRank (a+d*r) = (2*a+1)+(2*d)*r := by
  have phase : (a+d*r)%2048=1137 := by
    rw [Nat.add_mod, ha, Nat.mul_mod, hd, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
  rw [newRank1137 _ phase, Nat.mul_add, ←Nat.mul_assoc, Nat.add_right_comm]

theorem rankI (r : Nat) :
    newRank (i r) = (2*i 0+1)+(2*(2^180*3^290))*r := by
  rw [iBook r]
  exact rankLine (i 0) (2^180*3^290) r (by decide +kernel) (by decide +kernel)

theorem rankJ (r : Nat) :
    newRank (j r) = (2*j 0+1)+(2*(81*2^630))*r := by
  rw [jBook r]
  exact rankLine (j 0) (81*2^630) r (by decide +kernel) (by decide +kernel)

private theorem compareLines (a b c d r : Nat)
    (lo : 9*a < c) (ls : 9*b ≤ d) (hi : c < 10*a) (hs : d ≤ 10*b) :
    9*(a+b*r) < c+d*r ∧ c+d*r < 10*(a+b*r) := by
  constructor
  · rw [Nat.mul_add, ←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right r ls)
  · rw [Nat.mul_add, ←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hi (Nat.mul_le_mul_right r hs)

/-- El mayor multiplicador entero que conserva la desigualdad estricta es 9. -/
theorem rankBounds (r : Nat) :
    9*newRank (j r) < newRank (i r) ∧ newRank (i r) < 10*newRank (j r) := by
  rw [rankI r, rankJ r]
  exact compareLines (2*j 0+1) (2*(81*2^630)) (2*i 0+1) (2*(2^180*3^290)) r
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Descenso estricto para todo el parámetro natural de MER262. -/
theorem newRank_lt (r : Nat) : newRank (j r) < newRank (i r) :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0<9)) (rankBounds r).1

end MER262
