import Base0Lift59Paths

namespace Base0Lift59Direct

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a59 (p : Nat) : Nat := 44721+81*2^59*p
def Removed59 (i : Nat) : Prop := ∃ p, i=a59 p

/-- The old OutsideQ filters with the entire half-step support excluded. -/
def Exterior59 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
    ¬Base0K1L15Even12.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
    ¬Base0K1Q9.Removed i → ¬Base0Reserve15.Removed i →
    ¬Base0Corte58Q12.Removed58 i → ¬Base0Corte58Q12.RemovedQ12 i →
    ¬Base0Q12H5H4R0.Removed i → ¬Base0Q12H4RPos.Removed i →
    ¬Base0Q12H3_52.Removed i → (∀ p, i≠a59 p) → Transfer i

private theorem a59Phase (p : Nat) : a59 p%32=17 := by
  unfold a59
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem noNeighbor {i : Nat}
    (phase : i%128=7 ∨ i%128=55 ∨ i%128=101 ∨ i%128=105) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,k,d,eq,book,_⟩ | ⟨b,k,d,eq,book,_⟩)
  · rcases phase with h|h|h|h <;> omega
  · have book32 : (81*b+25)%32=0 := by
      apply Nat.dvd_iff_mod_eq_zero.mp
      refine ⟨4^k*d,?_⟩
      calc
        81*b+25 = 32*4^k*d := book
        _ = 32*(4^k*d) := by ac_rfl
    rcases phase with h|h|h|h <;> omega

private theorem paySource (rem : Exterior59) (i : Nat)
    (odd : i%2=1) (ternary : ¬3 ∣ i+1) (reserve : ¬8192 ∣ i+1)
    (phase : i%128=7 ∨ i%128=55 ∨ i%128=101 ∨ i%128=105) :
    Transfer i := by
  have no15 : i%32≠15 := by rcases phase with h|h|h|h <;> omega
  have no17 : i%32≠17 := by rcases phase with h|h|h|h <;> omega
  have no103 : i%128≠103 := by rcases phase with h|h|h|h <;> omega
  have no45 : i%196608≠45 := by rcases phase with h|h|h|h <;> omega
  have eligible : Eligible0 i := ⟨ternary,reserve,noNeighbor phase⟩
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · apply rem i odd eligible no15 direct (noCylinder45 no45) no103
    · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
    · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
    · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
    · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
    · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
    · exact fun hit => no17 (Base0K1L15.removed_phase hit)
    · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
    · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
    · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
    · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
    · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
    · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
    · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
    · exact fun p eq => no17 (by rw [eq]; exact a59Phase p)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

private theorem payEvenB (rem : Exterior59) (z : Nat) :
    Transfer (Base0Q12Uniforme49.b z) := by
  apply paySource rem
  · unfold Base0Q12Uniforme49.b; omega
  · rintro ⟨k,eq⟩; unfold Base0Q12Uniforme49.b at eq; omega
  · rintro ⟨k,eq⟩; unfold Base0Q12Uniforme49.b at eq; omega
  · left; unfold Base0Q12Uniforme49.b; omega

private theorem payEvenC (rem : Exterior59) (z : Nat) :
    Transfer (Base0Q12Uniforme49.c z) := by
  apply paySource rem
  · unfold Base0Q12Uniforme49.c; omega
  · rintro ⟨k,eq⟩; unfold Base0Q12Uniforme49.c at eq; omega
  · rintro ⟨k,eq⟩; unfold Base0Q12Uniforme49.c at eq; omega
  · right; left; unfold Base0Q12Uniforme49.c; omega

private theorem payEvenU (rem : Exterior59) (z : Nat) :
    Transfer (Base0Q12Uniforme49.u z) := by
  apply paySource rem
  · unfold Base0Q12Uniforme49.u; omega
  · rintro ⟨k,eq⟩; unfold Base0Q12Uniforme49.u at eq; omega
  · rintro ⟨k,eq⟩; unfold Base0Q12Uniforme49.u at eq; omega
  · right; right; right; unfold Base0Q12Uniforme49.u; omega

private theorem payOddB (rem : Exterior59) (n : Nat) :
    Transfer (Base0Lift59Paths.b n) := by
  apply paySource rem
  · unfold Base0Lift59Paths.b; omega
  · rintro ⟨k,eq⟩; unfold Base0Lift59Paths.b at eq; omega
  · rintro ⟨k,eq⟩; unfold Base0Lift59Paths.b at eq; omega
  · left; unfold Base0Lift59Paths.b; omega

private theorem payOddR (rem : Exterior59) (n : Nat) :
    Transfer (Base0Lift59Paths.r n) := by
  apply paySource rem
  · unfold Base0Lift59Paths.r; omega
  · rintro ⟨k,eq⟩; unfold Base0Lift59Paths.r at eq; omega
  · rintro ⟨k,eq⟩; unfold Base0Lift59Paths.r at eq; omega
  · right; right; left; unfold Base0Lift59Paths.r; omega

private theorem payOddU (rem : Exterior59) (n : Nat) :
    Transfer (Base0Lift59Paths.u n) := by
  apply paySource rem
  · unfold Base0Lift59Paths.u; omega
  · rintro ⟨k,eq⟩; unfold Base0Lift59Paths.u at eq; omega
  · rintro ⟨k,eq⟩; unfold Base0Lift59Paths.u at eq; omega
  · right; right; right; unfold Base0Lift59Paths.u; omega

theorem transferEven (rem : Exterior59) (z : Nat) : Transfer (a59 (2*z)) := by
  have aEq : a59 (2*z)=Base0Q12Uniforme49.a z := by
    unfold a59 Base0Q12Uniforme49.a
    omega
  rw [aEq]
  intro hx
  have hbX := (meeting (Base0Q12Uniforme49.path_Xa z)
    (Base0Q12Uniforme49.path_Xb z)).mp hx
  have hbY := payEvenB rem z hbX
  have hcX := (meeting (Base0Q12Uniforme49.path_Yb z)
    (Base0Q12Uniforme49.path_Xc z)).mp hbY
  have hcY := payEvenC rem z hcX
  have huX := (meeting (Base0Q12Uniforme49.path_Yc z)
    (Base0Q12Uniforme49.path_Xu z)).mp hcY
  have huY := payEvenU rem z huX
  exact (meeting (Base0Q12Uniforme49.path_Yu z)
    (Base0Q12Uniforme49.path_Ya z)).mp huY

theorem transferOdd (rem : Exterior59) (n : Nat) :
    Transfer (a59 (1+2*n)) := by
  have aEq : a59 (1+2*n)=Base0Lift59Paths.a n := by
    unfold a59 Base0Lift59Paths.a
    omega
  rw [aEq]
  intro hx
  have hbX := (meeting (Base0Lift59Paths.ax n) (Base0Lift59Paths.bx n)).mp hx
  have hbY := payOddB rem n hbX
  have hrX := (meeting (Base0Lift59Paths.byPath n) (Base0Lift59Paths.rx n)).mp hbY
  have hrY := payOddR rem n hrX
  have huX := (meeting (Base0Lift59Paths.ry n) (Base0Lift59Paths.ux n)).mp hrY
  have huY := payOddU rem n huX
  exact (meeting (Base0Lift59Paths.uy n) (Base0Lift59Paths.ay n)).mp huY

theorem transferFamily (rem : Exterior59) (p : Nat) : Transfer (a59 p) := by
  by_cases even : p%2=0
  · rw [show p=2*(p/2) by omega]
    exact transferEven rem (p/2)
  · rw [show p=1+2*(p/2) by omega]
    exact transferOdd rem (p/2)

theorem removedOne : Removed59 (a59 1) := ⟨1,rfl⟩

theorem oneNotOldQ (z : Nat) : a59 1≠Base0Corte58Q12.aQ z := by
  unfold a59 Base0Corte58Q12.aQ
  omega

end Base0Lift59Direct
