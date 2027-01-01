import Base0Lift1Paths

namespace Base0Lift1Direct

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a1 (n : Nat) : Nat := 9+162*n
def Removed1 (i : Nat) : Prop := ∃ n, i=a1 n

/-- Exterior59's filters, with the additional full a1 support excluded. -/
def Exterior1 : Prop :=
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
    ¬Base0Q12H3_52.Removed i →
    (∀ p, i≠Base0Lift59Direct.a59 p) → (∀ n, i≠a1 n) → Transfer i

private theorem a1Three (n : Nat) : a1 n%3=0 := by unfold a1; omega
private theorem a59Three (p : Nat) : Base0Lift59Direct.a59 p%3=0 := by
  unfold Base0Lift59Direct.a59
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem noNeighbor {i : Nat}
    (phase : i%128=21 ∨ i%128=99 ∨ i%128=29) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,k,d,eq,book,_⟩ | ⟨b,k,d,eq,book,_⟩)
  · rcases phase with h|h|h <;> omega
  · have book32 : (81*b+25)%32=0 := by
      apply Nat.dvd_iff_mod_eq_zero.mp
      refine ⟨4^k*d,?_⟩
      calc
        81*b+25 = 32*4^k*d := book
        _ = 32*(4^k*d) := by ac_rfl
    rcases phase with h|h|h <;> omega

private theorem paySource (rem : Exterior1) (i : Nat)
    (odd : i%2=1) (oneThree : i%3=1) (reserve : ¬8192 ∣ i+1)
    (phase : i%128=21 ∨ i%128=99 ∨ i%128=29) : Transfer i := by
  have no15 : i%32≠15 := by rcases phase with h|h|h <;> omega
  have no17 : i%32≠17 := by rcases phase with h|h|h <;> omega
  have no103 : i%128≠103 := by rcases phase with h|h|h <;> omega
  have no45 : i%196608≠45 := by rcases phase with h|h|h <;> omega
  have ternary : ¬3 ∣ i+1 := by
    rintro ⟨d,eq⟩
    omega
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
    · intro p eq
      have h := a59Three p
      rw [←eq] at h
      omega
    · intro n eq
      have h := a1Three n
      rw [←eq] at h
      omega

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

private theorem payB (rem : Exterior1) (n : Nat) : Transfer (Base0Lift1Paths.b n) := by
  apply paySource rem
  · unfold Base0Lift1Paths.b; omega
  · unfold Base0Lift1Paths.b; omega
  · rintro ⟨d,eq⟩; unfold Base0Lift1Paths.b at eq; omega
  · left; unfold Base0Lift1Paths.b; omega

private theorem payC (rem : Exterior1) (n : Nat) : Transfer (Base0Lift1Paths.c n) := by
  apply paySource rem
  · unfold Base0Lift1Paths.c; omega
  · unfold Base0Lift1Paths.c; omega
  · rintro ⟨d,eq⟩; unfold Base0Lift1Paths.c at eq; omega
  · right; left; unfold Base0Lift1Paths.c; omega

private theorem payU (rem : Exterior1) (n : Nat) : Transfer (Base0Lift1Paths.u n) := by
  apply paySource rem
  · unfold Base0Lift1Paths.u; omega
  · unfold Base0Lift1Paths.u; omega
  · rintro ⟨d,eq⟩; unfold Base0Lift1Paths.u at eq; omega
  · right; right; unfold Base0Lift1Paths.u; omega

theorem transferFamily (rem : Exterior1) (n : Nat) : Transfer (a1 n) := by
  have aEq : a1 n=Base0Lift1Paths.a n := by
    unfold a1 Base0Lift1Paths.a
    omega
  rw [aEq]
  intro hx
  have hbX := (meeting (Base0Lift1Paths.ax n) (Base0Lift1Paths.bx n)).mp hx
  have hbY := payB rem n hbX
  have hcX := (meeting (Base0Lift1Paths.byPath n) (Base0Lift1Paths.cx n)).mp hbY
  have hcY := payC rem n hcX
  have huX := (meeting (Base0Lift1Paths.cy n) (Base0Lift1Paths.ux n)).mp hcY
  have huY := payU rem n huX
  exact (meeting (Base0Lift1Paths.uy n) (Base0Lift1Paths.ay n)).mp huY

theorem transferPowerSucc (rem : Exterior1) (h p : Nat) :
    Transfer (44721+81*2^(h+1)*p) := by
  have scale : 81*2^(h+1)*p=162*(2^h*p) := by
    rw [Nat.pow_succ,show (162:Nat)=81*2 by decide]
    ac_rfl
  have eq : 44721+81*2^(h+1)*p=a1 (276+2^h*p) := by
    unfold a1
    rw [scale]
    omega
  rw [eq]
  exact transferFamily rem _

theorem transferPower (rem : Exterior1) (k p : Nat) (positive : 1≤k) :
    Transfer (44721+81*2^k*p) := by
  have eq : k=(k-1)+1 := by omega
  rw [eq]
  exact transferPowerSucc rem (k-1) p

theorem transferBoundary (rem : Exterior1) (p : Nat) (even : p%2=0) :
    Transfer (44721+81*p) := by
  have eq : 44721+81*p=a1 (276+p/2) := by
    unfold a1
    omega
  rw [eq]
  exact transferFamily rem _

theorem removed9 : Removed1 9 := ⟨0,rfl⟩

theorem nineNot59 (p : Nat) : 9≠Base0Lift59Direct.a59 p := by
  unfold Base0Lift59Direct.a59
  omega

theorem transfer9 (rem : Exterior1) : Transfer 9 := by
  simpa only [a1, Nat.mul_zero, Nat.add_zero] using transferFamily rem 0

end Base0Lift1Direct
