import ShadowBurdaDyadicSignedBridge19UniversalLeaf
namespace ShadowBurdaDyadicSignedBridge19TransportV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaDyadicSignedCut19
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 1000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pairPay (n k d v : Nat) (N : n=6 ∨ n=7) (D : 0<d)
    (E : 3^(12+k)*d=36*ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v+27)
    (P : Transfer (ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v)) :
    Converges (c (19+k) d) → Converges (x n (19+k) d) := by
  let j := ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v
  obtain ⟨L,R⟩ := cut n k d N D
  have Q : 3^(19+k)*d=2187*(36*j+27) := by
    rw [show 19+k=7+(12+k) by omega,Nat.pow_add,Nat.mul_assoc,E]
  change 3^(12+k)*d=36*j+27 at E
  have LL : orbit (c (19+k) d) (19+k)=78732*j+59048 := by omega
  have RR : orbit (x n (19+k) d) (19+k)=36*j+26 := by omega
  have A := eqConv ⟨59048,78732⟩ ⟨14762,19683⟩ 2 0 (by decide +kernel) j
  have B := eqConv ⟨26,36⟩ ⟨20,27⟩ 2 0 (by decide +kernel) j
  simp only [Prog.at] at A B
  have AA : Converges (c (19+k) d) ↔ Converges (6561*X j+1640) := by
    have H := converges_shift (c (19+k) d) (19+k)
    rw [LL,show 78732*j+59048=59048+78732*j by omega] at H
    rw [show 6561*X j+1640=14762+19683*j by unfold X; omega]
    exact H.symm.trans A
  have BB : Converges (x n (19+k) d) ↔ Converges (Y j) := by
    have H := converges_shift (x n (19+k) d) (19+k)
    rw [RR,show 36*j+26=26+36*j by omega] at H
    rw [show Y j=20+27*j by unfold Y; omega]
    exact H.symm.trans B
  have M : (X j)%524288=519835 := by
    simp only [j,ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf,Prog.at,X]
    omega
  have J : X j=ShadowBurdaDyadicSignedBridge19V2.src.at (X j/524288) :=
    affineOfMod ShadowBurdaDyadicSignedBridge19V2.src _ M
  have K : 6561*X j+1640=ShadowBurdaDyadicSignedBridge19V2.large.at (X j/524288) := by
    rw [J]
    simp only [ShadowBurdaDyadicSignedBridge19V2.src,ShadowBurdaDyadicSignedBridge19V2.large,Prog.at]
    omega
  have bridge := ShadowBurdaDyadicSignedBridge19V2.paired (X j/524288)
  rw [←J,←K] at bridge
  exact fun hc=>BB.mpr (P (bridge.mpr (AA.mp hc)))
theorem terminal (n k d v u : Nat) (N : n=6 ∨ n=7) (D : 0<d)
    (U : u+1=2^(n-1)*c (19+k) d)
    (E : 3^(12+k)*d=36*ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v+27)
    (P : Transfer (ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v)) :
    Converges (u+1) → Converges (3*u+2) := by
  have A : Converges (u+1) ↔ Converges (c (19+k) d) := by rw [U]; exact scale _ _
  have B : (3*u+2)+1=2^(n-1)*(3*c (19+k) d) := by
    rw [show 3*u+2+1=3*(u+1) by omega,U]
    ac_rfl
  have O := oddBook (3*u+2) (n-1) (3*c (19+k) d) B
  have power : 3^(n-1)*3=3^n := by rcases N with rfl|rfl <;> decide
  rw [←Nat.mul_assoc,power] at O
  have J : orbit (3*u+2) (n-1)=x n (19+k) d := by unfold x; omega
  have C := converges_shift (3*u+2) (n-1)
  rw [J] at C
  exact fun hc=>C.mp (pairPay n k d v N D E P (A.mp hc))
end ShadowBurdaDyadicSignedBridge19TransportV2
