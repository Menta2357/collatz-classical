import Portable167HeightFreeAdmission
import MinYRecUniform167ActiveV2_PENDING

namespace MinYRecHeightFreeCatalog
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
open MinYRecUniform167Active (pA pB okA okB sepA sepB gateA gateB highA highB)
open Portable167HeightFreeAdmission (ingressX origin)

private theorem pay {a j : Nat} {p : Prog}
    (J : j = p.at (j / 55296))
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (gate : AvoidGate p.a p.d) (high : AutoRank.high weights522 p.a p.d = 1)
    (off : p.at (j / 55296) % 2048 ≠ 167 ∧ p.at (j / 55296) % 2048 ≠ 1021)
    (raw : 4096 * (2*j+1) < 729 * (2*a+1))
    (get : Get a) : Transfer j := by
  have H := AutoRank.upper weights522 p.a p.d (j / 55296)
  change AutoRank.wt weights522 (p.at (j / 55296)) ≤ AutoRank.high weights522 p.a p.d at H
  rw [←J, high] at H
  have W : AutoRank.wt weights522 j = 1 :=
    Nat.le_antisymm H (AutoRank.baseBound _ _)
  have D : NewDown a j := by
    change 4096*AutoRank.rank weights522 j < 729*AutoRank.rank weights522 a
    unfold AutoRank.rank
    rw [W, Nat.one_mul]
    apply Nat.lt_of_lt_of_le raw
    apply Nat.mul_le_mul_left
    have low : 1 ≤ AutoRank.wt weights522 a := AutoRank.baseBound _ _
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*a+1) low
  rw [J] at D ⊢
  exact Q19Exact.payExact (p:=p) (w:=j / 55296) ok sep D off gate get

theorem leafA {v w : Nat} (E : Portable167HeightFree.x.at v = ingressX w)
    (get : Get (origin w)) : Transfer (Portable167HeightFree.A.at v) := by
  let j := Portable167HeightFree.A.at v
  have R := Portable167HeightFreeAdmission.residueA E
  change Transfer j
  have J : j = pA.at (j / 55296) := by
    change j % 55296 = 24019 at R
    simp only [pA, Prog.at]
    omega
  exact pay J okA sepA gateA highA (by dsimp [pA, Prog.at]; omega)
    (Portable167HeightFreeAdmission.rankA E) get

theorem leafB {v w : Nat} (E : Portable167HeightFree.x.at v = ingressX w)
    (get : Get (origin w)) : Transfer (Portable167HeightFree.B.at v) := by
  let j := Portable167HeightFree.B.at v
  have R := Portable167HeightFreeAdmission.residueB v
  change Transfer j
  have J : j = pB.at (j / 55296) := by
    change j % 55296 = 55293 at R
    simp only [pB, Prog.at]
    omega
  exact pay J okB sepB gateB highB (by dsimp [pB, Prog.at]; omega)
    (Portable167HeightFreeAdmission.rankB E) get

#print axioms leafA
#print axioms leafB
end MinYRecHeightFreeCatalog
