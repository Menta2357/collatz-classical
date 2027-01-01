import CollatzResidualBase0Rank0Q12H4H3_52
import Base0Outside15

namespace Base0Q12H3Alt
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Corte58Q12 (aQ)
open Base0Q12H3_52 (a t e f)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Only odd leaves away from the entire original Q12 progression. -/
def Leaves : Prop :=
  ∀ i : Nat, i%2=1 → ¬(3 ∣ i+1) → ¬(8192 ∣ i+1) →
    i%32≠15 → i%196608≠45 → (∀ z, i≠aQ z) → Transfer i

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem leaf (h : Leaves) {i : Nat} (o : i%2=1) (t3 : i%3≠2)
    (hi : i%128≠127) (f15 : i%32≠15) (c : i%128≠45) (q : i%128≠49) :
    Transfer i := by
  apply h i o
  · intro bad
    obtain ⟨m,hm⟩ := bad
    omega
  · intro bad
    obtain ⟨m,hm⟩ := bad
    omega
  · exact f15
  · omega
  · intro z
    unfold aQ
    omega

def base12 (j : Nat) := 59628+124515522497539473408*j
def src12_0 (j : Nat) := 212011+442721857769029238784*j
def src12_1 (j : Nat) := 13431+28047626830891450368*j

theorem path12_0_left (j : Nat) :
    Path (X (base12 j)) 5 (50312+105059972107298930688*j) 2 10 "EOOEE" := by
  have p : Path 178886 5 50312 2 10 "EOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (base12 j)=178886+373546567492618420224*j by unfold X base12; omega]
  exact liftAffine (z:=11673330234144325632) p (by decide) (by decide) j

theorem path12_0_right (j : Nat) :
    Path (X (src12_0 j)) 10 (50312+105059972107298930688*j) 4 653 "OOEEEOEEEO" := by
  have p : Path 636035 10 50312 4 653 "OOEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (src12_0 j)=636035+1328165573307087716352*j by unfold X src12_0; omega]
  exact liftAffine (z:=1297036692682702848) p (by decide) (by decide) j

theorem path12_1_left (j : Nat) :
    Path (Y (src12_0 j)) 23 (40295+84142880492674351104*j) 10 3764827 "OEEOOEOOEEEEEOEOOOEEOEE" := by
  have p : Path 5724317 23 40295 10 3764827 "OEEOOEOOEEEEEOEOOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src12_0 j)=5724317+11953490159763789447168*j by unfold Y src12_0; omega]
  exact liftAffine (z:=1424967069597696) p (by decide) (by decide) j

theorem path12_1_right (j : Nat) :
    Path (X (src12_1 j)) 0 (40295+84142880492674351104*j) 0 0 "" := by
  have p : Path 40295 0 40295 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (src12_1 j)=40295+84142880492674351104*j by unfold X src12_1; omega]
  exact liftAffine (z:=84142880492674351104) p (by decide) (by decide) j

theorem path12_2_left (j : Nat) :
    Path (Y (src12_1 j)) 0 (362657+757285924434069159936*j) 0 0 "" := by
  have p : Path 362657 0 362657 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (src12_1 j)=362657+757285924434069159936*j by unfold Y src12_1; omega]
  exact liftAffine (z:=757285924434069159936) p (by decide) (by decide) j

theorem path12_2_right (j : Nat) :
    Path (Y (base12 j)) 18 (362657+757285924434069159936*j) 10 883784 "EEEOOOOOEOEOEEOOEO" := by
  have p : Path 1609976 18 362657 10 883784 "EEEOOOOOEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (base12 j)=1609976+3361919107433565782016*j by unfold Y base12; omega]
  exact liftAffine (z:=12824703626379264) p (by decide) (by decide) j

theorem edge12 (h : Leaves) (j : Nat) : Transfer (base12 j) := by
  have psrc12_0 : Transfer (src12_0 j) := by
    apply leaf h <;> unfold src12_0 <;> omega
  have psrc12_1 : Transfer (src12_1 j) := by
    apply leaf h <;> unfold src12_1 <;> omega
  intro hx
  have hx0 := (meeting (path12_0_left j) (path12_0_right j)).mp hx
  have hy0 := psrc12_0 hx0
  have hx1 := (meeting (path12_1_left j) (path12_1_right j)).mp hy0
  have hy1 := psrc12_1 hx1
  exact (meeting (path12_2_left j) (path12_2_right j)).mp hy1

def base88 (j : Nat) := 22360+46693320936577302528*j
def src88_0 (j : Nat) := 119257+249031044995078946816*j
def src88_1 (j : Nat) := 536659+1120639702477855260672*j

theorem path88_0_left (j : Nat) :
    Path (X (base88 j)) 2 (50312+105059972107298930688*j) 1 2 "EO" := by
  have p : Path 67082 2 50312 1 2 "EO" := by
    unfold Path
    decide +kernel
  rw [show X (base88 j)=67082+140079962809731907584*j by unfold X base88; omega]
  exact liftAffine (z:=35019990702432976896) p (by decide) (by decide) j

theorem path88_0_right (j : Nat) :
    Path (X (src88_0 j)) 6 (50312+105059972107298930688*j) 2 11 "OEEOEE" := by
  have p : Path 357773 6 50312 2 11 "OEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (src88_0 j)=357773+747093134985236840448*j by unfold X src88_0; omega]
  exact liftAffine (z:=11673330234144325632) p (by decide) (by decide) j

theorem path88_1_left (j : Nat) :
    Path (Y (src88_0 j)) 5 (2716841+5673238493794142257152*j) 3 19 "OOOEE" := by
  have p : Path 3219959 5 2716841 3 19 "OOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src88_0 j)=3219959+6723838214867131564032*j by unfold Y src88_0; omega]
  exact liftAffine (z:=210119944214597861376) p (by decide) (by decide) j

theorem path88_1_right (j : Nat) :
    Path (X (src88_1 j)) 4 (2716841+5673238493794142257152*j) 3 23 "OOEO" := by
  have p : Path 1609979 4 2716841 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (src88_1 j)=1609979+3361919107433565782016*j by unfold X src88_1; omega]
  exact liftAffine (z:=210119944214597861376) p (by decide) (by decide) j

theorem path88_2_left (j : Nat) :
    Path (Y (src88_1 j)) 7 (339605+709154811724267782144*j) 1 1 "OEEEEEE" := by
  have p : Path 14489813 7 339605 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src88_1 j)=14489813+30257271966902092038144*j by unfold Y src88_1; omega]
  exact liftAffine (z:=236384937241422594048) p (by decide) (by decide) j

theorem path88_2_right (j : Nat) :
    Path (Y (base88 j)) 4 (339605+709154811724267782144*j) 2 20 "EEOO" := by
  have p : Path 603740 4 339605 2 20 "EEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (base88 j)=603740+1260719665287587168256*j by unfold Y base88; omega]
  exact liftAffine (z:=78794979080474198016) p (by decide) (by decide) j

theorem edge88 (h : Leaves) (j : Nat) : Transfer (base88 j) := by
  have psrc88_0 : Transfer (src88_0 j) := by
    apply leaf h <;> unfold src88_0 <;> omega
  have psrc88_1 : Transfer (src88_1 j) := by
    apply leaf h <;> unfold src88_1 <;> omega
  intro hx
  have hx0 := (meeting (path88_0_left j) (path88_0_right j)).mp hx
  have hy0 := psrc88_0 hx0
  have hx1 := (meeting (path88_1_left j) (path88_1_right j)).mp hy0
  have hy1 := psrc88_1 hx1
  exact (meeting (path88_2_left j) (path88_2_right j)).mp hy1


theorem rescue12 (l : Leaves) (j z : Nat) (eq : 9+72*j=aQ z) :
    Transfer (12+96*j) := by
  rw [show 12+96*j=base12 z by unfold base12; unfold aQ at eq; omega]
  exact edge12 l z

theorem rescue88 (l : Leaves) (j z : Nat) (eq : 177+192*j=aQ z) :
    Transfer (88+96*j) := by
  rw [show 88+96*j=base88 z by unfold base88; unfold aQ at eq; omega]
  exact edge88 l z

end Base0Q12H3Alt
