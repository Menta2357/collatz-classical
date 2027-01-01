import CoberturaInverted

namespace Base0Length32

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock

def parameter (r : Nat) := 14904543978584+2^44*r
def original (r : Nat) := 12124+24576*parameter r
def smallerIndex (r : Nat) := 5116+10368*parameter r
def destinationParameter (r : Nat) := 201211343710890+237494511599616*r
def endpointY (r : Nat) := 48894356521746431+57711166318706688*r
def endpointX (r : Nat) := 127163962857464633+150094635296999121*r

def Book (n z clock odd cost : Nat) : Prop :=
  orbit n clock=z ∧ oddCount n clock=odd ∧ additive n clock=cost

theorem Book.affine {n z clock odd cost : Nat} (book : Book n z clock odd cost) :
    2^clock*z=3^odd*n+cost := by
  have eq := exact_book n clock
  rw [book.1,book.2.1,book.2.2] at eq
  exact eq

private theorem liftBook {n z clock odd cost : Nat}
    (book : Book n z clock odd cost) (q : Nat) :
    Book (n+2^clock*q) (z+3^odd*q) clock odd cost := by
  obtain ⟨step,count,add⟩ := cylinder n clock q
  exact ⟨by simpa only [book.1,book.2.1] using step,
    count.trans book.2.1,add.trans book.2.2⟩

theorem matchesOriginalCarril (r : Nat) : original r=28+192*(63+128*parameter r) := by
  unfold original
  omega

theorem exactDestination (r : Nat) :
    smallerIndex r=508+768*destinationParameter r ∧
    smallerIndex r=124+192*(2+4*destinationParameter r) := by
  unfold smallerIndex parameter destinationParameter
  simp only [Nat.reducePow]
  constructor <;> omega

theorem priceAtOriginal (r : Nat) :
    0<Y (smallerIndex r) ∧ Y (smallerIndex r)<Y (original r) ∧
      Y (smallerIndex r)%27=20 ∧ (smallerIndex r+2)=2*(255+384*destinationParameter r) ∧
        (255+384*destinationParameter r)%2=1 := by
  have hd := (exactDestination r).1
  unfold Y original smallerIndex at *
  omega

private theorem yuEntry (r : Nat) : Y (original r)=9889939966077697736+2^14*(712483534798848*r) := by
  unfold Y original parameter
  simp only [Nat.reducePow]
  omega

private theorem ywEntry (r : Nat) : Y (smallerIndex r)=4172318423189028776+2^8*(19237055439568896*r) := by
  unfold Y smallerIndex parameter
  simp only [Nat.reducePow]
  omega

private theorem xuEntry (r : Nat) : X (original r)=1098882218453077526+2^57*(9*r) := by
  unfold X original parameter
  simp only [Nat.reducePow]
  omega

private theorem xwEntry (r : Nat) : X (smallerIndex r)=463590935909892086+2^51*(243*r) := by
  unfold X smallerIndex parameter
  simp only [Nat.reducePow]
  omega

set_option maxRecDepth 24000 in
theorem originalYBook (r : Nat) : Book (Y (original r)) (endpointY r) 14 4 8888 := by
  have base : Book 9889939966077697736 48894356521746431 14 4 8888 := by unfold Book; decide
  rw [yuEntry,endpointY]
  simpa only [←Nat.mul_assoc,Nat.reducePow] using liftBook base (712483534798848*r)

set_option maxRecDepth 24000 in
theorem smallerYBook (r : Nat) : Book (Y (smallerIndex r)) (endpointY r) 8 1 8 := by
  have base : Book 4172318423189028776 48894356521746431 8 1 8 := by unfold Book; decide
  rw [ywEntry,endpointY]
  simpa only [←Nat.mul_assoc,Nat.reducePow] using liftBook base (19237055439568896*r)

set_option maxRecDepth 24000 in
theorem originalXBook (r : Nat) : Book (X (original r)) (endpointX r) 57 34 649367149337946682 := by
  have base : Book 1098882218453077526 127163962857464633 57 34 649367149337946682 := by
    unfold Book
    decide
  rw [xuEntry,endpointX]
  simpa only [←Nat.mul_assoc,Nat.reducePow] using liftBook base (9*r)

set_option maxRecDepth 24000 in
theorem smallerXBook (r : Nat) : Book (X (smallerIndex r)) (endpointX r) 51 31 7231715369690542 := by
  have base : Book 463590935909892086 127163962857464633 51 31 7231715369690542 := by
    unfold Book
    decide
  rw [xwEntry,endpointX]
  simpa only [←Nat.mul_assoc,Nat.reducePow] using liftBook base (243*r)

private theorem convergesOfBook {n z clock odd cost : Nat} (book : Book n z clock odd cost) :
    Converges n ↔ Converges z := by
  rw [←book.1]
  exact (converges_shift n clock).symm

theorem sameTransfer (r : Nat) : Transfer (original r) ↔ Transfer (smallerIndex r) := by
  have xEq := (convergesOfBook (originalXBook r)).trans (convergesOfBook (smallerXBook r)).symm
  have yEq := (convergesOfBook (originalYBook r)).trans (convergesOfBook (smallerYBook r)).symm
  unfold Transfer
  rw [xEq,yEq]

/-- Admission is at rank one, encoded as `i % 4 = 0`. -/
theorem originalConvergesUnderRankOneMinimum (r : Nat)
    (smaller : ∀ i : Nat, i%4=0 → Y i<Y (original r) → Converges (Y i)) :
    Converges (Y (original r)) := by
  have rank : smallerIndex r%4=0 := by rw [(exactDestination r).1]; omega
  have yEq := (convergesOfBook (originalYBook r)).trans (convergesOfBook (smallerYBook r)).symm
  exact yEq.mpr (smaller _ rank (priceAtOriginal r).2.1)

def phaseTwo (s : Nat) := 508+768*s
def inverseIndex (s : Nat) := 53+81*s

theorem phaseTwoBooks (s : Nat) :
    Book (X (phaseTwo s)) (Y (inverseIndex s)) 8 5 638 ∧
    Book (Y (phaseTwo s)) (X (inverseIndex s)) 8 1 8 := by
  have xb : Book 1526 1451 8 5 638 := by unfold Book; decide
  have yb : Book 13736 161 8 1 8 := by unfold Book; decide
  have xIn : X (phaseTwo s)=1526+2^8*(9*s) := by unfold X phaseTwo; simp only [Nat.reducePow]; omega
  have yIn : Y (phaseTwo s)=13736+2^8*(81*s) := by unfold Y phaseTwo; simp only [Nat.reducePow]; omega
  have yOut : Y (inverseIndex s)=1451+2187*s := by unfold Y inverseIndex; omega
  have xOut : X (inverseIndex s)=161+243*s := by unfold X inverseIndex; omega
  rw [xIn,yIn,yOut,xOut]
  simpa only [←Nat.mul_assoc,Nat.reducePow,Nat.pow_one] using
    And.intro (liftBook xb (9*s)) (liftBook yb (81*s))

theorem phaseTwoTransfer (s : Nat) :
    Transfer (phaseTwo s) ↔ (Converges (Y (inverseIndex s)) → Converges (X (inverseIndex s))) := by
  unfold Transfer
  rw [convergesOfBook (phaseTwoBooks s).1,convergesOfBook (phaseTwoBooks s).2]

theorem historicTransferIffInverse (r : Nat) :
    Transfer (original r) ↔
      (Converges (Y (inverseIndex (destinationParameter r))) →
        Converges (X (inverseIndex (destinationParameter r)))) := by
  have h := sameTransfer r
  rw [(exactDestination r).1] at h
  exact h.trans (phaseTwoTransfer (destinationParameter r))

end Base0Length32
