import Base0Length32
import NexoRegion

namespace Base0Length32MinimalFailure

open CollatzCharacterBridge.CoberturaInverted
open CollatzCharacterBridge.CoberturaV4Kernel (IH)
open TerrasClock
open Base0Length32

private theorem affineBook {n z clock odd cost : Nat}
    (base : Book n z clock odd cost) (q : Nat) :
    Book (n+2^clock*q) (z+3^odd*q) clock odd cost := by
  obtain ⟨step,count,add⟩ := cylinder n clock q
  exact ⟨by simpa only [base.1,base.2.1] using step,
    count.trans base.2.1,add.trans base.2.2⟩

private theorem closeBySmallerTransfer {w v Z K n a b k o p c d e : Nat}
    (ih : IH w) (lower : v<w)
    (target : Book (Y w) Z n o c) (source : Book (Y v) Z a p d)
    (antecedent : Book (X v) K b k e) (known : Converges K) : Converges (Y w) := by
  have targetShift := converges_shift (Y w) n
  have sourceShift := converges_shift (Y v) a
  have antecedentShift := converges_shift (X v) b
  rw [target.1] at targetShift
  rw [source.1] at sourceShift
  rw [antecedent.1] at antecedentShift
  exact targetShift.mp (sourceShift.mpr (ih v lower (antecedentShift.mp known)))

/-- Source and antecedent books for `s = 0 (mod 3)` in `w = 508+768*s`. -/
theorem phaseZeroBooks (q : Nat) :
    Book (Y (phaseTwo (3*q))) (161+729*q) 8 1 8 ∧
    Book (Y (1+8*q)) (161+729*q) 3 3 19 ∧
    Book (X (1+8*q)) (2+9*q) 3 1 1 := by
  have phase := (phaseTwoBooks (3*q)).2
  have endpoint : X (inverseIndex (3*q))=161+729*q := by unfold X inverseIndex; omega
  have yb : Book 47 161 3 3 19 := by unfold Book; decide
  have xb : Book 5 2 3 1 1 := by unfold Book; decide
  have yIn : Y (1+8*q)=47+2^3*(27*q) := by unfold Y; simp only [Nat.reducePow]; omega
  have xIn : X (1+8*q)=5+2^3*(3*q) := by unfold X; simp only [Nat.reducePow]; omega
  refine ⟨endpoint ▸ phase,?_,?_⟩
  · rw [yIn]
    simpa only [←Nat.mul_assoc,Nat.reducePow] using affineBook yb (27*q)
  · rw [xIn]
    simpa only [←Nat.mul_assoc,Nat.pow_one] using affineBook xb (3*q)

theorem convergesPhaseZero (q : Nat) (ih : IH (phaseTwo (3*q))) :
    Converges (Y (phaseTwo (3*q))) := by
  obtain ⟨target,source,antecedent⟩ := phaseZeroBooks q
  have lower : 1+8*q < phaseTwo (3*q) := by unfold phaseTwo; omega
  have small : Converges (2+9*q) := by
    by_cases zero : q=0
    · subst q
      exact ⟨1,by decide⟩
    · apply CollatzCharacterBridge.NexoRegion.converges_of_le ih
      · omega
      · unfold phaseTwo
        omega
  exact closeBySmallerTransfer ih lower target source antecedent small

/-- Source and antecedent books for `s = 2 (mod 3)` in `w = 508+768*s`. -/
theorem phaseLastBooks (q : Nat) :
    Book (Y (phaseTwo (2+3*q))) (647+729*q) 8 1 8 ∧
    Book (Y (226+256*q)) (647+729*q) 8 3 338 ∧
    Book (X (226+256*q)) (8+9*q) 8 1 8 := by
  have phase := (phaseTwoBooks (2+3*q)).2
  have endpoint : X (inverseIndex (2+3*q))=647+729*q := by unfold X inverseIndex; omega
  have yb : Book 6122 647 8 3 338 := by unfold Book; decide
  have xb : Book 680 8 8 1 8 := by unfold Book; decide
  have yIn : Y (226+256*q)=6122+2^8*(27*q) := by unfold Y; simp only [Nat.reducePow]; omega
  have xIn : X (226+256*q)=680+2^8*(3*q) := by unfold X; simp only [Nat.reducePow]; omega
  refine ⟨endpoint ▸ phase,?_,?_⟩
  · rw [yIn]
    simpa only [←Nat.mul_assoc,Nat.reducePow] using affineBook yb (27*q)
  · rw [xIn]
    simpa only [←Nat.mul_assoc,Nat.pow_one] using affineBook xb (3*q)

theorem convergesPhaseLast (q : Nat) (ih : IH (phaseTwo (2+3*q))) :
    Converges (Y (phaseTwo (2+3*q))) := by
  obtain ⟨target,source,antecedent⟩ := phaseLastBooks q
  have lower : 226+256*q < phaseTwo (2+3*q) := by unfold phaseTwo; omega
  have small : Converges (8+9*q) := by
    apply CollatzCharacterBridge.NexoRegion.converges_of_le ih
    · omega
    · unfold phaseTwo
      omega
  exact closeBySmallerTransfer ih lower target source antecedent small

theorem historicalDestinationConverges (r : Nat) (ih : IH (smallerIndex r)) :
    Converges (Y (smallerIndex r)) := by
  let q := 67070447903630+79164837199872*r
  have phase : destinationParameter r=3*q := by unfold destinationParameter q; omega
  have eq : smallerIndex r=phaseTwo (3*q) := by
    rw [←phase]
    exact (exactDestination r).1
  rw [eq] at ih ⊢
  exact convergesPhaseZero q ih

theorem historicalDestinationTransfer (r : Nat) (ih : IH (smallerIndex r)) :
    Transfer (smallerIndex r) := by
  intro _
  exact historicalDestinationConverges r ih

theorem historicalOriginalConverges (r : Nat) (ih : IH (original r)) :
    Converges (Y (original r)) := by
  have price := (priceAtOriginal r).2.1
  have lower : smallerIndex r<original r := by unfold Y at price; omega
  have destination := historicalDestinationConverges r (fun j hj => ih j (Nat.lt_trans hj lower))
  have shared := (converges_shift (Y (smallerIndex r)) 8).mpr destination
  rw [(smallerYBook r).1] at shared
  apply (converges_shift (Y (original r)) 14).mp
  rwa [(originalYBook r).1]

theorem excludesLeastTransferFailure (r : Nat) (ih : IH (original r)) :
    Transfer (original r) := by
  intro _
  exact historicalOriginalConverges r ih

end Base0Length32MinimalFailure
