import Base0Cuts34

namespace Base0AnchorM2
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Anchor45 Base0Return45
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def tM2 (j : Nat) := 1099511627774+1099511627776*j
def uM2 (j : Nat) := 609359740009389+609359740010496*j

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meet {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem m2L (j : Nat) :
    Path (L (tM2 j)) 40 (68630377364759+68630377364883*j) 16 905084271725 "OOEEOOOEOEEEOEEOEOOOEEEEEEEEEEEOEOOEOOEE" := by
  have book : Path 1752976676927527379 40 68630377364759 16 905084271725 "OOEEOOOEOEEEOEEOEOOOEEEEEEEEEEEOEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show L (tM2 j)=1752976676927527379+1752976676930715648*j by unfold L tM2; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem m2X (j : Nat) :
    Path (X (uM2 j)) 19 (68630377364759+68630377364883*j) 9 316165 "OEOOOEOEOOEEOEEEEEO" := by
  have book : Path 1828079220028169 19 68630377364759 9 316165 "OEOOOEOEOOEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (uM2 j)=1828079220028169+1828079220031488*j by unfold X uM2; omega]
  exact liftAffine (z:=3486784401) book (by decide) (by decide) j

theorem m2S (j : Nat) :
    Path (S (tM2 j)) 38 (823564528377101+823564528378596*j) 21 787491542003 "OOOOOOEEEEOOEOEEOOEEOOOEOEEOEOEEOEOEOO" := by
  have book : Path 21641687369475647 38 823564528377101 21 787491542003 "OOOOOOEEEEOOEOEEOOEEOOOEOEEOEOEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show S (tM2 j)=21641687369475647+21641687369515008*j by unfold S tM2; omega]
  exact liftAffine (z:=78732) book (by decide) (by decide) j

theorem m2Y (j : Nat) :
    Path (Y (uM2 j)) 17 (823564528377101+823564528378596*j) 8 17869 "OOEEOOOOOEEEOEEEE" := by
  have book : Path 16452712980253523 17 823564528377101 8 17869 "OOEEOOOOOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (uM2 j)=16452712980253523+16452712980283392*j by unfold Y uM2; omega]
  exact liftAffine (z:=125524238436) book (by decide) (by decide) j

private theorem eligibleU (j : Nat) : Eligible0 (uM2 j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    unfold uM2 at hm
    omega
  · rintro ⟨m, hm⟩
    unfold uM2 at hm
    omega
  · rintro (⟨b,_,_,entry,_,_⟩ | ⟨b,k,d,entry,book,_⟩)
    · unfold uM2 at entry
      omega
    · have blocked : (81*b+25)%32≠0 := by
        unfold uM2 at entry
        omega
      rw [Nat.mul_assoc] at book
      omega

theorem payU (j : Nat) (small : SmallIH (originalA (tM2 j))) :
    Transfer (uM2 j) := by
  by_cases direct : Base0Direct27.Direct (uM2 j)
  · exact Base0Direct27.transfer (uM2 j) direct
  · exact small (uM2 j) (by unfold uM2 tM2 originalA; omega)
      (by unfold uM2; omega) (eligibleU j) (by unfold uM2; omega) direct

theorem anchorI (j : Nat) (small : SmallIH (originalA (tM2 j))) :
    I (tM2 j) := by
  intro hL
  have hXu := meet (m2L j) (m2X j) hL
  have hYu := (payU j small) hXu
  exact meet (m2Y j) (m2S j) hYu

theorem anchorTransfer (j : Nat) (small : SmallIH (originalA (tM2 j))) :
    Transfer (originalA (tM2 j)) :=
  Base0Cuts34.finishFromI small (anchorI j small)

end Base0AnchorM2
