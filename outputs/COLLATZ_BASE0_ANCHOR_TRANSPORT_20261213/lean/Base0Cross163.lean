import Base0AnchorM2

namespace Base0Cross163
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Anchor45 Base0Return45
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def t163 (j : Nat) := 2361183241434822606685+2361183241434822606848*j
def target163 (j : Nat) := 27670116110564327422+27670116110564327424*j
def m2Index (j : Nat) := 25165823+25165824*j

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meet {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem LFrom (j : Nat) :
    Path (L (t163 j)) 64 (518727059586428962142+518727059586428962176*j) 26 33376233152551096544 "EEEEEOEOEEOEEOEOOEOEOEOEOEEOEEEOOEEEOOEEOEOEOEEOEEEEOEEOOOEOOOEE" := by
  have book : Path 3764488749034090682757849632 64 518727059586428962142 26 33376233152551096544 "EEEEEOEOEEOEEOEOOEOEOEOEOEEOEEEOOEEEOOEEOEOEOEEOEEEEOEEOOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show L (t163 j)=3764488749034090682757849632+3764488749034090683017723904*j by unfold L t163; omega]
  exact liftAffine (z:=204073344) book (by decide) (by decide) j

theorem LTo (j : Nat) :
    Path (L (target163 j)) 56 (518727059586428962142+518727059586428962176*j) 25 251425810250674343 "OOEEOOOEOEEEOEEOEOOOEEEEEEEEEEEOEOOEOOEEEEOEOEOOOOEOOOEE" := by
  have book : Path 44115102527743250188425683 56 518727059586428962142 25 251425810250674343 "OOEEOOOEOEEEOEEOEOOOEEEEEEEEEEEOEOOEOOEEEEOEOEOOOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show L (target163 j)=44115102527743250188425683+44115102527743250191613952*j by unfold L target163; omega]
  exact liftAffine (z:=612220032) book (by decide) (by decide) j

theorem SFrom (j : Nat) :
    Path (S (t163 j)) 71 (109418989131512359202+109418989131512359209*j) 33 1306984743089923525516 "EEOOOOOEEOEEEEOOOOOEEEOEOEEEOEOEEOEOEEOEEOOEOEEEOEOOOEOOEOEOOEEEOEEOOEE" := by
  have book : Path 46475169741161613367380860 71 109418989131512359202 33 1306984743089923525516 "EEOOOOOEEOEEEEOOOOOEEEOEOEEEOEOEEOEOEEOEEOOEOEEEOEOOOEOOEOEOOEEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show S (t163 j)=46475169741161613367380860+46475169741161613370589184*j by unfold S t163; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem STo (j : Nat) :
    Path (S (target163 j)) 63 (109418989131512359202+109418989131512359209*j) 32 8373123395413882945 "OOOOOOEEEEOOEOEEOOEEOOOEOEEOEOEEOEOEOOOEOOOOOEOOEEEEEOEEEEEEOEO" := by
  have book : Path 544630895404237656647231 63 109418989131512359202 32 8373123395413882945 "OOOOOOEEEEOOEOEEOOEEOOOEOEEOEOEEOEOEOOOEOOOOOEOOEEEEEOEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show S (target163 j)=544630895404237656647231+544630895404237656686592*j by unfold S target163; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem targetSmaller (j : Nat) : target163 j < t163 j := by
  unfold target163 t163
  omega

theorem targetIsM2 (j : Nat) : target163 j = Base0AnchorM2.tM2 (m2Index j) := by
  unfold target163 Base0AnchorM2.tM2 m2Index
  omega

theorem priceSmaller (j : Nat) : originalA (target163 j) < originalA (t163 j) := by
  have lower := targetSmaller j
  unfold originalA
  omega

theorem bridge (j : Nat) (target : I (target163 j)) : I (t163 j) := by
  intro hL
  have hLt := meet (LFrom j) (LTo j) hL
  have hSt := target hLt
  exact meet (STo j) (SFrom j) hSt

theorem crossI (j : Nat) (small : SmallIH (originalA (t163 j))) :
    I (t163 j) := by
  have localIH : SmallIH (originalA (target163 j)) := by
    intro i hi odd eligible phase direct
    exact small i (by have h := priceSmaller j; omega) odd eligible phase direct
  have targetI : I (target163 j) := by
    rw [targetIsM2 j]
    apply Base0AnchorM2.anchorI (m2Index j)
    rw [← targetIsM2 j]
    exact localIH
  exact bridge j targetI

theorem crossTransfer (j : Nat) (small : SmallIH (originalA (t163 j))) :
    Transfer (originalA (t163 j)) :=
  Base0Cuts34.finishFromI small (crossI j small)

end Base0Cross163
