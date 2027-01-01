import Base0Return45

namespace Base0Cuts34
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Anchor45 Base0Return45
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meet {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

private theorem eligibleOdd {i : Nat} (three : (i+1)%3≠0)
    (reserve : (i+1)%8192≠0)
    (oneGuard : ∀ b, i=4*b+1 → (81*b+25)%32≠0)
    (odd : i%2=1) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩; omega
  · rintro ⟨m, hm⟩; omega
  · rintro (⟨b,_,_,entry,_,_⟩ | ⟨b,k,d,entry,book,_⟩)
    · omega
    · have blocked := oneGuard b entry
      rw [Nat.mul_assoc] at book
      omega

theorem finishFromI {t : Nat} (small : SmallIH (originalA t))
    (bridge : I t) : Transfer (originalA t) := by
  intro hx
  have hL : Converges (L t) := (pathConv (originalA_to_L t)).mp hx
  have hS : Converges (S t) := bridge hL
  have hXb : Converges (X (originalB t)) :=
    (pathConv (originalB_to_S t)).mpr hS
  have hYb : Converges (Y (originalB t)) := (originalB_paid t small) hXb
  exact (pathConv (originalY_to_B t)).mpr hYb

theorem cut3L (j : Nat) :
    Path (L (3+649037107316853453566312041152512*j)) 109 (314+67585198634817523235520443624317923*j) 60 1026074326369658204535761047618222 "EOEOOEOOOEEOOEOEEOEOOOOEOOEOOOEEOOEOOOEOOOOEOEOEEEEOOEEOEOEOEOEEOEOOOEOEEOEOOOOOEOEOEOEOOEEOEEEOEEEOOOEEOOEEO" := by
  have book : Path 4783346 109 314 60 1026074326369658204535761047618222 "EOEOOEOOOEEOOEOEEOEOOOOEOOEOOOEEOOEOOOEOOOOEOEOEEEEOOEEOEOEOEOEEOEOOOEOEEOEOOOOOEOEOEOEOOEEOEEEOEEEOOOEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show L (3+649037107316853453566312041152512*j)=4783346+1034774788048727748650203312386396389376*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem cut3X (j : Nat) :
    Path (X (2463+532291557638234438606071662750203904*j)) 106 (314+67585198634817523235520443624317923*j) 64 96349346404538278371584996360225 "OOOOOEEOEOEEOOEOEOOEEEOEOOOOOOEOEOOOOOOEOOEOEOOOEEOEEEOOOOEOOOOOEOOOEOOOEEOEOEEOOOEOOOOEEEEOOOOOEEEOEOEEEE" := by
  have book : Path 7391 106 314 64 96349346404538278371584996360225 "OOOOOEEOEOEEOOEOEOOEEEOEOOOOOOEOEOOOOOOEOOEOEOOOEEOEEEOOOOEOOOOOEOOOEOOOEEOEOEEOOOEOOOOEEEEOOOOOEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (2463+532291557638234438606071662750203904*j)=7391+1596874672914703315818214988250611712*j by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem cut3S (j : Nat) :
    Path (S (3+649037107316853453566312041152512*j)) 51 (1+178032235349827354746712718573568*j) 22 398622719535362 "EOOOEEEOEOOOOOOOEOEOEEOOEEOEEEEEEEEEOEEEOOOEOEEOEEE" := by
  have book : Path 59054 51 1 22 398622719535362 "EOOOEEEOEOOOOOOOEOEOEEOOEEOEEEEEEEEEOEEEOOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show S (3+649037107316853453566312041152512*j)=59054+12774997383317626526545719906004893696*j by unfold S; omega]
  exact liftAffine (z:=5673238493794142257152) book (by decide) (by decide) j

theorem cut3Y (j : Nat) :
    Path (Y (2463+532291557638234438606071662750203904*j)) 48 (1+178032235349827354746712718573568*j) 20 49530591571735 "OEOOEEEEEEEOEEOEOOOEEOEOEEOOEOOEEEOOEEOOEOEEOEEE" := by
  have book : Path 66521 48 1 20 49530591571735 "OEOOEEEEEEEOEEOEOOOEEOEOEEOOEOOEEEOOEEOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2463+532291557638234438606071662750203904*j)=66521+14371872056232329842363934894255505408*j by unfold Y; omega]
  exact liftAffine (z:=51059146444147280314368) book (by decide) (by decide) j

private theorem eligibleU3 (j : Nat) : Eligible0 (2463+532291557638234438606071662750203904*j) := by
  apply eligibleOdd
  · omega
  · omega
  · intro b eq; omega
  · omega

theorem payU3 (j : Nat)
    (small : SmallIH (originalA (3+649037107316853453566312041152512*j))) :
    Transfer (2463+532291557638234438606071662750203904*j) := by
  by_cases direct : Base0Direct27.Direct (2463+532291557638234438606071662750203904*j)
  · exact Base0Direct27.transfer (2463+532291557638234438606071662750203904*j) direct
  · exact small (2463+532291557638234438606071662750203904*j) (by unfold originalA; omega) (by omega)
      (eligibleU3 j) (by omega) direct

theorem cut3I (j : Nat)
    (small : SmallIH (originalA (3+649037107316853453566312041152512*j))) :
    I (3+649037107316853453566312041152512*j) := by
  intro hL
  have hXu := meet (cut3L j) (cut3X j) hL
  have hYu := (payU3 j small) hXu
  exact meet (cut3Y j) (cut3S j) hYu

theorem cut3Transfer (j : Nat)
    (small : SmallIH (originalA (3+649037107316853453566312041152512*j))) :
    Transfer (originalA (3+649037107316853453566312041152512*j)) :=
  finishFromI small (cut3I j small)

theorem cut4L (j : Nat) :
    Path (L (4+1152921504606846976*j)) 60 (380+109418989131512359209*j) 29 408341572285853153 "OEEEOEEEOOOEEEOOOOOOOEEEEEEOEEEOOOOOOOEOOEOEEOEEOEOEOEOEEOEE" := by
  have book : Path 6377669 60 380 29 408341572285853153 "OEEEOEEEOOOEEEOOOOOOOEEEEEEOEEEOOOOOOOEOOEOEEOEEOEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show L (4+1152921504606846976*j)=6377669+1838129271989302091317248*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem cut4X (j : Nat) :
    Path (X (435+126214320739011526656*j)) 43 (380+109418989131512359209*j) 26 20296710813037 "OOEOOOOOOEOOOOOOEOEEEOEOOEOOEEEOEEOEEOOEOEO" := by
  have book : Path 1307 43 380 26 20296710813037 "OOEOOOOOOEOOOOOOEOEEEOEOOEOOEEEOEEOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (435+126214320739011526656*j)=1307+378642962217034579968*j by unfold X; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem cut4S (j : Nat) :
    Path (S (4+1152921504606846976*j)) 53 (1+237186584173035648*j) 23 1594647783439493 "OEOEEOEOEOEOOOOOOOEOEOEEOOEEOEEEEEEEEEOEEEOOOEOEEOEEE" := by
  have book : Path 78737 53 1 23 1594647783439493 "OEOEEOEOEOEOOOOOOOEOEOEEOOEEOEEEEEEEEEOEEEOOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show S (4+1152921504606846976*j)=78737+22692953975176569028608*j by unfold S; omega]
  exact liftAffine (z:=2519424) book (by decide) (by decide) j

theorem cut4Y (j : Nat) :
    Path (Y (435+126214320739011526656*j)) 36 (1+237186584173035648*j) 14 12447846451 "OEEEEOOOOEEOEEEEOOEEEOEEEOOOEOEEOEEE" := by
  have book : Path 11765 36 1 14 12447846451 "OEEEEOOOOEEOEEEEOOEEEOEEEOOOEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (435+126214320739011526656*j)=11765+3407786659953311219712*j by unfold Y; omega]
  exact liftAffine (z:=49589822592) book (by decide) (by decide) j

private theorem eligibleU4 (j : Nat) : Eligible0 (435+126214320739011526656*j) := by
  apply eligibleOdd
  · omega
  · omega
  · intro b eq; omega
  · omega

theorem payU4 (j : Nat)
    (small : SmallIH (originalA (4+1152921504606846976*j))) :
    Transfer (435+126214320739011526656*j) := by
  by_cases direct : Base0Direct27.Direct (435+126214320739011526656*j)
  · exact Base0Direct27.transfer (435+126214320739011526656*j) direct
  · exact small (435+126214320739011526656*j) (by unfold originalA; omega) (by omega)
      (eligibleU4 j) (by omega) direct

theorem cut4I (j : Nat)
    (small : SmallIH (originalA (4+1152921504606846976*j))) :
    I (4+1152921504606846976*j) := by
  intro hL
  have hXu := meet (cut4L j) (cut4X j) hL
  have hYu := (payU4 j small) hXu
  exact meet (cut4Y j) (cut4S j) hYu

theorem cut4Transfer (j : Nat)
    (small : SmallIH (originalA (4+1152921504606846976*j))) :
    Transfer (originalA (4+1152921504606846976*j)) :=
  finishFromI small (cut4I j small)

end Base0Cuts34
