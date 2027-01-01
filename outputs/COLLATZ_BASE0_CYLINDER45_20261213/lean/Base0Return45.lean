import Base0Anchor45

namespace Base0Return45
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Anchor45
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def SmallIH (bound : Nat) : Prop :=
  ∀ i, i<bound → i%2=1 → Eligible0 i → i%32≠15 →
    ¬Base0Direct27.Direct i → Transfer i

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

private theorem pay (small : SmallIH bound) {i : Nat}
    (below : i<bound) (eligible : Eligible0 i) (phase : i%32≠15)
    (odd : i%2=1) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · exact small i below odd eligible phase direct

def c1 (j : Nat) := 6227829+51018336*j
def c2 (j : Nat) := 36864031+301989888*j
def c3 (j : Nat) := 49152039+402653184*j

theorem lowL0 (j : Nat) :
    Path (L (250+2048*j)) 11 (15764195+129140163*j) 4 73 "OOOEOEEEEEE" := by
  have book : Path 398581127 11 15764195 4 73 "OOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show L (250+2048*j) = 398581127+3265173504*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem lowR0 (j : Nat) :
    Path (X (6227829+51018336*j)) 5 (15764195+129140163*j) 3 37 "OEOEO" := by
  have book : Path 18683489 5 15764195 3 37 "OEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (6227829+51018336*j) = 18683489+153055008*j by unfold X; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem lowL1 (j : Nat) :
    Path (Y (6227829+51018336*j)) 5 (141877747+1162261467*j) 3 23 "OOEOE" := by
  have book : Path 168151403 5 141877747 3 23 "OOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (6227829+51018336*j) = 168151403+1377495072*j by unfold Y; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem lowR1 (j : Nat) :
    Path (X (36864031+301989888*j)) 25 (141877747+1162261467*j) 16 155754209 "OOOOOEEEOOEOOOEEOOEOOOEOE" := by
  have book : Path 110592095 25 141877747 16 155754209 "OOOOOEEEOOEOOOEEOOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (36864031+301989888*j) = 110592095+905969664*j by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem lowL2 (j : Nat) :
    Path (Y (36864031+301989888*j)) 25 (5254733+43046721*j) 11 60095677 "OEOOEEEOEEEEOEOOOEEEEOOEO" := by
  have book : Path 995328857 25 5254733 11 60095677 "OEOOEEEOEEEEOEOOOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (36864031+301989888*j) = 995328857+8153726976*j by unfold Y; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem lowR2 (j : Nat) :
    Path (X (49152039+402653184*j)) 27 (5254733+43046721*j) 14 278469313 "OOOEEOEEEOOEEOOEOOOEEEEOOEO" := by
  have book : Path 147456119 27 5254733 14 278469313 "OOOEEOEEEOOEEOOEOOOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (49152039+402653184*j) = 147456119+1207959552*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem lowL3 (j : Nat) :
    Path (Y (49152039+402653184*j)) 27 (194620+1594323*j) 9 45071501 "OEOEEEOOOEEEEEEEEOEOOEEEEOE" := by
  have book : Path 1327105073 27 194620 9 45071501 "OEOEEEOOOEEEEEEEEOEOOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (49152039+402653184*j) = 1327105073+10871635968*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem lowR3 (j : Nat) :
    Path (S (250+2048*j)) 11 (194620+1594323*j) 4 605 "OOEEOEEEEOE" := by
  have book : Path 4920755 11 194620 4 605 "OOEEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show S (250+2048*j) = 4920755+40310784*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

private theorem eligibleC1 (j : Nat) : Eligible0 (c1 j) := by
  apply eligibleOdd
  · unfold c1; omega
  · unfold c1; omega
  · intro b eq; unfold c1 at eq; omega
  · unfold c1; omega

private theorem payC1 (j : Nat) (small : SmallIH (45+196608*(250+2048*j))) : Transfer (c1 j) := by
  apply pay small
  · unfold c1; omega
  · exact eligibleC1 j
  · unfold c1; omega
  · unfold c1; omega

private theorem eligibleC2 (j : Nat) : Eligible0 (c2 j) := by
  apply eligibleOdd
  · unfold c2; omega
  · unfold c2; omega
  · intro b eq; unfold c2 at eq; omega
  · unfold c2; omega

private theorem payC2 (j : Nat) (small : SmallIH (45+196608*(250+2048*j))) : Transfer (c2 j) := by
  apply pay small
  · unfold c2; omega
  · exact eligibleC2 j
  · unfold c2; omega
  · unfold c2; omega

private theorem eligibleC3 (j : Nat) : Eligible0 (c3 j) := by
  apply eligibleOdd
  · unfold c3; omega
  · unfold c3; omega
  · intro b eq; unfold c3 at eq; omega
  · unfold c3; omega

private theorem payC3 (j : Nat) (small : SmallIH (45+196608*(250+2048*j))) : Transfer (c3 j) := by
  apply pay small
  · unfold c3; omega
  · exact eligibleC3 j
  · unfold c3; omega
  · unfold c3; omega

theorem row250 (j : Nat) (small : SmallIH (45+196608*(250+2048*j))) :
    I (250+2048*j) := by
  intro hL
  have hx1 := meet (lowL0 j) (lowR0 j) hL
  have hy1 := (payC1 j small) hx1
  have hx2 := meet (lowL1 j) (lowR1 j) hy1
  have hy2 := (payC2 j small) hx2
  have hx3 := meet (lowL2 j) (lowR2 j) hy2
  have hy3 := (payC3 j small) hx3
  have hx4 := meet (lowL3 j) (lowR3 j) hy3
  exact hx4

theorem shiftedBridgeLFrom (j : Nat) :
    Path (L (7113+281474976710656*j)) 48 (5204+205891132094649*j) 17 292107527174036 "EEOEOOOEEEEEOEOEEEEEEEEOOEEOEEEEOOEEEOEOOEEOOOEE" := by
  have book : Path 11340419876 48 5204 17 292107527174036 "EEOEOOOEEEEEOEOEEEEEEEEOOEEOEEEEOOEEEOEOOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show L (7113+281474976710656*j) = 11340419876+448762029294263205888*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem shiftedBridgeLTo (j : Nat) :
    Path (L (250+9895604649984*j)) 40 (5204+205891132094649*j) 15 2654987668115 "OOOEOEEEEEEOOEEEEEEEOEOEEEEEEOOOEOEEOOEO" := by
  have book : Path 398581127 40 5204 15 2654987668115 "OOOEOEEEEEEOOEEEEEEEOEOEEEEEEOOOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show L (250+9895604649984*j) = 398581127+15776790092376440832*j by unfold L; omega]
  exact liftAffine (z:=14348907) book (by decide) (by decide) j

theorem shiftedBridgeSFrom (j : Nat) :
    Path (S (7113+281474976710656*j)) 44 (344+13556617751088*j) 16 24947905077440 "EEEEEEOEEOOOEEOEEEOEEEEOOOEOEEEEOEEEOEOOOOEE" := by
  have book : Path 140005184 44 344 16 24947905077440 "EEEEEEOEEOOOEEOEEEOEEEEOOOEOEEEEOEEEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show S (7113+281474976710656*j) = 140005184+5540271966595842048*j by unfold S; omega]
  exact liftAffine (z:=314928) book (by decide) (by decide) j

theorem shiftedBridgeSTo (j : Nat) :
    Path (S (250+9895604649984*j)) 36 (344+13556617751088*j) 14 103681375589 "OOEEOEEEEOEEEOOOOEEEEOOEEEEOEEEEOOEO" := by
  have book : Path 4920755 36 344 14 103681375589 "OOEEOEEEEOEEEOOOOEEEEOOEEEEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show S (250+9895604649984*j) = 4920755+194775186325635072*j by unfold S; omega]
  exact liftAffine (z:=2834352) book (by decide) (by decide) j

theorem shiftedBridge (j : Nat) (target : I (250+9895604649984*j)) :
    I (7113+281474976710656*j) := by
  intro hL
  have htL := meet (shiftedBridgeLFrom j) (shiftedBridgeLTo j) hL
  have htS := target htL
  exact meet (shiftedBridgeSTo j) (shiftedBridgeSFrom j) htS

theorem shiftedDescent (j : Nat) :
    250+9895604649984*j < 7113+281474976710656*j := by omega

theorem shiftedOdd (j : Nat)
    (small : SmallIH (45+196608*(7113+281474976710656*j))) :
    I (7113+281474976710656*j) := by
  have hbound : 45+196608*(250+9895604649984*j) < 45+196608*(7113+281474976710656*j) := by omega
  have smallerIH : SmallIH (45+196608*(250+9895604649984*j)) := by
    intro i hi odd eligible phase direct
    exact small i (by omega) odd eligible phase direct
  have htarget : I (250+9895604649984*j) := by
    rw [show 250+9895604649984*j = 250+2048*(4831838208*j) by omega]
    apply row250 (4831838208*j)
    have heq : 9895604649984*j = 2048*(4831838208*j) := by omega
    rw [heq] at smallerIH
    exact smallerIH
  exact shiftedBridge j htarget

def originalA (t : Nat) := 45+196608*t
def originalB (t : Nat) := 25+110592*t

theorem originalA_to_L (t : Nat) :
    Path (X (originalA t)) 16 (L t) 11 437933 "OEOOOEOOOOEOEEOO" := by
  have book : Path 137 16 377 11 437933 "OEOOOEOOOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (originalA t)=137+589824*t by unfold X originalA; omega,
      show L t=377+1594323*t by unfold L; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t

theorem originalB_to_S (t : Nat) :
    Path (X (originalB t)) 12 (S t) 5 1769 "OEEOEEOOEOEE" := by
  have book : Path 77 12 5 5 1769 "OEEOEEOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (originalB t)=77+331776*t by unfold X originalB; omega,
      show S t=5+19683*t by unfold S; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t

theorem originalY_to_B (t : Nat) :
    Path (Y (originalA t)) 4 (Y (originalB t)) 2 5 "OOEE" := by
  have book : Path 1235 4 695 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (originalA t)=1235+5308416*t by unfold Y originalA; omega,
      show Y (originalB t)=695+2985984*t by unfold Y originalB; omega]
  exact liftAffine (z:=331776) book (by decide) (by decide) t

theorem originalB_smaller (t : Nat) : originalB t < originalA t := by
  unfold originalA originalB
  omega

private theorem originalB_eligible (t : Nat) : Eligible0 (originalB t) := by
  apply eligibleOdd
  · unfold originalB; omega
  · unfold originalB; omega
  · intro b eq; unfold originalB at eq; omega
  · unfold originalB; omega

theorem originalB_paid (t : Nat) (small : SmallIH (originalA t)) :
    Transfer (originalB t) := by
  apply pay small
  · exact originalB_smaller t
  · exact originalB_eligible t
  · unfold originalB; omega
  · unfold originalB; omega

theorem shiftedOriginal (j : Nat)
    (small : SmallIH (originalA (7113+281474976710656*j))) :
    Transfer (originalA (7113+281474976710656*j)) := by
  let t := 7113+281474976710656*j
  intro hx
  have hL : Converges (L t) := (pathConv (originalA_to_L t)).mp hx
  have bridge : I t := by
    dsimp [t]
    exact shiftedOdd j (by simpa only [originalA] using small)
  have hS : Converges (S t) := bridge hL
  have hXb : Converges (X (originalB t)) :=
    (pathConv (originalB_to_S t)).mpr hS
  have hYb : Converges (Y (originalB t)) := (originalB_paid t small) hXb
  exact (pathConv (originalY_to_B t)).mpr hYb

theorem early1BridgeLFrom (j : Nat) :
    Path (L (1320+32768*j)) 15 (15606542+387420489*j) 5 31165 "OEOEEEEEOEEEOEO" := by
  have book : Path 2104506737 15 15606542 5 31165 "OEOEEEEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show L (1320+32768*j) = 2104506737+52242776064*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early1BridgeLTo (j : Nat) :
    Path (L (990+24576*j)) 13 (15606542+387420489*j) 4 157 "OOEEOEOEEEEEE" := by
  have book : Path 1578380147 13 15606542 4 157 "OOEEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show L (990+24576*j) = 1578380147+39182082048*j by unfold L; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem early1BridgeSFrom (j : Nat) :
    Path (S (1320+32768*j)) 15 (46819630+1162261467*j) 10 204155 "OEEOOOOEOOOOEOE" := by
  have book : Path 25981565 15 46819630 10 204155 "OEEOOOOEOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show S (1320+32768*j) = 25981565+644972544*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early1BridgeSTo (j : Nat) :
    Path (S (990+24576*j)) 13 (46819630+1162261467*j) 9 26435 "OOOOOEEOOOEOE" := by
  have book : Path 19486175 13 46819630 9 26435 "OOOOOEEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show S (990+24576*j) = 19486175+483729408*j by unfold S; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem early1Bridge (j : Nat) (target : I (990+24576*j)) :
    I (1320+32768*j) := by
  intro hL
  have htL := meet (early1BridgeLFrom j) (early1BridgeLTo j) hL
  have htS := target htL
  exact meet (early1BridgeSTo j) (early1BridgeSFrom j) htS

theorem early1Descent (j : Nat) : 990+24576*j < 1320+32768*j := by omega

theorem early2BridgeLFrom (j : Nat) :
    Path (L (31264+65536*j)) 16 (554457746+1162261467*j) 6 62735 "OEOOEEEEEOEEEOEO" := by
  have book : Path 49844914649 16 554457746 6 62735 "OEOOEEEEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show L (31264+65536*j) = 49844914649+104485552128*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early2BridgeLTo (j : Nat) :
    Path (L (26379+55296*j)) 11 (554457746+1162261467*j) 3 370 "EOEEEOEEOEE" := by
  have book : Path 42056646794 11 554457746 3 370 "EOEEEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show L (26379+55296*j) = 42056646794+88159684608*j by unfold L; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) j

theorem early2BridgeSFrom (j : Nat) :
    Path (S (31264+65536*j)) 16 (20535473+43046721*j) 7 62249 "OEEEOOEEOEOOEEEO" := by
  have book : Path 615369317 16 20535473 7 62249 "OEEEOOEEOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show S (31264+65536*j) = 615369317+1289945088*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early2BridgeSTo (j : Nat) :
    Path (S (26379+55296*j)) 11 (20535473+43046721*j) 4 1882 "EOOEEEEEOEO" := by
  have book : Path 519217862 11 20535473 4 1882 "EOOEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show S (26379+55296*j) = 519217862+1088391168*j by unfold S; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem early2Bridge (j : Nat) (target : I (26379+55296*j)) :
    I (31264+65536*j) := by
  intro hL
  have htL := meet (early2BridgeLFrom j) (early2BridgeLTo j) hL
  have htS := target htL
  exact meet (early2BridgeSTo j) (early2BridgeSFrom j) htS

theorem early2Descent (j : Nat) : 26379+55296*j < 31264+65536*j := by omega

theorem early3BridgeLFrom (j : Nat) :
    Path (L (42280+65536*j)) 16 (749823230+1162261467*j) 6 101687 "OEOEEEEEOEEEOOEO" := by
  have book : Path 67407976817 16 749823230 6 101687 "OEOEEEEEOEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show L (42280+65536*j) = 67407976817+104485552128*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early3BridgeLTo (j : Nat) :
    Path (L (31710+49152*j)) 14 (749823230+1162261467*j) 5 2519 "OOEEOEOEEEEOEE" := by
  have book : Path 50555982707 14 749823230 5 2519 "OOEEOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show L (31710+49152*j) = 50555982707+78364164096*j by unfold L; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem early3BridgeSFrom (j : Nat) :
    Path (S (42280+65536*j)) 16 (749823232+1162261467*j) 10 212347 "OEEOOOOEOOOOEEOE" := by
  have book : Path 832197245 16 749823232 10 212347 "OEEOOOOEOOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show S (42280+65536*j) = 832197245+1289945088*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early3BridgeSTo (j : Nat) :
    Path (S (31710+49152*j)) 14 (749823232+1162261467*j) 9 28483 "OOOOOEEOOOEEOE" := by
  have book : Path 624147935 14 749823232 9 28483 "OOOOOEEOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show S (31710+49152*j) = 624147935+967458816*j by unfold S; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem early3Bridge (j : Nat) (target : I (31710+49152*j)) :
    I (42280+65536*j) := by
  intro hL
  have htL := meet (early3BridgeLFrom j) (early3BridgeLTo j) hL
  have htS := target htL
  exact meet (early3BridgeSTo j) (early3BridgeSFrom j) htS

theorem early3Descent (j : Nat) : 31710+49152*j < 42280+65536*j := by omega

theorem early4BridgeLFrom (j : Nat) :
    Path (L (30436+65536*j)) 16 (179924471+387420489*j) 5 36641 "OEEEOOEEEEOEEEEO" := by
  have book : Path 48524815205 16 179924471 5 36641 "OEEEOOEEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show L (30436+65536*j) = 48524815205+104485552128*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early4BridgeLTo (j : Nat) :
    Path (L (22827+49152*j)) 14 (179924471+387420489*j) 4 1526 "EOEEEEOOEOEEEE" := by
  have book : Path 36393611498 14 179924471 4 1526 "EOEEEEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show L (22827+49152*j) = 36393611498+78364164096*j by unfold L; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem early4BridgeSFrom (j : Nat) :
    Path (S (30436+65536*j)) 16 (59974825+129140163*j) 8 97327 "OEOEEEOOOEEOEOOE" := by
  have book : Path 599071793 16 59974825 8 97327 "OEOEEEOOOEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show S (30436+65536*j) = 599071793+1289945088*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early4BridgeSTo (j : Nat) :
    Path (S (22827+49152*j)) 14 (59974825+129140163*j) 7 21598 "EOOEEOOEEOEOOE" := by
  have book : Path 449303846 14 59974825 7 21598 "EOOEEOOEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show S (22827+49152*j) = 449303846+967458816*j by unfold S; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem early4Bridge (j : Nat) (target : I (22827+49152*j)) :
    I (30436+65536*j) := by
  intro hL
  have htL := meet (early4BridgeLFrom j) (early4BridgeLTo j) hL
  have htS := target htL
  exact meet (early4BridgeSTo j) (early4BridgeSFrom j) htS

theorem early4Descent (j : Nat) : 22827+49152*j < 30436+65536*j := by omega

theorem early5BridgeLFrom (j : Nat) :
    Path (L (64032+131072*j)) 17 (567794240+1162261467*j) 6 95503 "OEOOEEEEEOEEEOEEO" := by
  have book : Path 102087690713 17 567794240 6 95503 "OEOOEEEEEOEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show L (64032+131072*j) = 102087690713+208971104256*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early5BridgeLTo (j : Nat) :
    Path (L (48024+98304*j)) 15 (567794240+1162261467*j) 5 973 "OEOEOEEOOEEEEEE" := by
  have book : Path 76565768129 15 567794240 5 973 "OEOEOEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show L (48024+98304*j) = 76565768129+156728328192*j by unfold L; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem early5BridgeSFrom (j : Nat) :
    Path (S (64032+131072*j)) 17 (21029417+43046721*j) 7 95017 "OEEEOOEEOEOOEEEEO" := by
  have book : Path 1260341861 17 21029417 7 95017 "OEEEOOEEOEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show S (64032+131072*j) = 1260341861+2579890176*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early5BridgeSTo (j : Nat) :
    Path (S (48024+98304*j)) 15 (21029417+43046721*j) 6 22843 "OEEOEEOEOOEEEEO" := by
  have book : Path 945256397 15 21029417 6 22843 "OEEOEEOEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show S (48024+98304*j) = 945256397+1934917632*j by unfold S; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem early5Bridge (j : Nat) (target : I (48024+98304*j)) :
    I (64032+131072*j) := by
  intro hL
  have htL := meet (early5BridgeLFrom j) (early5BridgeLTo j) hL
  have htS := target htL
  exact meet (early5BridgeSTo j) (early5BridgeSFrom j) htS

theorem early5Descent (j : Nat) : 48024+98304*j < 64032+131072*j := by omega

theorem early6BridgeLFrom (j : Nat) :
    Path (L (25896+131072*j)) 17 (688886795+3486784401*j) 7 321445 "OEOEEEEEOEEEOOOEO" := by
  have book : Path 41286588785 17 688886795 7 321445 "OEOEEEEEOEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show L (25896+131072*j) = 41286588785+208971104256*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early6BridgeLTo (j : Nat) :
    Path (L (19422+98304*j)) 15 (688886795+3486784401*j) 6 11653 "OOEEOEOEEEEOOEE" := by
  have book : Path 30964941683 15 688886795 6 11653 "OOEEOEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show L (19422+98304*j) = 30964941683+156728328192*j by unfold L; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem early6BridgeSFrom (j : Nat) :
    Path (S (25896+131072*j)) 17 (229628933+1162261467*j) 10 261499 "OEEOOOOEOOOOEEEEO" := by
  have book : Path 509710973 17 229628933 10 261499 "OEEOOOOEOOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show S (25896+131072*j) = 509710973+2579890176*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early6BridgeSTo (j : Nat) :
    Path (S (19422+98304*j)) 15 (229628933+1162261467*j) 9 40771 "OOOOOEEOOOEEEEO" := by
  have book : Path 382283231 15 229628933 9 40771 "OOOOOEEOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show S (19422+98304*j) = 382283231+1934917632*j by unfold S; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem early6Bridge (j : Nat) (target : I (19422+98304*j)) :
    I (25896+131072*j) := by
  intro hL
  have htL := meet (early6BridgeLFrom j) (early6BridgeLTo j) hL
  have htS := target htL
  exact meet (early6BridgeSTo j) (early6BridgeSFrom j) htS

theorem early6Descent (j : Nat) : 19422+98304*j < 25896+131072*j := by omega

theorem early7BridgeLFrom (j : Nat) :
    Path (L (10980+131072*j)) 17 (97363520+1162261467*j) 6 110947 "OEEEOOEEEEEOEOEEO" := by
  have book : Path 17505666917 17 97363520 6 110947 "OEEEOOEEEEEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show L (10980+131072*j) = 17505666917+208971104256*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early7BridgeLTo (j : Nat) :
    Path (L (8235+98304*j)) 15 (97363520+1162261467*j) 5 4834 "EOEEEEOOOEOEEEE" := by
  have book : Path 13129250282 15 97363520 5 4834 "EOEEEEOOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show L (8235+98304*j) = 13129250282+156728328192*j by unfold L; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem early7BridgeSFrom (j : Nat) :
    Path (S (10980+131072*j)) 17 (32454508+387420489*j) 9 204941 "OEOEEEOOOEOOOEEOE" := by
  have book : Path 216119345 17 32454508 9 204941 "OEOEEEOOOEOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show S (10980+131072*j) = 216119345+2579890176*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early7BridgeSTo (j : Nat) :
    Path (S (8235+98304*j)) 15 (32454508+387420489*j) 8 43034 "EOOEEOOEOOOEEOE" := by
  have book : Path 162089510 15 32454508 8 43034 "EOOEEOOEOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show S (8235+98304*j) = 162089510+1934917632*j by unfold S; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem early7Bridge (j : Nat) (target : I (8235+98304*j)) :
    I (10980+131072*j) := by
  intro hL
  have htL := meet (early7BridgeLFrom j) (early7BridgeLTo j) hL
  have htS := target htL
  exact meet (early7BridgeSTo j) (early7BridgeSFrom j) htS

theorem early7Descent (j : Nat) : 8235+98304*j < 10980+131072*j := by omega

theorem early8BridgeLFrom (j : Nat) :
    Path (L (46820+131072*j)) 17 (415169390+1162261467*j) 6 126307 "OEEEOOEEEEOEEEOEO" := by
  have book : Path 74646203237 17 415169390 6 126307 "OEEEOOEEEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show L (46820+131072*j) = 74646203237+208971104256*j by unfold L; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem early8BridgeLTo (j : Nat) :
    Path (L (35115+98304*j)) 15 (415169390+1162261467*j) 5 8674 "EOEEEEOOEOEEOEE" := by
  have book : Path 55984652522 15 415169390 5 8674 "EOEEEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show L (35115+98304*j) = 55984652522+156728328192*j by unfold L; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) j

theorem early8BridgeSFrom (j : Nat) :
    Path (S (46820+131072*j)) 17 (46129933+129140163*j) 8 113711 "OEOEEEOOOEEOEOEOE" := by
  have book : Path 921558065 17 46129933 8 113711 "OEOEEEOOOEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show S (46820+131072*j) = 921558065+2579890176*j by unfold S; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem early8BridgeSTo (j : Nat) :
    Path (S (35115+98304*j)) 15 (46129933+129140163*j) 7 25694 "EOOEEOOEEOEOEOE" := by
  have book : Path 691168550 15 46129933 7 25694 "EOOEEOOEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show S (35115+98304*j) = 691168550+1934917632*j by unfold S; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem early8Bridge (j : Nat) (target : I (35115+98304*j)) :
    I (46820+131072*j) := by
  intro hL
  have htL := meet (early8BridgeLFrom j) (early8BridgeLTo j) hL
  have htS := target htL
  exact meet (early8BridgeSTo j) (early8BridgeSFrom j) htS

theorem early8Descent (j : Nat) : 35115+98304*j < 46820+131072*j := by omega

end Base0Return45
