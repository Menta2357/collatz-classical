import P53N17Local

namespace P53N17

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row28mod32P00 (t : Nat) :
    Path (X (118442325+134217728*t)) 27 (1025654066+1162261467*t) 18 7268250295 "OEOEOEOEOEEOOEOOEOOOOOOOEOO" := by
  have base : Path 355326977 27 1025654066 18 7268250295 "OEOEOEOEOEEOOEOOEOOOOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (118442325+134217728*t)=355326977+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row28mod32P01 (t : Nat) :
    Path (X (14053459+15925248*t)) 16 (1025654066+1162261467*t) 13 2940959 "OOEOOEOOOOOOOEOO" := by
  have base : Path 42160379 16 1025654066 13 2940959 "OOEOOEOOOOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (14053459+15925248*t)=42160379+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row28mod32P02 (t : Nat) :
    Path (Y (14053459+15925248*t)) 16 (156326+177147*t) 3 8585 "OEEEEEEOEEEEEOEE" := by
  have base : Path 379443413 16 156326 3 8585 "OEEEEEEOEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (14053459+15925248*t)=379443413+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row28mod32P03 (t : Nat) :
    Path (X (18737941+21233664*t)) 18 (156326+177147*t) 6 44519 "OEOEOEEEEOEOEEEOEE" := by
  have base : Path 56213825 18 156326 6 44519 "OEOEOEEEEOEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (18737941+21233664*t)=56213825+63700992*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row28mod32P04 (t : Nat) :
    Path (Y (18737941+21233664*t)) 18 (1406933+1594323*t) 6 137069 "OOEOEEEEOEOEEEEEEO" := by
  have base : Path 505924427 18 1406933 6 137069 "OOEOEEEEOEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (18737941+21233664*t)=505924427+573308928*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row28mod32P05 (t : Nat) :
    Path (Y (118442325+134217728*t)) 27 (1406933+1594323*t) 10 26606269 "OOEOEEOEEEEEEEEOOOOEOEOEEEE" := by
  have base : Path 3197942795 27 1406933 10 26606269 "OOEOEEOEEEEEEEEOOOOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (118442325+134217728*t)=3197942795+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row28mod32 (t : Nat) (ih : Local (118442325+134217728*t)) :
    Transfer (118442325+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row28mod32P00 t) (row28mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row28mod32P02 t) (row28mod32P03 t)).mp
    ((pay t ih 14053459 15925248 (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row28mod32P04 t) (row28mod32P05 t)).mp
    ((pay t ih 18737941 21233664 (by decide) (by decide) (by decide)) step1)

theorem row30mod32P00 (t : Nat) :
    Path (X (126830933+134217728*t)) 27 (122032823+129140163*t) 16 797330623 "OEOEOEOEOEEOOEOOEOOOOOOEOEE" := by
  have base : Path 380492801 27 122032823 16 797330623 "OEOEOEOEOEEOOEOOEOOOOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (126830933+134217728*t)=380492801+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row30mod32P01 (t : Nat) :
    Path (X (15048787+15925248*t)) 16 (122032823+129140163*t) 11 321767 "OOEOOEOOOOOOEOEE" := by
  have base : Path 45146363 16 122032823 11 321767 "OOEOOEOOOOOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (15048787+15925248*t)=45146363+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row30mod32P02 (t : Nat) :
    Path (Y (15048787+15925248*t)) 16 (502193+531441*t) 4 21659 "OEEEEEEOEEEEOOEE" := by
  have base : Path 406317269 16 502193 4 21659 "OEEEEEEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15048787+15925248*t)=406317269+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row30mod32P03 (t : Nat) :
    Path (X (8917765+9437184*t)) 20 (502193+531441*t) 9 2382317 "OEOEEOEEOEEEOEOEOOEO" := by
  have base : Path 26753297 20 502193 9 2382317 "OEOEEOEEOEEEOEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8917765+9437184*t)=26753297+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row30mod32P04 (t : Nat) :
    Path (Y (8917765+9437184*t)) 20 (13559150+14348907*t) 10 241325 "OOEOOOOEEOOEOEEEEOEE" := by
  have base : Path 240779675 20 13559150 10 241325 "OOEOOOOEEOOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (8917765+9437184*t)=240779675+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row30mod32P05 (t : Nat) :
    Path (X (2380755+2519424*t)) 7 (13559150+14348907*t) 5 319 "OOEOOEO" := by
  have base : Path 7142267 7 13559150 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2380755+2519424*t)=7142267+7558272*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row30mod32P06 (t : Nat) :
    Path (Y (2380755+2519424*t)) 7 (1506572+1594323*t) 1 1 "OEEEEEE" := by
  have base : Path 64280405 7 1506572 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2380755+2519424*t)=64280405+68024448*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row30mod32P07 (t : Nat) :
    Path (X (1486291+1572864*t)) 19 (1506572+1594323*t) 11 1291111 "OOEOOEOEOEOEOEOEEOO" := by
  have base : Path 4458875 19 1506572 11 1291111 "OOEOOEOEOEOEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1486291+1572864*t)=4458875+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row30mod32P08 (t : Nat) :
    Path (Y (1486291+1572864*t)) 19 (689+729*t) 2 65539 "OEEEEEEEEEEEEEEEOEE" := by
  have base : Path 40129877 19 689 2 65539 "OEEEEEEEEEEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1486291+1572864*t)=40129877+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row30mod32P09 (t : Nat) :
    Path (X (17419+18432*t)) 11 (689+729*t) 3 79 "OOEEEEOEEEE" := by
  have base : Path 52259 11 689 3 79 "OOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (17419+18432*t)=52259+55296*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row30mod32P10 (t : Nat) :
    Path (Y (17419+18432*t)) 11 (167420+177147*t) 6 3403 "OEEOOOEEOEO" := by
  have base : Path 470333 11 167420 6 3403 "OEEOOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (17419+18432*t)=470333+497664*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row30mod32P11 (t : Nat) :
    Path (X (29395+31104*t)) 7 (167420+177147*t) 5 319 "OOEOOEO" := by
  have base : Path 88187 7 167420 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (29395+31104*t)=88187+93312*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row30mod32P12 (t : Nat) :
    Path (Y (29395+31104*t)) 7 (18602+19683*t) 1 1 "OEEEEEE" := by
  have base : Path 793685 7 18602 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (29395+31104*t)=793685+839808*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row30mod32P13 (t : Nat) :
    Path (X (11611+12288*t)) 12 (18602+19683*t) 7 9647 "OOEEOOEOEEOO" := by
  have base : Path 34835 12 18602 7 9647 "OOEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (11611+12288*t)=34835+36864*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row30mod32P14 (t : Nat) :
    Path (Y (11611+12288*t)) 12 (6200+6561*t) 4 323 "OEEOEOEOEEEE" := by
  have base : Path 313517 12 6200 4 323 "OEEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11611+12288*t)=313517+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row30mod32P15 (t : Nat) :
    Path (X (92893+98304*t)) 15 (6200+6561*t) 6 3151 "OEOOEEOEOEOEEEE" := by
  have base : Path 278681 15 6200 6 3151 "OEOOEEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (92893+98304*t)=278681+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row30mod32P16 (t : Nat) :
    Path (Y (92893+98304*t)) 15 (502199+531441*t) 8 209341 "OOEEEEEOEOEOOOO" := by
  have base : Path 2508131 15 502199 8 209341 "OOEEEEEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (92893+98304*t)=2508131+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row30mod32P17 (t : Nat) :
    Path (X (836043+884736*t)) 15 (502199+531441*t) 8 209341 "OOEEEEEOEOEOOOO" := by
  have base : Path 2508131 15 502199 8 209341 "OOEEEEEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (836043+884736*t)=2508131+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row30mod32P18 (t : Nat) :
    Path (Y (836043+884736*t)) 15 (13559204+14348907*t) 9 75049 "OEEOOOOEOEOOOEE" := by
  have base : Path 22573181 15 13559204 9 75049 "OEEOOOOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (836043+884736*t)=22573181+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row30mod32P19 (t : Nat) :
    Path (Y (126830933+134217728*t)) 27 (13559204+14348907*t) 12 281399461 "OOEOEEOEEEEEEEEOOOOEOEOOOEE" := by
  have base : Path 3424435211 27 13559204 12 281399461 "OOEOEEOEEEEEEEEOOOOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (126830933+134217728*t)=3424435211+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row30mod32 (t : Nat) (ih : Local (126830933+134217728*t)) :
    Transfer (126830933+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row30mod32P00 t) (row30mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row30mod32P02 t) (row30mod32P03 t)).mp
    ((pay t ih 15048787 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row30mod32P04 t) (row30mod32P05 t)).mp
    ((pay t ih 8917765 9437184 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row30mod32P06 t) (row30mod32P07 t)).mp
    ((pay t ih 2380755 2519424 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row30mod32P08 t) (row30mod32P09 t)).mp
    ((pay t ih 1486291 1572864 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row30mod32P10 t) (row30mod32P11 t)).mp
    ((pay t ih 17419 18432 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row30mod32P12 t) (row30mod32P13 t)).mp
    ((pay t ih 29395 31104 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row30mod32P14 t) (row30mod32P15 t)).mp
    ((pay t ih 11611 12288 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row30mod32P16 t) (row30mod32P17 t)).mp
    ((pay t ih 92893 98304 (by decide) (by decide) (by decide)) step7)
  exact (P53Three.meeting (row30mod32P18 t) (row30mod32P19 t)).mp
    ((pay t ih 836043 884736 (by decide) (by decide) (by decide)) step8)

theorem row6mod64P00 (t : Nat) :
    Path (X (26167637+268435456*t)) 28 (113299654+1162261467*t) 18 7343747767 "OEOEOEOEOEEOOEOOEOOOOOOEOOOE" := by
  have base : Path 78502913 28 113299654 18 7343747767 "OEOEOEOEOEEOOEOOEOOOOOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (26167637+268435456*t)=78502913+805306368*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row6mod64P01 (t : Nat) :
    Path (X (3104851+31850496*t)) 17 (113299654+1162261467*t) 13 2977823 "OOEOOEOOOOOOEOOOE" := by
  have base : Path 9314555 17 113299654 13 2977823 "OOEOOEOOOOOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (3104851+31850496*t)=9314555+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row6mod64P02 (t : Nat) :
    Path (Y (3104851+31850496*t)) 17 (466256+4782969*t) 6 309619 "OEEEEEEOEEEEOOOEO" := by
  have base : Path 83830997 17 466256 6 309619 "OEEEEEEOEEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3104851+31850496*t)=83830997+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row6mod64P03 (t : Nat) :
    Path (X (344983+3538944*t)) 17 (466256+4782969*t) 10 284833 "OOOEOEOEEEOOOOOEE" := by
  have base : Path 1034951 17 466256 10 284833 "OOOEOEOEEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (344983+3538944*t)=1034951+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P04 (t : Nat) :
    Path (Y (344983+3538944*t)) 17 (1398764+14348907*t) 9 290845 "OEOEOEOEEOEOOEOEO" := by
  have base : Path 9314561 17 1398764 9 290845 "OEOEOEOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (344983+3538944*t)=9314561+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row6mod64P05 (t : Nat) :
    Path (X (2759869+28311552*t)) 20 (1398764+14348907*t) 11 2464541 "OEOOEOEOEOEEOEOOEOEO" := by
  have base : Path 8279609 20 1398764 11 2464541 "OEOOEOEOEOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2759869+28311552*t)=8279609+84934656*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P06 (t : Nat) :
    Path (Y (2759869+28311552*t)) 20 (51806+531441*t) 6 12149 "OOEEEOEOEOEEEOEEEEEE" := by
  have base : Path 74516483 20 51806 6 12149 "OOEEEOEOEOEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2759869+28311552*t)=74516483+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row6mod64P07 (t : Nat) :
    Path (X (57495+589824*t)) 16 (51806+531441*t) 9 96395 "OOOEOEOEOEOEEOEO" := by
  have base : Path 172487 16 51806 9 96395 "OOOEOEOEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (57495+589824*t)=172487+1769472*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row6mod64P08 (t : Nat) :
    Path (Y (57495+589824*t)) 16 (51805+531441*t) 7 26485 "OEOEOEOEOEOEEEOE" := by
  have base : Path 1552385 16 51805 7 26485 "OEOEOEOEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (57495+589824*t)=1552385+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row6mod64P09 (t : Nat) :
    Path (X (306643+3145728*t)) 20 (51805+531441*t) 10 474061 "OOEOOEOEOEOEOEOEEEOE" := by
  have base : Path 919931 20 51805 10 474061 "OOEOOEOEOEOEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (306643+3145728*t)=919931+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row6mod64P10 (t : Nat) :
    Path (Y (306643+3145728*t)) 20 (641+6561*t) 4 1507355 "OEEEEEEEEEEEEEEEOOEO" := by
  have base : Path 8279381 20 641 4 1507355 "OEEEEEEEEEEEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (306643+3145728*t)=8279381+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P11 (t : Nat) :
    Path (X (673+6912*t)) 8 (641+6561*t) 4 395 "OEEEOOEO" := by
  have base : Path 2021 8 641 4 395 "OEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (673+6912*t)=2021+20736*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P12 (t : Nat) :
    Path (Y (673+6912*t)) 8 (5756+59049*t) 4 65 "OOOOEEEE" := by
  have base : Path 18191 8 5756 4 65 "OOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (673+6912*t)=18191+186624*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row6mod64P13 (t : Nat) :
    Path (X (5389+55296*t)) 11 (5756+59049*t) 6 1087 "OEOOOOOEEEE" := by
  have base : Path 16169 11 5756 6 1087 "OEOOOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (5389+55296*t)=16169+165888*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P14 (t : Nat) :
    Path (Y (5389+55296*t)) 11 (17267+177147*t) 5 727 "OOEEOEOEOEE" := by
  have base : Path 145523 11 17267 5 727 "OOEEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5389+55296*t)=145523+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row6mod64P15 (t : Nat) :
    Path (X (306613+3145728*t)) 20 (17267+177147*t) 9 531389 "OEOEOOEEEEOEOOEOEOEE" := by
  have base : Path 919841 20 17267 9 531389 "OEOEOOEEEEOEOOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (306613+3145728*t)=919841+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row6mod64P16 (t : Nat) :
    Path (Y (306613+3145728*t)) 20 (1919+19683*t) 5 524591 "OOEOEOEEEEEEEEEEEEEO" := by
  have base : Path 8278571 20 1919 5 524591 "OOEOEOEEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (306613+3145728*t)=8278571+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P17 (t : Nat) :
    Path (X (19165+196608*t)) 16 (1919+19683*t) 7 17645 "OEOOEEOEOEOEEOEE" := by
  have base : Path 57497 16 1919 7 17645 "OEOOEEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (19165+196608*t)=57497+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row6mod64P18 (t : Nat) :
    Path (Y (19165+196608*t)) 16 (17270+177147*t) 7 88895 "OOEEEEEOEOEOOEEO" := by
  have base : Path 517475 16 17270 7 88895 "OOEEEEEOEOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (19165+196608*t)=517475+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P19 (t : Nat) :
    Path (X (172491+1769472*t)) 16 (17270+177147*t) 7 88895 "OOEEEEEOEOEOOEEO" := by
  have base : Path 517475 16 17270 7 88895 "OOEEEEEOEOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (172491+1769472*t)=517475+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row6mod64P20 (t : Nat) :
    Path (Y (172491+1769472*t)) 16 (37766573+387420489*t) 12 2181971 "OEEOOOOEOEOOOOOO" := by
  have base : Path 4657277 16 37766573 12 2181971 "OEEOOOOEOEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (172491+1769472*t)=4657277+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row6mod64P21 (t : Nat) :
    Path (Y (26167637+268435456*t)) 28 (37766573+387420489*t) 15 8235319655 "OOEOEEOEEEEEEEEOOOOEOEOOOOOO" := by
  have base : Path 706526219 28 37766573 15 8235319655 "OOEOEEOEEEEEEEEOOOOEOEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (26167637+268435456*t)=706526219+7247757312*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row6mod64 (t : Nat) (ih : Local (26167637+268435456*t)) :
    Transfer (26167637+268435456*t) := by
  intro hx
  have step0 := (P53Three.meeting (row6mod64P00 t) (row6mod64P01 t)).mp hx
  have step1 := (P53Three.meeting (row6mod64P02 t) (row6mod64P03 t)).mp
    ((pay t ih 3104851 31850496 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row6mod64P04 t) (row6mod64P05 t)).mp
    ((pay t ih 344983 3538944 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row6mod64P06 t) (row6mod64P07 t)).mp
    ((pay t ih 2759869 28311552 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row6mod64P08 t) (row6mod64P09 t)).mp
    ((pay t ih 57495 589824 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row6mod64P10 t) (row6mod64P11 t)).mp
    ((pay t ih 306643 3145728 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row6mod64P12 t) (row6mod64P13 t)).mp
    ((pay t ih 673 6912 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row6mod64P14 t) (row6mod64P15 t)).mp
    ((pay t ih 5389 55296 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row6mod64P16 t) (row6mod64P17 t)).mp
    ((pay t ih 306613 3145728 (by decide) (by decide) (by decide)) step7)
  have step9 := (P53Three.meeting (row6mod64P18 t) (row6mod64P19 t)).mp
    ((pay t ih 19165 196608 (by decide) (by decide) (by decide)) step8)
  exact (P53Three.meeting (row6mod64P20 t) (row6mod64P21 t)).mp
    ((pay t ih 172491 1769472 (by decide) (by decide) (by decide)) step9)


end P53N17
