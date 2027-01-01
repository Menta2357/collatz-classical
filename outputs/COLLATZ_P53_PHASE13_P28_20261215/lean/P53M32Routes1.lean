import P53M32Sources

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (U)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row451P00 (t : Nat) :
    Path (X (451+576*t)) 6 (572+729*t) 3 23 "OOEOEE" := by
  have base : Path 1355 6 572 3 23 "OOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (451+576*t)=1355+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row451P01 (t : Nat) :
    Path (X (38557+49152*t)) 14 (572+729*t) 4 2135 "OEOOEEEEEEEOEE" := by
  have base : Path 115673 14 572 4 2135 "OEOOEEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (38557+49152*t)=115673+147456*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row451P02 (t : Nat) :
    Path (Y (38557+49152*t)) 14 (416897+531441*t) 8 52349 "OOEEEEOOOOOEEO" := by
  have base : Path 1041059 14 416897 8 52349 "OOEEEEOOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (38557+49152*t)=1041059+1327104*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row451P03 (t : Nat) :
    Path (X (173509+221184*t)) 13 (416897+531441*t) 8 29455 "OEOEEOOOOOEEO" := by
  have base : Path 520529 13 416897 8 29455 "OEOEEOOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (173509+221184*t)=520529+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row451P04 (t : Nat) :
    Path (Y (173509+221184*t)) 13 (3752045+4782969*t) 8 22597 "OOEOOOEEEOEOO" := by
  have base : Path 4684763 13 3752045 8 22597 "OOEOOOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (173509+221184*t)=4684763+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row451P05 (t : Nat) :
    Path (X (1388077+1769472*t)) 16 (3752045+4782969*t) 10 226703 "OEOOOEOOOEEEOEOO" := by
  have base : Path 4164233 16 3752045 10 226703 "OEOOOEOOOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1388077+1769472*t)=4164233+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row451P06 (t : Nat) :
    Path (Y (1388077+1769472*t)) 16 (11256128+14348907*t) 9 181991 "OOEEOOOEEEOEOEOO" := by
  have base : Path 37478099 16 11256128 9 181991 "OOEEOOOEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1388077+1769472*t)=37478099+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row451P07 (t : Nat) :
    Path (X (12492699+15925248*t)) 16 (11256128+14348907*t) 9 181991 "OOEEOOOEEEOEOEOO" := by
  have base : Path 37478099 16 11256128 9 181991 "OOEEOOOEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (12492699+15925248*t)=37478099+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row451P08 (t : Nat) :
    Path (Y (12492699+15925248*t)) 16 (33768377+43046721*t) 8 74099 "OEEOEOOOEOEEOEEO" := by
  have base : Path 337302893 16 33768377 8 74099 "OEEOEOOOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12492699+15925248*t)=337302893+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row451P09 (t : Nat) :
    Path (X (1421391517+1811939328*t)) 26 (33768377+43046721*t) 12 230972855 "OEOOEEEEEEEOEOOEOEOEOEOEOO" := by
  have base : Path 4264174553 26 33768377 12 230972855 "OEOOEEEEEEEOEOOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1421391517+1811939328*t)=4264174553+5435817984*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row451P10 (t : Nat) :
    Path (Y (1421391517+1811939328*t)) 26 (101305121+129140163*t) 11 21475631 "OOEEEEOOOOOEEEEOEEEOEOEOEE" := by
  have base : Path 38377570979 26 101305121 11 21475631 "OOEEEEOOOOOEEEEOEEEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1421391517+1811939328*t)=38377570979+48922361856*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row451P11 (t : Nat) :
    Path (X (57566356465+73383542784*t)) 25 (101305121+129140163*t) 9 10905121 "OEEEEEEOOOEOEEOEEEOEOEOEE" := by
  have base : Path 172699069397 25 101305121 9 10905121 "OEEEEEEOOOEOEEOEEEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (57566356465+73383542784*t)=172699069397+220150628352*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row451P12 (t : Nat) :
    Path (Y (57566356465+73383542784*t)) 25 (221554298917+282429536481*t) 14 16286969 "OOOOOOOEOOEEOEEEEOOEOOEEE" := by
  have base : Path 1554291624575 25 221554298917 14 16286969 "OOOOOOOEOOEEOEEEEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (57566356465+73383542784*t)=1554291624575+1981355655168*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row451P13 (t : Nat) :
    Path (X (921061703451+1174136684544*t)) 29 (221554298917+282429536481*t) 16 284506349 "OOEEOOOOOOOEOOEEOEEEEOOEOOEEE" := by
  have base : Path 2763185110355 29 221554298917 16 284506349 "OOEEOOOOOOOEOOEEOEEEEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (921061703451+1174136684544*t)=2763185110355+3522410053632*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row451P14 (t : Nat) :
    Path (Y (921061703451+1174136684544*t)) 29 (221554298917+282429536481*t) 14 274940411 "OEEOEOOEOOEEEEOEOOEOOOOEEOEEE" := by
  have base : Path 24868665993197 29 221554298917 14 274940411 "OEEOEOOEOOEEEEOEOOEOOOOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (921061703451+1174136684544*t)=24868665993197+31701690482688*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row451P15 (t : Nat) :
    Path (X (129524302047+165112971264*t)) 23 (221554298917+282429536481*t) 14 7658969 "OOOOOEOOOEEOEOOOOEEOEEE" := by
  have base : Path 388572906143 23 221554298917 14 7658969 "OOOOOEOOOEEOEOOOOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (129524302047+165112971264*t)=388572906143+495338913792*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row451P16 (t : Nat) :
    Path (Y (129524302047+165112971264*t)) 23 (1993988690264+2541865828329*t) 14 151639471 "OEOOEEOEEEEOOOOEOOOOOEO" := by
  have base : Path 3497156155289 23 1993988690264 14 151639471 "OEOOEEOEEEEOOOOEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (129524302047+165112971264*t)=3497156155289+4458050224128*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row451P17 (t : Nat) :
    Path (X (690796277587+880602513408*t)) 27 (1993988690264+2541865828329*t) 17 2536239823 "OOEOOEOOEEOEEEEOOOOEOOOOOEO" := by
  have base : Path 2072388832763 27 1993988690264 17 2536239823 "OOEOOEOOEEOEEEEOOOOEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (690796277587+880602513408*t)=2072388832763+2641807540224*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row451P18 (t : Nat) :
    Path (Y (690796277587+880602513408*t)) 27 (1993988690264+2541865828329*t) 15 2507542009 "OEEEEEEOOEEOEOOOOOOEEOOOOEO" := by
  have base : Path 18651499494869 27 1993988690264 15 2507542009 "OEEEEEEOOEEOEOOOOOOEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (690796277587+880602513408*t)=18651499494869+23776267862016*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem row451P19 (t : Nat) :
    Path (X (32381075511+41278242816*t)) 21 (1993988690264+2541865828329*t) 16 72586393 "OOOEOOEOOOOOOEEOOOOEO" := by
  have base : Path 97143226535 21 1993988690264 16 72586393 "OOOEOOEOOOOOOEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (32381075511+41278242816*t)=97143226535+123834728448*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row451P20 (t : Nat) :
    Path (Y (32381075511+41278242816*t)) 21 (221554298918+282429536481*t) 12 6536239 "OEOEOOOOEEOEOEEEOOOEO" := by
  have base : Path 874289038817 21 221554298918 12 6536239 "OEOEOOOOEEOEOEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (32381075511+41278242816*t)=874289038817+1114512556032*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row451P21 (t : Nat) :
    Path (X (172699069395+220150628352*t)) 25 (221554298918+282429536481*t) 15 116802967 "OOEOOEOEOOOOEEOEOEEEOOOEO" := by
  have base : Path 518097208187 25 221554298918 15 116802967 "OOEOOEOEOOOOEEOEOEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (172699069395+220150628352*t)=518097208187+660451885056*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row451P22 (t : Nat) :
    Path (Y (172699069395+220150628352*t)) 25 (73851432976+94143178827*t) 12 149719547 "OEEEEEEEEOOOOEOEOOEOOOEOE" := by
  have base : Path 4662874873685 25 73851432976 12 149719547 "OEEEEEEEEOOOOEOEOOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (172699069395+220150628352*t)=4662874873685+5944066965504*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem row451P23 (t : Nat) :
    Path (X (4797196371+6115295232*t)) 23 (73851432976+94143178827*t) 16 93895493 "OOEOOEOOOOOEOEOOEOOOEOE" := by
  have base : Path 14391589115 23 73851432976 16 93895493 "OOEOOEOOOOOEOEOOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4797196371+6115295232*t)=14391589115+18345885696*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row451P24 (t : Nat) :
    Path (Y (4797196371+6115295232*t)) 23 (303915365+387420489*t) 9 25167649 "OEEEEEEOEEEOEOEOEOEOEOO" := by
  have base : Path 129524302037 23 303915365 9 25167649 "OEEEEEEOEEEOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4797196371+6115295232*t)=129524302037+165112971264*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row451P25 (t : Nat) :
    Path (X (4264174545+5435817984*t)) 26 (303915365+387420489*t) 13 234782609 "OEEEEOOEEOOEOEOEOEOEOEOEOO" := by
  have base : Path 12792523637 26 303915365 13 234782609 "OEEEEOOEEOOEOEOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4264174545+5435817984*t)=12792523637+16307453952*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row451P26 (t : Nat) :
    Path (Y (4264174545+5435817984*t)) 26 (2735238254+3486784401*t) 13 29480051 "OOOOOEOEEOEEEOEOEOEOEOEOEE" := by
  have base : Path 115132712735 26 2735238254 13 29480051 "OOOOOEOEEOEEEOEOEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4264174545+5435817984*t)=115132712735+146767085568*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row451P27 (t : Nat) :
    Path (X (115132712733+146767085568*t)) 26 (2735238254+3486784401*t) 12 31605815 "OEOOEEEOEOEOEOEOEOEOEOEOEE" := by
  have base : Path 345398138201 26 2735238254 12 31605815 "OEOOEEEOEOEOEOEOEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (115132712733+146767085568*t)=345398138201+440301256704*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row451P28 (t : Nat) :
    Path (Y (115132712733+146767085568*t)) 26 (24617144285+31381059609*t) 12 216280589 "OOEEEEOEEEOEOEOEOEOEOEOEOO" := by
  have base : Path 3108583243811 26 24617144285 12 216280589 "OOEEEEOEEEOEOEOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (115132712733+146767085568*t)=3108583243811+3962711310336*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row451P29 (t : Nat) :
    Path (X (51170094547+65229815808*t)) 28 (24617144285+31381059609*t) 16 950684357 "OOEOOEOEOEOEOEOEOEOEOEOEOEOO" := by
  have base : Path 153510283643 28 24617144285 16 950684357 "OOEOOEOEOEOEOEOEOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (51170094547+65229815808*t)=153510283643+195689447424*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row451P30 (t : Nat) :
    Path (Y (51170094547+65229815808*t)) 28 (46322+59049*t) 2 134217731 "OEEEEEEEEEEEEEEEEEEEEEEEEEEO" := by
  have base : Path 1381592552789 28 46322 2 134217731 "OEEEEEEEEEEEEEEEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (51170094547+65229815808*t)=1381592552789+1761205026816*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row451P31 (t : Nat) :
    Path (X (115665+147456*t)) 14 (46322+59049*t) 7 57209 "OEEEEOOEEOOEOO" := by
  have base : Path 346997 14 46322 7 57209 "OEEEEOOEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (115665+147456*t)=346997+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row451P32 (t : Nat) :
    Path (Y (115665+147456*t)) 14 (416867+531441*t) 7 2603 "OOOOOEOEEOEEEE" := by
  have base : Path 3122975 14 416867 7 2603 "OOOOOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (115665+147456*t)=3122975+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row451P33 (t : Nat) :
    Path (X (3122973+3981312*t)) 14 (416867+531441*t) 6 5519 "OEOOEEEOEOEOEE" := by
  have base : Path 9368921 14 416867 6 5519 "OEOOEEEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3122973+3981312*t)=9368921+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row451P34 (t : Nat) :
    Path (Y (3122973+3981312*t)) 14 (3751802+4782969*t) 6 31829 "OOEEEEOEEEOEOO" := by
  have base : Path 84320291 14 3751802 6 31829 "OOEEEEOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3122973+3981312*t)=84320291+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row451P35 (t : Nat) :
    Path (X (1387987+1769472*t)) 16 (3751802+4782969*t) 10 244685 "OOEOOEOEOEOEOEOO" := by
  have base : Path 4163963 16 3751802 10 244685 "OOEOOEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1387987+1769472*t)=4163963+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row451P36 (t : Nat) :
    Path (Y (1387987+1769472*t)) 16 (5147+6561*t) 2 32771 "OEEEEEEEEEEEEEEO" := by
  have base : Path 37475669 16 5147 2 32771 "OEEEEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1387987+1769472*t)=37475669+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row451P37 (t : Nat) :
    Path (Y (451+576*t)) 6 (5147+6561*t) 3 89 "OEEEOO" := by
  have base : Path 12197 6 5147 3 89 "OEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (451+576*t)=12197+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row451 (leaves : Leaves) (t : Nat) : Transfer (451+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row451P00 t) (row451P01 t)).mp hx
  have step1 := (P53Three.meeting (row451P02 t) (row451P03 t)).mp
    ((pay leaves 38557 49152 t (by decide)) step0)
  have step2 := (P53Three.meeting (row451P04 t) (row451P05 t)).mp
    ((pay leaves 173509 221184 t (by decide)) step1)
  have step3 := (P53Three.meeting (row451P06 t) (row451P07 t)).mp
    ((pay leaves 1388077 1769472 t (by decide)) step2)
  have step4 := (P53Three.meeting (row451P08 t) (row451P09 t)).mp
    ((pay leaves 12492699 15925248 t (by decide)) step3)
  have step5 := (P53Three.meeting (row451P10 t) (row451P11 t)).mp
    ((pay leaves 1421391517 1811939328 t (by decide)) step4)
  have step6 := (P53Three.meeting (row451P12 t) (row451P13 t)).mp
    ((pay leaves 57566356465 73383542784 t (by decide)) step5)
  have step7 := (P53Three.meeting (row451P14 t) (row451P15 t)).mp
    ((pay leaves 921061703451 1174136684544 t (by decide)) step6)
  have step8 := (P53Three.meeting (row451P16 t) (row451P17 t)).mp
    ((pay leaves 129524302047 165112971264 t (by decide)) step7)
  have step9 := (P53Three.meeting (row451P18 t) (row451P19 t)).mp
    ((pay leaves 690796277587 880602513408 t (by decide)) step8)
  have step10 := (P53Three.meeting (row451P20 t) (row451P21 t)).mp
    ((pay leaves 32381075511 41278242816 t (by decide)) step9)
  have step11 := (P53Three.meeting (row451P22 t) (row451P23 t)).mp
    ((pay leaves 172699069395 220150628352 t (by decide)) step10)
  have step12 := (P53Three.meeting (row451P24 t) (row451P25 t)).mp
    ((pay leaves 4797196371 6115295232 t (by decide)) step11)
  have step13 := (P53Three.meeting (row451P26 t) (row451P27 t)).mp
    ((pay leaves 4264174545 5435817984 t (by decide)) step12)
  have step14 := (P53Three.meeting (row451P28 t) (row451P29 t)).mp
    ((pay leaves 115132712733 146767085568 t (by decide)) step13)
  have step15 := (P53Three.meeting (row451P30 t) (row451P31 t)).mp
    ((pay leaves 51170094547 65229815808 t (by decide)) step14)
  have step16 := (P53Three.meeting (row451P32 t) (row451P33 t)).mp
    ((pay leaves 115665 147456 t (by decide)) step15)
  have step17 := (P53Three.meeting (row451P34 t) (row451P35 t)).mp
    ((pay leaves 3122973 3981312 t (by decide)) step16)
  exact (P53Three.meeting (row451P36 t) (row451P37 t)).mp
    ((pay leaves 1387987 1769472 t (by decide)) step17)


end P53M32
