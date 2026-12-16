import P53N17Local

namespace P53N65

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)
open P53N17 (Local pay)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row0mod2P00 (t : Nat) :
    Path (X (2574677+8388608*t)) 11 (916475+2985984*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 7724033 11 916475 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2574677+8388608*t)=7724033+25165824*t by unfold X; omega]
  exact liftAffine (z:=12288) base (by decide) (by decide) t

theorem row0mod2P01 (t : Nat) :
    Path (X (305491+995328*t)) 0 (916475+2985984*t) 0 0 "" := by
  have base : Path 916475 0 916475 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (305491+995328*t)=916475+2985984*t by unfold X; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem row0mod2P02 (t : Nat) :
    Path (Y (305491+995328*t)) 12 (489341+1594323*t) 5 9425 "OEEEEEEOOOEO" := by
  have base : Path 8248277 12 489341 5 9425 "OEEEEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (305491+995328*t)=8248277+26873856*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row0mod2P03 (t : Nat) :
    Path (Y (2574677+8388608*t)) 23 (489341+1594323*t) 10 21887677 "OOEOEEOEEEEEEEEOOOOOOEE" := by
  have base : Path 69516299 23 489341 10 21887677 "OOEOEEOEEEEEEEEOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2574677+8388608*t)=69516299+226492416*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row0mod2 (t : Nat) (ih : Local (2574677+8388608*t)) :
    Transfer (2574677+8388608*t) := by
  intro hx
  have step0 := (P53Three.meeting (row0mod2P00 t) (row0mod2P01 t)).mp hx
  exact (P53Three.meeting (row0mod2P02 t) (row0mod2P03 t)).mp
    ((pay t ih 305491 995328 (by decide) (by decide) (by decide)) step0)

theorem row1mod4P00 (t : Nat) :
    Path (X (6768981+16777216*t)) 11 (2409467+5971968*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 20306945 11 2409467 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (6768981+16777216*t)=20306945+50331648*t by unfold X; omega]
  exact liftAffine (z:=24576) base (by decide) (by decide) t

theorem row1mod4P01 (t : Nat) :
    Path (X (803155+1990656*t)) 0 (2409467+5971968*t) 0 0 "" := by
  have base : Path 2409467 0 2409467 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (803155+1990656*t)=2409467+5971968*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem row1mod4P02 (t : Nat) :
    Path (Y (803155+1990656*t)) 7 (508247+1259712*t) 1 1 "OEEEEEE" := by
  have base : Path 21685205 7 508247 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (803155+1990656*t)=21685205+53747712*t by unfold Y; omega]
  exact liftAffine (z:=419904) base (by decide) (by decide) t

theorem row1mod4P03 (t : Nat) :
    Path (X (713913+1769472*t)) 10 (508247+1259712*t) 5 1865 "OEEOEOEEOO" := by
  have base : Path 2141741 10 508247 5 1865 "OEEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (713913+1769472*t)=2141741+5308416*t by unfold X; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem row1mod4P04 (t : Nat) :
    Path (Y (713913+1769472*t)) 15 (47648+118098*t) 4 313 "OOOEEEEEOEEEEEE" := by
  have base : Path 19275671 15 47648 4 313 "OOOEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (713913+1769472*t)=19275671+47775744*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row1mod4P05 (t : Nat) :
    Path (X (8365+20736*t)) 7 (47648+118098*t) 5 373 "OEOOOEO" := by
  have base : Path 25097 7 47648 5 373 "OEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (8365+20736*t)=25097+62208*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem row1mod4P06 (t : Nat) :
    Path (Y (8365+20736*t)) 0 (225875+559872*t) 0 0 "" := by
  have base : Path 225875 0 225875 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (8365+20736*t)=225875+559872*t by unfold Y; omega]
  exact liftAffine (z:=559872) base (by decide) (by decide) t

theorem row1mod4P07 (t : Nat) :
    Path (X (475915+1179648*t)) 9 (225875+559872*t) 4 493 "OOEEEEOEO" := by
  have base : Path 1427747 9 225875 4 493 "OOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (475915+1179648*t)=1427747+3538944*t by unfold X; omega]
  exact liftAffine (z:=6912) base (by decide) (by decide) t

theorem row1mod4P08 (t : Nat) :
    Path (Y (475915+1179648*t)) 17 (71468+177147*t) 6 4171 "OEEOOOEEEOOEEEEEE" := by
  have base : Path 12849725 17 71468 6 4171 "OEEOOOEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (475915+1179648*t)=12849725+31850496*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row1mod4P09 (t : Nat) :
    Path (X (14871+36864*t)) 12 (71468+177147*t) 8 13913 "OOOEOEOOEEOO" := by
  have base : Path 44615 12 71468 8 13913 "OOOEOEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (14871+36864*t)=44615+110592*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row1mod4P10 (t : Nat) :
    Path (Y (14871+36864*t)) 0 (401537+995328*t) 0 0 "" := by
  have base : Path 401537 0 401537 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (14871+36864*t)=401537+995328*t by unfold Y; omega]
  exact liftAffine (z:=995328) base (by decide) (by decide) t

theorem row1mod4P11 (t : Nat) :
    Path (X (79315+196608*t)) 4 (401537+995328*t) 3 23 "OOEO" := by
  have base : Path 237947 4 401537 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (79315+196608*t)=237947+589824*t by unfold X; omega]
  exact liftAffine (z:=36864) base (by decide) (by decide) t

theorem row1mod4P12 (t : Nat) :
    Path (Y (79315+196608*t)) 12 (4706+11664*t) 2 2051 "OEEEEEEEEEEO" := by
  have base : Path 2141525 12 4706 2 2051 "OEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (79315+196608*t)=2141525+5308416*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem row1mod4P13 (t : Nat) :
    Path (X (44619+110592*t)) 8 (4706+11664*t) 2 5 "OOEEEEEE" := by
  have base : Path 133859 8 4706 2 5 "OOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (44619+110592*t)=133859+331776*t by unfold X; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem row1mod4P14 (t : Nat) :
    Path (Y (44619+110592*t)) 1 (1807100+4478976*t) 1 1 "O" := by
  have base : Path 1204733 1 1807100 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show Y (44619+110592*t)=1204733+2985984*t by unfold Y; omega]
  exact liftAffine (z:=1492992) base (by decide) (by decide) t

theorem row1mod4P15 (t : Nat) :
    Path (Y (6768981+16777216*t)) 13 (1807100+4478976*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 182762507 13 1807100 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6768981+16777216*t)=182762507+452984832*t by unfold Y; omega]
  exact liftAffine (z:=55296) base (by decide) (by decide) t

theorem row1mod4 (t : Nat) (ih : Local (6768981+16777216*t)) :
    Transfer (6768981+16777216*t) := by
  intro hx
  have step0 := (P53Three.meeting (row1mod4P00 t) (row1mod4P01 t)).mp hx
  have step1 := (P53Three.meeting (row1mod4P02 t) (row1mod4P03 t)).mp
    ((pay t ih 803155 1990656 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row1mod4P04 t) (row1mod4P05 t)).mp
    ((pay t ih 713913 1769472 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row1mod4P06 t) (row1mod4P07 t)).mp
    ((pay t ih 8365 20736 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row1mod4P08 t) (row1mod4P09 t)).mp
    ((pay t ih 475915 1179648 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row1mod4P10 t) (row1mod4P11 t)).mp
    ((pay t ih 14871 36864 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row1mod4P12 t) (row1mod4P13 t)).mp
    ((pay t ih 79315 196608 (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (row1mod4P14 t) (row1mod4P15 t)).mp
    ((pay t ih 44619 110592 (by decide) (by decide) (by decide)) step6)

theorem row3mod8P00 (t : Nat) :
    Path (X (15157589+33554432*t)) 11 (5395451+11943936*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 45472769 11 5395451 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (15157589+33554432*t)=45472769+100663296*t by unfold X; omega]
  exact liftAffine (z:=49152) base (by decide) (by decide) t

theorem row3mod8P01 (t : Nat) :
    Path (X (1798483+3981312*t)) 0 (5395451+11943936*t) 0 0 "" := by
  have base : Path 5395451 0 5395451 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (1798483+3981312*t)=5395451+11943936*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem row3mod8P02 (t : Nat) :
    Path (Y (1798483+3981312*t)) 7 (1138103+2519424*t) 1 1 "OEEEEEE" := by
  have base : Path 48559061 7 1138103 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1798483+3981312*t)=48559061+107495424*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem row3mod8P03 (t : Nat) :
    Path (X (1598649+3538944*t)) 10 (1138103+2519424*t) 5 1865 "OEEOEOEEOO" := by
  have base : Path 4795949 10 1138103 5 1865 "OEEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1598649+3538944*t)=4795949+10616832*t by unfold X; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row3mod8P04 (t : Nat) :
    Path (Y (1598649+3538944*t)) 15 (106697+236196*t) 4 313 "OOOEEEEEOEEEEEE" := by
  have base : Path 43163543 15 106697 4 313 "OOOEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1598649+3538944*t)=43163543+95551488*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem row3mod8P05 (t : Nat) :
    Path (X (18733+41472*t)) 7 (106697+236196*t) 5 373 "OEOOOEO" := by
  have base : Path 56201 7 106697 5 373 "OEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (18733+41472*t)=56201+124416*t by unfold X; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem row3mod8P06 (t : Nat) :
    Path (Y (18733+41472*t)) 0 (505811+1119744*t) 0 0 "" := by
  have base : Path 505811 0 505811 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (18733+41472*t)=505811+1119744*t by unfold Y; omega]
  exact liftAffine (z:=1119744) base (by decide) (by decide) t

theorem row3mod8P07 (t : Nat) :
    Path (X (299739+663552*t)) 4 (505811+1119744*t) 2 5 "OOEE" := by
  have base : Path 899219 4 505811 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (299739+663552*t)=899219+1990656*t by unfold X; omega]
  exact liftAffine (z:=124416) base (by decide) (by decide) t

theorem row3mod8P08 (t : Nat) :
    Path (Y (299739+663552*t)) 13 (80021+177147*t) 4 1219 "OEEOEOEEEEOEE" := by
  have base : Path 8092973 13 80021 4 1219 "OEEOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (299739+663552*t)=8092973+17915904*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row3mod8P09 (t : Nat) :
    Path (X (33303+73728*t)) 13 (80021+177147*t) 8 15961 "OOOEOEOOEEOEO" := by
  have base : Path 99911 13 80021 8 15961 "OOOEOEOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (33303+73728*t)=99911+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row3mod8P10 (t : Nat) :
    Path (Y (33303+73728*t)) 0 (899201+1990656*t) 0 0 "" := by
  have base : Path 899201 0 899201 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (33303+73728*t)=899201+1990656*t by unfold Y; omega]
  exact liftAffine (z:=1990656) base (by decide) (by decide) t

theorem row3mod8P11 (t : Nat) :
    Path (X (177619+393216*t)) 4 (899201+1990656*t) 3 23 "OOEO" := by
  have base : Path 532859 4 899201 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (177619+393216*t)=532859+1179648*t by unfold X; omega]
  exact liftAffine (z:=73728) base (by decide) (by decide) t

theorem row3mod8P12 (t : Nat) :
    Path (Y (177619+393216*t)) 12 (10538+23328*t) 2 2051 "OEEEEEEEEEEO" := by
  have base : Path 4795733 12 10538 2 2051 "OEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (177619+393216*t)=4795733+10616832*t by unfold Y; omega]
  exact liftAffine (z:=2592) base (by decide) (by decide) t

theorem row3mod8P13 (t : Nat) :
    Path (X (99915+221184*t)) 8 (10538+23328*t) 2 5 "OOEEEEEE" := by
  have base : Path 299747 8 10538 2 5 "OOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (99915+221184*t)=299747+663552*t by unfold X; omega]
  exact liftAffine (z:=2592) base (by decide) (by decide) t

theorem row3mod8P14 (t : Nat) :
    Path (Y (99915+221184*t)) 1 (4046588+8957952*t) 1 1 "O" := by
  have base : Path 2697725 1 4046588 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show Y (99915+221184*t)=2697725+5971968*t by unfold Y; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem row3mod8P15 (t : Nat) :
    Path (Y (15157589+33554432*t)) 13 (4046588+8957952*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 409254923 13 4046588 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15157589+33554432*t)=409254923+905969664*t by unfold Y; omega]
  exact liftAffine (z:=110592) base (by decide) (by decide) t

theorem row3mod8 (t : Nat) (ih : Local (15157589+33554432*t)) :
    Transfer (15157589+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row3mod8P00 t) (row3mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row3mod8P02 t) (row3mod8P03 t)).mp
    ((pay t ih 1798483 3981312 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row3mod8P04 t) (row3mod8P05 t)).mp
    ((pay t ih 1598649 3538944 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row3mod8P06 t) (row3mod8P07 t)).mp
    ((pay t ih 18733 41472 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row3mod8P08 t) (row3mod8P09 t)).mp
    ((pay t ih 299739 663552 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row3mod8P10 t) (row3mod8P11 t)).mp
    ((pay t ih 33303 73728 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row3mod8P12 t) (row3mod8P13 t)).mp
    ((pay t ih 177619 393216 (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (row3mod8P14 t) (row3mod8P15 t)).mp
    ((pay t ih 99915 221184 (by decide) (by decide) (by decide)) step6)

theorem row15mod16P00 (t : Nat) :
    Path (X (65489237+67108864*t)) 11 (23311355+23887872*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 196467713 11 23311355 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (65489237+67108864*t)=196467713+201326592*t by unfold X; omega]
  exact liftAffine (z:=98304) base (by decide) (by decide) t

theorem row15mod16P01 (t : Nat) :
    Path (X (7770451+7962624*t)) 0 (23311355+23887872*t) 0 0 "" := by
  have base : Path 23311355 0 23311355 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (7770451+7962624*t)=23311355+23887872*t by unfold X; omega]
  exact liftAffine (z:=23887872) base (by decide) (by decide) t

theorem row15mod16P02 (t : Nat) :
    Path (Y (7770451+7962624*t)) 7 (4917239+5038848*t) 1 1 "OEEEEEE" := by
  have base : Path 209802197 7 4917239 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7770451+7962624*t)=209802197+214990848*t by unfold Y; omega]
  exact liftAffine (z:=1679616) base (by decide) (by decide) t

theorem row15mod16P03 (t : Nat) :
    Path (X (6907065+7077888*t)) 10 (4917239+5038848*t) 5 1865 "OEEOEOEEOO" := by
  have base : Path 20721197 10 4917239 5 1865 "OEEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (6907065+7077888*t)=20721197+21233664*t by unfold X; omega]
  exact liftAffine (z:=20736) base (by decide) (by decide) t

theorem row15mod16P04 (t : Nat) :
    Path (Y (6907065+7077888*t)) 15 (460991+472392*t) 4 313 "OOOEEEEEOEEEEEE" := by
  have base : Path 186490775 15 460991 4 313 "OOOEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6907065+7077888*t)=186490775+191102976*t by unfold Y; omega]
  exact liftAffine (z:=5832) base (by decide) (by decide) t

theorem row15mod16P05 (t : Nat) :
    Path (X (6139591+6291456*t)) 18 (460991+472392*t) 8 441929 "OOOEEEOEEEEOEEOOEO" := by
  have base : Path 18418775 18 460991 8 441929 "OOOEEEOEEEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (6139591+6291456*t)=18418775+18874368*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem row15mod16P06 (t : Nat) :
    Path (Y (6139591+6291456*t)) 13 (14751659+15116544*t) 6 6295 "OEOEEOEEOOOEE" := by
  have base : Path 165768977 13 14751659 6 6295 "OEOEEOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (6139591+6291456*t)=165768977+169869312*t by unfold Y; omega]
  exact liftAffine (z:=20736) base (by decide) (by decide) t

theorem row15mod16P07 (t : Nat) :
    Path (X (2913907+2985984*t)) 4 (14751659+15116544*t) 3 23 "OOEO" := by
  have base : Path 8741723 4 14751659 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2913907+2985984*t)=8741723+8957952*t by unfold X; omega]
  exact liftAffine (z:=559872) base (by decide) (by decide) t

theorem row15mod16P08 (t : Nat) :
    Path (Y (2913907+2985984*t)) 12 (172871+177147*t) 2 35 "OEEEEOEEEEEE" := by
  have base : Path 78675509 12 172871 2 35 "OEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2913907+2985984*t)=78675509+80621568*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row15mod16P09 (t : Nat) :
    Path (X (143895+147456*t)) 14 (172871+177147*t) 8 20057 "OOOEOEOOEEOEEO" := by
  have base : Path 431687 14 172871 8 20057 "OOOEOEOOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (143895+147456*t)=431687+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row15mod16P10 (t : Nat) :
    Path (Y (143895+147456*t)) 0 (3885185+3981312*t) 0 0 "" := by
  have base : Path 3885185 0 3885185 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (143895+147456*t)=3885185+3981312*t by unfold Y; omega]
  exact liftAffine (z:=3981312) base (by decide) (by decide) t

theorem row15mod16P11 (t : Nat) :
    Path (X (767443+786432*t)) 4 (3885185+3981312*t) 3 23 "OOEO" := by
  have base : Path 2302331 4 3885185 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (767443+786432*t)=2302331+2359296*t by unfold X; omega]
  exact liftAffine (z:=147456) base (by decide) (by decide) t

theorem row15mod16P12 (t : Nat) :
    Path (Y (767443+786432*t)) 12 (45530+46656*t) 2 2051 "OEEEEEEEEEEO" := by
  have base : Path 20720981 12 45530 2 2051 "OEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (767443+786432*t)=20720981+21233664*t by unfold Y; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem row15mod16P13 (t : Nat) :
    Path (X (431691+442368*t)) 8 (45530+46656*t) 2 5 "OOEEEEEE" := by
  have base : Path 1295075 8 45530 2 5 "OOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (431691+442368*t)=1295075+1327104*t by unfold X; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem row15mod16P14 (t : Nat) :
    Path (Y (431691+442368*t)) 1 (17483516+17915904*t) 1 1 "O" := by
  have base : Path 11655677 1 17483516 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show Y (431691+442368*t)=11655677+11943936*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem row15mod16P15 (t : Nat) :
    Path (Y (65489237+67108864*t)) 13 (17483516+17915904*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 1768209419 13 17483516 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (65489237+67108864*t)=1768209419+1811939328*t by unfold Y; omega]
  exact liftAffine (z:=221184) base (by decide) (by decide) t

theorem row15mod16 (t : Nat) (ih : Local (65489237+67108864*t)) :
    Transfer (65489237+67108864*t) := by
  intro hx
  have step0 := (P53Three.meeting (row15mod16P00 t) (row15mod16P01 t)).mp hx
  have step1 := (P53Three.meeting (row15mod16P02 t) (row15mod16P03 t)).mp
    ((pay t ih 7770451 7962624 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row15mod16P04 t) (row15mod16P05 t)).mp
    ((pay t ih 6907065 7077888 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row15mod16P06 t) (row15mod16P07 t)).mp
    ((pay t ih 6139591 6291456 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row15mod16P08 t) (row15mod16P09 t)).mp
    ((pay t ih 2913907 2985984 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row15mod16P10 t) (row15mod16P11 t)).mp
    ((pay t ih 143895 147456 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row15mod16P12 t) (row15mod16P13 t)).mp
    ((pay t ih 767443 786432 (by decide) (by decide) (by decide)) step5)
  exact (P53Three.meeting (row15mod16P14 t) (row15mod16P15 t)).mp
    ((pay t ih 431691 442368 (by decide) (by decide) (by decide)) step6)

theorem row7mod32P00 (t : Nat) :
    Path (X (31934805+134217728*t)) 11 (11367419+47775744*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 95804417 11 11367419 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (31934805+134217728*t)=95804417+402653184*t by unfold X; omega]
  exact liftAffine (z:=196608) base (by decide) (by decide) t

theorem row7mod32P01 (t : Nat) :
    Path (X (3789139+15925248*t)) 0 (11367419+47775744*t) 0 0 "" := by
  have base : Path 11367419 0 11367419 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (3789139+15925248*t)=11367419+47775744*t by unfold X; omega]
  exact liftAffine (z:=47775744) base (by decide) (by decide) t

theorem row7mod32P02 (t : Nat) :
    Path (Y (3789139+15925248*t)) 7 (2397815+10077696*t) 1 1 "OEEEEEE" := by
  have base : Path 102306773 7 2397815 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3789139+15925248*t)=102306773+429981696*t by unfold Y; omega]
  exact liftAffine (z:=3359232) base (by decide) (by decide) t

theorem row7mod32P03 (t : Nat) :
    Path (X (3368121+14155776*t)) 10 (2397815+10077696*t) 5 1865 "OEEOEOEEOO" := by
  have base : Path 10104365 10 2397815 5 1865 "OEEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3368121+14155776*t)=10104365+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem row7mod32P04 (t : Nat) :
    Path (Y (3368121+14155776*t)) 15 (224795+944784*t) 4 313 "OOOEEEEEOEEEEEE" := by
  have base : Path 90939287 15 224795 4 313 "OOOEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3368121+14155776*t)=90939287+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem row7mod32P05 (t : Nat) :
    Path (X (44403+186624*t)) 4 (224795+944784*t) 3 23 "OOEO" := by
  have base : Path 133211 4 224795 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (44403+186624*t)=133211+559872*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem row7mod32P06 (t : Nat) :
    Path (Y (44403+186624*t)) 8 (42149+177147*t) 2 35 "OEEEEOEE" := by
  have base : Path 1198901 8 42149 2 35 "OEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (44403+186624*t)=1198901+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row7mod32P07 (t : Nat) :
    Path (X (70167+294912*t)) 15 (42149+177147*t) 8 28249 "OOOEOEOOEEOEEEO" := by
  have base : Path 210503 15 42149 8 28249 "OOOEOEOOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (70167+294912*t)=210503+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row7mod32P08 (t : Nat) :
    Path (Y (70167+294912*t)) 0 (1894529+7962624*t) 0 0 "" := by
  have base : Path 1894529 0 1894529 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (70167+294912*t)=1894529+7962624*t by unfold Y; omega]
  exact liftAffine (z:=7962624) base (by decide) (by decide) t

theorem row7mod32P09 (t : Nat) :
    Path (X (374227+1572864*t)) 4 (1894529+7962624*t) 3 23 "OOEO" := by
  have base : Path 1122683 4 1894529 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (374227+1572864*t)=1122683+4718592*t by unfold X; omega]
  exact liftAffine (z:=294912) base (by decide) (by decide) t

theorem row7mod32P10 (t : Nat) :
    Path (Y (374227+1572864*t)) 12 (22202+93312*t) 2 2051 "OEEEEEEEEEEO" := by
  have base : Path 10104149 12 22202 2 2051 "OEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (374227+1572864*t)=10104149+42467328*t by unfold Y; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row7mod32P11 (t : Nat) :
    Path (X (210507+884736*t)) 8 (22202+93312*t) 2 5 "OOEEEEEE" := by
  have base : Path 631523 8 22202 2 5 "OOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (210507+884736*t)=631523+2654208*t by unfold X; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row7mod32P12 (t : Nat) :
    Path (Y (210507+884736*t)) 1 (8525564+35831808*t) 1 1 "O" := by
  have base : Path 5683709 1 8525564 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show Y (210507+884736*t)=5683709+23887872*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem row7mod32P13 (t : Nat) :
    Path (Y (31934805+134217728*t)) 13 (8525564+35831808*t) 4 133 "OOEOEEOEEEEEE" := by
  have base : Path 862239755 13 8525564 4 133 "OOEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (31934805+134217728*t)=862239755+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=442368) base (by decide) (by decide) t

theorem row7mod32 (t : Nat) (ih : Local (31934805+134217728*t)) :
    Transfer (31934805+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row7mod32P00 t) (row7mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row7mod32P02 t) (row7mod32P03 t)).mp
    ((pay t ih 3789139 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row7mod32P04 t) (row7mod32P05 t)).mp
    ((pay t ih 3368121 14155776 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row7mod32P06 t) (row7mod32P07 t)).mp
    ((pay t ih 44403 186624 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row7mod32P08 t) (row7mod32P09 t)).mp
    ((pay t ih 70167 294912 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row7mod32P10 t) (row7mod32P11 t)).mp
    ((pay t ih 374227 1572864 (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row7mod32P12 t) (row7mod32P13 t)).mp
    ((pay t ih 210507 884736 (by decide) (by decide) (by decide)) step5)

theorem row23mod32P00 (t : Nat) :
    Path (X (99043669+134217728*t)) 11 (35255291+47775744*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 297131009 11 35255291 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (99043669+134217728*t)=297131009+402653184*t by unfold X; omega]
  exact liftAffine (z:=196608) base (by decide) (by decide) t

theorem row23mod32P01 (t : Nat) :
    Path (X (11751763+15925248*t)) 0 (35255291+47775744*t) 0 0 "" := by
  have base : Path 35255291 0 35255291 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (11751763+15925248*t)=35255291+47775744*t by unfold X; omega]
  exact liftAffine (z:=47775744) base (by decide) (by decide) t

theorem row23mod32P02 (t : Nat) :
    Path (Y (11751763+15925248*t)) 12 (6274685+8503056*t) 4 2459 "OEEEEEEOOOEE" := by
  have base : Path 317297621 12 6274685 4 2459 "OEEEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11751763+15925248*t)=317297621+429981696*t by unfold Y; omega]
  exact liftAffine (z:=104976) base (by decide) (by decide) t

theorem row23mod32P03 (t : Nat) :
    Path (X (2091561+2834352*t)) 0 (6274685+8503056*t) 0 0 "" := by
  have base : Path 6274685 0 6274685 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (2091561+2834352*t)=6274685+8503056*t by unfold X; omega]
  exact liftAffine (z:=8503056) base (by decide) (by decide) t

theorem row23mod32P04 (t : Nat) :
    Path (Y (2091561+2834352*t)) 0 (56472167+76527504*t) 0 0 "" := by
  have base : Path 56472167 0 56472167 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (2091561+2834352*t)=56472167+76527504*t by unfold Y; omega]
  exact liftAffine (z:=76527504) base (by decide) (by decide) t

theorem row23mod32P05 (t : Nat) :
    Path (Y (99043669+134217728*t)) 23 (56472167+76527504*t) 11 69857335 "OOEOEEOEEEEEEEEOOOOOOEO" := by
  have base : Path 2674179083 23 56472167 11 69857335 "OOEOEEOEEEEEEEEOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (99043669+134217728*t)=2674179083+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem row23mod32 (t : Nat) (ih : Local (99043669+134217728*t)) :
    Transfer (99043669+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row23mod32P00 t) (row23mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row23mod32P02 t) (row23mod32P03 t)).mp
    ((pay t ih 11751763 15925248 (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row23mod32P04 t) (row23mod32P05 t)).mp
    ((pay t ih 2091561 2834352 (by decide) (by decide) (by decide)) step1)


end P53N65
