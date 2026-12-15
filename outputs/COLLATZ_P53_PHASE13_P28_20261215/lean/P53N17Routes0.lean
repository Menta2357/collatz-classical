import P53N17Local

namespace P53N17

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row1mod4P00 (t : Nat) :
    Path (X (5196117+16777216*t)) 11 (1849595+5971968*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 15588353 11 1849595 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (5196117+16777216*t)=15588353+50331648*t by unfold X; omega]
  exact liftAffine (z:=24576) base (by decide) (by decide) t

theorem row1mod4P01 (t : Nat) :
    Path (X (616531+1990656*t)) 0 (1849595+5971968*t) 0 0 "" := by
  have base : Path 1849595 0 1849595 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (616531+1990656*t)=1849595+5971968*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem row1mod4P02 (t : Nat) :
    Path (Y (616531+1990656*t)) 12 (109730+354294*t) 3 2441 "OEEEEEEOEEEO" := by
  have base : Path 16646357 12 109730 3 2441 "OEEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (616531+1990656*t)=16646357+53747712*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem row1mod4P03 (t : Nat) :
    Path (X (616533+1990656*t)) 12 (109730+354294*t) 5 1037 "OEOEOEOEEOEE" := by
  have base : Path 1849601 12 109730 5 1037 "OEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (616533+1990656*t)=1849601+5971968*t by unfold X; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem row1mod4P04 (t : Nat) :
    Path (Y (616533+1990656*t)) 13 (493784+1594323*t) 5 655 "OOEOEEOEOEEEE" := by
  have base : Path 16646411 13 493784 5 655 "OOEOEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (616533+1990656*t)=16646411+53747712*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row1mod4P05 (t : Nat) :
    Path (Y (5196117+16777216*t)) 24 (493784+1594323*t) 10 30800573 "OOEOEEOEEEEEEEEOOOOEOEEO" := by
  have base : Path 140295179 24 493784 10 30800573 "OOEOEEOEEEEEEEEOOOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5196117+16777216*t)=140295179+452984832*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row1mod4 (t : Nat) (ih : Local (5196117+16777216*t)) :
    Transfer (5196117+16777216*t) := by
  intro hx
  have step0 := (P53Three.meeting (row1mod4P00 t) (row1mod4P01 t)).mp hx
  have step1 := (P53Three.meeting (row1mod4P02 t) (row1mod4P03 t)).mp
    ((pay t ih 616531 1990656 (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row1mod4P04 t) (row1mod4P05 t)).mp
    ((pay t ih 616533 1990656 (by decide) (by decide) (by decide)) step1)

theorem row3mod8P00 (t : Nat) :
    Path (X (13584725+33554432*t)) 11 (4835579+11943936*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 40754177 11 4835579 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (13584725+33554432*t)=40754177+100663296*t by unfold X; omega]
  exact liftAffine (z:=49152) base (by decide) (by decide) t

theorem row3mod8P01 (t : Nat) :
    Path (X (1611859+3981312*t)) 0 (4835579+11943936*t) 0 0 "" := by
  have base : Path 4835579 0 4835579 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (1611859+3981312*t)=4835579+11943936*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem row3mod8P02 (t : Nat) :
    Path (Y (1611859+3981312*t)) 12 (286877+708588*t) 3 2441 "OEEEEEEOEEEO" := by
  have base : Path 43520213 12 286877 3 2441 "OEEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1611859+3981312*t)=43520213+107495424*t by unfold Y; omega]
  exact liftAffine (z:=26244) base (by decide) (by decide) t

theorem row3mod8P03 (t : Nat) :
    Path (X (1432765+3538944*t)) 15 (286877+708588*t) 7 9997 "OEOOEOEOEOEEOEE" := by
  have base : Path 4298297 15 286877 7 9997 "OEOOEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1432765+3538944*t)=4298297+10616832*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem row3mod8P04 (t : Nat) :
    Path (Y (1432765+3538944*t)) 17 (645473+1594323*t) 7 52831 "OOEEEOEOEOEEEOOEE" := by
  have base : Path 38684675 17 645473 7 52831 "OOEEEOEOEOEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1432765+3538944*t)=38684675+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row3mod8P05 (t : Nat) :
    Path (Y (13584725+33554432*t)) 25 (645473+1594323*t) 10 39189181 "OOEOEEOEEEEEEEEOOOOEOEEEO" := by
  have base : Path 366787595 25 645473 10 39189181 "OOEOEEOEEEEEEEEOOOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (13584725+33554432*t)=366787595+905969664*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row3mod8 (t : Nat) (ih : Local (13584725+33554432*t)) :
    Transfer (13584725+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row3mod8P00 t) (row3mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row3mod8P02 t) (row3mod8P03 t)).mp
    ((pay t ih 1611859 3981312 (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row3mod8P04 t) (row3mod8P05 t)).mp
    ((pay t ih 1432765 3538944 (by decide) (by decide) (by decide)) step1)

theorem row7mod8P00 (t : Nat) :
    Path (X (30361941+33554432*t)) 11 (10807547+11943936*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 91085825 11 10807547 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (30361941+33554432*t)=91085825+100663296*t by unfold X; omega]
  exact liftAffine (z:=49152) base (by decide) (by decide) t

theorem row7mod8P01 (t : Nat) :
    Path (X (3602515+3981312*t)) 0 (10807547+11943936*t) 0 0 "" := by
  have base : Path 10807547 0 10807547 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (3602515+3981312*t)=10807547+11943936*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem row7mod8P02 (t : Nat) :
    Path (Y (3602515+3981312*t)) 7 (2279717+2519424*t) 1 1 "OEEEEEE" := by
  have base : Path 97267925 7 2279717 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3602515+3981312*t)=97267925+107495424*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem row7mod8P03 (t : Nat) :
    Path (X (3202233+3538944*t)) 10 (2279717+2519424*t) 5 1865 "OEEOEOEEOO" := by
  have base : Path 9606701 10 2279717 5 1865 "OEEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3202233+3538944*t)=9606701+10616832*t by unfold X; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem row7mod8P04 (t : Nat) :
    Path (Y (3202233+3538944*t)) 17 (480878+531441*t) 6 74497 "OOOEEEEEOEEOEEEEO" := by
  have base : Path 86460311 17 480878 6 74497 "OOOEEEEEOEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3202233+3538944*t)=86460311+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row7mod8P05 (t : Nat) :
    Path (Y (30361941+33554432*t)) 25 (480878+531441*t) 9 7470655 "OOEOEEOEEEEEEEEOOOOEOEEEE" := by
  have base : Path 819772427 25 480878 9 7470655 "OOEOEEOEEEEEEEEOOOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (30361941+33554432*t)=819772427+905969664*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row7mod8 (t : Nat) (ih : Local (30361941+33554432*t)) :
    Transfer (30361941+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row7mod8P00 t) (row7mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row7mod8P02 t) (row7mod8P03 t)).mp
    ((pay t ih 3602515 3981312 (by decide) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row7mod8P04 t) (row7mod8P05 t)).mp
    ((pay t ih 3202233 3538944 (by decide) (by decide) (by decide)) step1)

theorem row0mod8P00 (t : Nat) :
    Path (X (1001813+33554432*t)) 25 (11567042+387420489*t) 17 2383603261 "OEOEOEOEOEEOOEOOEOOOOOOOO" := by
  have base : Path 3005441 25 11567042 17 2383603261 "OEOEOEOEOEEOOEOOEOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1001813+33554432*t)=3005441+100663296*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row0mod8P01 (t : Nat) :
    Path (X (118867+3981312*t)) 14 (11567042+387420489*t) 12 961205 "OOEOOEOOOOOOOO" := by
  have base : Path 356603 14 11567042 12 961205 "OOEOOEOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (118867+3981312*t)=356603+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod8P02 (t : Nat) :
    Path (Y (118867+3981312*t)) 14 (1763+59049*t) 2 131 "OEEEEEEOEEEEEE" := by
  have base : Path 3209429 14 1763 2 131 "OEEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (118867+3981312*t)=3209429+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row0mod8P03 (t : Nat) :
    Path (X (140821+4718592*t)) 19 (1763+59049*t) 7 388789 "OEOEOEEEOEEOEEEOEEO" := by
  have base : Path 422465 19 1763 7 388789 "OEOEOEEEOEEOEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (140821+4718592*t)=422465+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row0mod8P04 (t : Nat) :
    Path (Y (140821+4718592*t)) 19 (142748+4782969*t) 9 2616703 "OOEOEEEEEEOEEOOEOOO" := by
  have base : Path 3802187 19 142748 9 2616703 "OOEOEEEEEEOEEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (140821+4718592*t)=3802187+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row0mod8P05 (t : Nat) :
    Path (X (52807+1769472*t)) 16 (142748+4782969*t) 10 413201 "OOOEEEOOEEOOEOOO" := by
  have base : Path 158423 16 142748 10 413201 "OOOEEEOOEEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (52807+1769472*t)=158423+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod8P06 (t : Nat) :
    Path (Y (52807+1769472*t)) 16 (5287+177147*t) 5 17245 "OEOEEOEOEEEEEEOE" := by
  have base : Path 1425809 16 5287 5 17245 "OEOEEOEOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (52807+1769472*t)=1425809+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod8P07 (t : Nat) :
    Path (X (2199+73728*t)) 13 (5287+177147*t) 8 15065 "OOOEOEOEOEOOE" := by
  have base : Path 6599 13 5287 8 15065 "OOOEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2199+73728*t)=6599+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row0mod8P08 (t : Nat) :
    Path (Y (2199+73728*t)) 13 (47573+1594323*t) 8 40543 "OEOEOEOEOEOOO" := by
  have base : Path 59393 13 47573 8 40543 "OEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2199+73728*t)=59393+1990656*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row0mod8P09 (t : Nat) :
    Path (X (11731+393216*t)) 17 (47573+1594323*t) 11 799591 "OOEOOEOEOEOEOEOOO" := by
  have base : Path 35195 17 47573 11 799591 "OOEOOEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (11731+393216*t)=35195+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row0mod8P10 (t : Nat) :
    Path (Y (11731+393216*t)) 17 (22+729*t) 2 32771 "OEEEEEEEEEEEEEEOE" := by
  have base : Path 316757 17 22 2 32771 "OEEEEEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (11731+393216*t)=316757+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod8P11 (t : Nat) :
    Path (X (277+9216*t)) 10 (22+729*t) 3 37 "OEOEOEEEEE" := by
  have base : Path 833 10 22 3 37 "OEOEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (277+9216*t)=833+27648*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row0mod8P12 (t : Nat) :
    Path (Y (277+9216*t)) 10 (1781+59049*t) 5 1487 "OOEOEEEEOO" := by
  have base : Path 7499 10 1781 5 1487 "OOEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (277+9216*t)=7499+248832*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row0mod8P13 (t : Nat) :
    Path (X (13323+442368*t)) 14 (1781+59049*t) 6 41045 "OOEEEEOEEEEOOO" := by
  have base : Path 39971 14 1781 6 41045 "OOEEEEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (13323+442368*t)=39971+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod8P14 (t : Nat) :
    Path (Y (13323+442368*t)) 14 (144062+4782969*t) 8 51107 "OEEOOOEEOEOEOO" := by
  have base : Path 359741 14 144062 8 51107 "OEEOOOEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (13323+442368*t)=359741+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod8P15 (t : Nat) :
    Path (X (22483+746496*t)) 10 (144062+4782969*t) 7 4151 "OOEOOEOEOO" := by
  have base : Path 67451 10 144062 7 4151 "OOEOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (22483+746496*t)=67451+2239488*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row0mod8P16 (t : Nat) :
    Path (Y (22483+746496*t)) 10 (5336+177147*t) 2 515 "OEEEEEEEEO" := by
  have base : Path 607061 10 5336 2 515 "OEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (22483+746496*t)=607061+20155392*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row0mod8P17 (t : Nat) :
    Path (X (5917+196608*t)) 16 (5336+177147*t) 9 267797 "OEOOEEEOEOEOOEOO" := by
  have base : Path 17753 16 5336 9 267797 "OEOOEEEOEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (5917+196608*t)=17753+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row0mod8P18 (t : Nat) :
    Path (Y (5917+196608*t)) 16 (593+19683*t) 5 36551 "OOEEEEOEEEOEEEEO" := by
  have base : Path 159779 16 593 5 36551 "OOEEEEOEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5917+196608*t)=159779+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod8P19 (t : Nat) :
    Path (X (91+3072*t)) 10 (593+19683*t) 7 5807 "OOEEOOEOOO" := by
  have base : Path 275 10 593 7 5807 "OOEEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (91+3072*t)=275+9216*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row0mod8P20 (t : Nat) :
    Path (Y (91+3072*t)) 10 (589+19683*t) 5 1225 "OEEOEOEOOE" := by
  have base : Path 2477 10 589 5 1225 "OEEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (91+3072*t)=2477+82944*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod8P21 (t : Nat) :
    Path (X (733+24576*t)) 13 (589+19683*t) 7 11501 "OEOOEEOEOEOOE" := by
  have base : Path 2201 13 589 7 11501 "OEOOEEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (733+24576*t)=2201+73728*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row0mod8P22 (t : Nat) :
    Path (Y (733+24576*t)) 13 (196+6561*t) 4 941 "OOEEEEEOEOEEE" := by
  have base : Path 19811 13 196 4 941 "OOEEEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (733+24576*t)=19811+663552*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod8P23 (t : Nat) :
    Path (X (6603+221184*t)) 13 (196+6561*t) 4 941 "OOEEEEEOEOEEE" := by
  have base : Path 19811 13 196 4 941 "OOEEEEEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (6603+221184*t)=19811+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row0mod8P24 (t : Nat) :
    Path (Y (6603+221184*t)) 13 (142805+4782969*t) 8 25699 "OEEOOOOEOEOEO" := by
  have base : Path 178301 13 142805 8 25699 "OEEOOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6603+221184*t)=178301+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row0mod8P25 (t : Nat) :
    Path (Y (1001813+33554432*t)) 25 (142805+4782969*t) 11 96596023 "OOEOEEOEEEEEEEEOOOOEOEOEO" := by
  have base : Path 27048971 25 142805 11 96596023 "OOEOEEOEEEEEEEEOOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1001813+33554432*t)=27048971+905969664*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row0mod8 (t : Nat) (ih : Local (1001813+33554432*t)) :
    Transfer (1001813+33554432*t) := by
  intro hx
  have step0 := (P53Three.meeting (row0mod8P00 t) (row0mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (row0mod8P02 t) (row0mod8P03 t)).mp
    ((pay t ih 118867 3981312 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row0mod8P04 t) (row0mod8P05 t)).mp
    ((pay t ih 140821 4718592 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row0mod8P06 t) (row0mod8P07 t)).mp
    ((pay t ih 52807 1769472 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row0mod8P08 t) (row0mod8P09 t)).mp
    ((pay t ih 2199 73728 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row0mod8P10 t) (row0mod8P11 t)).mp
    ((pay t ih 11731 393216 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row0mod8P12 t) (row0mod8P13 t)).mp
    ((pay t ih 277 9216 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row0mod8P14 t) (row0mod8P15 t)).mp
    ((pay t ih 13323 442368 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row0mod8P16 t) (row0mod8P17 t)).mp
    ((pay t ih 22483 746496 (by decide) (by decide) (by decide)) step7)
  have step9 := (P53Three.meeting (row0mod8P18 t) (row0mod8P19 t)).mp
    ((pay t ih 5917 196608 (by decide) (by decide) (by decide)) step8)
  have step10 := (P53Three.meeting (row0mod8P20 t) (row0mod8P21 t)).mp
    ((pay t ih 91 3072 (by decide) (by decide) (by decide)) step9)
  have step11 := (P53Three.meeting (row0mod8P22 t) (row0mod8P23 t)).mp
    ((pay t ih 733 24576 (by decide) (by decide) (by decide)) step10)
  exact (P53Three.meeting (row0mod8P24 t) (row0mod8P25 t)).mp
    ((pay t ih 6603 221184 (by decide) (by decide) (by decide)) step11)

theorem row2mod32P00 (t : Nat) :
    Path (X (9390421+134217728*t)) 27 (27105542+387420489*t) 17 2509432381 "OEOEOEOEOEEOOEOOEOOOOOOEEOO" := by
  have base : Path 28171265 27 27105542 17 2509432381 "OEOEOEOEOEEOOEOOEOOOOOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (9390421+134217728*t)=28171265+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row2mod32P01 (t : Nat) :
    Path (X (1114195+15925248*t)) 16 (27105542+387420489*t) 12 1022645 "OOEOOEOOOOOOEEOO" := by
  have base : Path 3342587 16 27105542 12 1022645 "OOEOOEOOOOOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1114195+15925248*t)=3342587+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod32P02 (t : Nat) :
    Path (Y (1114195+15925248*t)) 16 (12394+177147*t) 3 4489 "OEEEEEEOEEEEOEEE" := by
  have base : Path 30083285 16 12394 3 4489 "OEEEEEEOEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1114195+15925248*t)=30083285+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row2mod32P03 (t : Nat) :
    Path (X (990393+14155776*t)) 19 (12394+177147*t) 7 52625 "OEEOEOEEOOOEEEEOEEE" := by
  have base : Path 2971181 19 12394 7 52625 "OEEOEOEEOOOEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (990393+14155776*t)=2971181+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row2mod32P04 (t : Nat) :
    Path (Y (990393+14155776*t)) 19 (334637+4782969*t) 8 883465 "OOOEEEEEOEEOEEOEEOO" := by
  have base : Path 26740631 19 334637 8 883465 "OOOEEEEEOEEOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (990393+14155776*t)=26740631+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod32P05 (t : Nat) :
    Path (X (557095+7962624*t)) 15 (334637+4782969*t) 8 71209 "OOOEEOEEEOOEEOO" := by
  have base : Path 1671287 15 334637 8 71209 "OOOEEOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (557095+7962624*t)=1671287+23887872*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod32P06 (t : Nat) :
    Path (Y (557095+7962624*t)) 15 (111545+1594323*t) 5 1405 "OEOEEEOOOEEEEEE" := by
  have base : Path 15041585 15 111545 5 1405 "OEOEEEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (557095+7962624*t)=15041585+214990848*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row2mod32P07 (t : Nat) :
    Path (X (880339+12582912*t)) 22 (111545+1594323*t) 11 5046887 "OOEOOEOEEOEEOEEOOEOEEO" := by
  have base : Path 2641019 22 111545 11 5046887 "OOEOOEOEEOEEOEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (880339+12582912*t)=2641019+37748736*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row2mod32P08 (t : Nat) :
    Path (Y (880339+12582912*t)) 22 (12395+177147*t) 7 5216729 "OEEEEEEEOEOEEOEEEOEOEO" := by
  have base : Path 23769173 22 12395 7 5216729 "OEEEEEEEOEOEEOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (880339+12582912*t)=23769173+339738624*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row2mod32P09 (t : Nat) :
    Path (X (15475+221184*t)) 13 (12395+177147*t) 7 3991 "OOEOOOEOEEOEE" := by
  have base : Path 46427 13 12395 7 3991 "OOEOOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (15475+221184*t)=46427+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row2mod32P10 (t : Nat) :
    Path (Y (15475+221184*t)) 13 (4132+59049*t) 4 3899 "OEEEEOEEEOEOE" := by
  have base : Path 417845 13 4132 4 3899 "OEEEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (15475+221184*t)=417845+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod32P11 (t : Nat) :
    Path (X (61899+884736*t)) 15 (4132+59049*t) 6 22805 "OOEEEEEOEOEOEOE" := by
  have base : Path 185699 15 4132 6 22805 "OOEEEEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (61899+884736*t)=185699+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row2mod32P12 (t : Nat) :
    Path (Y (61899+884736*t)) 15 (3011732+43046721*t) 10 253819 "OEEOOOOEOEOOEOO" := by
  have base : Path 1671293 15 3011732 10 253819 "OEEOOOOEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (61899+884736*t)=1671293+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row2mod32P13 (t : Nat) :
    Path (Y (9390421+134217728*t)) 27 (3011732+43046721*t) 13 961638895 "OOEOEEOEEEEEEEEOOOOEOEOOEOO" := by
  have base : Path 253541387 27 3011732 13 961638895 "OOEOEEOEEEEEEEEOOOOEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (9390421+134217728*t)=253541387+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row2mod32 (t : Nat) (ih : Local (9390421+134217728*t)) :
    Transfer (9390421+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row2mod32P00 t) (row2mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row2mod32P02 t) (row2mod32P03 t)).mp
    ((pay t ih 1114195 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row2mod32P04 t) (row2mod32P05 t)).mp
    ((pay t ih 990393 14155776 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row2mod32P06 t) (row2mod32P07 t)).mp
    ((pay t ih 557095 7962624 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row2mod32P08 t) (row2mod32P09 t)).mp
    ((pay t ih 880339 12582912 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row2mod32P10 t) (row2mod32P11 t)).mp
    ((pay t ih 15475 221184 (by decide) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row2mod32P12 t) (row2mod32P13 t)).mp
    ((pay t ih 61899 884736 (by decide) (by decide) (by decide)) step5)


end P53N17
