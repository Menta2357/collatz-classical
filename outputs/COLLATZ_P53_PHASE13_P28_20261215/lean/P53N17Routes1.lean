import P53N17Local

namespace P53N17

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row4mod32P00 (t : Nat) :
    Path (X (17779029+134217728*t)) 27 (51319322+387420489*t) 17 2433934909 "OEOEOEOEOEEOOEOOEOOOOOOOEEO" := by
  have base : Path 53337089 27 51319322 17 2433934909 "OEOEOEOEOEEOOEOOEOOOOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (17779029+134217728*t)=53337089+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row4mod32P01 (t : Nat) :
    Path (X (2109523+15925248*t)) 16 (51319322+387420489*t) 12 985781 "OOEOOEOOOOOOOEEO" := by
  have base : Path 6328571 16 51319322 12 985781 "OOEOOEOOOOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (2109523+15925248*t)=6328571+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row4mod32P02 (t : Nat) :
    Path (Y (2109523+15925248*t)) 16 (211193+1594323*t) 5 159185 "OEEEEEEOEEEEEOOO" := by
  have base : Path 56957141 16 211193 5 159185 "OEEEEEEOEEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2109523+15925248*t)=56957141+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row4mod32P03 (t : Nat) :
    Path (X (234391+1769472*t)) 16 (211193+1594323*t) 9 150923 "OOOEOEOEEEOOEEOO" := by
  have base : Path 703175 16 211193 9 150923 "OOOEOEOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (234391+1769472*t)=703175+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row4mod32P04 (t : Nat) :
    Path (Y (234391+1769472*t)) 16 (70397+531441*t) 6 5159 "OEOEOEOEEOEOEEEE" := by
  have base : Path 6328577 16 70397 6 5159 "OEOEOEOEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (234391+1769472*t)=6328577+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row4mod32P05 (t : Nat) :
    Path (X (2373217+17915904*t)) 13 (70397+531441*t) 4 331 "OEEEOOOEEEEEE" := by
  have base : Path 7119653 13 70397 4 331 "OEEEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (2373217+17915904*t)=7119653+53747712*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row4mod32P06 (t : Nat) :
    Path (Y (2373217+17915904*t)) 13 (1900718+14348907*t) 5 259 "OOOOEEOEEEEEE" := by
  have base : Path 64076879 13 1900718 5 259 "OOOOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2373217+17915904*t)=64076879+483729408*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row4mod32P07 (t : Nat) :
    Path (Y (17779029+134217728*t)) 27 (1900718+14348907*t) 12 407228581 "OOEOEEOEEEEEEEEOOOOEOEOEEOO" := by
  have base : Path 480033803 27 1900718 12 407228581 "OOEOEEOEEEEEEEEOOOOEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (17779029+134217728*t)=480033803+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row4mod32 (t : Nat) (ih : Local (17779029+134217728*t)) :
    Transfer (17779029+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row4mod32P00 t) (row4mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row4mod32P02 t) (row4mod32P03 t)).mp
    ((pay t ih 2109523 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row4mod32P04 t) (row4mod32P05 t)).mp
    ((pay t ih 234391 1769472 (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row4mod32P06 t) (row4mod32P07 t)).mp
    ((pay t ih 2373217 17915904 (by decide) (by decide) (by decide)) step2)

theorem row10mod32P00 (t : Nat) :
    Path (X (42944853+134217728*t)) 27 (13773407+43046721*t) 15 260184469 "OEOEOEOEOEEOOEOOEOOOOOOEEEE" := by
  have base : Path 128834561 27 13773407 15 260184469 "OEOEOEOEOEEOOEOOEOOOOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (42944853+134217728*t)=128834561+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row10mod32P01 (t : Nat) :
    Path (X (5095507+15925248*t)) 16 (13773407+43046721*t) 10 104525 "OOEOOEOOOOOOEEEE" := by
  have base : Path 15286523 16 13773407 10 104525 "OOEOOEOOOOOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (5095507+15925248*t)=15286523+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row10mod32P02 (t : Nat) :
    Path (Y (5095507+15925248*t)) 16 (510128+1594323*t) 5 122321 "OEEEEEEOEEEEOEOO" := by
  have base : Path 137578709 16 510128 5 122321 "OEEEEEEOEEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (5095507+15925248*t)=137578709+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row10mod32P03 (t : Nat) :
    Path (X (4529337+14155776*t)) 19 (510128+1594323*t) 9 1128985 "OEEOEOEEOOOEEEEOEOO" := by
  have base : Path 13588013 19 510128 9 1128985 "OEEOEOEEOOOEEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4529337+14155776*t)=13588013+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P04 (t : Nat) :
    Path (Y (4529337+14155776*t)) 19 (170042+531441*t) 6 25345 "OOOEEEEEOEEOEEOEEEE" := by
  have base : Path 122292119 19 170042 6 25345 "OOOEEEEEOEEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4529337+14155776*t)=122292119+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row10mod32P05 (t : Nat) :
    Path (X (1433109+4478976*t)) 11 (170042+531441*t) 4 367 "OEOEOEEEOEE" := by
  have base : Path 4299329 11 170042 4 367 "OEOEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1433109+4478976*t)=4299329+13436928*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row10mod32P06 (t : Nat) :
    Path (Y (1433109+4478976*t)) 11 (1530377+4782969*t) 4 1093 "OOEOEEEEEEO" := by
  have base : Path 38693963 11 1530377 4 1093 "OOEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1433109+4478976*t)=38693963+120932352*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row10mod32P07 (t : Nat) :
    Path (X (4026067+12582912*t)) 22 (1530377+4782969*t) 12 14092085 "OOEOOEOEEOEEOEEOOEOEOO" := by
  have base : Path 12078203 22 1530377 12 14092085 "OOEOOEOEEOEEOEEOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4026067+12582912*t)=12078203+37748736*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P08 (t : Nat) :
    Path (Y (4026067+12582912*t)) 22 (170045+531441*t) 8 14601611 "OEEEEEEEOEOEEOEEEOEOOO" := by
  have base : Path 108703829 22 170045 8 14601611 "OEEEEEEEOEOEEOEEEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (4026067+12582912*t)=108703829+339738624*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P09 (t : Nat) :
    Path (X (53077+165888*t)) 11 (170045+531441*t) 7 9589 "OEOEOEOEOOO" := by
  have base : Path 159233 11 170045 7 9589 "OEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (53077+165888*t)=159233+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod32P10 (t : Nat) :
    Path (Y (53077+165888*t)) 11 (170041+531441*t) 5 911 "OOEOEEOEEOE" := by
  have base : Path 1433099 11 170041 5 911 "OOEOEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (53077+165888*t)=1433099+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row10mod32P11 (t : Nat) :
    Path (X (94359+294912*t)) 15 (170041+531441*t) 9 59531 "OOOEOEOEOEOEOOE" := by
  have base : Path 283079 15 170041 9 59531 "OOOEOEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (94359+294912*t)=283079+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row10mod32P12 (t : Nat) :
    Path (Y (94359+294912*t)) 15 (1530359+4782969*t) 9 168733 "OEOEOEOEOEOEOOO" := by
  have base : Path 2547713 15 1530359 9 168733 "OEOEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (94359+294912*t)=2547713+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod32P13 (t : Nat) :
    Path (X (503251+1572864*t)) 19 (1530359+4782969*t) 12 3152437 "OOEOOEOEOEOEOEOEOOO" := by
  have base : Path 1509755 19 1530359 12 3152437 "OOEOOEOEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (503251+1572864*t)=1509755+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P14 (t : Nat) :
    Path (Y (503251+1572864*t)) 19 (701+2187*t) 3 655369 "OEEEEEEEEEEEEEEEEOO" := by
  have base : Path 13587797 19 701 3 655369 "OEEEEEEEEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (503251+1572864*t)=13587797+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P15 (t : Nat) :
    Path (X (377817+1179648*t)) 17 (701+2187*t) 4 71779 "OEEOEEEEEEEOEEEEO" := by
  have base : Path 1133453 17 701 4 71779 "OEEOEEEEEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (377817+1179648*t)=1133453+3538944*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row10mod32P16 (t : Nat) :
    Path (Y (377817+1179648*t)) 17 (170210+531441*t) 7 5347 "OOOEEOEOOEOEEEEEE" := by
  have base : Path 10201079 17 170210 7 5347 "OOOEEOEOOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (377817+1179648*t)=10201079+31850496*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod32P17 (t : Nat) :
    Path (X (1133445+3538944*t)) 17 (170210+531441*t) 8 154063 "OEOEEOEOOEOEEEOEO" := by
  have base : Path 3400337 17 170210 8 154063 "OEOEEOEOOEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1133445+3538944*t)=3400337+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P18 (t : Nat) :
    Path (Y (1133445+3538944*t)) 17 (41360749+129140163*t) 11 251783 "OOEOOOOOOOOOEEEEE" := by
  have base : Path 30603035 17 41360749 11 251783 "OOEOOOOOOOOOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1133445+3538944*t)=30603035+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row10mod32P19 (t : Nat) :
    Path (X (6045043+18874368*t)) 21 (41360749+129140163*t) 14 8102909 "OOEOOOEOOOOOOOOOEEEEE" := by
  have base : Path 18135131 21 41360749 14 8102909 "OOEOOOEOOOOOOOOOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (6045043+18874368*t)=18135131+56623104*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row10mod32P20 (t : Nat) :
    Path (Y (6045043+18874368*t)) 21 (56737+177147*t) 6 1517075 "OEEEEOEEOEEEEEEEOOEOE" := by
  have base : Path 163216181 21 56737 6 1517075 "OEEEEOEEOEEEEEEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (6045043+18874368*t)=163216181+509607936*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod32P21 (t : Nat) :
    Path (X (19923+62208*t)) 8 (56737+177147*t) 5 319 "OOEOOEOE" := by
  have base : Path 59771 8 56737 5 319 "OOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (19923+62208*t)=59771+186624*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row10mod32P22 (t : Nat) :
    Path (Y (19923+62208*t)) 8 (6304+19683*t) 1 1 "OEEEEEEE" := by
  have base : Path 537941 8 6304 1 1 "OEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19923+62208*t)=537941+1679616*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row10mod32P23 (t : Nat) :
    Path (X (15739+49152*t)) 14 (6304+19683*t) 7 16783 "OOEEOEOEOEEOOE" := by
  have base : Path 47219 14 6304 7 16783 "OOEEOEOEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (15739+49152*t)=47219+147456*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P24 (t : Nat) :
    Path (Y (15739+49152*t)) 14 (18910+59049*t) 6 16123 "OEEOEEEOEOOEOE" := by
  have base : Path 424973 14 18910 6 16123 "OEEOEEEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (15739+49152*t)=424973+1327104*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P25 (t : Nat) :
    Path (X (251833+786432*t)) 18 (18910+59049*t) 8 300979 "OEEOEOEEEOEOEOOEOE" := by
  have base : Path 755501 18 18910 8 300979 "OEEOEOEEEOEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (251833+786432*t)=755501+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P26 (t : Nat) :
    Path (Y (251833+786432*t)) 18 (2101+6561*t) 4 4153 "OOOEEEEEEEEEOEEEEE" := by
  have base : Path 6799511 18 2101 4 4153 "OOOEEEEEEEEEOEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (251833+786432*t)=6799511+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P27 (t : Nat) :
    Path (X (2949+9216*t)) 10 (2101+6561*t) 5 1117 "OEOEEOEOOE" := by
  have base : Path 8849 10 2101 5 1117 "OEOEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2949+9216*t)=8849+27648*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row10mod32P28 (t : Nat) :
    Path (Y (2949+9216*t)) 10 (1530899+4782969*t) 9 27407 "OOEOOOOOOO" := by
  have base : Path 79643 10 1530899 9 27407 "OOEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2949+9216*t)=79643+248832*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod32P29 (t : Nat) :
    Path (X (1006849+3145728*t)) 20 (1530899+4782969*t) 12 20368715 "OEEEOEOEEOOOEEOOOOOO" := by
  have base : Path 3020549 20 1530899 12 20368715 "OEEEOEOEEOOOEEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1006849+3145728*t)=3020549+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P30 (t : Nat) :
    Path (Y (1006849+3145728*t)) 20 (170099+531441*t) 8 1318001 "OOOOEOEOEEEEEEEEEEOO" := by
  have base : Path 27184943 20 170099 8 1318001 "OOOOEOEOEEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1006849+3145728*t)=27184943+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P31 (t : Nat) :
    Path (X (2013625+6291456*t)) 21 (170099+531441*t) 10 15712075 "OEEOEOEEEEOEOEEEOOOOO" := by
  have base : Path 6040877 21 170099 10 15712075 "OEEOEOEEEEOEOEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2013625+6291456*t)=6040877+18874368*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P32 (t : Nat) :
    Path (Y (2013625+6291456*t)) 21 (170093+531441*t) 8 3116041 "OOOEEEEEEOEOEEEEEOOEO" := by
  have base : Path 54367895 21 170093 8 3116041 "OOOEEEEEEOEOEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2013625+6291456*t)=54367895+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P33 (t : Nat) :
    Path (X (6040861+18874368*t)) 21 (170093+531441*t) 9 4034581 "OEOOEEEOEEOEEEEOEOOEO" := by
  have base : Path 18122585 21 170093 9 4034581 "OEOOEEEOEEOEEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (6040861+18874368*t)=18122585+56623104*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row10mod32P34 (t : Nat) :
    Path (Y (6040861+18874368*t)) 21 (1530821+4782969*t) 9 2717431 "OOEEEEOEEOEEOOOEEEOEO" := by
  have base : Path 163103267 21 1530821 9 2717431 "OOEEEEOEEOEEOOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6040861+18874368*t)=163103267+509607936*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod32P35 (t : Nat) :
    Path (X (849495+2654208*t)) 15 (1530821+4782969*t) 9 72907 "OOOEOEEOOEOEOEO" := by
  have base : Path 2548487 15 1530821 9 72907 "OOOEOEEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (849495+2654208*t)=2548487+7962624*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row10mod32P36 (t : Nat) :
    Path (Y (849495+2654208*t)) 15 (18899+59049*t) 3 37 "OEOEOEEEEEEEEEE" := by
  have base : Path 22936385 15 18899 3 37 "OEOEOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (849495+2654208*t)=22936385+71663616*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row10mod32P37 (t : Nat) :
    Path (X (3931+12288*t)) 12 (18899+59049*t) 8 23309 "OOEEOOEOEOOO" := by
  have base : Path 11795 12 18899 8 23309 "OOEEOOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (3931+12288*t)=11795+36864*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P38 (t : Nat) :
    Path (Y (3931+12288*t)) 12 (18895+59049*t) 6 5467 "OEEOEOEOEOOE" := by
  have base : Path 106157 12 18895 6 5467 "OEEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (3931+12288*t)=106157+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P39 (t : Nat) :
    Path (X (31453+98304*t)) 15 (18895+59049*t) 8 48839 "OEOOEEOEOEOEOOE" := by
  have base : Path 94361 15 18895 8 48839 "OEOOEEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (31453+98304*t)=94361+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row10mod32P40 (t : Nat) :
    Path (Y (31453+98304*t)) 15 (6298+19683*t) 5 4871 "OOEEEEEOEOEOEEE" := by
  have base : Path 849251 15 6298 5 4871 "OOEEEEEOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (31453+98304*t)=849251+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P41 (t : Nat) :
    Path (X (283083+884736*t)) 15 (6298+19683*t) 5 4871 "OOEEEEEOEOEOEEE" := by
  have base : Path 849251 15 6298 5 4871 "OOEEEEEOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (283083+884736*t)=849251+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row10mod32P42 (t : Nat) :
    Path (Y (283083+884736*t)) 15 (1530379+4782969*t) 8 23651 "OEEOOOOEOEOOEEE" := by
  have base : Path 7643261 15 1530379 8 23651 "OEEOOOOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (283083+884736*t)=7643261+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row10mod32P43 (t : Nat) :
    Path (Y (42944853+134217728*t)) 27 (1530379+4782969*t) 11 88207415 "OOEOEEOEEEEEEEEOOOOEOEOOEEE" := by
  have base : Path 1159511051 27 1530379 11 88207415 "OOEOEEOEEEEEEEEOOOOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (42944853+134217728*t)=1159511051+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row10mod32 (t : Nat) (ih : Local (42944853+134217728*t)) :
    Transfer (42944853+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row10mod32P00 t) (row10mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row10mod32P02 t) (row10mod32P03 t)).mp
    ((pay t ih 5095507 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row10mod32P04 t) (row10mod32P05 t)).mp
    ((pay t ih 4529337 14155776 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row10mod32P06 t) (row10mod32P07 t)).mp
    ((pay t ih 1433109 4478976 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row10mod32P08 t) (row10mod32P09 t)).mp
    ((pay t ih 4026067 12582912 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row10mod32P10 t) (row10mod32P11 t)).mp
    ((pay t ih 53077 165888 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row10mod32P12 t) (row10mod32P13 t)).mp
    ((pay t ih 94359 294912 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row10mod32P14 t) (row10mod32P15 t)).mp
    ((pay t ih 503251 1572864 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row10mod32P16 t) (row10mod32P17 t)).mp
    ((pay t ih 377817 1179648 (by decide) (by decide) (by decide)) step7)
  have step9 := (P53Three.meeting (row10mod32P18 t) (row10mod32P19 t)).mp
    ((pay t ih 1133445 3538944 (by decide) (by decide) (by decide)) step8)
  have step10 := (P53Three.meeting (row10mod32P20 t) (row10mod32P21 t)).mp
    ((pay t ih 6045043 18874368 (by decide) (by decide) (by decide)) step9)
  have step11 := (P53Three.meeting (row10mod32P22 t) (row10mod32P23 t)).mp
    ((pay t ih 19923 62208 (by decide) (by decide) (by decide)) step10)
  have step12 := (P53Three.meeting (row10mod32P24 t) (row10mod32P25 t)).mp
    ((pay t ih 15739 49152 (by decide) (by decide) (by decide)) step11)
  have step13 := (P53Three.meeting (row10mod32P26 t) (row10mod32P27 t)).mp
    ((pay t ih 251833 786432 (by decide) (by decide) (by decide)) step12)
  have step14 := (P53Three.meeting (row10mod32P28 t) (row10mod32P29 t)).mp
    ((pay t ih 2949 9216 (by decide) (by decide) (by decide)) step13)
  have step15 := (P53Three.meeting (row10mod32P30 t) (row10mod32P31 t)).mp
    ((pay t ih 1006849 3145728 (by decide) (by decide) (by decide)) step14)
  have step16 := (P53Three.meeting (row10mod32P32 t) (row10mod32P33 t)).mp
    ((pay t ih 2013625 6291456 (by decide) (by decide) (by decide)) step15)
  have step17 := (P53Three.meeting (row10mod32P34 t) (row10mod32P35 t)).mp
    ((pay t ih 6040861 18874368 (by decide) (by decide) (by decide)) step16)
  have step18 := (P53Three.meeting (row10mod32P36 t) (row10mod32P37 t)).mp
    ((pay t ih 849495 2654208 (by decide) (by decide) (by decide)) step17)
  have step19 := (P53Three.meeting (row10mod32P38 t) (row10mod32P39 t)).mp
    ((pay t ih 3931 12288 (by decide) (by decide) (by decide)) step18)
  have step20 := (P53Three.meeting (row10mod32P40 t) (row10mod32P41 t)).mp
    ((pay t ih 31453 98304 (by decide) (by decide) (by decide)) step19)
  exact (P53Three.meeting (row10mod32P42 t) (row10mod32P43 t)).mp
    ((pay t ih 283083 884736 (by decide) (by decide) (by decide)) step20)


end P53N17
