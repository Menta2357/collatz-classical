import P53N17Local

namespace P53N17

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row12mod32P00 (t : Nat) :
    Path (X (51333461+134217728*t)) 27 (148174444+387420489*t) 17 2400380477 "OEOEOEOEOEEOOEOOEOOOOOOOEOE" := by
  have base : Path 154000385 27 148174444 17 2400380477 "OEOEOEOEOEEOOEOOEOOOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (51333461+134217728*t)=154000385+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row12mod32P01 (t : Nat) :
    Path (X (6090835+15925248*t)) 16 (148174444+387420489*t) 12 969397 "OOEOOEOOOOOOOEOE" := by
  have base : Path 18272507 16 148174444 12 969397 "OOEOOEOOOOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (6090835+15925248*t)=18272507+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row12mod32P02 (t : Nat) :
    Path (Y (6090835+15925248*t)) 16 (203258+531441*t) 4 58523 "OEEEEEEOEEEEEOEO" := by
  have base : Path 164452565 16 203258 4 58523 "OEEEEEEOEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6090835+15925248*t)=164452565+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row12mod32P03 (t : Nat) :
    Path (X (676759+1769472*t)) 16 (203258+531441*t) 8 55769 "OOOEOEOEEEOOEEEO" := by
  have base : Path 2030279 16 203258 8 55769 "OOOEOEOEEEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (676759+1769472*t)=2030279+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row12mod32P04 (t : Nat) :
    Path (Y (676759+1769472*t)) 16 (609772+1594323*t) 7 31861 "OEOEOEOEEOEOEEOE" := by
  have base : Path 18272513 16 609772 7 31861 "OEOEOEOEEOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (676759+1769472*t)=18272513+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row12mod32P05 (t : Nat) :
    Path (X (5414077+14155776*t)) 19 (609772+1594323*t) 9 270197 "OEOOEOEOEOEEOEOEEOE" := by
  have base : Path 16242233 19 609772 9 270197 "OEOOEOEOEOEEOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5414077+14155776*t)=16242233+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row12mod32P06 (t : Nat) :
    Path (Y (5414077+14155776*t)) 19 (1829315+4782969*t) 8 273181 "OOEEEOEOEOEEEOEOOEE" := by
  have base : Path 146180099 19 1829315 8 273181 "OOEEEOEOEOEEEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (5414077+14155776*t)=146180099+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row12mod32P07 (t : Nat) :
    Path (Y (51333461+134217728*t)) 27 (1829315+4782969*t) 11 146927671 "OOEOEEOEEEEEEEEOOOOEOEOEEEO" := by
  have base : Path 1386003467 27 1829315 11 146927671 "OOEOEEOEEEEEEEEOOOOEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (51333461+134217728*t)=1386003467+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row12mod32 (t : Nat) (ih : Local (51333461+134217728*t)) :
    Transfer (51333461+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row12mod32P00 t) (row12mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row12mod32P02 t) (row12mod32P03 t)).mp
    ((pay t ih 6090835 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row12mod32P04 t) (row12mod32P05 t)).mp
    ((pay t ih 676759 1769472 (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row12mod32P06 t) (row12mod32P07 t)).mp
    ((pay t ih 5414077 14155776 (by decide) (by decide) (by decide)) step2)

theorem row14mod32P00 (t : Nat) :
    Path (X (59722069+134217728*t)) 27 (172388225+387420489*t) 17 2459100733 "OEOEOEOEOEEOOEOOEOOOOOOEOEO" := by
  have base : Path 179166209 27 172388225 17 2459100733 "OEOEOEOEOEEOOEOOEOOOOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (59722069+134217728*t)=179166209+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row14mod32P01 (t : Nat) :
    Path (X (7086163+15925248*t)) 16 (172388225+387420489*t) 12 998069 "OOEOOEOOOOOOEOEO" := by
  have base : Path 21258491 16 172388225 12 998069 "OOEOOEOOOOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7086163+15925248*t)=21258491+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row14mod32P02 (t : Nat) :
    Path (Y (7086163+15925248*t)) 16 (709418+1594323*t) 5 97745 "OEEEEEEOEEEEOOEO" := by
  have base : Path 191326421 16 709418 5 97745 "OEEEEEEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7086163+15925248*t)=191326421+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row14mod32P03 (t : Nat) :
    Path (X (787351+1769472*t)) 16 (709418+1594323*t) 9 89483 "OOOEOEOEEEOOOOEE" := by
  have base : Path 2362055 16 709418 9 89483 "OOOEOEOEEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (787351+1769472*t)=2362055+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row14mod32P04 (t : Nat) :
    Path (Y (787351+1769472*t)) 16 (709417+1594323*t) 7 19573 "OEOEOEOEEOEOOEEE" := by
  have base : Path 21258497 16 709417 7 19573 "OEOEOEOEEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (787351+1769472*t)=21258497+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row14mod32P05 (t : Nat) :
    Path (X (7086165+15925248*t)) 16 (709417+1594323*t) 7 19573 "OEOEOEOEEOEOOEEE" := by
  have base : Path 21258497 16 709417 7 19573 "OEOEOEOEEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (7086165+15925248*t)=21258497+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row14mod32P06 (t : Nat) :
    Path (Y (7086165+15925248*t)) 16 (19154252+43046721*t) 8 56597 "OOEOEEOEOEEOOOEE" := by
  have base : Path 191326475 16 19154252 8 56597 "OOEOEEOEOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7086165+15925248*t)=191326475+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row14mod32P07 (t : Nat) :
    Path (Y (59722069+134217728*t)) 27 (19154252+43046721*t) 13 911307247 "OOEOEEOEEEEEEEEOOOOEOEOOOEO" := by
  have base : Path 1612495883 27 19154252 13 911307247 "OOEOEEOEEEEEEEEOOOOEOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (59722069+134217728*t)=1612495883+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row14mod32 (t : Nat) (ih : Local (59722069+134217728*t)) :
    Transfer (59722069+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row14mod32P00 t) (row14mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row14mod32P02 t) (row14mod32P03 t)).mp
    ((pay t ih 7086163 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row14mod32P04 t) (row14mod32P05 t)).mp
    ((pay t ih 787351 1769472 (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row14mod32P06 t) (row14mod32P07 t)).mp
    ((pay t ih 7086165 15925248 (by decide) (by decide) (by decide)) step2)

theorem row18mod32P00 (t : Nat) :
    Path (X (76499285+134217728*t)) 27 (73605262+129140163*t) 16 814107839 "OEOEOEOEOEEOOEOOEOOOOOOEEOE" := by
  have base : Path 229497857 27 73605262 16 814107839 "OEOEOEOEOEEOOEOOEOOOOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (76499285+134217728*t)=229497857+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row18mod32P01 (t : Nat) :
    Path (X (9076819+15925248*t)) 16 (73605262+129140163*t) 11 329959 "OOEOOEOOOOOOEEOE" := by
  have base : Path 27230459 16 73605262 11 329959 "OOEOOEOOOOOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (9076819+15925248*t)=27230459+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row18mod32P02 (t : Nat) :
    Path (Y (9076819+15925248*t)) 16 (302903+531441*t) 4 46235 "OEEEEEEOEEEEOEEO" := by
  have base : Path 245074133 16 302903 4 46235 "OEEEEEEOEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9076819+15925248*t)=245074133+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row18mod32P03 (t : Nat) :
    Path (X (179497+314928*t)) 4 (302903+531441*t) 2 11 "OEEO" := by
  have base : Path 538493 4 302903 2 11 "OEEO" := by
    unfold Path
    decide +kernel
  rw [show X (179497+314928*t)=538493+944784*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row18mod32P04 (t : Nat) :
    Path (Y (179497+314928*t)) 4 (8178367+14348907*t) 3 19 "OOOE" := by
  have base : Path 4846439 4 8178367 3 19 "OOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (179497+314928*t)=4846439+8503056*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row18mod32P05 (t : Nat) :
    Path (X (9076821+15925248*t)) 16 (8178367+14348907*t) 9 217117 "OEOEOEOEEOEOOOOE" := by
  have base : Path 27230465 16 8178367 9 217117 "OEOEOEOEEOEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (9076821+15925248*t)=27230465+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row18mod32P06 (t : Nat) :
    Path (Y (9076821+15925248*t)) 16 (8178364+14348907*t) 7 16135 "OOEOEEOEOEEOOEEE" := by
  have base : Path 245074187 16 8178364 7 16135 "OOEOEEOEOEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9076821+15925248*t)=245074187+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row18mod32P07 (t : Nat) :
    Path (Y (76499285+134217728*t)) 27 (8178364+14348907*t) 12 298176677 "OOEOEEOEEEEEEEEOOOOEOEOOEOE" := by
  have base : Path 2065480715 27 8178364 12 298176677 "OOEOEEOEEEEEEEEOOOOEOEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (76499285+134217728*t)=2065480715+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row18mod32 (t : Nat) (ih : Local (76499285+134217728*t)) :
    Transfer (76499285+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row18mod32P00 t) (row18mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row18mod32P02 t) (row18mod32P03 t)).mp
    ((pay t ih 9076819 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row18mod32P04 t) (row18mod32P05 t)).mp
    ((pay t ih 179497 314928 (by decide) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row18mod32P06 t) (row18mod32P07 t)).mp
    ((pay t ih 9076821 15925248 (by decide) (by decide) (by decide)) step2)

theorem row20mod32P00 (t : Nat) :
    Path (X (84887893+134217728*t)) 27 (81676522+129140163*t) 16 788942015 "OEOEOEOEOEEOOEOOEOOOOOOOEEE" := by
  have base : Path 254663681 27 81676522 16 788942015 "OEOEOEOEOEEOOEOOEOOOOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (84887893+134217728*t)=254663681+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row20mod32P01 (t : Nat) :
    Path (X (10072147+15925248*t)) 16 (81676522+129140163*t) 11 317671 "OOEOOEOOOOOOOEEE" := by
  have base : Path 30216443 16 81676522 11 317671 "OOEOOEOOOOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (10072147+15925248*t)=30216443+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row20mod32P02 (t : Nat) :
    Path (Y (10072147+15925248*t)) 16 (336118+531441*t) 4 42139 "OEEEEEEOEEEEEOOE" := by
  have base : Path 271947989 16 336118 4 42139 "OEEEEEEOEEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (10072147+15925248*t)=271947989+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row20mod32P03 (t : Nat) :
    Path (X (398361+629856*t)) 5 (336118+531441*t) 2 11 "OEEOE" := by
  have base : Path 1195085 5 336118 2 11 "OEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (398361+629856*t)=1195085+1889568*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row20mod32P04 (t : Nat) :
    Path (Y (398361+629856*t)) 5 (9075179+14348907*t) 3 19 "OOOEE" := by
  have base : Path 10755767 5 9075179 3 19 "OOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (398361+629856*t)=10755767+17006112*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row20mod32P05 (t : Nat) :
    Path (X (3979123+6291456*t)) 21 (9075179+14348907*t) 13 4645375 "OOEOOOEOOEEOOOEEOOOEE" := by
  have base : Path 11937371 21 9075179 13 4645375 "OOEOOOEOOEEOOOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3979123+6291456*t)=11937371+18874368*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row20mod32P06 (t : Nat) :
    Path (Y (3979123+6291456*t)) 21 (112040+177147*t) 7 1632313 "OEEEEOEEOOEEEEOEEOEEO" := by
  have base : Path 107436341 21 112040 7 1632313 "OEEEEOEEOOEEEEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3979123+6291456*t)=107436341+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row20mod32P07 (t : Nat) :
    Path (X (104917+165888*t)) 11 (112040+177147*t) 6 2983 "OEOEOEOOEEO" := by
  have base : Path 314753 11 112040 6 2983 "OEOEOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (104917+165888*t)=314753+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row20mod32P08 (t : Nat) :
    Path (Y (104917+165888*t)) 11 (3025046+4782969*t) 7 6535 "OOEOEEOOOEO" := by
  have base : Path 2832779 11 3025046 7 6535 "OOEOEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (104917+165888*t)=2832779+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row20mod32P09 (t : Nat) :
    Path (X (1678683+2654208*t)) 15 (3025046+4782969*t) 9 115495 "OOEEOOEOEEOOOEO" := by
  have base : Path 5036051 15 3025046 9 115495 "OOEEOOEOEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1678683+2654208*t)=5036051+7962624*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row20mod32P10 (t : Nat) :
    Path (Y (1678683+2654208*t)) 15 (336116+531441*t) 5 5065 "OEEOEOEOEEEEOEE" := by
  have base : Path 45324461 15 336116 5 5065 "OEEOEOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1678683+2654208*t)=45324461+71663616*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row20mod32P11 (t : Nat) :
    Path (X (186519+294912*t)) 15 (336116+531441*t) 9 49291 "OOOEOEOEOEOOOEE" := by
  have base : Path 559559 15 336116 9 49291 "OOOEOEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (186519+294912*t)=559559+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row20mod32P12 (t : Nat) :
    Path (Y (186519+294912*t)) 15 (336115+531441*t) 7 12149 "OEOEOEOEOEOOEEE" := by
  have base : Path 5036033 15 336115 7 12149 "OEOEOEOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (186519+294912*t)=5036033+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row20mod32P13 (t : Nat) :
    Path (X (994771+1572864*t)) 19 (336115+531441*t) 10 244685 "OOEOOEOEOEOEOEOOEEE" := by
  have base : Path 2984315 19 336115 10 244685 "OOEOOEOEOEOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (994771+1572864*t)=2984315+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row20mod32P14 (t : Nat) :
    Path (Y (994771+1572864*t)) 19 (4151+6561*t) 4 753691 "OEEEEEEEEEEEEEEOOEO" := by
  have base : Path 26858837 19 4151 4 753691 "OEEEEEEEEEEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (994771+1572864*t)=26858837+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row20mod32P15 (t : Nat) :
    Path (X (23317+36864*t)) 12 (4151+6561*t) 5 3917 "OEOEOEEEEOEO" := by
  have base : Path 69953 12 4151 5 3917 "OEOEOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (23317+36864*t)=69953+110592*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row20mod32P16 (t : Nat) :
    Path (Y (23317+36864*t)) 12 (37351+59049*t) 5 1999 "OOEOEEEEOEOE" := by
  have base : Path 629579 12 37351 5 1999 "OOEOEEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (23317+36864*t)=629579+995328*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row20mod32P17 (t : Nat) :
    Path (X (139905+221184*t)) 13 (37351+59049*t) 6 5699 "OEEEOEOOOOEEE" := by
  have base : Path 419717 13 37351 6 5699 "OEEEOEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (139905+221184*t)=419717+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row20mod32P18 (t : Nat) :
    Path (Y (139905+221184*t)) 13 (112051+177147*t) 5 227 "OOOOEOEEEEEEE" := by
  have base : Path 3777455 13 112051 5 227 "OOOOEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (139905+221184*t)=3777455+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row20mod32P19 (t : Nat) :
    Path (X (497437+786432*t)) 18 (112051+177147*t) 9 300565 "OEOOEEEOEOEOOEOEOE" := by
  have base : Path 1492313 18 112051 9 300565 "OEOOEEEOEOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (497437+786432*t)=1492313+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row20mod32P20 (t : Nat) :
    Path (Y (497437+786432*t)) 18 (4150+6561*t) 4 1261 "OOEEEEOEEEOEEEEEEE" := by
  have base : Path 13430819 18 4150 4 1261 "OOEEEEOEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (497437+786432*t)=13430819+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row20mod32P21 (t : Nat) :
    Path (X (7771+12288*t)) 12 (4150+6561*t) 6 1765 "OOEEOOEOOEEE" := by
  have base : Path 23315 12 4150 6 1765 "OOEEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (7771+12288*t)=23315+36864*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row20mod32P22 (t : Nat) :
    Path (Y (7771+12288*t)) 12 (112043+177147*t) 7 14609 "OEEOEOEOOOEO" := by
  have base : Path 209837 12 112043 7 14609 "OEEOEOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7771+12288*t)=209837+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row20mod32P23 (t : Nat) :
    Path (X (62173+98304*t)) 15 (112043+177147*t) 9 132181 "OEOOEEOEOEOOOEO" := by
  have base : Path 186521 15 112043 9 132181 "OEOOEEOEOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (62173+98304*t)=186521+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row20mod32P24 (t : Nat) :
    Path (Y (62173+98304*t)) 15 (12449+19683*t) 5 6919 "OOEEEEEOEOEEOEE" := by
  have base : Path 1678691 15 12449 5 6919 "OOEEEEEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (62173+98304*t)=1678691+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row20mod32P25 (t : Nat) :
    Path (X (559563+884736*t)) 15 (12449+19683*t) 5 6919 "OOEEEEEOEOEEOEE" := by
  have base : Path 1678691 15 12449 5 6919 "OOEEEEEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (559563+884736*t)=1678691+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row20mod32P26 (t : Nat) :
    Path (Y (559563+884736*t)) 15 (3025057+4782969*t) 8 29795 "OEEOOOOEOEOEEOE" := by
  have base : Path 15108221 15 3025057 8 29795 "OEEOOOOEOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (559563+884736*t)=15108221+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row20mod32P27 (t : Nat) :
    Path (Y (84887893+134217728*t)) 27 (3025057+4782969*t) 11 113373239 "OOEOEEOEEEEEEEEOOOOEOEOEEOE" := by
  have base : Path 2291973131 27 3025057 11 113373239 "OOEOEEOEEEEEEEEOOOOEOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (84887893+134217728*t)=2291973131+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row20mod32 (t : Nat) (ih : Local (84887893+134217728*t)) :
    Transfer (84887893+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row20mod32P00 t) (row20mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row20mod32P02 t) (row20mod32P03 t)).mp
    ((pay t ih 10072147 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row20mod32P04 t) (row20mod32P05 t)).mp
    ((pay t ih 398361 629856 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row20mod32P06 t) (row20mod32P07 t)).mp
    ((pay t ih 3979123 6291456 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row20mod32P08 t) (row20mod32P09 t)).mp
    ((pay t ih 104917 165888 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row20mod32P10 t) (row20mod32P11 t)).mp
    ((pay t ih 1678683 2654208 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row20mod32P12 t) (row20mod32P13 t)).mp
    ((pay t ih 186519 294912 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row20mod32P14 t) (row20mod32P15 t)).mp
    ((pay t ih 994771 1572864 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row20mod32P16 t) (row20mod32P17 t)).mp
    ((pay t ih 23317 36864 (by decide) (by decide) (by decide)) step7)
  have step9 := (P53Three.meeting (row20mod32P18 t) (row20mod32P19 t)).mp
    ((pay t ih 139905 221184 (by decide) (by decide) (by decide)) step8)
  have step10 := (P53Three.meeting (row20mod32P20 t) (row20mod32P21 t)).mp
    ((pay t ih 497437 786432 (by decide) (by decide) (by decide)) step9)
  have step11 := (P53Three.meeting (row20mod32P22 t) (row20mod32P23 t)).mp
    ((pay t ih 7771 12288 (by decide) (by decide) (by decide)) step10)
  have step12 := (P53Three.meeting (row20mod32P24 t) (row20mod32P25 t)).mp
    ((pay t ih 62173 98304 (by decide) (by decide) (by decide)) step11)
  exact (P53Three.meeting (row20mod32P26 t) (row20mod32P27 t)).mp
    ((pay t ih 559563 884736 (by decide) (by decide) (by decide)) step12)

theorem row26mod32P00 (t : Nat) :
    Path (X (110053717+134217728*t)) 27 (105890303+129140163*t) 16 847662271 "OEOEOEOEOEEOOEOOEOOOOOOEEEO" := by
  have base : Path 330161153 27 105890303 16 847662271 "OEOEOEOEOEEOOEOOEOOOOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (110053717+134217728*t)=330161153+402653184*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row26mod32P01 (t : Nat) :
    Path (X (13058131+15925248*t)) 16 (105890303+129140163*t) 11 346343 "OOEOOEOOOOOOEEEO" := by
  have base : Path 39174395 16 105890303 11 346343 "OOEOOEOOOOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (13058131+15925248*t)=39174395+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row26mod32P02 (t : Nat) :
    Path (Y (13058131+15925248*t)) 16 (435763+531441*t) 4 29851 "OEEEEEEOEEEEOEOE" := by
  have base : Path 352569557 16 435763 4 29851 "OEEEEEEOEEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (13058131+15925248*t)=352569557+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row26mod32P03 (t : Nat) :
    Path (X (11607225+14155776*t)) 19 (435763+531441*t) 8 288947 "OEEOEOEEOOOEEEEOEOE" := by
  have base : Path 34821677 19 435763 8 288947 "OEEOEOEEOOOEEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (11607225+14155776*t)=34821677+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P04 (t : Nat) :
    Path (Y (11607225+14155776*t)) 19 (1307288+1594323*t) 7 338179 "OOOEEEEEOEEOEEOEEEO" := by
  have base : Path 313395095 19 1307288 7 338179 "OOOEEEEEOEEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (11607225+14155776*t)=313395095+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row26mod32P05 (t : Nat) :
    Path (X (3672597+4478976*t)) 11 (1307288+1594323*t) 5 2125 "OEOEOEEEOEO" := by
  have base : Path 11017793 11 1307288 5 2125 "OEOEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3672597+4478976*t)=11017793+13436928*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row26mod32P06 (t : Nat) :
    Path (Y (3672597+4478976*t)) 11 (1307287+1594323*t) 3 23 "OOEOEEEEEEE" := by
  have base : Path 99160139 11 1307287 3 23 "OOEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3672597+4478976*t)=99160139+120932352*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row26mod32P07 (t : Nat) :
    Path (X (10317523+12582912*t)) 22 (1307287+1594323*t) 11 3998311 "OOEOOEOEEOEEOEEOOEOEOE" := by
  have base : Path 30952571 22 1307287 11 3998311 "OOEOOEOEEOEEOEEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (10317523+12582912*t)=30952571+37748736*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P08 (t : Nat) :
    Path (Y (10317523+12582912*t)) 22 (145255+177147*t) 7 4168153 "OEEEEEEEOEOEEOEEEOEOOE" := by
  have base : Path 278573141 22 145255 7 4168153 "OEEEEEEEOEOEEOEEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (10317523+12582912*t)=278573141+339738624*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P09 (t : Nat) :
    Path (X (136021+165888*t)) 11 (145255+177147*t) 6 2855 "OEOEOEOEOOE" := by
  have base : Path 408065 11 145255 6 2855 "OEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (136021+165888*t)=408065+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row26mod32P10 (t : Nat) :
    Path (Y (136021+165888*t)) 11 (1307285+1594323*t) 6 3757 "OOEOEEOEEOO" := by
  have base : Path 3672587 11 1307285 6 3757 "OOEOEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (136021+165888*t)=3672587+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row26mod32P11 (t : Nat) :
    Path (X (241815+294912*t)) 15 (1307285+1594323*t) 10 194977 "OOOEOEOEOEOEOOO" := by
  have base : Path 725447 15 1307285 10 194977 "OOOEOEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (241815+294912*t)=725447+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row26mod32P12 (t : Nat) :
    Path (Y (241815+294912*t)) 15 (1307281+1594323*t) 8 50783 "OEOEOEOEOEOEOOE" := by
  have base : Path 6529025 15 1307281 8 50783 "OEOEOEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (241815+294912*t)=6529025+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row26mod32P13 (t : Nat) :
    Path (X (1289683+1572864*t)) 19 (1307281+1594323*t) 11 963431 "OOEOOEOEOEOEOEOEOOE" := by
  have base : Path 3869051 19 1307281 11 963431 "OOEOOEOEOEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1289683+1572864*t)=3869051+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P14 (t : Nat) :
    Path (Y (1289683+1572864*t)) 19 (598+729*t) 2 131075 "OEEEEEEEEEEEEEEEEOE" := by
  have base : Path 34821461 19 598 2 131075 "OEEEEEEEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1289683+1572864*t)=34821461+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P15 (t : Nat) :
    Path (X (483825+589824*t)) 16 (598+729*t) 3 649 "OEEEEEEOOEEEEEEE" := by
  have base : Path 1451477 16 598 3 649 "OEEEEEEOOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (483825+589824*t)=1451477+1769472*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row26mod32P16 (t : Nat) :
    Path (Y (483825+589824*t)) 16 (317796533+387420489*t) 13 1912403 "OOOOOOOEOEOEOOOO" := by
  have base : Path 13063295 16 317796533 13 1912403 "OOOOOOOEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (483825+589824*t)=13063295+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row26mod32P17 (t : Nat) :
    Path (X (2580403+3145728*t)) 20 (317796533+387420489*t) 16 67267877 "OOEOOOOOOOOEOEOEOOOO" := by
  have base : Path 7741211 20 317796533 16 67267877 "OOEOOOOOOOOEOEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2580403+3145728*t)=7741211+9437184*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P18 (t : Nat) :
    Path (Y (2580403+3145728*t)) 20 (435935+531441*t) 8 197099 "OEEEEOOOOOOEEEEEEOEE" := by
  have base : Path 69670901 20 435935 8 197099 "OEEEEOOOOOOEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2580403+3145728*t)=69670901+84934656*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P19 (t : Nat) :
    Path (X (7741177+9437184*t)) 20 (435935+531441*t) 9 2178521 "OEEOEOOEEEEOEEOEOOEO" := by
  have base : Path 23223533 20 435935 9 2178521 "OEEOEOOEEEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7741177+9437184*t)=23223533+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row26mod32P20 (t : Nat) :
    Path (Y (7741177+9437184*t)) 20 (48437+59049*t) 5 8555 "OOOEEEOEEEEEEOEEEEEE" := by
  have base : Path 209011799 20 48437 5 8555 "OOOEEEOEEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7741177+9437184*t)=209011799+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row26mod32P21 (t : Nat) :
    Path (X (40315+49152*t)) 14 (48437+59049*t) 8 58541 "OOEEOEOEOEEOOO" := by
  have base : Path 120947 14 48437 8 58541 "OOEEOEOEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (40315+49152*t)=120947+147456*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P22 (t : Nat) :
    Path (Y (40315+49152*t)) 14 (145304+177147*t) 7 56561 "OEEOEEEOEOOEOO" := by
  have base : Path 1088525 14 145304 7 56561 "OEEOEEEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (40315+49152*t)=1088525+1327104*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P23 (t : Nat) :
    Path (X (645049+786432*t)) 18 (145304+177147*t) 9 1034009 "OEEOEOEEEOEOEOOEOO" := by
  have base : Path 1935149 18 145304 9 1034009 "OEEOEOEEEOEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (645049+786432*t)=1935149+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P24 (t : Nat) :
    Path (Y (645049+786432*t)) 18 (16145+19683*t) 5 143531 "OOOEEEEEEEEEOEEEEO" := by
  have base : Path 17416343 18 16145 5 143531 "OOOEEEEEEEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (645049+786432*t)=17416343+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P25 (t : Nat) :
    Path (X (20155+24576*t)) 13 (16145+19683*t) 7 18511 "OOEEOEEOOEEOO" := by
  have base : Path 60467 13 16145 7 18511 "OOEEOEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (20155+24576*t)=60467+73728*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P26 (t : Nat) :
    Path (Y (20155+24576*t)) 13 (5381+6561*t) 4 547 "OEEOEEOEOEEEE" := by
  have base : Path 544205 13 5381 4 547 "OEEOEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (20155+24576*t)=544205+663552*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P27 (t : Nat) :
    Path (X (30229+36864*t)) 12 (5381+6561*t) 5 3149 "OEOEOEEEOEEO" := by
  have base : Path 90689 12 5381 5 3149 "OEOEOEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (30229+36864*t)=90689+110592*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row26mod32P28 (t : Nat) :
    Path (Y (30229+36864*t)) 12 (16141+19683*t) 4 1093 "OOEOEEEEEEOE" := by
  have base : Path 816203 12 16141 4 1093 "OOEOEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (30229+36864*t)=816203+995328*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row26mod32P29 (t : Nat) :
    Path (X (10075+12288*t)) 12 (16141+19683*t) 7 7087 "OOEEOOEOEOOE" := by
  have base : Path 30227 12 16141 7 7087 "OOEEOOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (10075+12288*t)=30227+36864*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P30 (t : Nat) :
    Path (Y (10075+12288*t)) 12 (145259+177147*t) 7 18449 "OEEOEOEOEOOO" := by
  have base : Path 272045 12 145259 7 18449 "OEEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (10075+12288*t)=272045+331776*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P31 (t : Nat) :
    Path (X (80605+98304*t)) 15 (145259+177147*t) 9 162901 "OEOOEEOEOEOEOOO" := by
  have base : Path 241817 15 145259 9 162901 "OEOOEEOEOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (80605+98304*t)=241817+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row26mod32P32 (t : Nat) :
    Path (Y (80605+98304*t)) 15 (48419+59049*t) 6 30997 "OOEEEEEOEOEOEEO" := by
  have base : Path 2176355 15 48419 6 30997 "OOEEEEEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (80605+98304*t)=2176355+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P33 (t : Nat) :
    Path (X (725451+884736*t)) 15 (48419+59049*t) 6 30997 "OOEEEEEOEOEOEEO" := by
  have base : Path 2176355 15 48419 6 30997 "OOEEEEEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (725451+884736*t)=2176355+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row26mod32P34 (t : Nat) :
    Path (Y (725451+884736*t)) 15 (11765591+14348907*t) 9 87337 "OEEOOOOEOEOOEEO" := by
  have base : Path 19587197 15 11765591 9 87337 "OEEOOOOEOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (725451+884736*t)=19587197+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row26mod32P35 (t : Nat) :
    Path (Y (110053717+134217728*t)) 27 (11765591+14348907*t) 12 331731109 "OOEOEEOEEEEEEEEOOOOEOEOOEEO" := by
  have base : Path 2971450379 27 11765591 12 331731109 "OOEOEEOEEEEEEEEOOOOEOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (110053717+134217728*t)=2971450379+3623878656*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row26mod32 (t : Nat) (ih : Local (110053717+134217728*t)) :
    Transfer (110053717+134217728*t) := by
  intro hx
  have step0 := (P53Three.meeting (row26mod32P00 t) (row26mod32P01 t)).mp hx
  have step1 := (P53Three.meeting (row26mod32P02 t) (row26mod32P03 t)).mp
    ((pay t ih 13058131 15925248 (by decide) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row26mod32P04 t) (row26mod32P05 t)).mp
    ((pay t ih 11607225 14155776 (by decide) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row26mod32P06 t) (row26mod32P07 t)).mp
    ((pay t ih 3672597 4478976 (by decide) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row26mod32P08 t) (row26mod32P09 t)).mp
    ((pay t ih 10317523 12582912 (by decide) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row26mod32P10 t) (row26mod32P11 t)).mp
    ((pay t ih 136021 165888 (by decide) (by decide) (by decide)) step4)
  have step6 := (P53Three.meeting (row26mod32P12 t) (row26mod32P13 t)).mp
    ((pay t ih 241815 294912 (by decide) (by decide) (by decide)) step5)
  have step7 := (P53Three.meeting (row26mod32P14 t) (row26mod32P15 t)).mp
    ((pay t ih 1289683 1572864 (by decide) (by decide) (by decide)) step6)
  have step8 := (P53Three.meeting (row26mod32P16 t) (row26mod32P17 t)).mp
    ((pay t ih 483825 589824 (by decide) (by decide) (by decide)) step7)
  have step9 := (P53Three.meeting (row26mod32P18 t) (row26mod32P19 t)).mp
    ((pay t ih 2580403 3145728 (by decide) (by decide) (by decide)) step8)
  have step10 := (P53Three.meeting (row26mod32P20 t) (row26mod32P21 t)).mp
    ((pay t ih 7741177 9437184 (by decide) (by decide) (by decide)) step9)
  have step11 := (P53Three.meeting (row26mod32P22 t) (row26mod32P23 t)).mp
    ((pay t ih 40315 49152 (by decide) (by decide) (by decide)) step10)
  have step12 := (P53Three.meeting (row26mod32P24 t) (row26mod32P25 t)).mp
    ((pay t ih 645049 786432 (by decide) (by decide) (by decide)) step11)
  have step13 := (P53Three.meeting (row26mod32P26 t) (row26mod32P27 t)).mp
    ((pay t ih 20155 24576 (by decide) (by decide) (by decide)) step12)
  have step14 := (P53Three.meeting (row26mod32P28 t) (row26mod32P29 t)).mp
    ((pay t ih 30229 36864 (by decide) (by decide) (by decide)) step13)
  have step15 := (P53Three.meeting (row26mod32P30 t) (row26mod32P31 t)).mp
    ((pay t ih 10075 12288 (by decide) (by decide) (by decide)) step14)
  have step16 := (P53Three.meeting (row26mod32P32 t) (row26mod32P33 t)).mp
    ((pay t ih 80605 98304 (by decide) (by decide) (by decide)) step15)
  exact (P53Three.meeting (row26mod32P34 t) (row26mod32P35 t)).mp
    ((pay t ih 725451 884736 (by decide) (by decide) (by decide)) step16)


end P53N17
