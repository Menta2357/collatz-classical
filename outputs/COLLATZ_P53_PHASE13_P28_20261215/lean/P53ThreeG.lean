import P53ThreeRows

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem G00P00 (t : Nat) :
    Path (X (3413+4096*t)) 12 (5471+6561*t) 7 12149 "OEOEOEOEOEOO" := by
  have base : Path 10241 12 5471 7 12149 "OEOEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3413+4096*t)=10241+12288*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem G00P01 (t : Nat) :
    Path (X (7681+9216*t)) 10 (5471+6561*t) 5 2369 "OEEEOEOEOO" := by
  have base : Path 23045 10 5471 5 2369 "OEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (7681+9216*t)=23045+27648*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G00P02 (t : Nat) :
    Path (Y (7681+9216*t)) 10 (1328912+1594323*t) 8 8561 "OOOOEOEOOO" := by
  have base : Path 207407 10 1328912 8 8561 "OOOOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (7681+9216*t)=207407+248832*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G00P03 (t : Nat) :
    Path (X (61453+73728*t)) 13 (1328912+1594323*t) 10 114415 "OEOOOOOEOEOOO" := by
  have base : Path 184361 13 1328912 10 114415 "OEOOOOOEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (61453+73728*t)=184361+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G00P04 (t : Nat) :
    Path (Y (61453+73728*t)) 13 (147656+177147*t) 6 3973 "OOEEOEOEEOOEE" := by
  have base : Path 1659251 13 147656 6 3973 "OOEEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (61453+73728*t)=1659251+1990656*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G00P05 (t : Nat) :
    Path (X (737437+884736*t)) 15 (147656+177147*t) 7 63277 "OEOOEEEEEOEOOEO" := by
  have base : Path 2212313 15 147656 7 63277 "OEOOEEEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (737437+884736*t)=2212313+2654208*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem G00P06 (t : Nat) :
    Path (Y (737437+884736*t)) 15 (1328888+1594323*t) 7 40831 "OOEEEEOOOEEEOEO" := by
  have base : Path 19910819 15 1328888 7 40831 "OOEEEEOOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (737437+884736*t)=19910819+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem G00P07 (t : Nat) :
    Path (X (1966497+2359296*t)) 18 (1328888+1594323*t) 10 853715 "OEEEOOEOEOOOEOEOEO" := by
  have base : Path 5899493 18 1328888 10 853715 "OEEEOOEOEOOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1966497+2359296*t)=5899493+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G00P08 (t : Nat) :
    Path (Y (1966497+2359296*t)) 18 (3986657+4782969*t) 9 686771 "OOOOEEEEOEOEEEEOOO" := by
  have base : Path 53095439 18 3986657 9 686771 "OOOOEEEEOEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1966497+2359296*t)=53095439+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G00P09 (t : Nat) :
    Path (X (245811+294912*t)) 15 (3986657+4782969*t) 11 378631 "OOEOOOOEOEEOOOO" := by
  have base : Path 737435 15 3986657 11 378631 "OOEOOOOEOEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (245811+294912*t)=737435+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G00P10 (t : Nat) :
    Path (Y (245811+294912*t)) 15 (16406+19683*t) 4 1531 "OEEEEOOEEEOEEEE" := by
  have base : Path 6636917 15 16406 4 1531 "OEEEEOOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (245811+294912*t)=6636917+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G00P11 (t : Nat) :
    Path (Y (3413+4096*t)) 12 (16406+19683*t) 6 6317 "OOEOEEOEEEOO" := by
  have base : Path 92171 12 16406 6 6317 "OOEOEEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3413+4096*t)=92171+110592*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G00Transfer (t : Nat)
    (ih : IH (3413+4096*t)) :
    Transfer (3413+4096*t) := by
  intro hx
  have h0 := (meeting (G00P00 t) (G00P01 t)).mp hx
  have h1 := (meeting (G00P02 t) (G00P03 t)).mp ((payRow (r:=⟨3413,4096,7681,9216,4096⟩) t ih (by decide)) h0)
  have h2 := (meeting (G00P04 t) (G00P05 t)).mp ((payRow (r:=⟨3413,4096,61453,73728,4096⟩) t ih (by decide)) h1)
  have h3 := (meeting (G00P06 t) (G00P07 t)).mp ((payRow (r:=⟨3413,4096,737437,884736,4096⟩) t ih (by decide)) h2)
  have h4 := (meeting (G00P08 t) (G00P09 t)).mp ((payRow (r:=⟨3413,4096,1966497,2359296,4096⟩) t ih (by decide)) h3)
  exact (meeting (G00P10 t) (G00P11 t)).mp ((payRow (r:=⟨3413,4096,245811,294912,4096⟩) t ih (by decide)) h4)

theorem G01P00 (t : Nat) :
    Path (X (1365+8192*t)) 13 (365+2187*t) 6 3367 "OEOEOEOEOEOEE" := by
  have base : Path 4097 13 365 6 3367 "OEOEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1365+8192*t)=4097+24576*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem G01P01 (t : Nat) :
    Path (X (3073+18432*t)) 11 (365+2187*t) 4 619 "OEEEOEOEOEE" := by
  have base : Path 9221 11 365 4 619 "OEEEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3073+18432*t)=9221+55296*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G01P02 (t : Nat) :
    Path (Y (3073+18432*t)) 11 (88625+531441*t) 7 2683 "OOOOEOEOOEE" := by
  have base : Path 82991 11 88625 7 2683 "OOOOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3073+18432*t)=82991+497664*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G01P03 (t : Nat) :
    Path (X (24589+147456*t)) 14 (88625+531441*t) 9 36773 "OEOOOOOEOEOOEE" := by
  have base : Path 73769 14 88625 9 36773 "OEOOOOOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (24589+147456*t)=73769+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G01P04 (t : Nat) :
    Path (Y (24589+147456*t)) 14 (88624+531441*t) 7 16015 "OOEEOEOEEOOEOE" := by
  have base : Path 663923 14 88624 7 16015 "OOEEOEOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (24589+147456*t)=663923+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G01P05 (t : Nat) :
    Path (X (110653+663552*t)) 13 (88624+531441*t) 7 9101 "OEOOEOEEOOEOE" := by
  have base : Path 331961 13 88624 7 9101 "OEOOEOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (110653+663552*t)=331961+1990656*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G01P06 (t : Nat) :
    Path (Y (110653+663552*t)) 13 (9847+59049*t) 3 47 "OOEEEOEEEEEEE" := by
  have base : Path 2987651 13 9847 3 47 "OOEEEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (110653+663552*t)=2987651+17915904*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem G01P07 (t : Nat) :
    Path (X (41493+248832*t)) 10 (9847+59049*t) 4 367 "OEOEOEEEOE" := by
  have base : Path 124481 10 9847 4 367 "OEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (41493+248832*t)=124481+746496*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem G01P08 (t : Nat) :
    Path (Y (41493+248832*t)) 10 (29540+177147*t) 3 23 "OOEOEEEEEE" := by
  have base : Path 1120331 10 29540 3 23 "OOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (41493+248832*t)=1120331+6718464*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem G01P09 (t : Nat) :
    Path (X (131131+786432*t)) 18 (29540+177147*t) 9 539975 "OOEEOEEEOOEEOOEOEO" := by
  have base : Path 393395 18 29540 9 539975 "OOEEOEEEOOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (131131+786432*t)=393395+2359296*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem G01P10 (t : Nat) :
    Path (Y (131131+786432*t)) 18 (1094+6561*t) 4 419 "OEEOEEOOEEEEEEEEEE" := by
  have base : Path 3540557 18 1094 4 419 "OEEOEEOOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (131131+786432*t)=3540557+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem G01P11 (t : Nat) :
    Path (Y (1365+8192*t)) 13 (1094+6561*t) 5 1423 "OOEOEEOEEEOEE" := by
  have base : Path 36875 13 1094 5 1423 "OOEOEEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1365+8192*t)=36875+221184*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G01Transfer (t : Nat)
    (ih : IH (1365+8192*t)) :
    Transfer (1365+8192*t) := by
  intro hx
  have h0 := (meeting (G01P00 t) (G01P01 t)).mp hx
  have h1 := (meeting (G01P02 t) (G01P03 t)).mp ((payRow (r:=⟨1365,8192,3073,18432,4096⟩) t ih (by decide)) h0)
  have h2 := (meeting (G01P04 t) (G01P05 t)).mp ((payRow (r:=⟨1365,8192,24589,147456,4096⟩) t ih (by decide)) h1)
  have h3 := (meeting (G01P06 t) (G01P07 t)).mp ((payRow (r:=⟨1365,8192,110653,663552,4096⟩) t ih (by decide)) h2)
  have h4 := (meeting (G01P08 t) (G01P09 t)).mp ((payRow (r:=⟨1365,8192,41493,248832,4096⟩) t ih (by decide)) h3)
  exact (meeting (G01P10 t) (G01P11 t)).mp ((payRow (r:=⟨1365,8192,131131,786432,4096⟩) t ih (by decide)) h4)

theorem G02P00 (t : Nat) :
    Path (X (5461+8192*t)) 13 (4376+6561*t) 7 14197 "OEOEOEOEOEOEO" := by
  have base : Path 16385 13 4376 7 14197 "OEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5461+8192*t)=16385+24576*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem G02P01 (t : Nat) :
    Path (X (16387+24576*t)) 13 (4376+6561*t) 6 8365 "OOEOEEOEEEOEO" := by
  have base : Path 49163 13 4376 6 8365 "OOEOEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (16387+24576*t)=49163+73728*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem G02P02 (t : Nat) :
    Path (Y (16387+24576*t)) 13 (39376+59049*t) 6 8291 "OEEEOOEEOOEOE" := by
  have base : Path 442469 13 39376 6 8291 "OEEEOOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (16387+24576*t)=442469+663552*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem G02P03 (t : Nat) :
    Path (X (131101+196608*t)) 16 (39376+59049*t) 8 71431 "OEOOEEEOOEEOOEOE" := by
  have base : Path 393305 16 39376 8 71431 "OEOOEEEOOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (131101+196608*t)=393305+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem G02P04 (t : Nat) :
    Path (Y (131101+196608*t)) 16 (4375+6561*t) 4 493 "OOEEEEOEOEEEEEEE" := by
  have base : Path 3539747 16 4375 4 493 "OOEEEEOEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (131101+196608*t)=3539747+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem G02P05 (t : Nat) :
    Path (X (49159+73728*t)) 13 (4375+6561*t) 5 2603 "OOOEEEEOEEEOE" := by
  have base : Path 147479 13 4375 5 2603 "OOOEEEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (49159+73728*t)=147479+221184*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G02P06 (t : Nat) :
    Path (Y (49159+73728*t)) 13 (118117+177147*t) 6 3287 "OEOEEOOEOOEEE" := by
  have base : Path 1327313 13 118117 6 3287 "OEOEEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (49159+73728*t)=1327313+1990656*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G02P07 (t : Nat) :
    Path (X (393277+589824*t)) 16 (118117+177147*t) 8 31399 "OEOOEOEEOOEOOEEE" := by
  have base : Path 1179833 16 118117 8 31399 "OEOOEOEEOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (393277+589824*t)=1179833+1769472*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G02P08 (t : Nat) :
    Path (Y (393277+589824*t)) 16 (118118+177147*t) 6 95477 "OOEEEOEEEEEEOOEO" := by
  have base : Path 10618499 16 118118 6 95477 "OOEEEOEEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (393277+589824*t)=10618499+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem G02P09 (t : Nat) :
    Path (X (262183+393216*t)) 17 (118118+177147*t) 9 279163 "OOOEEOEEEOOEEOOEO" := by
  have base : Path 786551 17 118118 9 279163 "OOOEEOEEEOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (262183+393216*t)=786551+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem G02P10 (t : Nat) :
    Path (Y (262183+393216*t)) 17 (13124+19683*t) 5 1405 "OEOEEEOOOEEEEEEEE" := by
  have base : Path 7078961 17 13124 5 1405 "OEOEEEOOOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (262183+393216*t)=7078961+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem G02P11 (t : Nat) :
    Path (Y (5461+8192*t)) 13 (13124+19683*t) 6 8365 "OOEOEEOEEEOEO" := by
  have base : Path 147467 13 13124 6 8365 "OOEOEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5461+8192*t)=147467+221184*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem G02Transfer (t : Nat)
    (ih : IH (5461+8192*t)) :
    Transfer (5461+8192*t) := by
  intro hx
  have h0 := (meeting (G02P00 t) (G02P01 t)).mp hx
  have h1 := (meeting (G02P02 t) (G02P03 t)).mp ((payRow (r:=⟨5461,8192,16387,24576,4096⟩) t ih (by decide)) h0)
  have h2 := (meeting (G02P04 t) (G02P05 t)).mp ((payRow (r:=⟨5461,8192,131101,196608,4096⟩) t ih (by decide)) h1)
  have h3 := (meeting (G02P06 t) (G02P07 t)).mp ((payRow (r:=⟨5461,8192,49159,73728,4096⟩) t ih (by decide)) h2)
  have h4 := (meeting (G02P08 t) (G02P09 t)).mp ((payRow (r:=⟨5461,8192,393277,589824,4096⟩) t ih (by decide)) h3)
  exact (meeting (G02P10 t) (G02P11 t)).mp ((payRow (r:=⟨5461,8192,262183,393216,4096⟩) t ih (by decide)) h4)

end P53Three
