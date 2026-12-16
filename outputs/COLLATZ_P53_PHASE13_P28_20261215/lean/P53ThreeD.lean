import P53ThreeRows

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem D00P00 (t : Nat) :
    Path (X (2360067+4718592*t)) 19 (265808+531441*t) 9 309055 "OOEOEEOEOEEOOEEOOEE" := by
  have base : Path 7080203 19 265808 9 309055 "OOEOEEOEOEEOOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (2360067+4718592*t)=7080203+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D00P01 (t : Nat) :
    Path (Y (2360067+4718592*t)) 19 (265808+531441*t) 7 304681 "OEEEOOEEEOOEOEEEEEO" := by
  have base : Path 63721829 19 265808 7 304681 "OEEEOOEEEOOEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2360067+4718592*t)=63721829+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D00Transfer (t : Nat)
    (_ih : IH (2360067+4718592*t)) :
    Transfer (2360067+4718592*t) := by
  intro hx
  exact (meeting (D00P00 t) (D00P01 t)).mp hx

theorem D01P00 (t : Nat) :
    Path (X (771+9437184*t)) 20 (395+4782969*t) 11 4092215 "OOEOEEOEOEEOOEEOOEOO" := by
  have base : Path 2315 20 395 11 4092215 "OOEOEEOEOEEOOEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (771+9437184*t)=2315+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D01P01 (t : Nat) :
    Path (X (31+393216*t)) 17 (395+4782969*t) 12 1286545 "OOOOOEEEOOEOOOEOO" := by
  have base : Path 95 17 395 12 1286545 "OOOOOEEEOOEOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (31+393216*t)=95+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem D01P02 (t : Nat) :
    Path (Y (31+393216*t)) 17 (5+59049*t) 6 30607 "OEOOEEEOEEEEOEOEE" := by
  have base : Path 857 17 5 6 30607 "OEOOEEEOEEEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (31+393216*t)=857+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem D01P03 (t : Nat) :
    Path (X (7+93312*t)) 7 (5+59049*t) 3 19 "OOOEEEE" := by
  have base : Path 23 7 5 3 19 "OOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (7+93312*t)=23+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem D01P04 (t : Nat) :
    Path (Y (7+93312*t)) 7 (134+1594323*t) 4 223 "OEOEEOO" := by
  have base : Path 209 7 134 4 223 "OEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (7+93312*t)=209+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem D01P05 (t : Nat) :
    Path (X (61+746496*t)) 10 (134+1594323*t) 6 2351 "OEOOEOEEOO" := by
  have base : Path 185 10 134 6 2351 "OEOOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (61+746496*t)=185+2239488*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem D01P06 (t : Nat) :
    Path (Y (61+746496*t)) 10 (44+531441*t) 3 47 "OOEEEOEEEE" := by
  have base : Path 1667 10 44 3 47 "OOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (61+746496*t)=1667+20155392*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem D01P07 (t : Nat) :
    Path (Y (771+9437184*t)) 20 (44+531441*t) 7 566825 "OEEEOOEEEOOEOEEEEEEO" := by
  have base : Path 20837 20 44 7 566825 "OEEEOOEEEOOEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (771+9437184*t)=20837+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D01Transfer (t : Nat)
    (ih : IH (771+9437184*t)) :
    Transfer (771+9437184*t) := by
  intro hx
  have h0 := (meeting (D01P00 t) (D01P01 t)).mp hx
  have h1 := (meeting (D01P02 t) (D01P03 t)).mp ((payRow (r:=⟨771,9437184,31,393216,20⟩) t ih (by decide)) h0)
  have h2 := (meeting (D01P04 t) (D01P05 t)).mp ((payRow (r:=⟨771,9437184,7,93312,20⟩) t ih (by decide)) h1)
  exact (meeting (D01P06 t) (D01P07 t)).mp ((payRow (r:=⟨771,9437184,61,746496,20⟩) t ih (by decide)) h2)

theorem D02P00 (t : Nat) :
    Path (X (4719363+9437184*t)) 20 (797293+1594323*t) 10 1189309 "OOEOEEOEOEEOOEEOOEOE" := by
  have base : Path 14158091 20 797293 10 1189309 "OOEOEEOEOEEOOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4719363+9437184*t)=14158091+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D02P01 (t : Nat) :
    Path (X (196639+393216*t)) 17 (797293+1594323*t) 11 407003 "OOOOOEEEOOEOOOEOE" := by
  have base : Path 589919 17 797293 11 407003 "OOOOOEEEOOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (196639+393216*t)=589919+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem D02P02 (t : Nat) :
    Path (Y (196639+393216*t)) 17 (88589+177147*t) 7 157357 "OEOOEEEOEEEEOEOEO" := by
  have base : Path 5309273 17 88589 7 157357 "OEOOEEEOEEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (196639+393216*t)=5309273+10616832*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem D02P03 (t : Nat) :
    Path (X (23331+46656*t)) 6 (88589+177147*t) 4 101 "OOEOEO" := by
  have base : Path 69995 6 88589 4 101 "OOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (23331+46656*t)=69995+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem D02P04 (t : Nat) :
    Path (Y (23331+46656*t)) 6 (88588+177147*t) 2 19 "OEEEOE" := by
  have base : Path 629957 6 88588 2 19 "OEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (23331+46656*t)=629957+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem D02P05 (t : Nat) :
    Path (Y (4719363+9437184*t)) 20 (88588+177147*t) 6 14179 "OEEEOOEEEOOEOEEEEEEE" := by
  have base : Path 127422821 20 88588 6 14179 "OEEEOOEEEOOEOEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4719363+9437184*t)=127422821+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D02Transfer (t : Nat)
    (ih : IH (4719363+9437184*t)) :
    Transfer (4719363+9437184*t) := by
  intro hx
  have h0 := (meeting (D02P00 t) (D02P01 t)).mp hx
  have h1 := (meeting (D02P02 t) (D02P03 t)).mp ((payRow (r:=⟨4719363,9437184,196639,393216,20⟩) t ih (by decide)) h0)
  exact (meeting (D02P04 t) (D02P05 t)).mp ((payRow (r:=⟨4719363,9437184,23331,46656,20⟩) t ih (by decide)) h1)

theorem D03P00 (t : Nat) :
    Path (X (3539715+9437184*t)) 20 (1794008+4782969*t) 11 3698999 "OOEOEEOEOEEOOEEOOOEO" := by
  have base : Path 10619147 20 1794008 11 3698999 "OOEOEEOEOEEOOEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3539715+9437184*t)=10619147+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D03P01 (t : Nat) :
    Path (X (209997+559872*t)) 8 (1794008+4782969*t) 6 1151 "OEOOOOEO" := by
  have base : Path 629993 8 1794008 6 1151 "OEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (209997+559872*t)=629993+1679616*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem D03P02 (t : Nat) :
    Path (Y (209997+559872*t)) 8 (1794005+4782969*t) 4 221 "OOEEOEEO" := by
  have base : Path 5669939 8 1794005 4 221 "OOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (209997+559872*t)=5669939+15116544*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem D03P03 (t : Nat) :
    Path (X (5309569+14155776*t)) 19 (1794005+4782969*t) 10 955699 "OEEEOEOOOEOOOEEOEEO" := by
  have base : Path 15928709 19 1794005 10 955699 "OEEEOEOOOEOOOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (5309569+14155776*t)=15928709+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem D03P04 (t : Nat) :
    Path (Y (5309569+14155776*t)) 19 (5382010+14348907*t) 9 206291 "OOOOEOEEEOEOEOEEEOE" := by
  have base : Path 143358383 19 5382010 9 206291 "OOOOEOEEEOEOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5309569+14155776*t)=143358383+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem D03P05 (t : Nat) :
    Path (X (11946531+31850496*t)) 17 (5382010+14348907*t) 9 66335 "OOEOEOOEOEOEOOEEE" := by
  have base : Path 35839595 17 5382010 9 66335 "OOEOEOOEOEOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (11946531+31850496*t)=35839595+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem D03P06 (t : Nat) :
    Path (Y (11946531+31850496*t)) 17 (199334+531441*t) 4 41131 "OEEEOEEEEEEEEOOEE" := by
  have base : Path 322556357 17 199334 4 41131 "OEEEOEEEEEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11946531+31850496*t)=322556357+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem D03P07 (t : Nat) :
    Path (Y (3539715+9437184*t)) 20 (199334+531441*t) 7 173609 "OEEEOOEEEOOEOEEEEOEE" := by
  have base : Path 95572325 20 199334 7 173609 "OEEEOOEEEOOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3539715+9437184*t)=95572325+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D03Transfer (t : Nat)
    (ih : IH (3539715+9437184*t)) :
    Transfer (3539715+9437184*t) := by
  intro hx
  have h0 := (meeting (D03P00 t) (D03P01 t)).mp hx
  have h1 := (meeting (D03P02 t) (D03P03 t)).mp ((payRow (r:=⟨3539715,9437184,209997,559872,20⟩) t ih (by decide)) h0)
  have h2 := (meeting (D03P04 t) (D03P05 t)).mp ((payRow (r:=⟨3539715,9437184,5309569,14155776,20⟩) t ih (by decide)) h1)
  exact (meeting (D03P06 t) (D03P07 t)).mp ((payRow (r:=⟨3539715,9437184,11946531,31850496,20⟩) t ih (by decide)) h2)

theorem D04P00 (t : Nat) :
    Path (X (8258307+9437184*t)) 20 (1395164+1594323*t) 10 1058237 "OOEOEEOEOEEOOEEOOOEE" := by
  have base : Path 24774923 20 1395164 10 1058237 "OOEOEEOEOEEOOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (8258307+9437184*t)=24774923+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D04P01 (t : Nat) :
    Path (Y (8258307+9437184*t)) 20 (1395164+1594323*t) 8 1045115 "OEEEOOEEEOOEOEEEEOEO" := by
  have base : Path 222974309 20 1395164 8 1045115 "OEEEOOEEEOOEOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8258307+9437184*t)=222974309+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D04Transfer (t : Nat)
    (_ih : IH (8258307+9437184*t)) :
    Transfer (8258307+9437184*t) := by
  intro hx
  exact (meeting (D04P00 t) (D04P01 t)).mp hx

theorem D05P00 (t : Nat) :
    Path (X (5899011+18874368*t)) 21 (1494875+4782969*t) 11 3436855 "OOEOEEOEOEEOOEEOOOOEE" := by
  have base : Path 17697035 21 1494875 11 3436855 "OOEOEEOEOEEOOEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (5899011+18874368*t)=17697035+56623104*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D05P01 (t : Nat) :
    Path (Y (5899011+18874368*t)) 21 (1494875+4782969*t) 9 3397489 "OEEEOOEEEOOEOEEEEOOEO" := by
  have base : Path 159273317 21 1494875 9 3397489 "OEEEOOEEEOOEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5899011+18874368*t)=159273317+509607936*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D05Transfer (t : Nat)
    (_ih : IH (5899011+18874368*t)) :
    Transfer (5899011+18874368*t) := by
  intro hx
  exact (meeting (D05P00 t) (D05P01 t)).mp hx

theorem D06P00 (t : Nat) :
    Path (X (15336195+18874368*t)) 21 (11659079+14348907*t) 12 11359141 "OOEOEEOEOEEOOEEOOOOEO" := by
  have base : Path 46008587 21 11659079 12 11359141 "OOEOEEOEOEEOOEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (15336195+18874368*t)=46008587+56623104*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D06P01 (t : Nat) :
    Path (X (909837+1119744*t)) 9 (11659079+14348907*t) 7 3517 "OEOOOOOEO" := by
  have base : Path 2729513 9 11659079 7 3517 "OEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (909837+1119744*t)=2729513+3359232*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem D06P02 (t : Nat) :
    Path (Y (909837+1119744*t)) 9 (3886358+4782969*t) 4 157 "OOEEOEOEE" := by
  have base : Path 24565619 9 3886358 4 157 "OOEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (909837+1119744*t)=24565619+30233088*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem D06P03 (t : Nat) :
    Path (X (23004289+28311552*t)) 20 (3886358+4782969*t) 10 824627 "OEEEOEOOOEOOOEEOEOEE" := by
  have base : Path 69012869 20 3886358 10 824627 "OEEEOEOOOEOOOEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (23004289+28311552*t)=69012869+84934656*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem D06P04 (t : Nat) :
    Path (Y (23004289+28311552*t)) 20 (11659072+14348907*t) 9 337363 "OOOOEOEEEOEOEOEEEEOE" := by
  have base : Path 621115823 20 11659072 9 337363 "OOOOEOEEEOEOEOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (23004289+28311552*t)=621115823+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem D06P05 (t : Nat) :
    Path (X (11502141+14155776*t)) 19 (11659072+14348907*t) 11 1871261 "OEOOEOEEOEOEOOEOOOE" := by
  have base : Path 34506425 19 11659072 11 1871261 "OEOOEOEEOEOEOOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (11502141+14155776*t)=34506425+42467328*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem D06P06 (t : Nat) :
    Path (Y (11502141+14155776*t)) 19 (1295453+1594323*t) 7 494815 "OOEEEOEEEOEOEEEEOEO" := by
  have base : Path 310557827 19 1295453 7 494815 "OOEEEOEEEOEOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (11502141+14155776*t)=310557827+382205952*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem D06P07 (t : Nat) :
    Path (Y (15336195+18874368*t)) 21 (1295453+1594323*t) 8 782971 "OEEEOOEEEOOEOEEEEOOEE" := by
  have base : Path 414077285 21 1295453 8 782971 "OEEEOOEEEOOEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (15336195+18874368*t)=414077285+509607936*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D06Transfer (t : Nat)
    (ih : IH (15336195+18874368*t)) :
    Transfer (15336195+18874368*t) := by
  intro hx
  have h0 := (meeting (D06P00 t) (D06P01 t)).mp hx
  have h1 := (meeting (D06P02 t) (D06P03 t)).mp ((payRow (r:=⟨15336195,18874368,909837,1119744,20⟩) t ih (by decide)) h0)
  have h2 := (meeting (D06P04 t) (D06P05 t)).mp ((payRow (r:=⟨15336195,18874368,23004289,28311552,20⟩) t ih (by decide)) h1)
  exact (meeting (D06P06 t) (D06P07 t)).mp ((payRow (r:=⟨15336195,18874368,11502141,14155776,20⟩) t ih (by decide)) h2)

theorem D07P00 (t : Nat) :
    Path (X (1180419+37748736*t)) 22 (1346098+43046721*t) 13 33553135 "OOEOEEOEOEEOOEEOOOOOOE" := by
  have base : Path 3541259 22 1346098 13 33553135 "OOEOEEOEOEEOOEEOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1180419+37748736*t)=3541259+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D07P01 (t : Nat) :
    Path (X (78783+2519424*t)) 7 (1346098+43046721*t) 6 665 "OOOOOOE" := by
  have base : Path 236351 7 1346098 6 665 "OOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (78783+2519424*t)=236351+7558272*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem D07P02 (t : Nat) :
    Path (Y (78783+2519424*t)) 7 (1346095+43046721*t) 4 119 "OEOOEOE" := by
  have base : Path 2127161 7 1346095 4 119 "OEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (78783+2519424*t)=2127161+68024448*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem D07P03 (t : Nat) :
    Path (X (709053+22674816*t)) 7 (1346095+43046721*t) 4 119 "OEOOEOE" := by
  have base : Path 2127161 7 1346095 4 119 "OEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (709053+22674816*t)=2127161+68024448*t by unfold X; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem D07P04 (t : Nat) :
    Path (Y (709053+22674816*t)) 7 (4038283+129140163*t) 3 47 "OOEEEOE" := by
  have base : Path 19144451 7 4038283 3 47 "OOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (709053+22674816*t)=19144451+612220032*t by unfold Y; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) t

theorem D07P05 (t : Nat) :
    Path (X (1770633+56623104*t)) 21 (4038283+129140163*t) 13 7331993 "OEEOOEOOOOOOEOOOEEEOE" := by
  have base : Path 5311901 21 4038283 13 7331993 "OEEOOEOOOOOOEOOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1770633+56623104*t)=5311901+169869312*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem D07P06 (t : Nat) :
    Path (Y (1770633+56623104*t)) 21 (448699+14348907*t) 9 2639435 "OOOEOEEEOEEEOEEEEOOOE" := by
  have base : Path 47807111 21 448699 9 2639435 "OOOEOEEEOEEEOEEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1770633+56623104*t)=47807111+1528823808*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem D07P07 (t : Nat) :
    Path (Y (1180419+37748736*t)) 22 (448699+14348907*t) 10 9668179 "OEEEOOEEEOOEOEEEEOOOOE" := by
  have base : Path 31871333 22 448699 10 9668179 "OEEEOOEEEOOEOEEEEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1180419+37748736*t)=31871333+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D07Transfer (t : Nat)
    (ih : IH (1180419+37748736*t)) :
    Transfer (1180419+37748736*t) := by
  intro hx
  have h0 := (meeting (D07P00 t) (D07P01 t)).mp hx
  have h1 := (meeting (D07P02 t) (D07P03 t)).mp ((payRow (r:=⟨1180419,37748736,78783,2519424,20⟩) t ih (by decide)) h0)
  have h2 := (meeting (D07P04 t) (D07P05 t)).mp ((payRow (r:=⟨1180419,37748736,709053,22674816,20⟩) t ih (by decide)) h1)
  exact (meeting (D07P06 t) (D07P07 t)).mp ((payRow (r:=⟨1180419,37748736,1770633,56623104,20⟩) t ih (by decide)) h2)

theorem D08P00 (t : Nat) :
    Path (X (10617603+37748736*t)) 22 (4035926+14348907*t) 12 10834853 "OOEOEEOEOEEOOEEOOOOOEE" := by
  have base : Path 31852811 22 4035926 12 10834853 "OOEOEEOEOEEOOEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (10617603+37748736*t)=31852811+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D08P01 (t : Nat) :
    Path (Y (10617603+37748736*t)) 22 (4035926+14348907*t) 10 10716755 "OEEEOOEEEOOEOEEEEOOOEO" := by
  have base : Path 286675301 22 4035926 10 10716755 "OEEEOOEEEOOEOEEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (10617603+37748736*t)=286675301+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D08Transfer (t : Nat)
    (_ih : IH (10617603+37748736*t)) :
    Transfer (10617603+37748736*t) := by
  intro hx
  exact (meeting (D08P00 t) (D08P01 t)).mp hx

theorem D09P00 (t : Nat) :
    Path (X (29491971+37748736*t)) 22 (33631139+43046721*t) 13 34601711 "OOEOEEOEOEEOOEEOOOOOEO" := by
  have base : Path 88475915 22 33631139 13 34601711 "OOEOEEOEOEEOOEEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (29491971+37748736*t)=88475915+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D09P01 (t : Nat) :
    Path (X (3936703+5038848*t)) 8 (33631139+43046721*t) 6 665 "OOOOOOEE" := by
  have base : Path 11810111 8 33631139 6 665 "OOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3936703+5038848*t)=11810111+15116544*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem D09P02 (t : Nat) :
    Path (Y (3936703+5038848*t)) 8 (100893413+129140163*t) 5 485 "OEOOEOEO" := by
  have base : Path 106291001 8 100893413 5 485 "OEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3936703+5038848*t)=106291001+136048896*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem D09P03 (t : Nat) :
    Path (X (62987259+80621568*t)) 12 (100893413+129140163*t) 7 8975 "OOEEOEOOEOEO" := by
  have base : Path 188961779 12 100893413 7 8975 "OOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (62987259+80621568*t)=188961779+241864704*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem D09P04 (t : Nat) :
    Path (Y (62987259+80621568*t)) 12 (3736793+4782969*t) 2 11 "OEEOEEEEEEEE" := by
  have base : Path 1700656013 12 3736793 2 11 "OEEOEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (62987259+80621568*t)=1700656013+2176782336*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem D09P05 (t : Nat) :
    Path (Y (29491971+37748736*t)) 22 (3736793+4782969*t) 9 2873201 "OEEEOOEEEOOEOEEEEOOOEE" := by
  have base : Path 796283237 22 3736793 9 2873201 "OEEEOOEEEOOEOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (29491971+37748736*t)=796283237+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D09Transfer (t : Nat)
    (ih : IH (29491971+37748736*t)) :
    Transfer (29491971+37748736*t) := by
  intro hx
  have h0 := (meeting (D09P00 t) (D09P01 t)).mp hx
  have h1 := (meeting (D09P02 t) (D09P03 t)).mp ((payRow (r:=⟨29491971,37748736,3936703,5038848,20⟩) t ih (by decide)) h0)
  exact (meeting (D09P04 t) (D09P05 t)).mp ((payRow (r:=⟨29491971,37748736,62987259,80621568,20⟩) t ih (by decide)) h1)

theorem D10P00 (t : Nat) :
    Path (X (20054787+75497472*t)) 23 (34304188+129140163*t) 14 102756557 "OOEOEEOEOEEOOEEOOOOOOOE" := by
  have base : Path 60164363 23 34304188 14 102756557 "OOEOEEOEOEEOOEEOOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (20054787+75497472*t)=60164363+226492416*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D10P01 (t : Nat) :
    Path (X (45123267+169869312*t)) 21 (34304188+129140163*t) 12 32996453 "OOEOEEEEEEOEOOOOOOOOE" := by
  have base : Path 135369803 21 34304188 12 32996453 "OOEOEEEEEEOEOOOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (45123267+169869312*t)=135369803+509607936*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D10P02 (t : Nat) :
    Path (Y (45123267+169869312*t)) 21 (34304174+129140163*t) 10 3518227 "OEEEOOOOOOEEEEEEOEEOO" := by
  have base : Path 1218328229 21 34304174 10 3518227 "OEEEOOOOOOEEEEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (45123267+169869312*t)=1218328229+4586471424*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem D10P03 (t : Nat) :
    Path (X (8030971+30233088*t)) 9 (34304174+129140163*t) 6 2053 "OOEEOEOOO" := by
  have base : Path 24092915 9 34304174 6 2053 "OOEEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (8030971+30233088*t)=24092915+90699264*t by unfold X; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem D10P04 (t : Nat) :
    Path (Y (8030971+30233088*t)) 9 (11434724+43046721*t) 3 289 "OEEOEEEEO" := by
  have base : Path 216836237 9 11434724 3 289 "OEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8030971+30233088*t)=216836237+816293376*t by unfold Y; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) t

theorem D10P05 (t : Nat) :
    Path (X (67684899+254803968*t)) 20 (11434724+43046721*t) 10 231773 "OOEOEOOEOEOEOOEOEEEE" := by
  have base : Path 203054699 20 11434724 10 231773 "OOEOEOOEOEOEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (67684899+254803968*t)=203054699+764411904*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem D10P06 (t : Nat) :
    Path (Y (67684899+254803968*t)) 20 (11434729+43046721*t) 8 5461531 "OEEEOEEEEEEEEOOOOOOE" := by
  have base : Path 1827492293 20 11434729 8 5461531 "OEEEOEEEEEEEEOOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (67684899+254803968*t)=1827492293+6879707136*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem D10P07 (t : Nat) :
    Path (Y (20054787+75497472*t)) 23 (11434729+43046721*t) 11 31101689 "OEEEOOEEEOOEOEEEEOOOOOE" := by
  have base : Path 541479269 23 11434729 11 31101689 "OEEEOOEEEOOEOEEEEOOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (20054787+75497472*t)=541479269+2038431744*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D10Transfer (t : Nat)
    (ih : IH (20054787+75497472*t)) :
    Transfer (20054787+75497472*t) := by
  intro hx
  have h0 := (meeting (D10P00 t) (D10P01 t)).mp hx
  have h1 := (meeting (D10P02 t) (D10P03 t)).mp ((payRow (r:=⟨20054787,75497472,45123267,169869312,20⟩) t ih (by decide)) h0)
  have h2 := (meeting (D10P04 t) (D10P05 t)).mp ((payRow (r:=⟨20054787,75497472,8030971,30233088,20⟩) t ih (by decide)) h1)
  exact (meeting (D10P06 t) (D10P07 t)).mp ((payRow (r:=⟨20054787,75497472,67684899,254803968,20⟩) t ih (by decide)) h2)

theorem D11P00 (t : Nat) :
    Path (X (57803523+75497472*t)) 23 (296622809+387420489*t) 15 312463975 "OOEOEEOEOEEOOEEOOOOOOOO" := by
  have base : Path 173410571 23 296622809 15 312463975 "OOEOEEOEOEEOOEEOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (57803523+75497472*t)=173410571+226492416*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem D11P01 (t : Nat) :
    Path (X (3429261+4478976*t)) 11 (296622809+387420489*t) 10 96367 "OEOOOOOOOOO" := by
  have base : Path 10287785 11 296622809 10 96367 "OEOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (3429261+4478976*t)=10287785+13436928*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem D11P02 (t : Nat) :
    Path (Y (3429261+4478976*t)) 11 (98874260+129140163*t) 7 7951 "OOEEOEOOEOO" := by
  have base : Path 92590067 11 98874260 7 7951 "OOEEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3429261+4478976*t)=92590067+120932352*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem D11P03 (t : Nat) :
    Path (X (65028961+84934656*t)) 20 (98874260+129140163*t) 12 6802475 "OEEEOOOEOOOEEOEOOEOO" := by
  have base : Path 195086885 20 98874260 12 6802475 "OEEEOOOEOOOEEOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (65028961+84934656*t)=195086885+254803968*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D11P04 (t : Nat) :
    Path (Y (65028961+84934656*t)) 20 (98874254+129140163*t) 10 392921 "OOOOEEOEOEEOEOOEEOEE" := by
  have base : Path 1755781967 20 98874254 10 392921 "OOOOEEOEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (65028961+84934656*t)=1755781967+2293235712*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem D11P05 (t : Nat) :
    Path (X (195086883+254803968*t)) 20 (98874254+129140163*t) 11 1219607 "OOEOEOOEOEOEOOEOEEEO" := by
  have base : Path 585260651 20 98874254 11 1219607 "OOEOEOOEOEOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (195086883+254803968*t)=585260651+764411904*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem D11P06 (t : Nat) :
    Path (Y (195086883+254803968*t)) 20 (98874269+129140163*t) 9 16908881 "OEEEOEEEEEEEEOOOOOOO" := by
  have base : Path 5267345861 20 98874269 9 16908881 "OEEEOEEEEEEEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (195086883+254803968*t)=5267345861+6879707136*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem D11P07 (t : Nat) :
    Path (Y (57803523+75497472*t)) 23 (98874269+129140163*t) 12 97499371 "OEEEOOEEEOOEOEEEEOOOOOO" := by
  have base : Path 1560695141 23 98874269 12 97499371 "OEEEOOEEEOOEOEEEEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (57803523+75497472*t)=1560695141+2038431744*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem D11Transfer (t : Nat)
    (ih : IH (57803523+75497472*t)) :
    Transfer (57803523+75497472*t) := by
  intro hx
  have h0 := (meeting (D11P00 t) (D11P01 t)).mp hx
  have h1 := (meeting (D11P02 t) (D11P03 t)).mp ((payRow (r:=⟨57803523,75497472,3429261,4478976,20⟩) t ih (by decide)) h0)
  have h2 := (meeting (D11P04 t) (D11P05 t)).mp ((payRow (r:=⟨57803523,75497472,65028961,84934656,20⟩) t ih (by decide)) h1)
  exact (meeting (D11P06 t) (D11P07 t)).mp ((payRow (r:=⟨57803523,75497472,195086883,254803968,20⟩) t ih (by decide)) h2)

end P53Three
