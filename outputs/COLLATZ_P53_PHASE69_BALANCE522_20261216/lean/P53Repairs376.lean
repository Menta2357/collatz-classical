import P53Use376

namespace P53Local376
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Local345 (Meet move)
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192


theorem path21_3 (t : Nat) :
    Path (X (9727+884736*t)) 11 (841448+76527504*t) 10 58537 "OOOOOOOOOEO" := by
  have base : Path 29183 11 841448 10 58537 "OOOOOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (9727+884736*t)=29183+2654208*t by unfold X; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path21_4 (t : Nat) :
    Path (Y (9727+884736*t)) 3 (295481+26873856*t) 2 7 "OEO" := by
  have base : Path 262649 3 295481 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show Y (9727+884736*t)=262649+23887872*t by unfold Y; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem path21_5 (t : Nat) :
    Path (X (175099+15925248*t)) 4 (295481+26873856*t) 2 5 "OOEE" := by
  have base : Path 525299 4 295481 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (175099+15925248*t)=525299+47775744*t by unfold X; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem path21_6 (t : Nat) :
    Path (Y (175099+15925248*t)) 10 (41552+3779136*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 4727693 10 41552 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (175099+15925248*t)=4727693+429981696*t by unfold Y; omega]
  exact liftAffine (z:=419904) base (by decide) (by decide) t

theorem path21_7 (t : Nat) :
    Path (X (276691+25165824*t)) 17 (41552+3779136*t) 8 181669 "OOEOOEOEEEOEEEEOO" := by
  have base : Path 830075 17 41552 8 181669 "OOEOOEOEEEOEEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (276691+25165824*t)=830075+75497472*t by unfold X; omega]
  exact liftAffine (z:=576) base (by decide) (by decide) t

theorem path21_8 (t : Nat) :
    Path (Y (276691+25165824*t)) 23 (52589+4782969*t) 10 12499939 "OEEEEEEEOOEOOEOOEEOOOEE" := by
  have base : Path 7470677 23 52589 10 12499939 "OEEEEEEEOOEOOEOOEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (276691+25165824*t)=7470677+679477248*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path21_29 (t : Nat) :
    Path (X (6055+559872*t)) 8 (17246+1594323*t) 5 395 "OOOEEOEO" := by
  have base : Path 18167 8 17246 5 395 "OOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (6055+559872*t)=18167+1679616*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path21_30 (t : Nat) :
    Path (Y (6055+559872*t)) 0 (163505+15116544*t) 0 0 "" := by
  have base : Path 163505 0 163505 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (6055+559872*t)=163505+15116544*t by unfold Y; omega]
  exact liftAffine (z:=15116544) base (by decide) (by decide) t

theorem path21_31 (t : Nat) :
    Path (X (48445+4478976*t)) 3 (163505+15116544*t) 2 7 "OEO" := by
  have base : Path 145337 3 163505 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (48445+4478976*t)=145337+13436928*t by unfold X; omega]
  exact liftAffine (z:=1679616) base (by decide) (by decide) t

theorem path21_32 (t : Nat) :
    Path (Y (48445+4478976*t)) 11 (51734+4782969*t) 4 397 "OOEEEOEEOEE" := by
  have base : Path 1308035 11 51734 4 397 "OOEEEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (48445+4478976*t)=1308035+120932352*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem path21_33 (t : Nat) :
    Path (X (17011+1572864*t)) 19 (51734+4782969*t) 12 1423957 "OOEOOOEOEOOEOOOEEEO" := by
  have base : Path 51035 19 51734 12 1423957 "OOEOOOEOEOOEOOOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (17011+1572864*t)=51035+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem route21 (t : Nat) : Route (21+2048*t) 23 (X (21+2048*t)) 17 := by
  refine Route.step (joinPaths (Phase21.p00 t) (Phase21.p01 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 2161 196608
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=219) rfl)
  refine Route.step (joinPaths (Phase21.p02 t) (path21_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 9727 884736
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=338) rfl)
  refine Route.step (joinPaths (path21_4 t) (path21_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 175099 15925248
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=339) rfl)
  refine Route.step (joinPaths (path21_6 t) (path21_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 276691 25165824
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=340) rfl)
  refine Route.step (joinPaths (path21_8 t) (Phase21.p05 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 32829 2985984
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=220) rfl)
  refine Route.step (joinPaths (Phase21.p06 t) (Phase21.p07 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 12967 1179648
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=221) rfl)
  refine Route.step (joinPaths (Phase21.p08 t) (Phase21.p09 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 1617 147456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=222) rfl)
  refine Route.step (joinPaths (Phase21.p10 t) (Phase21.p11 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 14559 1327104
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=223) rfl)
  refine Route.step (joinPaths (Phase21.p12 t) (Phase21.p13 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 807 73728
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=224) rfl)
  refine Route.step (joinPaths (Phase21.p14 t) (Phase21.p15 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 9693 884736
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=225) rfl)
  refine Route.step (joinPaths (Phase21.p16 t) (Phase21.p17 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 1813 165888
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=226) rfl)
  refine Route.step (joinPaths (Phase21.p18 t) (Phase21.p19 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 339 31104
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=227) rfl)
  refine Route.step (joinPaths (Phase21.p20 t) (Phase21.p21 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 265 24576
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=228) rfl)
  refine Route.step (joinPaths (Phase21.p22 t) (Phase21.p23 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 16149 1492992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=229) rfl)
  refine Route.step (joinPaths (Phase21.p24 t) (path21_29 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 6055 559872
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=341) rfl)
  refine Route.step (joinPaths (path21_30 t) (path21_31 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 48445 4478976
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=342) rfl)
  refine Route.step (joinPaths (path21_32 t) (path21_33 t) (by decide) (by decide)) ?_ ?_
  · exact source 21 2048 t 17011 1572864
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=230) rfl)
  exact Route.finish (joinPaths (Phase21.p28 t) (Phase21.p29 t) (by decide) (by decide))

theorem phase21 (i : Nat) (p : i%2048=21) (ih : IH i) : Transfer i := by
  have form : i=21+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute ih (route21 _)

theorem path31_5 (t : Nat) :
    Path (X (82593+10616832*t)) 17 (12404+1594323*t) 8 125947 "OEEEOOEOOEOEOEEEO" := by
  have base : Path 247781 17 12404 8 125947 "OEEEOOEOOEOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (82593+10616832*t)=247781+31850496*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path31_6 (t : Nat) :
    Path (Y (82593+10616832*t)) 16 (223256+28697814*t) 8 71825 "OOOOEEEEEEOOOOEE" := by
  have base : Path 2230031 16 223256 8 71825 "OOOOEEEEEEOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (82593+10616832*t)=2230031+286654464*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path31_7 (t : Nat) :
    Path (X (20647+2654208*t)) 14 (223256+28697814*t) 10 154097 "OOOEEOEOOOOOEO" := by
  have base : Path 61943 14 223256 10 154097 "OOOEEOEOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (20647+2654208*t)=61943+7962624*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem path31_8 (t : Nat) :
    Path (Y (20647+2654208*t)) 14 (24806+3188646*t) 6 12023 "OEOEEEOEEOOOEE" := by
  have base : Path 557489 14 24806 6 12023 "OEOEEEOEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (20647+2654208*t)=557489+71663616*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path31_9 (t : Nat) :
    Path (X (11613+1492992*t)) 10 (24806+3188646*t) 6 2255 "OEOOEEOOEO" := by
  have base : Path 34841 10 24806 6 2255 "OEOOEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (11613+1492992*t)=34841+4478976*t by unfold X; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path31_10 (t : Nat) :
    Path (Y (11613+1492992*t)) 8 (11024+1417176*t) 2 5 "OOEEEEEE" := by
  have base : Path 313571 8 11024 2 5 "OOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (11613+1492992*t)=313571+40310784*t by unfold Y; omega]
  exact liftAffine (z:=157464) base (by decide) (by decide) t

theorem path31_11 (t : Nat) :
    Path (X (27525+3538944*t)) 14 (11024+1417176*t) 7 21317 "OEOEEOEOOEOEEO" := by
  have base : Path 82577 14 11024 7 21317 "OEOEEOEOOEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (27525+3538944*t)=82577+10616832*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path31_12 (t : Nat) :
    Path (Y (27525+3538944*t)) 0 (743195+95551488*t) 0 0 "" := by
  have base : Path 743195 0 743195 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (27525+3538944*t)=743195+95551488*t by unfold Y; omega]
  exact liftAffine (z:=95551488) base (by decide) (by decide) t

theorem path31_13 (t : Nat) :
    Path (X (146803+18874368*t)) 4 (743195+95551488*t) 3 23 "OOEO" := by
  have base : Path 440411 4 743195 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (146803+18874368*t)=440411+56623104*t by unfold X; omega]
  exact liftAffine (z:=3538944) base (by decide) (by decide) t

theorem path31_14 (t : Nat) :
    Path (Y (146803+18874368*t)) 15 (3266+419904*t) 3 361 "OEEEEOEEOEEEEEE" := by
  have base : Path 3963701 15 3266 3 361 "OEEEEOEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (146803+18874368*t)=3963701+509607936*t by unfold Y; omega]
  exact liftAffine (z:=15552) base (by decide) (by decide) t

theorem path31_15 (t : Nat) :
    Path (X (763+98304*t)) 9 (3266+419904*t) 6 2053 "OOEEOEOOO" := by
  have base : Path 2291 9 3266 6 2053 "OOEEOEOOO" := by
    unfold Path; decide +kernel
  rw [show X (763+98304*t)=2291+294912*t by unfold X; omega]
  exact liftAffine (z:=576) base (by decide) (by decide) t

theorem route31 (t : Nat) : Route (31+4096*t) 17 (X (31+4096*t)) 8 := by
  refine Route.step (joinPaths (P53Local322.path3_00 t) (P53Local322.path3_01 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 9177 1179648
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=276) rfl)
  refine Route.step (joinPaths (P53Local322.path3_02 t) (P53Local322.path3_03 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 69693 8957952
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=277) rfl)
  refine Route.step (joinPaths (P53Local322.path3_04 t) (path31_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 82593 10616832
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=343) rfl)
  refine Route.step (joinPaths (path31_6 t) (path31_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 20647 2654208
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=344) rfl)
  refine Route.step (joinPaths (path31_8 t) (path31_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 11613 1492992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=345) rfl)
  refine Route.step (joinPaths (path31_10 t) (path31_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 27525 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=346) rfl)
  refine Route.step (joinPaths (path31_12 t) (path31_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 146803 18874368
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=347) rfl)
  refine Route.step (joinPaths (path31_14 t) (path31_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 31 4096 t 763 98304
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=278) rfl)
  exact Route.finish (joinPaths (P53Local322.path3_08 t) (P53Local322.path3_09 t) (by decide) (by decide))

theorem phase31 (i : Nat) (p : i%2048=31) (ih : IH i) : Transfer i := by
  by_cases par : i%4096=31
  · have form : i=31+4096*(i/4096) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route31 _)
  · have form : i=2079+4096*(i/4096) := by omega
    rw [form]
    exact Base0Direct27.transfer _ (P53Local322.odd31 _)

end P53Local376
