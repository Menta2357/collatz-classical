import P53_341_Families

namespace P53Wide

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (FlexSafe payAffine affineFlex a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row557mod1024P00 (t : Nat) :
    Path (X (2339326293+4294967296*t)) 32 (1899135872+3486784401*t) 19 31294363685 "OEOEOEOEOEEOOEOOEOOOOEOEOOEEOEOO" := by
  have base : Path 7017978881 32 1899135872 19 31294363685 "OEOEOEOEOEEOOEOOEOOOOEOEOOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2339326293+4294967296*t)=7017978881+12884901888*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row557mod1024P01 (t : Nat) :
    Path (X (277566547+509607936*t)) 21 (1899135872+3486784401*t) 14 13456477 "OOEOOEOOOOEOEOOEEOEOO" := by
  have base : Path 832699643 21 1899135872 14 13456477 "OOEOOEOOOOEOEOOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (277566547+509607936*t)=832699643+1528823808*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row557mod1024P02 (t : Nat) :
    Path (Y (277566547+509607936*t)) 21 (23446124+43046721*t) 8 4606219 "OEEEEEEOEEOOEEEOOEEOO" := by
  have base : Path 7494296789 21 23446124 8 4606219 "OEEEEEEOEEOOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (277566547+509607936*t)=7494296789+13759414272*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row557mod1024P03 (t : Nat) :
    Path (X (109655923+201326592*t)) 26 (23446124+43046721*t) 14 96151037 "OOEOOOEOOEEOOOEOEOEEEEEEOO" := by
  have base : Path 328967771 26 23446124 14 96151037 "OOEOOOEOOEEOOOEOEOEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (109655923+201326592*t)=328967771+603979776*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row557mod1024P04 (t : Nat) :
    Path (Y (109655923+201326592*t)) 26 (7815376+14348907*t) 11 121174537 "OEEEEOEEOOEEEEOOEEOEOOOEOE" := by
  have base : Path 2960709941 26 7815376 11 121174537 "OEEEEOEEOOEEEEOOEEOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (109655923+201326592*t)=2960709941+5435817984*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row557mod1024P05 (t : Nat) :
    Path (X (5782635+10616832*t)) 17 (7815376+14348907*t) 10 402629 "OOEEEOOEOOEOOOEOE" := by
  have base : Path 17347907 17 7815376 10 402629 "OOEEEOOEOOEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (5782635+10616832*t)=17347907+31850496*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row557mod1024P06 (t : Nat) :
    Path (Y (5782635+10616832*t)) 17 (7815374+14348907*t) 8 127363 "OEEOOEEEOOOOEEEEO" := by
  have base : Path 156131165 17 7815374 8 127363 "OEEOOEEEOOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5782635+10616832*t)=156131165+286654464*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row557mod1024P07 (t : Nat) :
    Path (Y (2339326293+4294967296*t)) 32 (7815374+14348907*t) 12 304468133 "OOEOEEOEEEEEEEEOOOOEOOEEOOEEEEEE" := by
  have base : Path 63161809931 32 7815374 12 304468133 "OOEOEEOEEEEEEEEOOOOEOOEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2339326293+4294967296*t)=63161809931+115964116992*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row557mod1024 (t : Nat) (ih : IH (2339326293+4294967296*t)) :
    Transfer (2339326293+4294967296*t) := by
  intro hx
  have step0 := (P53Three.meeting (row557mod1024P00 t) (row557mod1024P01 t)).mp hx
  have step1 := (P53Three.meeting (row557mod1024P02 t) (row557mod1024P03 t)).mp
    ((payAffine t ih (affineFlex 277566547 509607936 t (by decide)) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row557mod1024P04 t) (row557mod1024P05 t)).mp
    ((payAffine t ih (affineFlex 109655923 201326592 t (by decide)) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row557mod1024P06 t) (row557mod1024P07 t)).mp
    ((payAffine t ih (affineFlex 5782635 10616832 t (by decide)) (by decide) (by decide)) step2)

theorem row927mod1024P00 (t : Nat) :
    Path (X (3891218773+4294967296*t)) 32 (9477027422+10460353203*t) 20 78087342191 "OEOEOEOEOEEOOEOOEOOOOEOOEOOEOEOO" := by
  have base : Path 11673656321 32 9477027422 20 78087342191 "OEOEOEOEOEEOOEOOEOOOOEOOEOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (3891218773+4294967296*t)=11673656321+12884901888*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row927mod1024P01 (t : Nat) :
    Path (X (461702227+509607936*t)) 21 (9477027422+10460353203*t) 15 32656663 "OOEOOEOOOOEOOEOOEOEOO" := by
  have base : Path 1385106683 21 9477027422 15 32656663 "OOEOOEOOOOEOOEOOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (461702227+509607936*t)=1385106683+1528823808*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row927mod1024P02 (t : Nat) :
    Path (Y (461702227+509607936*t)) 21 (117000341+129140163*t) 9 5516065 "OEEEEEEOEEOOOEOEOEEOO" := by
  have base : Path 12465960149 21 117000341 9 5516065 "OEEEEEEOEEOOOEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (461702227+509607936*t)=12465960149+13759414272*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row927mod1024P03 (t : Nat) :
    Path (X (76950369+84934656*t)) 20 (117000341+129140163*t) 12 5346347 "OEEEOOOEOOOOEOEOEEOO" := by
  have base : Path 230851109 20 117000341 12 5346347 "OEEEOOOEOOOOEOEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (76950369+84934656*t)=230851109+254803968*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row927mod1024P04 (t : Nat) :
    Path (Y (76950369+84934656*t)) 20 (39000113+43046721*t) 9 1043699 "OOOOEEOEOEEEEEEOOEEO" := by
  have base : Path 2077659983 20 39000113 9 1043699 "OOOOEEOEOEEEEEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (76950369+84934656*t)=2077659983+2293235712*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row927mod1024P05 (t : Nat) :
    Path (Y (3891218773+4294967296*t)) 32 (39000113+43046721*t) 13 972124655 "OOEOEEOEEEEEEEEOOOOEOOEOEOEOEEEE" := by
  have base : Path 105062906891 32 39000113 13 972124655 "OOEOEEOEEEEEEEEOOOOEOOEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3891218773+4294967296*t)=105062906891+115964116992*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row927mod1024 (t : Nat) (ih : IH (3891218773+4294967296*t)) :
    Transfer (3891218773+4294967296*t) := by
  intro hx
  have step0 := (P53Three.meeting (row927mod1024P00 t) (row927mod1024P01 t)).mp hx
  have step1 := (P53Three.meeting (row927mod1024P02 t) (row927mod1024P03 t)).mp
    ((payAffine t ih (affineFlex 461702227 509607936 t (by decide)) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row927mod1024P04 t) (row927mod1024P05 t)).mp
    ((payAffine t ih (affineFlex 76950369 84934656 t (by decide)) (by decide) (by decide)) step1)

theorem row1013mod1024P00 (t : Nat) :
    Path (X (4251928917+4294967296*t)) 32 (1150614850+1162261467*t) 18 9614963383 "OEOEOEOEOEEOOEOOEOOOOEOEOEOOEEOE" := by
  have base : Path 12755786753 32 1150614850 18 9614963383 "OEOEOEOEOEEOOEOOEOOOOEOEOEOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (4251928917+4294967296*t)=12755786753+12884901888*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row1013mod1024P01 (t : Nat) :
    Path (X (504501331+509607936*t)) 21 (1150614850+1162261467*t) 13 4086815 "OOEOOEOOOOEOEOEOOEEOE" := by
  have base : Path 1513503995 21 1150614850 13 4086815 "OOEOOEOOOOEOEOEOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (504501331+509607936*t)=1513503995+1528823808*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row1013mod1024P02 (t : Nat) :
    Path (Y (504501331+509607936*t)) 21 (127846097+129140163*t) 9 5774113 "OEEEEEEOEEOOEEOOOOEEO" := by
  have base : Path 13621535957 21 127846097 9 5774113 "OEEEEEEOEEOOEEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (504501331+509607936*t)=13621535957+13759414272*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row1013mod1024P03 (t : Nat) :
    Path (X (11223799+11337408*t)) 6 (127846097+129140163*t) 5 251 "OOOEOO" := by
  have base : Path 33671399 6 127846097 5 251 "OOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (11223799+11337408*t)=33671399+34012224*t by unfold X; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row1013mod1024P04 (t : Nat) :
    Path (Y (11223799+11337408*t)) 6 (383538284+387420489*t) 4 143 "OEOEOO" := by
  have base : Path 303042593 6 383538284 4 143 "OEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (11223799+11337408*t)=303042593+306110016*t by unfold Y; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) t

theorem row1013mod1024P05 (t : Nat) :
    Path (X (378375999+382205952*t)) 19 (383538284+387420489*t) 11 202939 "OOOOOOEOOOOEEEOEEEE" := by
  have base : Path 1135127999 19 383538284 11 202939 "OOOOOOEOOOOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (378375999+382205952*t)=1135127999+1146617856*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row1013mod1024P06 (t : Nat) :
    Path (Y (378375999+382205952*t)) 19 (42615365+43046721*t) 7 76429 "OEOOEOEEEOOEEEEEOEE" := by
  have base : Path 10216151993 19 42615365 7 76429 "OEOOEOEEEOOEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (378375999+382205952*t)=10216151993+10319560704*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row1013mod1024P07 (t : Nat) :
    Path (Y (4251928917+4294967296*t)) 32 (42615365+43046721*t) 13 1148285423 "OOEOEEOEEEEEEEEOOOOEOOEEOEOOEEEE" := by
  have base : Path 114802080779 32 42615365 13 1148285423 "OOEOEEOEEEEEEEEOOOOEOOEEOEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4251928917+4294967296*t)=114802080779+115964116992*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row1013mod1024 (t : Nat) (ih : IH (4251928917+4294967296*t)) :
    Transfer (4251928917+4294967296*t) := by
  intro hx
  have step0 := (P53Three.meeting (row1013mod1024P00 t) (row1013mod1024P01 t)).mp hx
  have step1 := (P53Three.meeting (row1013mod1024P02 t) (row1013mod1024P03 t)).mp
    ((payAffine t ih (affineFlex 504501331 509607936 t (by decide)) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row1013mod1024P04 t) (row1013mod1024P05 t)).mp
    ((payAffine t ih (affineFlex 11223799 11337408 t (by decide)) (by decide) (by decide)) step1)
  exact (P53Three.meeting (row1013mod1024P06 t) (row1013mod1024P07 t)).mp
    ((payAffine t ih (affineFlex 378375999 382205952 t (by decide)) (by decide) (by decide)) step2)

theorem row781mod1024P00 (t : Nat) :
    Path (X (3278850389+4294967296*t)) 32 (7985609876+10460353203*t) 20 80327100527 "OEOEOEOEOEEOOEOOEOOOOEOEOOEOOOEO" := by
  have base : Path 9836551169 32 7985609876 20 80327100527 "OEOEOEOEOEEOOEOOEOOOOEOEOOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (3278850389+4294967296*t)=9836551169+12884901888*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row781mod1024P01 (t : Nat) :
    Path (X (389043283+509607936*t)) 21 (7985609876+10460353203*t) 15 33750295 "OOEOOEOOOOEOEOOEOOOEO" := by
  have base : Path 1167129851 21 7985609876 15 33750295 "OOEOOEOOOOEOEOOEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (389043283+509607936*t)=1167129851+1528823808*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row781mod1024P02 (t : Nat) :
    Path (Y (389043283+509607936*t)) 21 (10954198+14348907*t) 7 1382489 "OEEEEEEOEEOOEEEOEOEOE" := by
  have base : Path 10504168661 21 10954198 7 1382489 "OEEEEEEOEEOOEEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (389043283+509607936*t)=10504168661+13759414272*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row781mod1024P03 (t : Nat) :
    Path (X (97260823+127401984*t)) 19 (10954198+14348907*t) 9 184331 "OOOEOEOOOEEEEOEEEOE" := by
  have base : Path 291782471 19 10954198 9 184331 "OOOEOEOOOEEEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (97260823+127401984*t)=291782471+382205952*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row781mod1024P04 (t : Nat) :
    Path (Y (97260823+127401984*t)) 19 (295763339+387420489*t) 10 1188823 "OEOEOEOOEEEOOEEOOEO" := by
  have base : Path 2626042241 19 295763339 10 1188823 "OEOEOEOOEEEOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (97260823+127401984*t)=2626042241+3439853568*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row781mod1024P05 (t : Nat) :
    Path (X (153696115+201326592*t)) 26 (295763339+387420489*t) 16 263476709 "OOEOOOEOOEEOOOEOEOEEEOOOEO" := by
  have base : Path 461088347 26 295763339 16 263476709 "OOEOOOEOOEEOOOEOEOEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (153696115+201326592*t)=461088347+603979776*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row781mod1024P06 (t : Nat) :
    Path (Y (153696115+201326592*t)) 26 (3651400+4782969*t) 10 53673475 "OEEEEOEEOOEEEEOOEEOEOEOEOE" := by
  have base : Path 4149795125 26 3651400 10 53673475 "OEEEEOEEOOEEEEOOEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (153696115+201326592*t)=4149795125+5435817984*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row781mod1024P07 (t : Nat) :
    Path (X (6838651+8957952*t)) 12 (3651400+4782969*t) 6 3205 "OOEEOEOEOEOE" := by
  have base : Path 20515955 12 3651400 6 3205 "OOEEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (6838651+8957952*t)=20515955+26873856*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row781mod1024P08 (t : Nat) :
    Path (Y (6838651+8957952*t)) 12 (10954199+14348907*t) 5 5033 "OEEOEEEOEOEO" := by
  have base : Path 184643597 12 10954199 5 5033 "OEEOEEEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6838651+8957952*t)=184643597+241864704*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row781mod1024P09 (t : Nat) :
    Path (X (172908147+226492416*t)) 23 (10954199+14348907*t) 11 2460871 "OOEOOOEOEOEEEEOOEOEEOEE" := by
  have base : Path 518724443 23 10954199 11 2460871 "OOEOOOEOEOEEEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (172908147+226492416*t)=518724443+679477248*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row781mod1024P10 (t : Nat) :
    Path (Y (172908147+226492416*t)) 23 (1217134+1594323*t) 7 6793529 "OEEEEOEEEEEOEEEEOOEOEOE" := by
  have base : Path 4668519989 23 1217134 7 6793529 "OEEEEOEEEEEOEEEEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (172908147+226492416*t)=4668519989+6115295232*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row781mod1024P11 (t : Nat) :
    Path (X (21613515+28311552*t)) 20 (1217134+1594323*t) 9 1014583 "OOEEEEEOEEOOOOOEEEOE" := by
  have base : Path 64840547 20 1217134 9 1014583 "OOEEEEEOEEOOOOOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (21613515+28311552*t)=64840547+84934656*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row781mod1024P12 (t : Nat) :
    Path (Y (21613515+28311552*t)) 20 (98587777+129140163*t) 11 1086577 "OEEOOOOEOOEEOOEOEEOE" := by
  have base : Path 583564925 20 98587777 11 1086577 "OEEOOOOEOOEEOOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (21613515+28311552*t)=583564925+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row781mod1024P13 (t : Nat) :
    Path (Y (3278850389+4294967296*t)) 32 (98587777+129140163*t) 14 4216608205 "OOEOEEOEEEEEEEEOOOOEOOEEOOEOEEOE" := by
  have base : Path 88528960523 32 98587777 14 4216608205 "OOEOEEOEEEEEEEEOOOOEOOEEOOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (3278850389+4294967296*t)=88528960523+115964116992*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row781mod1024 (t : Nat) (ih : IH (3278850389+4294967296*t)) :
    Transfer (3278850389+4294967296*t) := by
  intro hx
  have step0 := (P53Three.meeting (row781mod1024P00 t) (row781mod1024P01 t)).mp hx
  have step1 := (P53Three.meeting (row781mod1024P02 t) (row781mod1024P03 t)).mp
    ((payAffine t ih (affineFlex 389043283 509607936 t (by decide)) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row781mod1024P04 t) (row781mod1024P05 t)).mp
    ((payAffine t ih (affineFlex 97260823 127401984 t (by decide)) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row781mod1024P06 t) (row781mod1024P07 t)).mp
    ((payAffine t ih (affineFlex 153696115 201326592 t (by decide)) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row781mod1024P08 t) (row781mod1024P09 t)).mp
    ((payAffine t ih (affineFlex 6838651 8957952 t (by decide)) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row781mod1024P10 t) (row781mod1024P11 t)).mp
    ((payAffine t ih (affineFlex 172908147 226492416 t (by decide)) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row781mod1024P12 t) (row781mod1024P13 t)).mp
    ((payAffine t ih (affineFlex 21613515 28311552 t (by decide)) (by decide) (by decide)) step5)

theorem row372mod1024P00 (t : Nat) :
    Path (X (1563380053+4294967296*t)) 32 (47007380+129140163*t) 16 4809182399 "OEOEOEOEOEEOOEOOEOOOOEEEEOEEEOEO" := by
  have base : Path 4690140161 32 47007380 16 4809182399 "OEOEOEOEOEEOOEOOEOOOOEEEEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1563380053+4294967296*t)=4690140161+12884901888*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row372mod1024P01 (t : Nat) :
    Path (X (234771805+644972544*t)) 15 (47007380+129140163*t) 7 10861 "OEOOEEOOEOEEOEE" := by
  have base : Path 704315417 15 47007380 7 10861 "OEOOEEOOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (234771805+644972544*t)=704315417+1934917632*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row372mod1024P02 (t : Nat) :
    Path (Y (234771805+644972544*t)) 15 (15669127+43046721*t) 4 14381 "OOEEEEEEEEEOEOE" := by
  have base : Path 6338838755 15 15669127 4 14381 "OOEEEEEEEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (234771805+644972544*t)=6338838755+17414258688*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row372mod1024P03 (t : Nat) :
    Path (X (139124029+382205952*t)) 19 (15669127+43046721*t) 9 428789 "OEOOEOEEEOEOEOEOEOE" := by
  have base : Path 417372089 19 15669127 9 428789 "OEOOEOEEEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (139124029+382205952*t)=417372089+1146617856*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row372mod1024P04 (t : Nat) :
    Path (Y (139124029+382205952*t)) 19 (47007380+129140163*t) 8 748957 "OOEEEOEEOEEEOEOEOEO" := by
  have base : Path 3756348803 19 47007380 8 748957 "OOEEEOEEOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (139124029+382205952*t)=3756348803+10319560704*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row372mod1024P05 (t : Nat) :
    Path (Y (1563380053+4294967296*t)) 32 (47007380+129140163*t) 14 4799616461 "OOEOEEOEEEEEEEEOOOOEOOOEOEEOEEEO" := by
  have base : Path 42211261451 32 47007380 14 4799616461 "OOEOEEOEEEEEEEEOOOOEOOOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1563380053+4294967296*t)=42211261451+115964116992*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row372mod1024 (t : Nat) (ih : IH (1563380053+4294967296*t)) :
    Transfer (1563380053+4294967296*t) := by
  intro hx
  have step0 := (P53Three.meeting (row372mod1024P00 t) (row372mod1024P01 t)).mp hx
  have step1 := (P53Three.meeting (row372mod1024P02 t) (row372mod1024P03 t)).mp
    ((payAffine t ih (affineFlex 234771805 644972544 t (by decide)) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row372mod1024P04 t) (row372mod1024P05 t)).mp
    ((payAffine t ih (affineFlex 139124029 382205952 t (by decide)) (by decide) (by decide)) step1)

theorem ordinaryP00 (t : Nat) :
    Path (X (3098965+4194304*t)) 11 (1103099+1492992*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 9296897 11 1103099 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3098965+4194304*t)=9296897+12582912*t by unfold X; omega]
  exact liftAffine (z:=6144) base (by decide) (by decide) t

theorem ordinaryP01 (t : Nat) :
    Path (X (367699+497664*t)) 0 (1103099+1492992*t) 0 0 "" := by
  have base : Path 1103099 0 1103099 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (367699+497664*t)=1103099+1492992*t by unfold X; omega]
  exact liftAffine (z:=1492992) base (by decide) (by decide) t

theorem ordinaryP02 (t : Nat) :
    Path (Y (367699+497664*t)) 10 (87257+118098*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 9927893 10 87257 2 131 "OEEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (367699+497664*t)=9927893+13436928*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem ordinaryP03 (t : Nat) :
    Path (X (29085+39366*t)) 0 (87257+118098*t) 0 0 "" := by
  have base : Path 87257 0 87257 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (29085+39366*t)=87257+118098*t by unfold X; omega]
  exact liftAffine (z:=118098) base (by decide) (by decide) t

theorem ordinaryP04 (t : Nat) :
    Path (Y (29085+39366*t)) 0 (785315+1062882*t) 0 0 "" := by
  have base : Path 785315 0 785315 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (29085+39366*t)=785315+1062882*t by unfold Y; omega]
  exact liftAffine (z:=1062882) base (by decide) (by decide) t

theorem ordinaryP05 (t : Nat) :
    Path (Y (3098965+4194304*t)) 21 (785315+1062882*t) 9 7470655 "OOEOEEOEEEEEEEEOOOOEO" := by
  have base : Path 83672075 21 785315 9 7470655 "OOEOEEOEEEEEEEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3098965+4194304*t)=83672075+113246208*t by unfold Y; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem ordinary (t : Nat) (ih : IH (3098965+4194304*t))
    (hl : FlexSafe (29085+39366*t)) :
    Transfer (3098965+4194304*t) := by
  intro hx
  have step0 := (P53Three.meeting (ordinaryP00 t) (ordinaryP01 t)).mp hx
  have step1 := (P53Three.meeting (ordinaryP02 t) (ordinaryP03 t)).mp
    ((payAffine t ih (affineFlex 367699 497664 t (by decide)) (by decide) (by decide)) step0)
  exact (P53Three.meeting (ordinaryP04 t) (ordinaryP05 t)).mp
    ((payAffine t ih hl (by decide) (by decide)) step1)


end P53Wide
