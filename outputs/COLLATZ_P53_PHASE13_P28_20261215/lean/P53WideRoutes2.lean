import P53_341_Families

namespace P53Wide

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (FlexSafe payAffine affineFlex a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row174mod1024P00 (t : Nat) :
    Path (X (732907861+4294967296*t)) 32 (594996785+3486784401*t) 19 33370544165 "OEOEOEOEOEEOOEOOEOOOOEEOEOOOEEOO" := by
  have base : Path 2198723585 32 594996785 19 33370544165 "OEOEOEOEOEEOOEOOEOOOOEEOEOOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (732907861+4294967296*t)=2198723585+12884901888*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row174mod1024P01 (t : Nat) :
    Path (X (86961235+509607936*t)) 21 (594996785+3486784401*t) 14 14470237 "OOEOOEOOOOEEOEOOOEEOO" := by
  have base : Path 260883707 21 594996785 14 14470237 "OOEOOEOOOOEEOEOOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (86961235+509607936*t)=260883707+1528823808*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row174mod1024P02 (t : Nat) :
    Path (Y (86961235+509607936*t)) 21 (7345646+43046721*t) 8 14172427 "OEEEEEEOEEOEEEEEOOOOO" := by
  have base : Path 2347953365 21 7345646 8 14172427 "OEEEEEEOEEOEEEEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (86961235+509607936*t)=2347953365+13759414272*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row174mod1024P03 (t : Nat) :
    Path (X (2038153+11943936*t)) 14 (7345646+43046721*t) 9 128201 "OEEOOEOOEEOOOO" := by
  have base : Path 6114461 14 7345646 9 128201 "OEEOOEOOEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (2038153+11943936*t)=6114461+35831808*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row174mod1024P04 (t : Nat) :
    Path (Y (2038153+11943936*t)) 14 (7345640+43046721*t) 7 25523 "OOOEOEEEEEOOEO" := by
  have base : Path 55030151 14 7345640 7 25523 "OOOEOEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2038153+11943936*t)=55030151+322486272*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row174mod1024P05 (t : Nat) :
    Path (X (86961219+509607936*t)) 21 (7345640+43046721*t) 10 4436989 "OOEOEEEOOEEEOEEOEOOEO" := by
  have base : Path 260883659 21 7345640 10 4436989 "OOEOEEEOOEEEOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (86961219+509607936*t)=260883659+1528823808*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row174mod1024P06 (t : Nat) :
    Path (Y (86961219+509607936*t)) 21 (816182+4782969*t) 6 25507 "OEEEOOOEEEEOEEOEEEEEE" := by
  have base : Path 2347952933 21 816182 6 25507 "OEEEOOOEEEEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (86961219+509607936*t)=2347952933+13759414272*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row174mod1024P07 (t : Nat) :
    Path (X (8588755+50331648*t)) 24 (816182+4782969*t) 12 11008565 "OOEOOEOEOEOEOOOEEEOEEEEO" := by
  have base : Path 25766267 24 816182 12 11008565 "OOEOOEOEOEOEOOOEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (8588755+50331648*t)=25766267+150994944*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row174mod1024P08 (t : Nat) :
    Path (Y (8588755+50331648*t)) 24 (30230+177147*t) 7 17801945 "OEEEEEEEEEEEEOOEOOEEOEEO" := by
  have base : Path 231896405 24 30230 7 17801945 "OEEEEEEEEEEEEOOEOOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8588755+50331648*t)=231896405+1358954496*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row174mod1024P09 (t : Nat) :
    Path (X (4831179+28311552*t)) 20 (30230+177147*t) 7 1082687 "OOEEEEEOEEEOEEEOOEEO" := by
  have base : Path 14493539 20 30230 7 1082687 "OOEEEEEOEEEOEEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (4831179+28311552*t)=14493539+84934656*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row174mod1024P10 (t : Nat) :
    Path (Y (4831179+28311552*t)) 20 (198332264+1162261467*t) 13 5655545 "OEEOOOOEOOOOOOOEEOEE" := by
  have base : Path 130441853 20 198332264 13 5655545 "OEEOOOOEOOOOOOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4831179+28311552*t)=130441853+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row174mod1024P11 (t : Nat) :
    Path (Y (732907861+4294967296*t)) 32 (198332264+1162261467*t) 16 21059011637 "OOEOEEOEEEEEEEEOOOOEOOOOOOOEEOEE" := by
  have base : Path 19788512267 32 198332264 16 21059011637 "OOEOEEOEEEEEEEEOOOOEOOOOOOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (732907861+4294967296*t)=19788512267+115964116992*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row174mod1024 (t : Nat) (ih : IH (732907861+4294967296*t)) :
    Transfer (732907861+4294967296*t) := by
  intro hx
  have step0 := (P53Three.meeting (row174mod1024P00 t) (row174mod1024P01 t)).mp hx
  have step1 := (P53Three.meeting (row174mod1024P02 t) (row174mod1024P03 t)).mp
    ((payAffine t ih (affineFlex 86961235 509607936 t (by decide)) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row174mod1024P04 t) (row174mod1024P05 t)).mp
    ((payAffine t ih (affineFlex 2038153 11943936 t (by decide)) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row174mod1024P06 t) (row174mod1024P07 t)).mp
    ((payAffine t ih (affineFlex 86961219 509607936 t (by decide)) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row174mod1024P08 t) (row174mod1024P09 t)).mp
    ((payAffine t ih (affineFlex 8588755 50331648 t (by decide)) (by decide) (by decide)) step3)
  exact (P53Three.meeting (row174mod1024P10 t) (row174mod1024P11 t)).mp
    ((payAffine t ih (affineFlex 4831179 28311552 t (by decide)) (by decide) (by decide)) step4)

theorem row23mod64P00 (t : Nat) :
    Path (X (99567957+268435456*t)) 28 (47900614+129140163*t) 16 879119551 "OEOEOEOEOEEOOEOOEOOOOEOOEEOE" := by
  have base : Path 298703873 28 47900614 16 879119551 "OEOEOEOEOEEOOEOOEOOOOEOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (99567957+268435456*t)=298703873+805306368*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row23mod64P01 (t : Nat) :
    Path (X (11813971+31850496*t)) 17 (47900614+129140163*t) 11 361703 "OOEOOEOOOOEOOEEOE" := by
  have base : Path 35441915 17 47900614 11 361703 "OOEOOEOOOOEOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (11813971+31850496*t)=35441915+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row23mod64P02 (t : Nat) :
    Path (Y (11813971+31850496*t)) 17 (5322293+14348907*t) 7 370777 "OEEEEEEOEEOOOEEOO" := by
  have base : Path 318977237 17 5322293 7 370777 "OEEEEEEOEEOOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (11813971+31850496*t)=318977237+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row23mod64P03 (t : Nat) :
    Path (X (467251+1259712*t)) 6 (5322293+14348907*t) 5 287 "OOEOOO" := by
  have base : Path 1401755 6 5322293 5 287 "OOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (467251+1259712*t)=1401755+3779136*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row23mod64P04 (t : Nat) :
    Path (Y (467251+1259712*t)) 6 (1774097+4782969*t) 2 35 "OEEEEO" := by
  have base : Path 12615797 6 1774097 2 35 "OEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (467251+1259712*t)=12615797+34012224*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row23mod64P05 (t : Nat) :
    Path (Y (99567957+268435456*t)) 28 (1774097+4782969*t) 11 81915959 "OOEOEEOEEEEEEEEOOOOEOOEOEEEE" := by
  have base : Path 2688334859 28 1774097 11 81915959 "OOEOEEOEEEEEEEEOOOOEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (99567957+268435456*t)=2688334859+7247757312*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row23mod64 (t : Nat) (ih : IH (99567957+268435456*t)) :
    Transfer (99567957+268435456*t) := by
  intro hx
  have step0 := (P53Three.meeting (row23mod64P00 t) (row23mod64P01 t)).mp hx
  have step1 := (P53Three.meeting (row23mod64P02 t) (row23mod64P03 t)).mp
    ((payAffine t ih (affineFlex 11813971 31850496 t (by decide)) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row23mod64P04 t) (row23mod64P05 t)).mp
    ((payAffine t ih (affineFlex 467251 1259712 t (by decide)) (by decide) (by decide)) step1)

theorem row63mod256P00 (t : Nat) :
    Path (X (267340117+1073741824*t)) 30 (2604417623+10460353203*t) 20 72852850799 "OEOEOEOEOEEOOEOOEOOOOEOOEOOOOO" := by
  have base : Path 802020353 30 2604417623 20 72852850799 "OEOEOEOEOEEOOEOOEOOOOEOOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (267340117+1073741824*t)=802020353+3221225472*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row63mod256P01 (t : Nat) :
    Path (X (31720531+127401984*t)) 19 (2604417623+10460353203*t) 15 30100759 "OOEOOEOOOOEOOEOOOOO" := by
  have base : Path 95161595 19 2604417623 15 30100759 "OOEOOEOOOOEOOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (31720531+127401984*t)=95161595+382205952*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row63mod256P02 (t : Nat) :
    Path (Y (31720531+127401984*t)) 19 (3572590+14348907*t) 7 387161 "OEEEEEEOEEOOOEOEEOE" := by
  have base : Path 856454357 19 3572590 7 387161 "OEEEEEEOEEOOOEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (31720531+127401984*t)=856454357+3439853568*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row63mod256P03 (t : Nat) :
    Path (X (37594707+150994944*t)) 24 (3572590+14348907*t) 12 6998197 "OOEOOEOOOEOEEEEOOOEEEEOE" := by
  have base : Path 112784123 24 3572590 12 6998197 "OOEOOEOOOEOEEEEOOOEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (37594707+150994944*t)=112784123+452984832*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row63mod256P04 (t : Nat) :
    Path (Y (37594707+150994944*t)) 24 (396956+1594323*t) 8 26862347 "OEEEEEEOEOEOEEEEEEOOEOEO" := by
  have base : Path 1015057109 24 396956 8 26862347 "OEEEEEEOEOEOEEEEEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (37594707+150994944*t)=1015057109+4076863488*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row63mod256P05 (t : Nat) :
    Path (X (6265771+25165824*t)) 23 (396956+1594323*t) 11 20316943 "OOEEEOEOOEEEOEEEOOOEOEO" := by
  have base : Path 18797315 23 396956 11 20316943 "OOEEEOEOOEEEOEEEOOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (6265771+25165824*t)=18797315+75497472*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row63mod256P06 (t : Nat) :
    Path (Y (6265771+25165824*t)) 23 (3572585+14348907*t) 11 23114641 "OEEOOEOEOEEEOOEOEEEEOOO" := by
  have base : Path 169175837 23 3572585 11 23114641 "OEEOOEOEOEEEOOEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (6265771+25165824*t)=169175837+679477248*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row63mod256P07 (t : Nat) :
    Path (X (3132883+12582912*t)) 22 (3572585+14348907*t) 13 22097567 "OOEOOEOEOEOEOOEEEEOOOO" := by
  have base : Path 9398651 22 3572585 13 22097567 "OOEOOEOEOEOEOOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (3132883+12582912*t)=9398651+37748736*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row63mod256P08 (t : Nat) :
    Path (Y (3132883+12582912*t)) 22 (4901+19683*t) 5 1433681 "OEEEEEEEEEEEEOEOEOEOEE" := by
  have base : Path 84587861 22 4901 5 1433681 "OEEEEEEEEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3132883+12582912*t)=84587861+339738624*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row63mod256P09 (t : Nat) :
    Path (X (6883+27648*t)) 10 (4901+19683*t) 5 431 "OOEOEOEOEE" := by
  have base : Path 20651 10 4901 5 431 "OOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (6883+27648*t)=20651+82944*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row63mod256P10 (t : Nat) :
    Path (Y (6883+27648*t)) 10 (44108+177147*t) 5 2369 "OEEEOEOEOO" := by
  have base : Path 185861 10 44108 5 2369 "OEEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (6883+27648*t)=185861+746496*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row63mod256P11 (t : Nat) :
    Path (X (1762251+7077888*t)) 18 (44108+177147*t) 7 514367 "OOEEEEEOEEOEEEOEOO" := by
  have base : Path 5286755 18 44108 7 514367 "OOEEEEEOEEOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1762251+7077888*t)=5286755+21233664*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row63mod256P12 (t : Nat) :
    Path (Y (1762251+7077888*t)) 18 (10717769+43046721*t) 10 354683 "OEEOOOOEOOEOEOEEEO" := by
  have base : Path 47580797 18 10717769 10 354683 "OEEOOOOEOOEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1762251+7077888*t)=47580797+191102976*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row63mod256P13 (t : Nat) :
    Path (Y (267340117+1073741824*t)) 30 (10717769+43046721*t) 13 1374777839 "OOEOEEOEEEEEEEEOOOOEOOEOEOEEEO" := by
  have base : Path 7218183179 30 10717769 13 1374777839 "OOEOEEOEEEEEEEEOOOOEOOEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (267340117+1073741824*t)=7218183179+28991029248*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row63mod256 (t : Nat) (ih : IH (267340117+1073741824*t)) :
    Transfer (267340117+1073741824*t) := by
  intro hx
  have step0 := (P53Three.meeting (row63mod256P00 t) (row63mod256P01 t)).mp hx
  have step1 := (P53Three.meeting (row63mod256P02 t) (row63mod256P03 t)).mp
    ((payAffine t ih (affineFlex 31720531 127401984 t (by decide)) (by decide) (by decide)) step0)
  have step2 := (P53Three.meeting (row63mod256P04 t) (row63mod256P05 t)).mp
    ((payAffine t ih (affineFlex 37594707 150994944 t (by decide)) (by decide) (by decide)) step1)
  have step3 := (P53Three.meeting (row63mod256P06 t) (row63mod256P07 t)).mp
    ((payAffine t ih (affineFlex 6265771 25165824 t (by decide)) (by decide) (by decide)) step2)
  have step4 := (P53Three.meeting (row63mod256P08 t) (row63mod256P09 t)).mp
    ((payAffine t ih (affineFlex 3132883 12582912 t (by decide)) (by decide) (by decide)) step3)
  have step5 := (P53Three.meeting (row63mod256P10 t) (row63mod256P11 t)).mp
    ((payAffine t ih (affineFlex 6883 27648 t (by decide)) (by decide) (by decide)) step4)
  exact (P53Three.meeting (row63mod256P12 t) (row63mod256P13 t)).mp
    ((payAffine t ih (affineFlex 1762251 7077888 t (by decide)) (by decide) (by decide)) step5)

theorem row997mod1024P00 (t : Nat) :
    Path (X (4184820053+4294967296*t)) 32 (1132454515+1162261467*t) 18 11426902711 "OEOEOEOEOEEOOEOOEOOOOEOEOEEOEOOE" := by
  have base : Path 12554460161 32 1132454515 18 11426902711 "OEOEOEOEOEEOOEOOEOOOOEOEOEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4184820053+4294967296*t)=12554460161+12884901888*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem row997mod1024P01 (t : Nat) :
    Path (X (496538707+509607936*t)) 21 (1132454515+1162261467*t) 13 4971551 "OOEOOEOOOOEOEOEEOEOOE" := by
  have base : Path 1489616123 21 1132454515 13 4971551 "OOEOOEOOOOEOEOEEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (496538707+509607936*t)=1489616123+1528823808*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row997mod1024P02 (t : Nat) :
    Path (Y (496538707+509607936*t)) 21 (41942762+43046721*t) 8 4753675 "OEEEEEEOEEOOEEOEEOEOO" := by
  have base : Path 13406545109 21 41942762 8 4753675 "OEEEEEEOEEOOEEOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (496538707+509607936*t)=13406545109+13759414272*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row997mod1024P03 (t : Nat) :
    Path (X (19638493+20155392*t)) 10 (41942762+43046721*t) 6 2639 "OEOOEEOEOO" := by
  have base : Path 58915481 10 41942762 6 2639 "OEOOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (19638493+20155392*t)=58915481+60466176*t by unfold X; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row997mod1024P04 (t : Nat) :
    Path (Y (19638493+20155392*t)) 10 (13980920+14348907*t) 3 143 "OOEEEEEOEE" := by
  have base : Path 530239331 10 13980920 3 143 "OOEEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19638493+20155392*t)=530239331+544195584*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem row997mod1024P05 (t : Nat) :
    Path (Y (4184820053+4294967296*t)) 32 (13980920+14348907*t) 12 405131429 "OOEOEEOEEEEEEEEOOOOEOOEEOEEOEEEE" := by
  have base : Path 112990141451 32 13980920 12 405131429 "OOEOEEOEEEEEEEEOOOOEOOEEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4184820053+4294967296*t)=112990141451+115964116992*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row997mod1024 (t : Nat) (ih : IH (4184820053+4294967296*t)) :
    Transfer (4184820053+4294967296*t) := by
  intro hx
  have step0 := (P53Three.meeting (row997mod1024P00 t) (row997mod1024P01 t)).mp hx
  have step1 := (P53Three.meeting (row997mod1024P02 t) (row997mod1024P03 t)).mp
    ((payAffine t ih (affineFlex 496538707 509607936 t (by decide)) (by decide) (by decide)) step0)
  exact (P53Three.meeting (row997mod1024P04 t) (row997mod1024P05 t)).mp
    ((payAffine t ih (affineFlex 19638493 20155392 t (by decide)) (by decide) (by decide)) step1)


end P53Wide
