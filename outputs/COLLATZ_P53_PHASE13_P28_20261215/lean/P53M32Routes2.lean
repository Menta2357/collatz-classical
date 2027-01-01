import P53M32Sources

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (U)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem row99P00 (t : Nat) :
    Path (X (99+576*t)) 6 (380+2187*t) 4 101 "OOEOEO" := by
  have base : Path 299 6 380 4 101 "OOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (99+576*t)=299+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row99P01 (t : Nat) :
    Path (X (51121+294912*t)) 15 (380+2187*t) 4 29275 "OEEEEEOEEEEEOEO" := by
  have base : Path 153365 15 380 4 29275 "OEEEEEOEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (51121+294912*t)=153365+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row99P02 (t : Nat) :
    Path (Y (51121+294912*t)) 15 (829108+4782969*t) 9 21923 "OOOOOOEOOEEOEEE" := by
  have base : Path 1380287 15 829108 9 21923 "OOOOOOEOOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (51121+294912*t)=1380287+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row99P03 (t : Nat) :
    Path (X (460095+2654208*t)) 15 (829108+4782969*t) 9 21923 "OOOOOOEOOEEOEEE" := by
  have base : Path 1380287 15 829108 9 21923 "OOOOOOEOOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (460095+2654208*t)=1380287+7962624*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row99P04 (t : Nat) :
    Path (Y (460095+2654208*t)) 15 (829109+4782969*t) 7 50317 "OEOOEOEEEEEOOEO" := by
  have base : Path 12422585 15 829109 7 50317 "OEOOEOEEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (460095+2654208*t)=12422585+71663616*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row99P05 (t : Nat) :
    Path (X (817945+4718592*t)) 19 (829109+4782969*t) 11 2036353 "OEEOEEOOOOEOOOEEOEO" := by
  have base : Path 2453837 19 829109 11 2036353 "OEEOEEOOOOEOOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (817945+4718592*t)=2453837+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row99P06 (t : Nat) :
    Path (Y (817945+4718592*t)) 19 (7461953+43046721*t) 11 3292819 "OOOEEOOEEEEEOOOOEOO" := by
  have base : Path 22084535 19 7461953 11 3292819 "OOOEEOOEEEEEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (817945+4718592*t)=22084535+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row99P07 (t : Nat) :
    Path (X (655095+3779136*t)) 6 (7461953+43046721*t) 5 251 "OOOEOO" := by
  have base : Path 1965287 6 7461953 5 251 "OOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (655095+3779136*t)=1965287+11337408*t by unfold X; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem row99P08 (t : Nat) :
    Path (Y (655095+3779136*t)) 6 (22385852+129140163*t) 4 143 "OEOEOO" := by
  have base : Path 17687585 6 22385852 4 143 "OEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (655095+3779136*t)=17687585+102036672*t by unfold Y; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) t

theorem row99P09 (t : Nat) :
    Path (X (1635891+9437184*t)) 20 (22385852+129140163*t) 14 9759677 "OOEOOOOEOOOOEEOEOEOO" := by
  have base : Path 4907675 20 22385852 14 9759677 "OOEOOOOEOOOOEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1635891+9437184*t)=4907675+28311552*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row99P10 (t : Nat) :
    Path (Y (1635891+9437184*t)) 20 (276371+1594323*t) 8 2683499 "OEEEEOOEEOEEOEEEEOOO" := by
  have base : Path 44169077 20 276371 8 2683499 "OEEEEOOEEOEEOEEEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1635891+9437184*t)=44169077+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row99P11 (t : Nat) :
    Path (X (6211321+35831808*t)) 14 (276371+1594323*t) 5 8969 "OEEOEOOEEEEEEO" := by
  have base : Path 18633965 14 276371 5 8969 "OEEOEOOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (6211321+35831808*t)=18633965+107495424*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row99P12 (t : Nat) :
    Path (Y (6211321+35831808*t)) 14 (7462003+43046721*t) 6 11329 "OOOEEEOEEEEOOE" := by
  have base : Path 167705687 14 7462003 6 11329 "OOOEEEOEEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (6211321+35831808*t)=167705687+967458816*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row99P13 (t : Nat) :
    Path (X (1035219+5971968*t)) 13 (7462003+43046721*t) 9 42479 "OOEOOEOEOOOOE" := by
  have base : Path 3105659 13 7462003 9 42479 "OOEOOEOEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1035219+5971968*t)=3105659+17915904*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row99P14 (t : Nat) :
    Path (Y (1035219+5971968*t)) 13 (829115+4782969*t) 5 33361 "OEEEEEEEEOOOO" := by
  have base : Path 27950933 13 829115 5 33361 "OEEEEEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1035219+5971968*t)=27950933+161243136*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row99P15 (t : Nat) :
    Path (X (28755+165888*t)) 11 (829115+4782969*t) 9 34159 "OOEOOEOOOOO" := by
  have base : Path 86267 11 829115 9 34159 "OOEOOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (28755+165888*t)=86267+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row99P16 (t : Nat) :
    Path (Y (28755+165888*t)) 11 (3412+19683*t) 2 131 "OEEEEEEOEEE" := by
  have base : Path 776405 11 3412 2 131 "OEEEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (28755+165888*t)=776405+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row99P17 (t : Nat) :
    Path (X (17035+98304*t)) 15 (3412+19683*t) 7 33407 "OOEEEEOOEEOOEOE" := by
  have base : Path 51107 15 3412 7 33407 "OOEEEEOOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (17035+98304*t)=51107+294912*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row99P18 (t : Nat) :
    Path (Y (17035+98304*t)) 15 (92098+531441*t) 8 36899 "OEEOOOEOEOEOEOE" := by
  have base : Path 459965 15 92098 8 36899 "OEEOOOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (17035+98304*t)=459965+2654208*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row99P19 (t : Nat) :
    Path (X (57495+331776*t)) 12 (92098+531441*t) 7 4339 "OOOEOEOEOEOE" := by
  have base : Path 172487 12 92098 7 4339 "OOOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (57495+331776*t)=172487+995328*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row99P20 (t : Nat) :
    Path (Y (57495+331776*t)) 12 (276292+1594323*t) 6 3367 "OEOEOEOEOEOE" := by
  have base : Path 1552385 12 276292 6 3367 "OEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (57495+331776*t)=1552385+8957952*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row99P21 (t : Nat) :
    Path (X (306643+1769472*t)) 16 (276292+1594323*t) 9 70639 "OOEOOEOEOEOEOEOE" := by
  have base : Path 919931 16 276292 9 70639 "OOEOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (306643+1769472*t)=919931+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row99P22 (t : Nat) :
    Path (Y (306643+1769472*t)) 16 (379+2187*t) 1 1 "OEEEEEEEEEEEEEEE" := by
  have base : Path 8279381 16 379 1 1 "OEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (306643+1769472*t)=8279381+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row99P23 (t : Nat) :
    Path (Y (99+576*t)) 6 (379+2187*t) 2 19 "OEEEOE" := by
  have base : Path 2693 6 379 2 19 "OEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (99+576*t)=2693+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row99 (leaves : Leaves) (t : Nat) : Transfer (99+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row99P00 t) (row99P01 t)).mp hx
  have step1 := (P53Three.meeting (row99P02 t) (row99P03 t)).mp
    ((pay leaves 51121 294912 t (by decide)) step0)
  have step2 := (P53Three.meeting (row99P04 t) (row99P05 t)).mp
    ((pay leaves 460095 2654208 t (by decide)) step1)
  have step3 := (P53Three.meeting (row99P06 t) (row99P07 t)).mp
    ((pay leaves 817945 4718592 t (by decide)) step2)
  have step4 := (P53Three.meeting (row99P08 t) (row99P09 t)).mp
    ((pay leaves 655095 3779136 t (by decide)) step3)
  have step5 := (P53Three.meeting (row99P10 t) (row99P11 t)).mp
    ((pay leaves 1635891 9437184 t (by decide)) step4)
  have step6 := (P53Three.meeting (row99P12 t) (row99P13 t)).mp
    ((pay leaves 6211321 35831808 t (by decide)) step5)
  have step7 := (P53Three.meeting (row99P14 t) (row99P15 t)).mp
    ((pay leaves 1035219 5971968 t (by decide)) step6)
  have step8 := (P53Three.meeting (row99P16 t) (row99P17 t)).mp
    ((pay leaves 28755 165888 t (by decide)) step7)
  have step9 := (P53Three.meeting (row99P18 t) (row99P19 t)).mp
    ((pay leaves 17035 98304 t (by decide)) step8)
  have step10 := (P53Three.meeting (row99P20 t) (row99P21 t)).mp
    ((pay leaves 57495 331776 t (by decide)) step9)
  exact (P53Three.meeting (row99P22 t) (row99P23 t)).mp
    ((pay leaves 306643 1769472 t (by decide)) step10)

theorem row163P00 (t : Nat) :
    Path (X (163+576*t)) 6 (623+2187*t) 4 101 "OOEOEO" := by
  have base : Path 491 6 623 4 101 "OOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (163+576*t)=491+1728*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row163P01 (t : Nat) :
    Path (X (13981+49152*t)) 14 (623+2187*t) 5 14597 "OEOOEEEEEEEOEO" := by
  have base : Path 41945 14 623 5 14597 "OEOOEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (13981+49152*t)=41945+147456*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem row163P02 (t : Nat) :
    Path (Y (13981+49152*t)) 14 (50392+177147*t) 7 14719 "OOEEEEOOOOOEEE" := by
  have base : Path 377507 14 50392 7 14719 "OOEEEEOOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13981+49152*t)=377507+1327104*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row163P03 (t : Nat) :
    Path (X (566257+1990656*t)) 13 (50392+177147*t) 5 9425 "OEEEEEEOOOEOE" := by
  have base : Path 1698773 13 50392 5 9425 "OEEEEEEOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (566257+1990656*t)=1698773+5971968*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row163P04 (t : Nat) :
    Path (Y (566257+1990656*t)) 13 (110204810+387420489*t) 10 63529 "OOOOOOOEOOEEO" := by
  have base : Path 15288959 13 110204810 10 63529 "OOOOOOOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (566257+1990656*t)=15288959+53747712*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row163P05 (t : Nat) :
    Path (X (9060123+31850496*t)) 17 (110204810+387420489*t) 12 1311709 "OOEEOOOOOOOEOOEEO" := by
  have base : Path 27180371 17 110204810 12 1311709 "OOEEOOOOOOOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (9060123+31850496*t)=27180371+95551488*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row163P06 (t : Nat) :
    Path (Y (9060123+31850496*t)) 17 (12244979+43046721*t) 8 147187 "OEEOEOOEOOEEEEOEO" := by
  have base : Path 244623341 17 12244979 8 147187 "OEEOEOOEOOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (9060123+31850496*t)=244623341+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row163P07 (t : Nat) :
    Path (X (1274079+4478976*t)) 11 (12244979+43046721*t) 8 6913 "OOOOOEOOOEE" := by
  have base : Path 3822239 11 12244979 8 6913 "OOOOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1274079+4478976*t)=3822239+13436928*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row163P08 (t : Nat) :
    Path (Y (1274079+4478976*t)) 11 (1360553+4782969*t) 4 151 "OEOOEEOEEEE" := by
  have base : Path 34400153 11 1360553 4 151 "OEOOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1274079+4478976*t)=34400153+120932352*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row163P09 (t : Nat) :
    Path (X (6795091+23887872*t)) 15 (1360553+4782969*t) 7 4279 "OOEOOEOOEEOEEEE" := by
  have base : Path 20385275 15 1360553 7 4279 "OOEOOEOOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (6795091+23887872*t)=20385275+71663616*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row163P10 (t : Nat) :
    Path (Y (6795091+23887872*t)) 15 (4081661+14348907*t) 6 76915 "OEEEEEEOOEEOEOO" := by
  have base : Path 183467477 15 4081661 6 76915 "OEEEEEEOOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (6795091+23887872*t)=183467477+644972544*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row163P11 (t : Nat) :
    Path (X (318519+1119744*t)) 9 (4081661+14348907*t) 7 2899 "OOOEOOEOO" := by
  have base : Path 955559 9 4081661 7 2899 "OOOEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (318519+1119744*t)=955559+3359232*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row163P12 (t : Nat) :
    Path (Y (318519+1119744*t)) 9 (12244972+43046721*t) 6 1607 "OEOEOOOOE" := by
  have base : Path 8600033 9 12244972 6 1607 "OEOEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (318519+1119744*t)=8600033+30233088*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem row163P13 (t : Nat) :
    Path (X (1698771+5971968*t)) 13 (12244972+43046721*t) 9 42479 "OOEOOEOEOOOOE" := by
  have base : Path 5096315 13 12244972 9 42479 "OOEOOEOEOOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1698771+5971968*t)=5096315+17915904*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row163P14 (t : Nat) :
    Path (Y (1698771+5971968*t)) 13 (1360556+4782969*t) 5 33361 "OEEEEEEEEOOOO" := by
  have base : Path 45866837 13 1360556 5 33361 "OEEEEEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1698771+5971968*t)=45866837+161243136*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem row163P15 (t : Nat) :
    Path (X (47187+165888*t)) 11 (1360556+4782969*t) 9 34159 "OOEOOEOOOOO" := by
  have base : Path 141563 11 1360556 9 34159 "OOEOOEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (47187+165888*t)=141563+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row163P16 (t : Nat) :
    Path (Y (47187+165888*t)) 11 (5599+19683*t) 2 131 "OEEEEEEOEEE" := by
  have base : Path 1274069 11 5599 2 131 "OEEEEEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (47187+165888*t)=1274069+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem row163P17 (t : Nat) :
    Path (X (41937+147456*t)) 14 (5599+19683*t) 6 16339 "OEEEEOOEEOOEOE" := by
  have base : Path 125813 14 5599 6 16339 "OEEEEOOEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (41937+147456*t)=125813+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem row163P18 (t : Nat) :
    Path (Y (41937+147456*t)) 14 (453440+1594323*t) 8 16001 "OOOOOEOEEOEEEO" := by
  have base : Path 1132319 14 453440 8 16001 "OOOOOEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (41937+147456*t)=1132319+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row163P19 (t : Nat) :
    Path (X (1132317+3981312*t)) 14 (453440+1594323*t) 7 24749 "OEOOEEEOEOEOEO" := by
  have base : Path 3396953 14 453440 7 24749 "OEOOEEEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1132317+3981312*t)=3396953+11943936*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row163P20 (t : Nat) :
    Path (Y (1132317+3981312*t)) 14 (453439+1594323*t) 5 7879 "OOEEEEOEEEOEOE" := by
  have base : Path 30572579 14 453439 5 7879 "OOEEEEOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1132317+3981312*t)=30572579+107495424*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem row163P21 (t : Nat) :
    Path (X (503251+1769472*t)) 16 (453439+1594323*t) 9 70639 "OOEOOEOEOEOEOEOE" := by
  have base : Path 1509755 16 453439 9 70639 "OOEOOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (503251+1769472*t)=1509755+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem row163P22 (t : Nat) :
    Path (Y (503251+1769472*t)) 16 (622+2187*t) 1 1 "OEEEEEEEEEEEEEEE" := by
  have base : Path 13587797 16 622 1 1 "OEEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (503251+1769472*t)=13587797+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem row163P23 (t : Nat) :
    Path (Y (163+576*t)) 6 (622+2187*t) 2 19 "OEEEOE" := by
  have base : Path 4421 6 622 2 19 "OEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (163+576*t)=4421+15552*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem row163 (leaves : Leaves) (t : Nat) : Transfer (163+576*t) := by
  intro hx
  have step0 := (P53Three.meeting (row163P00 t) (row163P01 t)).mp hx
  have step1 := (P53Three.meeting (row163P02 t) (row163P03 t)).mp
    ((pay leaves 13981 49152 t (by decide)) step0)
  have step2 := (P53Three.meeting (row163P04 t) (row163P05 t)).mp
    ((pay leaves 566257 1990656 t (by decide)) step1)
  have step3 := (P53Three.meeting (row163P06 t) (row163P07 t)).mp
    ((pay leaves 9060123 31850496 t (by decide)) step2)
  have step4 := (P53Three.meeting (row163P08 t) (row163P09 t)).mp
    ((pay leaves 1274079 4478976 t (by decide)) step3)
  have step5 := (P53Three.meeting (row163P10 t) (row163P11 t)).mp
    ((pay leaves 6795091 23887872 t (by decide)) step4)
  have step6 := (P53Three.meeting (row163P12 t) (row163P13 t)).mp
    ((pay leaves 318519 1119744 t (by decide)) step5)
  have step7 := (P53Three.meeting (row163P14 t) (row163P15 t)).mp
    ((pay leaves 1698771 5971968 t (by decide)) step6)
  have step8 := (P53Three.meeting (row163P16 t) (row163P17 t)).mp
    ((pay leaves 47187 165888 t (by decide)) step7)
  have step9 := (P53Three.meeting (row163P18 t) (row163P19 t)).mp
    ((pay leaves 41937 147456 t (by decide)) step8)
  have step10 := (P53Three.meeting (row163P20 t) (row163P21 t)).mp
    ((pay leaves 1132317 3981312 t (by decide)) step9)
  exact (P53Three.meeting (row163P22 t) (row163P23 t)).mp
    ((pay leaves 503251 1769472 t (by decide)) step10)


end P53M32
