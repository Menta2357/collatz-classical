import P53ThreeRows

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem A00P00 (t : Nat) :
    Path (X (4779+32768*t)) 15 (958+6561*t) 7 32351 "OOEEEOEOEOEEOOE" := by
  have base : Path 14339 15 958 7 32351 "OOEEEOEOEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4779+32768*t)=14339+98304*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem A00P01 (t : Nat) :
    Path (X (4033+27648*t)) 10 (958+6561*t) 4 811 "OEEEOEEOOE" := by
  have base : Path 12101 10 958 4 811 "OEEEOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (4033+27648*t)=12101+82944*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A00P02 (t : Nat) :
    Path (Y (4033+27648*t)) 10 (77536+531441*t) 6 745 "OOOOEOOEEE" := by
  have base : Path 108911 10 77536 6 745 "OOOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4033+27648*t)=108911+746496*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A00P03 (t : Nat) :
    Path (X (32269+221184*t)) 13 (77536+531441*t) 8 11063 "OEOOOOOEOOEEE" := by
  have base : Path 96809 13 77536 8 11063 "OEOOOOOEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (32269+221184*t)=96809+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A00P04 (t : Nat) :
    Path (Y (32269+221184*t)) 13 (8615+59049*t) 4 157 "OOEEOEOEEEEEE" := by
  have base : Path 871283 13 8615 4 157 "OOEEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (32269+221184*t)=871283+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A00P05 (t : Nat) :
    Path (X (32265+221184*t)) 13 (8615+59049*t) 6 9067 "OEEOOEOEEEOEO" := by
  have base : Path 96797 13 8615 6 9067 "OEEOOEOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (32265+221184*t)=96797+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A00P06 (t : Nat) :
    Path (Y (32265+221184*t)) 13 (697729+4782969*t) 8 16793 "OOOEOEEOOEOOE" := by
  have base : Path 871175 13 697729 8 16793 "OOOEOEEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (32265+221184*t)=871175+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A00P07 (t : Nat) :
    Path (X (172083+1179648*t)) 17 (697729+4782969*t) 11 419591 "OOEOOOOEOEEOOEOOE" := by
  have base : Path 516251 17 697729 11 419591 "OOEOOOOEOEEOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (172083+1179648*t)=516251+3538944*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A00P08 (t : Nat) :
    Path (Y (172083+1179648*t)) 17 (8614+59049*t) 5 12785 "OEEEEOOEEEOEEOEEE" := by
  have base : Path 4646261 17 8614 5 12785 "OEEEEOOEEEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (172083+1179648*t)=4646261+31850496*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A00P09 (t : Nat) :
    Path (Y (4779+32768*t)) 15 (8614+59049*t) 7 24641 "OEEOOEOEEOEOEOE" := by
  have base : Path 129053 15 8614 7 24641 "OEEOOEOEEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4779+32768*t)=129053+884736*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A00Transfer (t : Nat)
    (ih : IH (4779+32768*t)) :
    Transfer (4779+32768*t) := by
  intro hx
  have h0 := (meeting (A00P00 t) (A00P01 t)).mp hx
  have h1 := (meeting (A00P02 t) (A00P03 t)).mp ((payRow (r:=⟨4779,32768,4033,27648,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (A00P04 t) (A00P05 t)).mp ((payRow (r:=⟨4779,32768,32269,221184,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (A00P06 t) (A00P07 t)).mp ((payRow (r:=⟨4779,32768,32265,221184,1048576⟩) t ih (by decide)) h2)
  exact (meeting (A00P08 t) (A00P09 t)).mp ((payRow (r:=⟨4779,32768,172083,1179648,1048576⟩) t ih (by decide)) h3)

theorem A01P00 (t : Nat) :
    Path (X (21163+32768*t)) 15 (12716+19683*t) 8 113437 "OOEEEOEOEOEEOOO" := by
  have base : Path 63491 15 12716 8 113437 "OOEEEOEOEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (21163+32768*t)=63491+98304*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem A01P01 (t : Nat) :
    Path (X (23809+36864*t)) 12 (12716+19683*t) 6 12995 "OEEEOEOEEOOO" := by
  have base : Path 71429 12 12716 6 12995 "OEEEOEOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (23809+36864*t)=71429+110592*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A01P02 (t : Nat) :
    Path (Y (23809+36864*t)) 12 (114416+177147*t) 6 809 "OOOOEOEOEEEE" := by
  have base : Path 642863 12 114416 6 809 "OOOOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (23809+36864*t)=642863+995328*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A01P03 (t : Nat) :
    Path (Y (21163+32768*t)) 15 (114416+177147*t) 8 90307 "OEEOOEOEEOEOEOO" := by
  have base : Path 571421 15 114416 8 90307 "OEEOOEOEEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (21163+32768*t)=571421+884736*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A01Transfer (t : Nat)
    (ih : IH (21163+32768*t)) :
    Transfer (21163+32768*t) := by
  intro hx
  have h0 := (meeting (A01P00 t) (A01P01 t)).mp hx
  exact (meeting (A01P02 t) (A01P03 t)).mp ((payRow (r:=⟨21163,32768,23809,36864,1048576⟩) t ih (by decide)) h0)

theorem A02P00 (t : Nat) :
    Path (X (4495+5832*t)) 3 (45521+59049*t) 3 19 "OOO" := by
  have base : Path 13487 3 45521 3 19 "OOO" := by
    unfold Path
    decide +kernel
  rw [show X (4495+5832*t)=13487+17496*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A02P01 (t : Nat) :
    Path (X (170505+221184*t)) 13 (45521+59049*t) 6 12139 "OEEOOEOEEEEOO" := by
  have base : Path 511517 13 45521 6 12139 "OEEOOEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (170505+221184*t)=511517+663552*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A02P02 (t : Nat) :
    Path (Y (170505+221184*t)) 13 (409676+531441*t) 6 1297 "OOOEOEEOOEEEE" := by
  have base : Path 4603655 13 409676 6 1297 "OOOEOEEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (170505+221184*t)=4603655+5971968*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A02P03 (t : Nat) :
    Path (X (909363+1179648*t)) 17 (409676+531441*t) 9 37519 "OOEOOOOEOEEOOEEEE" := by
  have base : Path 2728091 17 409676 9 37519 "OOEOOOOEOEEOOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (909363+1179648*t)=2728091+3538944*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A02P04 (t : Nat) :
    Path (Y (909363+1179648*t)) 17 (136559+177147*t) 6 54739 "OEEEEOOEEEOEEOOEE" := by
  have base : Path 24552821 17 136559 6 54739 "OEEEEOOEEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (909363+1179648*t)=24552821+31850496*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A02P05 (t : Nat) :
    Path (Y (4495+5832*t)) 3 (136559+177147*t) 2 7 "OEO" := by
  have base : Path 121385 3 136559 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show Y (4495+5832*t)=121385+157464*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A02Transfer (t : Nat)
    (ih : IH (25259+32768*t)) :
    Transfer (4495+5832*t) := by
  intro hx
  have h0 := (meeting (A02P00 t) (A02P01 t)).mp hx
  have h1 := (meeting (A02P02 t) (A02P03 t)).mp ((payRow (r:=⟨25259,32768,170505,221184,1048576⟩) t ih (by decide)) h0)
  exact (meeting (A02P04 t) (A02P05 t)).mp ((payRow (r:=⟨25259,32768,909363,1179648,1048576⟩) t ih (by decide)) h1)

theorem A03P00 (t : Nat) :
    Path (X (5224+5832*t)) 3 (5878+6561*t) 1 2 "EOE" := by
  have base : Path 15674 3 5878 1 2 "EOE" := by
    unfold Path
    decide +kernel
  rw [show X (5224+5832*t)=15674+17496*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A03P01 (t : Nat) :
    Path (X (132103+147456*t)) 14 (5878+6561*t) 5 1579 "OOOEEEEOEEOEEE" := by
  have base : Path 396311 14 5878 5 1579 "OOOEEEEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (132103+147456*t)=396311+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A03P02 (t : Nat) :
    Path (Y (132103+147456*t)) 14 (4285001+4782969*t) 9 112301 "OEOEEOOEOOOOEO" := by
  have base : Path 3566801 14 4285001 9 112301 "OEOEEOOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (132103+147456*t)=3566801+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A03P03 (t : Nat) :
    Path (X (1056829+1179648*t)) 17 (4285001+4782969*t) 11 1036189 "OEOOEOEEOOEOOOOEO" := by
  have base : Path 3170489 17 4285001 11 1036189 "OEOOEOEEOOEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1056829+1179648*t)=3170489+3538944*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A03P04 (t : Nat) :
    Path (Y (1056829+1179648*t)) 17 (158705+177147*t) 6 201973 "OOEEEOEEEEEEOEEOO" := by
  have base : Path 28534403 17 158705 6 201973 "OOEEEOEEEEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1056829+1179648*t)=28534403+31850496*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A03P05 (t : Nat) :
    Path (X (396309+442368*t)) 14 (158705+177147*t) 7 34997 "OEOEOEEEOOEEOO" := by
  have base : Path 1188929 14 158705 7 34997 "OEOEOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (396309+442368*t)=1188929+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A03P06 (t : Nat) :
    Path (Y (396309+442368*t)) 14 (52901+59049*t) 4 581 "OOEOEEEEEOEEEE" := by
  have base : Path 10700363 14 52901 4 581 "OOEOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (396309+442368*t)=10700363+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A03P07 (t : Nat) :
    Path (Y (5224+5832*t)) 3 (52901+59049*t) 1 4 "EEO" := by
  have base : Path 141068 3 52901 1 4 "EEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5224+5832*t)=141068+157464*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A03Transfer (t : Nat)
    (ih : IH (29355+32768*t)) :
    Transfer (5224+5832*t) := by
  intro hx
  have h0 := (meeting (A03P00 t) (A03P01 t)).mp hx
  have h1 := (meeting (A03P02 t) (A03P03 t)).mp ((payRow (r:=⟨29355,32768,132103,147456,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (A03P04 t) (A03P05 t)).mp ((payRow (r:=⟨29355,32768,1056829,1179648,1048576⟩) t ih (by decide)) h1)
  exact (meeting (A03P06 t) (A03P07 t)).mp ((payRow (r:=⟨29355,32768,396309,442368,1048576⟩) t ih (by decide)) h2)

theorem A04P00 (t : Nat) :
    Path (X (121+11664*t)) 4 (206+19683*t) 2 11 "OEEO" := by
  have base : Path 365 4 206 2 11 "OEEO" := by
    unfold Path
    decide +kernel
  rw [show X (121+11664*t)=365+34992*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A04P01 (t : Nat) :
    Path (X (121+11664*t)) 4 (206+19683*t) 2 11 "OEEO" := by
  have base : Path 365 4 206 2 11 "OEEO" := by
    unfold Path
    decide +kernel
  rw [show X (121+11664*t)=365+34992*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A04P02 (t : Nat) :
    Path (Y (121+11664*t)) 4 (5548+531441*t) 3 19 "OOOE" := by
  have base : Path 3287 4 5548 3 19 "OOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (121+11664*t)=3287+314928*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A04P03 (t : Nat) :
    Path (Y (121+11664*t)) 4 (5548+531441*t) 3 19 "OOOE" := by
  have base : Path 3287 4 5548 3 19 "OOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (121+11664*t)=3287+314928*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A04Transfer (t : Nat)
    (ih : IH (683+65536*t)) :
    Transfer (121+11664*t) := by
  intro hx
  have h0 := (meeting (A04P00 t) (A04P01 t)).mp hx
  exact (meeting (A04P02 t) (A04P03 t)).mp ((payRow (r:=⟨683,65536,121,11664,1048576⟩) t ih (by decide)) h0)

theorem A05P00 (t : Nat) :
    Path (X (7411+11664*t)) 4 (37523+59049*t) 3 23 "OOEO" := by
  have base : Path 22235 4 37523 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7411+11664*t)=22235+34992*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A05P01 (t : Nat) :
    Path (X (7411+11664*t)) 4 (37523+59049*t) 3 23 "OOEO" := by
  have base : Path 22235 4 37523 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7411+11664*t)=22235+34992*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A05P02 (t : Nat) :
    Path (Y (7411+11664*t)) 4 (37522+59049*t) 1 1 "OEEE" := by
  have base : Path 200117 4 37522 1 1 "OEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7411+11664*t)=200117+314928*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A05P03 (t : Nat) :
    Path (Y (7411+11664*t)) 4 (37522+59049*t) 1 1 "OEEE" := by
  have base : Path 200117 4 37522 1 1 "OEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (7411+11664*t)=200117+314928*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A05Transfer (t : Nat)
    (ih : IH (41643+65536*t)) :
    Transfer (7411+11664*t) := by
  intro hx
  have h0 := (meeting (A05P00 t) (A05P01 t)).mp hx
  exact (meeting (A05P02 t) (A05P03 t)).mp ((payRow (r:=⟨41643,65536,7411,11664,1048576⟩) t ih (by decide)) h0)

theorem A06P00 (t : Nat) :
    Path (X (8140+11664*t)) 4 (13738+19683*t) 2 10 "EOOE" := by
  have base : Path 24422 4 13738 2 10 "EOOE" := by
    unfold Path
    decide +kernel
  rw [show X (8140+11664*t)=24422+34992*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A06P01 (t : Nat) :
    Path (X (205831+294912*t)) 15 (13738+19683*t) 6 12929 "OOOEEEEOEEOEEOE" := by
  have base : Path 617495 15 13738 6 12929 "OOOEEEEOEEOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (205831+294912*t)=617495+884736*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A06P02 (t : Nat) :
    Path (Y (205831+294912*t)) 15 (3338243+4782969*t) 9 120493 "OEOEEOOEOOOOEEO" := by
  have base : Path 5557457 15 3338243 9 120493 "OEOEEOOEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (205831+294912*t)=5557457+7962624*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A06P03 (t : Nat) :
    Path (X (1646653+2359296*t)) 18 (3338243+4782969*t) 11 1101725 "OEOOEOEEOOEOOOOEEO" := by
  have base : Path 4939961 18 3338243 11 1101725 "OEOOEOEEOOEOOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1646653+2359296*t)=4939961+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A06P04 (t : Nat) :
    Path (Y (1646653+2359296*t)) 18 (41213+59049*t) 5 45479 "OOEEEOEEEEEEOEEOEE" := by
  have base : Path 44459651 18 41213 5 45479 "OOEEEOEEEEEEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1646653+2359296*t)=44459651+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A06P05 (t : Nat) :
    Path (Y (8140+11664*t)) 4 (41213+59049*t) 1 8 "EEEO" := by
  have base : Path 219800 4 41213 1 8 "EEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8140+11664*t)=219800+314928*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A06Transfer (t : Nat)
    (ih : IH (45739+65536*t)) :
    Transfer (8140+11664*t) := by
  intro hx
  have h0 := (meeting (A06P00 t) (A06P01 t)).mp hx
  have h1 := (meeting (A06P02 t) (A06P03 t)).mp ((payRow (r:=⟨45739,65536,205831,294912,1048576⟩) t ih (by decide)) h0)
  exact (meeting (A06P04 t) (A06P05 t)).mp ((payRow (r:=⟨45739,65536,1646653,2359296,1048576⟩) t ih (by decide)) h1)

theorem A07P00 (t : Nat) :
    Path (X (8869+11664*t)) 4 (14968+19683*t) 2 7 "OEOE" := by
  have base : Path 26609 4 14968 2 7 "OEOE" := by
    unfold Path
    decide +kernel
  rw [show X (8869+11664*t)=26609+34992*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A07P01 (t : Nat) :
    Path (X (336393+442368*t)) 14 (14968+19683*t) 5 4729 "OEEOOEOEEEEEOE" := by
  have base : Path 1009181 14 14968 5 4729 "OEEOOEOEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (336393+442368*t)=1009181+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A07P02 (t : Nat) :
    Path (Y (336393+442368*t)) 14 (3637156+4782969*t) 8 21913 "OOOEOEEOOEEOOE" := by
  have base : Path 9082631 14 3637156 8 21913 "OOOEOEEOOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (336393+442368*t)=9082631+11943936*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A07P03 (t : Nat) :
    Path (X (1794099+2359296*t)) 18 (3637156+4782969*t) 11 501511 "OOEOOOOEOEEOOEEOOE" := by
  have base : Path 5382299 18 3637156 11 501511 "OOEOOOOEOEEOOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1794099+2359296*t)=5382299+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A07P04 (t : Nat) :
    Path (Y (1794099+2359296*t)) 18 (404129+531441*t) 7 196985 "OEEEEOOEEEOEEOOOEE" := by
  have base : Path 48440693 18 404129 7 196985 "OEEEEOOEEEOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1794099+2359296*t)=48440693+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A07P05 (t : Nat) :
    Path (Y (8869+11664*t)) 4 (404129+531441*t) 3 23 "OOEO" := by
  have base : Path 239483 4 404129 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (8869+11664*t)=239483+314928*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A07Transfer (t : Nat)
    (ih : IH (49835+65536*t)) :
    Transfer (8869+11664*t) := by
  intro hx
  have h0 := (meeting (A07P00 t) (A07P01 t)).mp hx
  have h1 := (meeting (A07P02 t) (A07P03 t)).mp ((payRow (r:=⟨49835,65536,336393,442368,1048576⟩) t ih (by decide)) h0)
  exact (meeting (A07P04 t) (A07P05 t)).mp ((payRow (r:=⟨49835,65536,1794099,2359296,1048576⟩) t ih (by decide)) h1)

theorem A08P00 (t : Nat) :
    Path (X (5953+23328*t)) 5 (5024+19683*t) 2 19 "OEEEO" := by
  have base : Path 17861 5 5024 2 19 "OEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (5953+23328*t)=17861+69984*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A08P01 (t : Nat) :
    Path (X (5953+23328*t)) 5 (5024+19683*t) 2 19 "OEEEO" := by
  have base : Path 17861 5 5024 2 19 "OEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (5953+23328*t)=17861+69984*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A08P02 (t : Nat) :
    Path (Y (5953+23328*t)) 5 (406903+1594323*t) 4 65 "OOOOE" := by
  have base : Path 160751 5 406903 4 65 "OOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5953+23328*t)=160751+629856*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A08P03 (t : Nat) :
    Path (Y (5953+23328*t)) 5 (406903+1594323*t) 4 65 "OOOOE" := by
  have base : Path 160751 5 406903 4 65 "OOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (5953+23328*t)=160751+629856*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A08Transfer (t : Nat)
    (ih : IH (33451+131072*t)) :
    Transfer (5953+23328*t) := by
  intro hx
  have h0 := (meeting (A08P00 t) (A08P01 t)).mp hx
  exact (meeting (A08P02 t) (A08P03 t)).mp ((payRow (r:=⟨33451,131072,5953,23328,1048576⟩) t ih (by decide)) h0)

theorem A09P00 (t : Nat) :
    Path (X (13972+23328*t)) 5 (106109+177147*t) 4 130 "EOOOO" := by
  have base : Path 41918 5 106109 4 130 "EOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (13972+23328*t)=41918+69984*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A09P01 (t : Nat) :
    Path (X (1059879+1769472*t)) 16 (106109+177147*t) 7 88931 "OOOEEOEEEOEEEEOO" := by
  have base : Path 3179639 16 106109 7 88931 "OOOEEOEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1059879+1769472*t)=3179639+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A09P02 (t : Nat) :
    Path (Y (1059879+1769472*t)) 16 (8594723+14348907*t) 9 217229 "OEOEEEOOOEOOEOEO" := by
  have base : Path 28616753 16 8594723 9 217229 "OEOEEEOOOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1059879+1769472*t)=28616753+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A09P03 (t : Nat) :
    Path (X (2012115+3359232*t)) 9 (8594723+14348907*t) 6 1213 "OOEOOEOEO" := by
  have base : Path 6036347 9 8594723 6 1213 "OOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2012115+3359232*t)=6036347+10077696*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A09P04 (t : Nat) :
    Path (Y (2012115+3359232*t)) 9 (318323+531441*t) 1 1 "OEEEEEEEE" := by
  have base : Path 54327125 9 318323 1 1 "OEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2012115+3359232*t)=54327125+90699264*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem A09P05 (t : Nat) :
    Path (X (55891+93312*t)) 7 (318323+531441*t) 5 319 "OOEOOEO" := by
  have base : Path 167675 7 318323 5 319 "OOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (55891+93312*t)=167675+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A09P06 (t : Nat) :
    Path (Y (55891+93312*t)) 7 (35369+59049*t) 1 1 "OEEEEEE" := by
  have base : Path 1509077 7 35369 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (55891+93312*t)=1509077+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A09P07 (t : Nat) :
    Path (Y (13972+23328*t)) 5 (35369+59049*t) 1 16 "EEEEO" := by
  have base : Path 377264 5 35369 1 16 "EEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (13972+23328*t)=377264+629856*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A09Transfer (t : Nat)
    (ih : IH (78507+131072*t)) :
    Transfer (13972+23328*t) := by
  intro hx
  have h0 := (meeting (A09P00 t) (A09P01 t)).mp hx
  have h1 := (meeting (A09P02 t) (A09P03 t)).mp ((payRow (r:=⟨78507,131072,1059879,1769472,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (A09P04 t) (A09P05 t)).mp ((payRow (r:=⟨78507,131072,2012115,3359232,1048576⟩) t ih (by decide)) h1)
  exact (meeting (A09P06 t) (A09P07 t)).mp ((payRow (r:=⟨78507,131072,55891,93312,1048576⟩) t ih (by decide)) h2)

theorem A10P00 (t : Nat) :
    Path (X (82603+131072*t)) 17 (12406+19683*t) 8 191261 "OOEEEOEOEOEEEOOOE" := by
  have base : Path 247811 17 12406 8 191261 "OOEEEOEOEOEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (82603+131072*t)=247811+393216*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem A10P01 (t : Nat) :
    Path (X (92929+147456*t)) 14 (12406+19683*t) 6 22723 "OEEEOEOEEEOOOE" := by
  have base : Path 278789 14 12406 6 22723 "OEEEOEOEEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (92929+147456*t)=278789+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A10P02 (t : Nat) :
    Path (Y (92929+147456*t)) 14 (334925+531441*t) 7 2939 "OOOOEOEOEOEEEE" := by
  have base : Path 2509103 14 334925 7 2939 "OOOOEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (92929+147456*t)=2509103+3981312*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A10P03 (t : Nat) :
    Path (Y (82603+131072*t)) 17 (334925+531441*t) 9 275017 "OEEOOEOEEOEOOOEEO" := by
  have base : Path 2230301 17 334925 9 275017 "OEEOOEOEEOEOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (82603+131072*t)=2230301+3538944*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A10Transfer (t : Nat)
    (ih : IH (82603+131072*t)) :
    Transfer (82603+131072*t) := by
  intro hx
  have h0 := (meeting (A10P00 t) (A10P01 t)).mp hx
  exact (meeting (A10P02 t) (A10P03 t)).mp ((payRow (r:=⟨82603,131072,92929,147456,1048576⟩) t ih (by decide)) h0)

theorem A11P00 (t : Nat) :
    Path (X (12971+262144*t)) 18 (325+6561*t) 7 89695 "OOEEEOEOEOEEOEEEOE" := by
  have base : Path 38915 18 325 7 89695 "OOEEEOEOEOEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (12971+262144*t)=38915+786432*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem A11P01 (t : Nat) :
    Path (X (77785+1572864*t)) 19 (325+6561*t) 6 276347 "OEEOEEEEEEOOEEEOEOE" := by
  have base : Path 233357 19 325 6 276347 "OEEOEEEEEEOOEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (77785+1572864*t)=233357+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem A11P02 (t : Nat) :
    Path (Y (77785+1572864*t)) 19 (236542+4782969*t) 10 536561 "OOOEEOEOOEEOOEEEOOE" := by
  have base : Path 2100215 19 236542 10 536561 "OOOEEOEOOEEOOEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (77785+1572864*t)=2100215+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A11P03 (t : Nat) :
    Path (X (350035+7077888*t)) 18 (236542+4782969*t) 10 297805 "OOEOOEOOEEOOEEEOOE" := by
  have base : Path 1050107 18 236542 10 297805 "OOEOOEOOEEOOEEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (350035+7077888*t)=1050107+21233664*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A11P04 (t : Nat) :
    Path (Y (350035+7077888*t)) 18 (236546+4782969*t) 8 1333259 "OEEEEEEOOEEEOOEOOO" := by
  have base : Path 9450965 18 236546 8 1333259 "OEEEEEEOOEEEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (350035+7077888*t)=9450965+191102976*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A11P05 (t : Nat) :
    Path (X (16407+331776*t)) 12 (236546+4782969*t) 9 36107 "OOOEOEOOEOOO" := by
  have base : Path 49223 12 236546 9 36107 "OOOEOEOOEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (16407+331776*t)=49223+995328*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A11P06 (t : Nat) :
    Path (Y (16407+331776*t)) 12 (236540+4782969*t) 7 7157 "OEOEOEOOOOEE" := by
  have base : Path 443009 12 236540 7 7157 "OEOEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (16407+331776*t)=443009+8957952*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A11P07 (t : Nat) :
    Path (X (87507+1769472*t)) 16 (236540+4782969*t) 10 164813 "OOEOOEOEOEOOOOEE" := by
  have base : Path 262523 16 236540 10 164813 "OOEOOEOEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (87507+1769472*t)=262523+5308416*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A11P08 (t : Nat) :
    Path (Y (87507+1769472*t)) 16 (974+19683*t) 3 38921 "OEEEEEEEEEEOEEEO" := by
  have base : Path 2362709 16 974 3 38921 "OEEEEEEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (87507+1769472*t)=2362709+47775744*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A11P09 (t : Nat) :
    Path (Y (12971+262144*t)) 18 (974+19683*t) 6 5483 "OEEOOEOEEOEOEEEEEE" := by
  have base : Path 350237 18 974 6 5483 "OEEOOEOEEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (12971+262144*t)=350237+7077888*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A11Transfer (t : Nat)
    (ih : IH (12971+262144*t)) :
    Transfer (12971+262144*t) := by
  intro hx
  have h0 := (meeting (A11P00 t) (A11P01 t)).mp hx
  have h1 := (meeting (A11P02 t) (A11P03 t)).mp ((payRow (r:=⟨12971,262144,77785,1572864,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (A11P04 t) (A11P05 t)).mp ((payRow (r:=⟨12971,262144,350035,7077888,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (A11P06 t) (A11P07 t)).mp ((payRow (r:=⟨12971,262144,16407,331776,1048576⟩) t ih (by decide)) h2)
  exact (meeting (A11P08 t) (A11P09 t)).mp ((payRow (r:=⟨12971,262144,87507,1769472,1048576⟩) t ih (by decide)) h3)

theorem A12P00 (t : Nat) :
    Path (X (13243+46656*t)) 6 (16762+59049*t) 3 31 "OOEEOE" := by
  have base : Path 39731 6 16762 3 31 "OOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (13243+46656*t)=39731+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A12P01 (t : Nat) :
    Path (X (669703+2359296*t)) 18 (16762+59049*t) 7 131971 "OOOEEEEOEEEEOOEEOE" := by
  have base : Path 2009111 18 16762 7 131971 "OOOEEEEOEEEEOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (669703+2359296*t)=2009111+7077888*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem A12P02 (t : Nat) :
    Path (Y (669703+2359296*t)) 18 (1357682+4782969*t) 9 164525 "OEOEEOOEOOEOEOEOEE" := by
  have base : Path 18082001 18 1357682 9 164525 "OEOEEOOEOOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (669703+2359296*t)=18082001+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem A12P03 (t : Nat) :
    Path (X (1695187+5971968*t)) 13 (1357682+4782969*t) 7 4663 "OOEOOEOEOEOEE" := by
  have base : Path 5085563 13 1357682 7 4663 "OOEOOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1695187+5971968*t)=5085563+17915904*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A12P04 (t : Nat) :
    Path (Y (1695187+5971968*t)) 13 (50285+177147*t) 2 4099 "OEEEEEEEEEEEO" := by
  have base : Path 45770069 13 50285 2 4099 "OEEEEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1695187+5971968*t)=45770069+161243136*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A12P05 (t : Nat) :
    Path (Y (13243+46656*t)) 6 (50285+177147*t) 2 11 "OEEOEE" := by
  have base : Path 357581 6 50285 2 11 "OEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13243+46656*t)=357581+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A12Transfer (t : Nat)
    (ih : IH (74411+262144*t)) :
    Transfer (13243+46656*t) := by
  intro hx
  have h0 := (meeting (A12P00 t) (A12P01 t)).mp hx
  have h1 := (meeting (A12P02 t) (A12P03 t)).mp ((payRow (r:=⟨74411,262144,669703,2359296,1048576⟩) t ih (by decide)) h0)
  exact (meeting (A12P04 t) (A12P05 t)).mp ((payRow (r:=⟨74411,262144,1695187,5971968,1048576⟩) t ih (by decide)) h1)

theorem A13P00 (t : Nat) :
    Path (X (17617+46656*t)) 6 (7433+19683*t) 2 35 "OEEEEO" := by
  have base : Path 52853 6 7433 2 35 "OEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (17617+46656*t)=52853+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A13P01 (t : Nat) :
    Path (X (17617+46656*t)) 6 (7433+19683*t) 2 35 "OEEEEO" := by
  have base : Path 52853 6 7433 2 35 "OEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (17617+46656*t)=52853+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A13P02 (t : Nat) :
    Path (Y (17617+46656*t)) 6 (1806097+4782969*t) 5 211 "OOOOOE" := by
  have base : Path 475679 6 1806097 5 211 "OOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (17617+46656*t)=475679+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A13P03 (t : Nat) :
    Path (Y (17617+46656*t)) 6 (1806097+4782969*t) 5 211 "OOOOOE" := by
  have base : Path 475679 6 1806097 5 211 "OOOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (17617+46656*t)=475679+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A13Transfer (t : Nat)
    (ih : IH (98987+262144*t)) :
    Transfer (17617+46656*t) := by
  intro hx
  have h0 := (meeting (A13P00 t) (A13P01 t)).mp hx
  exact (meeting (A13P02 t) (A13P03 t)).mp ((payRow (r:=⟨98987,262144,17617,46656,1048576⟩) t ih (by decide)) h0)

theorem A14P00 (t : Nat) :
    Path (X (24907+46656*t)) 6 (10508+19683*t) 2 5 "OOEEEE" := by
  have base : Path 74723 6 10508 2 5 "OOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (24907+46656*t)=74723+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A14P01 (t : Nat) :
    Path (X (24907+46656*t)) 6 (10508+19683*t) 2 5 "OOEEEE" := by
  have base : Path 74723 6 10508 2 5 "OOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (24907+46656*t)=74723+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A14P02 (t : Nat) :
    Path (Y (24907+46656*t)) 6 (851147+1594323*t) 4 179 "OEEOOO" := by
  have base : Path 672509 6 851147 4 179 "OEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (24907+46656*t)=672509+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A14P03 (t : Nat) :
    Path (Y (24907+46656*t)) 6 (851147+1594323*t) 4 179 "OEEOOO" := by
  have base : Path 672509 6 851147 4 179 "OEEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (24907+46656*t)=672509+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A14Transfer (t : Nat)
    (ih : IH (139947+262144*t)) :
    Transfer (24907+46656*t) := by
  intro hx
  have h0 := (meeting (A14P00 t) (A14P01 t)).mp hx
  exact (meeting (A14P02 t) (A14P03 t)).mp ((payRow (r:=⟨139947,262144,24907,46656,1048576⟩) t ih (by decide)) h0)

theorem A15P00 (t : Nat) :
    Path (X (25636+46656*t)) 6 (32447+59049*t) 3 38 "EOOOEE" := by
  have base : Path 76910 6 32447 3 38 "EOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (25636+46656*t)=76910+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A15P01 (t : Nat) :
    Path (Y (25636+46656*t)) 6 (32447+59049*t) 1 32 "EEEEEO" := by
  have base : Path 692192 6 32447 1 32 "EEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (25636+46656*t)=692192+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A15Transfer (t : Nat)
    (_ih : IH (144043+262144*t)) :
    Transfer (25636+46656*t) := by
  intro hx
  exact (meeting (A15P00 t) (A15P01 t)).mp hx

theorem A16P00 (t : Nat) :
    Path (X (26365+46656*t)) 6 (100109+177147*t) 4 119 "OEOOEO" := by
  have base : Path 79097 6 100109 4 119 "OEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (26365+46656*t)=79097+139968*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A16P01 (t : Nat) :
    Path (X (52731+93312*t)) 7 (100109+177147*t) 4 157 "OOEEOEO" := by
  have base : Path 158195 7 100109 4 157 "OOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (52731+93312*t)=158195+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A16P02 (t : Nat) :
    Path (Y (52731+93312*t)) 7 (100108+177147*t) 2 11 "OEEOEEE" := by
  have base : Path 1423757 7 100108 2 11 "OEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (52731+93312*t)=1423757+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A16P03 (t : Nat) :
    Path (X (1999893+3538944*t)) 17 (100108+177147*t) 7 53429 "OEOEOEEEOOEOEEEOE" := by
  have base : Path 5999681 17 100108 7 53429 "OEOEOEEEOOEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (1999893+3538944*t)=5999681+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem A16P04 (t : Nat) :
    Path (Y (1999893+3538944*t)) 17 (300323+531441*t) 6 27757 "OOEOEEEEEOEOEEOEE" := by
  have base : Path 53997131 17 300323 6 27757 "OOEOEEEEEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1999893+3538944*t)=53997131+95551488*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem A16P05 (t : Nat) :
    Path (Y (26365+46656*t)) 6 (300323+531441*t) 3 47 "OOEEEO" := by
  have base : Path 711875 6 300323 3 47 "OOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (26365+46656*t)=711875+1259712*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A16Transfer (t : Nat)
    (ih : IH (148139+262144*t)) :
    Transfer (26365+46656*t) := by
  intro hx
  have h0 := (meeting (A16P00 t) (A16P01 t)).mp hx
  have h1 := (meeting (A16P02 t) (A16P03 t)).mp ((payRow (r:=⟨148139,262144,52731,93312,1048576⟩) t ih (by decide)) h0)
  exact (meeting (A16P04 t) (A16P05 t)).mp ((payRow (r:=⟨148139,262144,1999893,3538944,1048576⟩) t ih (by decide)) h1)

theorem A17P00 (t : Nat) :
    Path (X (36571+93312*t)) 7 (69430+177147*t) 4 125 "OOEEOOE" := by
  have base : Path 109715 7 69430 4 125 "OOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (36571+93312*t)=109715+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A17P01 (t : Nat) :
    Path (X (36571+93312*t)) 7 (69430+177147*t) 4 125 "OOEEOOE" := by
  have base : Path 109715 7 69430 4 125 "OOEEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (36571+93312*t)=109715+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem A17P02 (t : Nat) :
    Path (Y (36571+93312*t)) 7 (208288+531441*t) 3 65 "OEEOEOE" := by
  have base : Path 987437 7 208288 3 65 "OEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (36571+93312*t)=987437+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A17P03 (t : Nat) :
    Path (Y (36571+93312*t)) 7 (208288+531441*t) 3 65 "OEEOEOE" := by
  have base : Path 987437 7 208288 3 65 "OEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (36571+93312*t)=987437+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem A17Transfer (t : Nat)
    (ih : IH (205483+524288*t)) :
    Transfer (36571+93312*t) := by
  intro hx
  have h0 := (meeting (A17P00 t) (A17P01 t)).mp hx
  exact (meeting (A17P02 t) (A17P03 t)).mp ((payRow (r:=⟨205483,524288,36571,93312,1048576⟩) t ih (by decide)) h0)

end P53Three
