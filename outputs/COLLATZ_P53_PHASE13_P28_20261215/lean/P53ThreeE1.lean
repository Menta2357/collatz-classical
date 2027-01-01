import P53ThreeRows

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem F00P00 (t : Nat) :
    Path (X (4437+1492992*t)) 11 (1580+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 13313 11 1580 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (4437+1492992*t)=13313+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F00P01 (t : Nat) :
    Path (X (126229+42467328*t)) 19 (1580+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 378689 19 1580 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (126229+42467328*t)=378689+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F00P02 (t : Nat) :
    Path (Y (126229+42467328*t)) 19 (4739+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 3408203 19 4739 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (126229+42467328*t)=3408203+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F00P03 (t : Nat) :
    Path (X (6059019+2038431744*t)) 23 (4739+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 18177059 23 4739 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (6059019+2038431744*t)=18177059+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F00P04 (t : Nat) :
    Path (Y (6059019+2038431744*t)) 23 (93276841+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 163593533 23 93276841 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (6059019+2038431744*t)=163593533+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F00P05 (t : Nat) :
    Path (X (10224595+3439853568*t)) 19 (93276841+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 30673787 19 93276841 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (10224595+3439853568*t)=30673787+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F00P06 (t : Nat) :
    Path (Y (10224595+3439853568*t)) 19 (10364102+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 276064085 19 10364102 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (10224595+3439853568*t)=276064085+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F00P07 (t : Nat) :
    Path (X (2692893+905969664*t)) 25 (10364102+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 8078681 25 10364102 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2692893+905969664*t)=8078681+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F00P08 (t : Nat) :
    Path (Y (2692893+905969664*t)) 25 (4739+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 72708131 25 4739 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2692893+905969664*t)=72708131+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F00P09 (t : Nat) :
    Path (Y (4437+1492992*t)) 11 (4739+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 119819 11 4739 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4437+1492992*t)=119819+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F00Transfer (t : Nat)
    (ih : IH (8875+2985984*t)) :
    Transfer (4437+1492992*t) := by
  intro hx
  have h0 := (meeting (F00P00 t) (F00P01 t)).mp hx
  have h1 := (meeting (F00P02 t) (F00P03 t)).mp ((payRow (r:=⟨8875,2985984,126229,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F00P04 t) (F00P05 t)).mp ((payRow (r:=⟨8875,2985984,6059019,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F00P06 t) (F00P07 t)).mp ((payRow (r:=⟨8875,2985984,10224595,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F00P08 t) (F00P09 t)).mp ((payRow (r:=⟨8875,2985984,2692893,905969664,1048576⟩) t ih (by decide)) h3)

theorem F01P00 (t : Nat) :
    Path (X (170325+1492992*t)) 11 (60629+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 510977 11 60629 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (170325+1492992*t)=510977+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F01P01 (t : Nat) :
    Path (X (4844821+42467328*t)) 19 (60629+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 14534465 19 60629 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (4844821+42467328*t)=14534465+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F01P02 (t : Nat) :
    Path (Y (4844821+42467328*t)) 19 (181886+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 130810187 19 181886 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4844821+42467328*t)=130810187+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F01P03 (t : Nat) :
    Path (X (232551435+2038431744*t)) 23 (181886+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 697654307 23 181886 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (232551435+2038431744*t)=697654307+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F01P04 (t : Nat) :
    Path (Y (232551435+2038431744*t)) 23 (3580061242+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 6278888765 23 3580061242 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (232551435+2038431744*t)=6278888765+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F01P05 (t : Nat) :
    Path (X (392430547+3439853568*t)) 19 (3580061242+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 1177291643 19 3580061242 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (392430547+3439853568*t)=1177291643+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F01P06 (t : Nat) :
    Path (Y (392430547+3439853568*t)) 19 (397784591+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 10595624789 19 397784591 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (392430547+3439853568*t)=10595624789+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F01P07 (t : Nat) :
    Path (X (103356189+905969664*t)) 25 (397784591+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 310068569 25 397784591 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (103356189+905969664*t)=310068569+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F01P08 (t : Nat) :
    Path (Y (103356189+905969664*t)) 25 (181886+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 2790617123 25 181886 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (103356189+905969664*t)=2790617123+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F01P09 (t : Nat) :
    Path (Y (170325+1492992*t)) 11 (181886+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 4598795 11 181886 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (170325+1492992*t)=4598795+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F01Transfer (t : Nat)
    (ih : IH (340651+2985984*t)) :
    Transfer (170325+1492992*t) := by
  intro hx
  have h0 := (meeting (F01P00 t) (F01P01 t)).mp hx
  have h1 := (meeting (F01P02 t) (F01P03 t)).mp ((payRow (r:=⟨340651,2985984,4844821,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F01P04 t) (F01P05 t)).mp ((payRow (r:=⟨340651,2985984,232551435,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F01P06 t) (F01P07 t)).mp ((payRow (r:=⟨340651,2985984,392430547,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F01P08 t) (F01P09 t)).mp ((payRow (r:=⟨340651,2985984,103356189,905969664,1048576⟩) t ih (by decide)) h3)

theorem F02P00 (t : Nat) :
    Path (X (336213+1492992*t)) 11 (119678+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 1008641 11 119678 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (336213+1492992*t)=1008641+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F02P01 (t : Nat) :
    Path (X (9563413+42467328*t)) 19 (119678+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 28690241 19 119678 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (9563413+42467328*t)=28690241+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F02P02 (t : Nat) :
    Path (Y (9563413+42467328*t)) 19 (359033+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 258212171 19 359033 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (9563413+42467328*t)=258212171+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F02P03 (t : Nat) :
    Path (X (459043851+2038431744*t)) 23 (359033+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 1377131555 23 359033 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (459043851+2038431744*t)=1377131555+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F02P04 (t : Nat) :
    Path (Y (459043851+2038431744*t)) 23 (7066845643+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 12394183997 23 7066845643 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (459043851+2038431744*t)=12394183997+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F02P05 (t : Nat) :
    Path (X (774636499+3439853568*t)) 19 (7066845643+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 2323909499 19 7066845643 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (774636499+3439853568*t)=2323909499+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F02P06 (t : Nat) :
    Path (Y (774636499+3439853568*t)) 19 (785205080+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 20915185493 19 785205080 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (774636499+3439853568*t)=20915185493+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F02P07 (t : Nat) :
    Path (X (204019485+905969664*t)) 25 (785205080+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 612058457 25 785205080 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (204019485+905969664*t)=612058457+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F02P08 (t : Nat) :
    Path (Y (204019485+905969664*t)) 25 (359033+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 5508526115 25 359033 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (204019485+905969664*t)=5508526115+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F02P09 (t : Nat) :
    Path (Y (336213+1492992*t)) 11 (359033+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 9077771 11 359033 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (336213+1492992*t)=9077771+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F02Transfer (t : Nat)
    (ih : IH (672427+2985984*t)) :
    Transfer (336213+1492992*t) := by
  intro hx
  have h0 := (meeting (F02P00 t) (F02P01 t)).mp hx
  have h1 := (meeting (F02P02 t) (F02P03 t)).mp ((payRow (r:=⟨672427,2985984,9563413,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F02P04 t) (F02P05 t)).mp ((payRow (r:=⟨672427,2985984,459043851,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F02P06 t) (F02P07 t)).mp ((payRow (r:=⟨672427,2985984,774636499,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F02P08 t) (F02P09 t)).mp ((payRow (r:=⟨672427,2985984,204019485,905969664,1048576⟩) t ih (by decide)) h3)

theorem F03P00 (t : Nat) :
    Path (X (502101+1492992*t)) 11 (178727+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 1506305 11 178727 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (502101+1492992*t)=1506305+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F03P01 (t : Nat) :
    Path (X (14282005+42467328*t)) 19 (178727+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 42846017 19 178727 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (14282005+42467328*t)=42846017+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F03P02 (t : Nat) :
    Path (Y (14282005+42467328*t)) 19 (536180+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 385614155 19 536180 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (14282005+42467328*t)=385614155+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F03P03 (t : Nat) :
    Path (X (685536267+2038431744*t)) 23 (536180+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 2056608803 23 536180 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (685536267+2038431744*t)=2056608803+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F03P04 (t : Nat) :
    Path (Y (685536267+2038431744*t)) 23 (10553630044+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 18509479229 23 10553630044 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (685536267+2038431744*t)=18509479229+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F03P05 (t : Nat) :
    Path (X (1156842451+3439853568*t)) 19 (10553630044+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 3470527355 19 10553630044 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1156842451+3439853568*t)=3470527355+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F03P06 (t : Nat) :
    Path (Y (1156842451+3439853568*t)) 19 (1172625569+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 31234746197 19 1172625569 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1156842451+3439853568*t)=31234746197+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F03P07 (t : Nat) :
    Path (X (304682781+905969664*t)) 25 (1172625569+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 914048345 25 1172625569 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (304682781+905969664*t)=914048345+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F03P08 (t : Nat) :
    Path (Y (304682781+905969664*t)) 25 (536180+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 8226435107 25 536180 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (304682781+905969664*t)=8226435107+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F03P09 (t : Nat) :
    Path (Y (502101+1492992*t)) 11 (536180+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 13556747 11 536180 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (502101+1492992*t)=13556747+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F03Transfer (t : Nat)
    (ih : IH (1004203+2985984*t)) :
    Transfer (502101+1492992*t) := by
  intro hx
  have h0 := (meeting (F03P00 t) (F03P01 t)).mp hx
  have h1 := (meeting (F03P02 t) (F03P03 t)).mp ((payRow (r:=⟨1004203,2985984,14282005,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F03P04 t) (F03P05 t)).mp ((payRow (r:=⟨1004203,2985984,685536267,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F03P06 t) (F03P07 t)).mp ((payRow (r:=⟨1004203,2985984,1156842451,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F03P08 t) (F03P09 t)).mp ((payRow (r:=⟨1004203,2985984,304682781,905969664,1048576⟩) t ih (by decide)) h3)

theorem F04P00 (t : Nat) :
    Path (X (667989+1492992*t)) 11 (237776+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 2003969 11 237776 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (667989+1492992*t)=2003969+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F04P01 (t : Nat) :
    Path (X (19000597+42467328*t)) 19 (237776+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 57001793 19 237776 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (19000597+42467328*t)=57001793+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F04P02 (t : Nat) :
    Path (Y (19000597+42467328*t)) 19 (713327+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 513016139 19 713327 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (19000597+42467328*t)=513016139+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F04P03 (t : Nat) :
    Path (X (912028683+2038431744*t)) 23 (713327+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 2736086051 23 713327 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (912028683+2038431744*t)=2736086051+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F04P04 (t : Nat) :
    Path (Y (912028683+2038431744*t)) 23 (14040414445+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 24624774461 23 14040414445 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (912028683+2038431744*t)=24624774461+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F04P05 (t : Nat) :
    Path (X (1539048403+3439853568*t)) 19 (14040414445+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 4617145211 19 14040414445 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1539048403+3439853568*t)=4617145211+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F04P06 (t : Nat) :
    Path (Y (1539048403+3439853568*t)) 19 (1560046058+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 41554306901 19 1560046058 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1539048403+3439853568*t)=41554306901+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F04P07 (t : Nat) :
    Path (X (405346077+905969664*t)) 25 (1560046058+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 1216038233 25 1560046058 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (405346077+905969664*t)=1216038233+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F04P08 (t : Nat) :
    Path (Y (405346077+905969664*t)) 25 (713327+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 10944344099 25 713327 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (405346077+905969664*t)=10944344099+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F04P09 (t : Nat) :
    Path (Y (667989+1492992*t)) 11 (713327+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 18035723 11 713327 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (667989+1492992*t)=18035723+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F04Transfer (t : Nat)
    (ih : IH (1335979+2985984*t)) :
    Transfer (667989+1492992*t) := by
  intro hx
  have h0 := (meeting (F04P00 t) (F04P01 t)).mp hx
  have h1 := (meeting (F04P02 t) (F04P03 t)).mp ((payRow (r:=⟨1335979,2985984,19000597,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F04P04 t) (F04P05 t)).mp ((payRow (r:=⟨1335979,2985984,912028683,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F04P06 t) (F04P07 t)).mp ((payRow (r:=⟨1335979,2985984,1539048403,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F04P08 t) (F04P09 t)).mp ((payRow (r:=⟨1335979,2985984,405346077,905969664,1048576⟩) t ih (by decide)) h3)

theorem F05P00 (t : Nat) :
    Path (X (833877+1492992*t)) 11 (296825+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 2501633 11 296825 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (833877+1492992*t)=2501633+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F05P01 (t : Nat) :
    Path (X (23719189+42467328*t)) 19 (296825+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 71157569 19 296825 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (23719189+42467328*t)=71157569+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F05P02 (t : Nat) :
    Path (Y (23719189+42467328*t)) 19 (890474+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 640418123 19 890474 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (23719189+42467328*t)=640418123+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F05P03 (t : Nat) :
    Path (X (1138521099+2038431744*t)) 23 (890474+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 3415563299 23 890474 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1138521099+2038431744*t)=3415563299+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F05P04 (t : Nat) :
    Path (Y (1138521099+2038431744*t)) 23 (17527198846+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 30740069693 23 17527198846 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1138521099+2038431744*t)=30740069693+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F05P05 (t : Nat) :
    Path (X (1921254355+3439853568*t)) 19 (17527198846+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 5763763067 19 17527198846 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (1921254355+3439853568*t)=5763763067+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F05P06 (t : Nat) :
    Path (Y (1921254355+3439853568*t)) 19 (1947466547+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 51873867605 19 1947466547 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1921254355+3439853568*t)=51873867605+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F05P07 (t : Nat) :
    Path (X (506009373+905969664*t)) 25 (1947466547+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 1518028121 25 1947466547 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (506009373+905969664*t)=1518028121+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F05P08 (t : Nat) :
    Path (Y (506009373+905969664*t)) 25 (890474+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 13662253091 25 890474 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (506009373+905969664*t)=13662253091+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F05P09 (t : Nat) :
    Path (Y (833877+1492992*t)) 11 (890474+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 22514699 11 890474 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (833877+1492992*t)=22514699+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F05Transfer (t : Nat)
    (ih : IH (1667755+2985984*t)) :
    Transfer (833877+1492992*t) := by
  intro hx
  have h0 := (meeting (F05P00 t) (F05P01 t)).mp hx
  have h1 := (meeting (F05P02 t) (F05P03 t)).mp ((payRow (r:=⟨1667755,2985984,23719189,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F05P04 t) (F05P05 t)).mp ((payRow (r:=⟨1667755,2985984,1138521099,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F05P06 t) (F05P07 t)).mp ((payRow (r:=⟨1667755,2985984,1921254355,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F05P08 t) (F05P09 t)).mp ((payRow (r:=⟨1667755,2985984,506009373,905969664,1048576⟩) t ih (by decide)) h3)

theorem F06P00 (t : Nat) :
    Path (X (999765+1492992*t)) 11 (355874+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 2999297 11 355874 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (999765+1492992*t)=2999297+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F06P01 (t : Nat) :
    Path (X (28437781+42467328*t)) 19 (355874+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 85313345 19 355874 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (28437781+42467328*t)=85313345+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F06P02 (t : Nat) :
    Path (Y (28437781+42467328*t)) 19 (1067621+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 767820107 19 1067621 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (28437781+42467328*t)=767820107+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F06P03 (t : Nat) :
    Path (X (1365013515+2038431744*t)) 23 (1067621+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 4095040547 23 1067621 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1365013515+2038431744*t)=4095040547+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F06P04 (t : Nat) :
    Path (Y (1365013515+2038431744*t)) 23 (21013983247+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 36855364925 23 21013983247 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1365013515+2038431744*t)=36855364925+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F06P05 (t : Nat) :
    Path (X (2303460307+3439853568*t)) 19 (21013983247+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 6910380923 19 21013983247 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2303460307+3439853568*t)=6910380923+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F06P06 (t : Nat) :
    Path (Y (2303460307+3439853568*t)) 19 (2334887036+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 62193428309 19 2334887036 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2303460307+3439853568*t)=62193428309+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F06P07 (t : Nat) :
    Path (X (606672669+905969664*t)) 25 (2334887036+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 1820018009 25 2334887036 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (606672669+905969664*t)=1820018009+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F06P08 (t : Nat) :
    Path (Y (606672669+905969664*t)) 25 (1067621+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 16380162083 25 1067621 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (606672669+905969664*t)=16380162083+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F06P09 (t : Nat) :
    Path (Y (999765+1492992*t)) 11 (1067621+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 26993675 11 1067621 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (999765+1492992*t)=26993675+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F06Transfer (t : Nat)
    (ih : IH (1999531+2985984*t)) :
    Transfer (999765+1492992*t) := by
  intro hx
  have h0 := (meeting (F06P00 t) (F06P01 t)).mp hx
  have h1 := (meeting (F06P02 t) (F06P03 t)).mp ((payRow (r:=⟨1999531,2985984,28437781,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F06P04 t) (F06P05 t)).mp ((payRow (r:=⟨1999531,2985984,1365013515,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F06P06 t) (F06P07 t)).mp ((payRow (r:=⟨1999531,2985984,2303460307,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F06P08 t) (F06P09 t)).mp ((payRow (r:=⟨1999531,2985984,606672669,905969664,1048576⟩) t ih (by decide)) h3)

theorem F07P00 (t : Nat) :
    Path (X (1165653+1492992*t)) 11 (414923+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 3496961 11 414923 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1165653+1492992*t)=3496961+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F07P01 (t : Nat) :
    Path (X (33156373+42467328*t)) 19 (414923+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 99469121 19 414923 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (33156373+42467328*t)=99469121+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F07P02 (t : Nat) :
    Path (Y (33156373+42467328*t)) 19 (1244768+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 895222091 19 1244768 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (33156373+42467328*t)=895222091+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F07P03 (t : Nat) :
    Path (X (1591505931+2038431744*t)) 23 (1244768+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 4774517795 23 1244768 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1591505931+2038431744*t)=4774517795+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F07P04 (t : Nat) :
    Path (Y (1591505931+2038431744*t)) 23 (24500767648+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 42970660157 23 24500767648 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1591505931+2038431744*t)=42970660157+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F07P05 (t : Nat) :
    Path (X (2685666259+3439853568*t)) 19 (24500767648+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 8056998779 19 24500767648 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (2685666259+3439853568*t)=8056998779+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F07P06 (t : Nat) :
    Path (Y (2685666259+3439853568*t)) 19 (2722307525+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 72512989013 19 2722307525 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (2685666259+3439853568*t)=72512989013+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F07P07 (t : Nat) :
    Path (X (20119778581+25769803776*t)) 33 (2722307525+3486784401*t) 18 209016325495 "OEOEOEEEEEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 60359335745 33 2722307525 18 209016325495 "OEOEOEEEEEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (20119778581+25769803776*t)=60359335745+77309411328*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem F07P08 (t : Nat) :
    Path (Y (20119778581+25769803776*t)) 33 (907435835+1162261467*t) 15 12377180071 "OOEOEEEEOOEOEOOEOOOEEEOEEEEOEEEOO" := by
  have base : Path 543234021707 33 907435835 15 12377180071 "OOEOEEEEOOEOEOOEOOOEEEOEEEEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (20119778581+25769803776*t)=543234021707+695784701952*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F07P09 (t : Nat) :
    Path (X (12732047383+16307453952*t)) 26 (907435835+1162261467*t) 13 97132667 "OOOEOEOOEOOOEEEOEEEEOEEEOO" := by
  have base : Path 38196142151 26 907435835 13 97132667 "OOOEOEOOEOOOEEEOEEEEOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (12732047383+16307453952*t)=38196142151+48922361856*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F07P10 (t : Nat) :
    Path (Y (12732047383+16307453952*t)) 26 (24500767508+31381059609*t) 14 129988103 "OEOEOEOOOOEEEOEOEEOOEOOEEO" := by
  have base : Path 343765279361 26 24500767508 14 129988103 "OEOEOEOOOOEEEOEOEEOOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12732047383+16307453952*t)=343765279361+440301256704*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F07P11 (t : Nat) :
    Path (X (241437342979+309237645312*t)) 35 (24500767508+31381059609*t) 19 69686753431 "OOEOEEOEOOEOEOEOOOOEEEOEOEEOOEOOEEO" := by
  have base : Path 724312028939 35 24500767508 19 69686753431 "OOEOEEOEOOEOEOEOOOOEEEOEOEEOOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (241437342979+309237645312*t)=724312028939+927712935936*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem F07P12 (t : Nat) :
    Path (Y (241437342979+309237645312*t)) 35 (1244768+1594323*t) 8 1812026491 "OEEEOOEEEEEEEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 6518808260453 35 1244768 8 1812026491 "OEEEOOEEEEEEEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (241437342979+309237645312*t)=6518808260453+8349416423424*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F07P13 (t : Nat) :
    Path (Y (1165653+1492992*t)) 11 (1244768+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 31472651 11 1244768 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1165653+1492992*t)=31472651+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F07Transfer (t : Nat)
    (ih : IH (2331307+2985984*t)) :
    Transfer (1165653+1492992*t) := by
  intro hx
  have h0 := (meeting (F07P00 t) (F07P01 t)).mp hx
  have h1 := (meeting (F07P02 t) (F07P03 t)).mp ((payRow (r:=⟨2331307,2985984,33156373,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F07P04 t) (F07P05 t)).mp ((payRow (r:=⟨2331307,2985984,1591505931,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F07P06 t) (F07P07 t)).mp ((payRow (r:=⟨2331307,2985984,2685666259,3439853568,1048576⟩) t ih (by decide)) h2)
  have h4 := (meeting (F07P08 t) (F07P09 t)).mp ((payRow (r:=⟨2331307,2985984,20119778581,25769803776,1048576⟩) t ih (by decide)) h3)
  have h5 := (meeting (F07P10 t) (F07P11 t)).mp ((payRow (r:=⟨2331307,2985984,12732047383,16307453952,1048576⟩) t ih (by decide)) h4)
  exact (meeting (F07P12 t) (F07P13 t)).mp ((payRow (r:=⟨2331307,2985984,241437342979,309237645312,1048576⟩) t ih (by decide)) h5)

theorem F08P00 (t : Nat) :
    Path (X (1331541+1492992*t)) 11 (473972+531441*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 3994625 11 473972 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1331541+1492992*t)=3994625+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F08P01 (t : Nat) :
    Path (X (37874965+42467328*t)) 19 (473972+531441*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 113624897 19 473972 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (37874965+42467328*t)=113624897+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F08P02 (t : Nat) :
    Path (Y (37874965+42467328*t)) 19 (1421915+1594323*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 1022624075 19 1421915 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (37874965+42467328*t)=1022624075+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F08P03 (t : Nat) :
    Path (X (1817998347+2038431744*t)) 23 (1421915+1594323*t) 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
  have base : Path 5453995043 23 1421915 7 385279 "OOEEEEOEEEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1817998347+2038431744*t)=5453995043+6115295232*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F08P04 (t : Nat) :
    Path (Y (1817998347+2038431744*t)) 23 (27987552049+31381059609*t) 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
  have base : Path 49085955389 23 27987552049 14 57687851 "OEEOOOEEOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (1817998347+2038431744*t)=49085955389+55037657088*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F08P05 (t : Nat) :
    Path (X (3067872211+3439853568*t)) 19 (27987552049+31381059609*t) 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
  have base : Path 9203616635 19 27987552049 13 4303007 "OOEOOEOEOOOEOOOEOOE" := by
    unfold Path
    decide +kernel
  rw [show X (3067872211+3439853568*t)=9203616635+10319560704*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F08P06 (t : Nat) :
    Path (Y (3067872211+3439853568*t)) 19 (3109728014+3486784401*t) 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
  have base : Path 82832549717 19 3109728014 9 4924321 "OEEEEEEEEOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (3067872211+3439853568*t)=82832549717+92876046336*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem F08P07 (t : Nat) :
    Path (X (807999261+905969664*t)) 25 (3109728014+3486784401*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 2423997785 25 3109728014 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (807999261+905969664*t)=2423997785+2717908992*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F08P08 (t : Nat) :
    Path (Y (807999261+905969664*t)) 25 (1421915+1594323*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 21815980067 25 1421915 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (807999261+905969664*t)=21815980067+24461180928*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F08P09 (t : Nat) :
    Path (Y (1331541+1492992*t)) 11 (1421915+1594323*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 35951627 11 1421915 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1331541+1492992*t)=35951627+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F08Transfer (t : Nat)
    (ih : IH (2663083+2985984*t)) :
    Transfer (1331541+1492992*t) := by
  intro hx
  have h0 := (meeting (F08P00 t) (F08P01 t)).mp hx
  have h1 := (meeting (F08P02 t) (F08P03 t)).mp ((payRow (r:=⟨2663083,2985984,37874965,42467328,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F08P04 t) (F08P05 t)).mp ((payRow (r:=⟨2663083,2985984,1817998347,2038431744,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F08P06 t) (F08P07 t)).mp ((payRow (r:=⟨2663083,2985984,3067872211,3439853568,1048576⟩) t ih (by decide)) h2)
  exact (meeting (F08P08 t) (F08P09 t)).mp ((payRow (r:=⟨2663083,2985984,807999261,905969664,1048576⟩) t ih (by decide)) h3)

theorem F09P00 (t : Nat) :
    Path (X (59733+165888*t)) 11 (21263+59049*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 179201 11 21263 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (59733+165888*t)=179201+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F09P01 (t : Nat) :
    Path (X (1699093+4718592*t)) 19 (21263+59049*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 5097281 19 21263 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1699093+4718592*t)=5097281+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem F09P02 (t : Nat) :
    Path (Y (1699093+4718592*t)) 19 (63788+177147*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 45875531 19 63788 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1699093+4718592*t)=45875531+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F09P03 (t : Nat) :
    Path (X (15291843+42467328*t)) 19 (63788+177147*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 45875531 19 63788 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (15291843+42467328*t)=45875531+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F09P04 (t : Nat) :
    Path (Y (15291843+42467328*t)) 19 (418512818+1162261467*t) 12 4629163 "OEEEOOOOEOEOOOEOOEO" := by
  have base : Path 412879781 19 418512818 12 4629163 "OEEEOOOOEOEOOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (15291843+42467328*t)=412879781+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F09P05 (t : Nat) :
    Path (X (1101012757+3057647616*t)) 22 (418512818+1162261467*t) 12 23747279 "OEOEOEEEEOOEOEOOOEOOEO" := by
  have base : Path 3303038273 22 418512818 12 23747279 "OEOEOEEEEOOEOEOOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1101012757+3057647616*t)=3303038273+9172942848*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F09P06 (t : Nat) :
    Path (Y (1101012757+3057647616*t)) 22 (418512815+1162261467*t) 10 11046269 "OOEOEEEEOEEEOEOOEEOEOO" := by
  have base : Path 29727344459 22 418512815 10 11046269 "OOEOEEEEOEEEOEOOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1101012757+3057647616*t)=29727344459+82556485632*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem F09P07 (t : Nat) :
    Path (X (206439891+573308928*t)) 18 (418512815+1162261467*t) 11 908135 "OOEOOEOEOEOOEEOEOO" := by
  have base : Path 619319675 18 418512815 11 908135 "OOEOOEOEOEOOEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (206439891+573308928*t)=619319675+1719926784*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem F09P08 (t : Nat) :
    Path (Y (206439891+573308928*t)) 18 (15500477+43046721*t) 6 653555 "OEEEEEEEEEEOOEOOEO" := by
  have base : Path 5573877077 18 15500477 6 653555 "OEEEEEEEEEEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (206439891+573308928*t)=5573877077+15479341056*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem F09P09 (t : Nat) :
    Path (X (20389123+56623104*t)) 21 (15500477+43046721*t) 12 7529893 "OOEOEEOEOOEOEEOOEOOEO" := by
  have base : Path 61167371 21 15500477 12 7529893 "OOEOEEOEOOEOEEOOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (20389123+56623104*t)=61167371+169869312*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F09P10 (t : Nat) :
    Path (Y (20389123+56623104*t)) 21 (63788+177147*t) 5 90913 "OEEEOOEEEEEEEOEEOEEEE" := by
  have base : Path 550506341 21 63788 5 90913 "OEEEOOEEEEEEEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (20389123+56623104*t)=550506341+1528823808*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem F09P11 (t : Nat) :
    Path (Y (59733+165888*t)) 11 (63788+177147*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 1612811 11 63788 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (59733+165888*t)=1612811+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F09Transfer (t : Nat)
    (ih : IH (119467+331776*t)) :
    Transfer (59733+165888*t) := by
  intro hx
  have h0 := (meeting (F09P00 t) (F09P01 t)).mp hx
  have h1 := (meeting (F09P02 t) (F09P03 t)).mp ((payRow (r:=⟨119467,331776,1699093,4718592,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F09P04 t) (F09P05 t)).mp ((payRow (r:=⟨119467,331776,15291843,42467328,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (F09P06 t) (F09P07 t)).mp ((payRow (r:=⟨119467,331776,1101012757,3057647616,1048576⟩) t ih (by decide)) h2)
  have h4 := (meeting (F09P08 t) (F09P09 t)).mp ((payRow (r:=⟨119467,331776,206439891,573308928,1048576⟩) t ih (by decide)) h3)
  exact (meeting (F09P10 t) (F09P11 t)).mp ((payRow (r:=⟨119467,331776,20389123,56623104,1048576⟩) t ih (by decide)) h4)

theorem F10P00 (t : Nat) :
    Path (X (115029+165888*t)) 11 (40946+59049*t) 5 781 "OEOEOEOEOEE" := by
  have base : Path 345089 11 40946 5 781 "OEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (115029+165888*t)=345089+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F10P01 (t : Nat) :
    Path (X (3271957+4718592*t)) 19 (40946+59049*t) 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
  have base : Path 9815873 19 40946 7 182197 "OEOEOEEEEEOEOEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (3271957+4718592*t)=9815873+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem F10P02 (t : Nat) :
    Path (Y (3271957+4718592*t)) 19 (122837+177147*t) 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
  have base : Path 88342859 19 122837 6 20845 "OOEOEEEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3271957+4718592*t)=88342859+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem F10P03 (t : Nat) :
    Path (X (8725219+12582912*t)) 22 (122837+177147*t) 9 224351 "OOEOEOEOEEOOOEEEEOEEEE" := by
  have base : Path 26175659 22 122837 9 224351 "OOEOEOEOEEOOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (8725219+12582912*t)=26175659+37748736*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem F10P04 (t : Nat) :
    Path (Y (8725219+12582912*t)) 22 (268644428+387420489*t) 14 99408035 "OEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 235580933 22 268644428 14 99408035 "OEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (8725219+12582912*t)=235580933+339738624*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F10P05 (t : Nat) :
    Path (X (69801757+100663296*t)) 25 (268644428+387420489*t) 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
  have base : Path 209405273 25 268644428 16 828745063 "OEOOEEEOEOEOOEOOOEOOOOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (69801757+100663296*t)=209405273+301989888*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem F10P06 (t : Nat) :
    Path (Y (69801757+100663296*t)) 25 (122837+177147*t) 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
  have base : Path 1884647459 25 122837 7 1770751 "OOEEEEOEEEOEEEEOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (69801757+100663296*t)=1884647459+2717908992*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem F10P07 (t : Nat) :
    Path (Y (115029+165888*t)) 11 (122837+177147*t) 4 133 "OOEOEEOEEEE" := by
  have base : Path 3105803 11 122837 4 133 "OOEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (115029+165888*t)=3105803+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem F10Transfer (t : Nat)
    (ih : IH (230059+331776*t)) :
    Transfer (115029+165888*t) := by
  intro hx
  have h0 := (meeting (F10P00 t) (F10P01 t)).mp hx
  have h1 := (meeting (F10P02 t) (F10P03 t)).mp ((payRow (r:=⟨230059,331776,3271957,4718592,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (F10P04 t) (F10P05 t)).mp ((payRow (r:=⟨230059,331776,8725219,12582912,1048576⟩) t ih (by decide)) h1)
  exact (meeting (F10P06 t) (F10P07 t)).mp ((payRow (r:=⟨230059,331776,69801757,100663296,1048576⟩) t ih (by decide)) h2)

end P53Three
