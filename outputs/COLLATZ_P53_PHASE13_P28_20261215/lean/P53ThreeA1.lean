import P53ThreeRows

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem B00P00 (t : Nat) :
    Path (X (40945+93312*t)) 7 (2879+6561*t) 1 1 "OEEEEEE" := by
  have base : Path 122837 7 2879 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (40945+93312*t)=122837+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B00P01 (t : Nat) :
    Path (X (40945+93312*t)) 7 (2879+6561*t) 1 1 "OEEEEEE" := by
  have base : Path 122837 7 2879 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (40945+93312*t)=122837+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B00P02 (t : Nat) :
    Path (Y (40945+93312*t)) 7 (18889118+43046721*t) 7 2059 "OOOOOOO" := by
  have base : Path 1105535 7 18889118 7 2059 "OOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (40945+93312*t)=1105535+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B00P03 (t : Nat) :
    Path (Y (40945+93312*t)) 7 (18889118+43046721*t) 7 2059 "OOOOOOO" := by
  have base : Path 1105535 7 18889118 7 2059 "OOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (40945+93312*t)=1105535+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B00Transfer (t : Nat)
    (ih : IH (230059+524288*t)) :
    Transfer (40945+93312*t) := by
  intro hx
  have h0 := (meeting (B00P00 t) (B00P01 t)).mp hx
  exact (meeting (B00P02 t) (B00P03 t)).mp ((payRow (r:=⟨230059,524288,40945,93312,1048576⟩) t ih (by decide)) h0)

theorem B01P00 (t : Nat) :
    Path (X (48235+93312*t)) 7 (91574+177147*t) 4 205 "OOEEEOO" := by
  have base : Path 144707 7 91574 4 205 "OOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (48235+93312*t)=144707+279936*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B01P01 (t : Nat) :
    Path (X (2439175+4718592*t)) 19 (91574+177147*t) 8 854665 "OOOEEEEOEEEEOOEEEOO" := by
  have base : Path 7317527 19 91574 8 854665 "OOOEEEEOEEEEOOEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2439175+4718592*t)=7317527+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem B01P02 (t : Nat) :
    Path (Y (2439175+4718592*t)) 19 (22252090+43046721*t) 11 1808405 "OEOEEOOEOOEOEOEOOOE" := by
  have base : Path 65857745 19 22252090 11 1808405 "OEOEEOOEOOEOEOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2439175+4718592*t)=65857745+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem B01P03 (t : Nat) :
    Path (X (6174163+11943936*t)) 14 (22252090+43046721*t) 9 52207 "OOEOOEOEOEOOOE" := by
  have base : Path 18522491 14 22252090 9 52207 "OOEOOEOEOEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (6174163+11943936*t)=18522491+35831808*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B01P04 (t : Nat) :
    Path (Y (6174163+11943936*t)) 14 (274718+531441*t) 3 14345 "OEEEEEEEEEEOEO" := by
  have base : Path 166702421 14 274718 3 14345 "OEEEEEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (6174163+11943936*t)=166702421+322486272*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B01P05 (t : Nat) :
    Path (Y (48235+93312*t)) 7 (274718+531441*t) 3 49 "OEEOOEE" := by
  have base : Path 1302365 7 274718 3 49 "OEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (48235+93312*t)=1302365+2519424*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B01Transfer (t : Nat)
    (ih : IH (271019+524288*t)) :
    Transfer (48235+93312*t) := by
  intro hx
  have h0 := (meeting (B01P00 t) (B01P01 t)).mp hx
  have h1 := (meeting (B01P02 t) (B01P03 t)).mp ((payRow (r:=⟨271019,524288,2439175,4718592,1048576⟩) t ih (by decide)) h0)
  exact (meeting (B01P04 t) (B01P05 t)).mp ((payRow (r:=⟨271019,524288,6174163,11943936,1048576⟩) t ih (by decide)) h1)

theorem B02P00 (t : Nat) :
    Path (X (279211+524288*t)) 19 (31448+59049*t) 9 639319 "OOEEEOEOEOEEEOOOOEE" := by
  have base : Path 837635 19 31448 9 639319 "OOEEEOEOEOEEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (279211+524288*t)=837635+1572864*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem B02P01 (t : Nat) :
    Path (X (837637+1572864*t)) 19 (31448+59049*t) 8 586831 "OEOEEOEEEOEEEOOOOEE" := by
  have base : Path 2512913 19 31448 8 586831 "OEOEEOEEEOEEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (837637+1572864*t)=2512913+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem B02P02 (t : Nat) :
    Path (Y (837637+1572864*t)) 19 (283022+531441*t) 8 25477 "OOEOOOOEOEEEEEOEEEE" := by
  have base : Path 22616219 19 283022 8 25477 "OOEOOOOEOEEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (837637+1572864*t)=22616219+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem B02P03 (t : Nat) :
    Path (Y (279211+524288*t)) 19 (283022+531441*t) 9 471625 "OEEOOEOEEOEOOOEEEEO" := by
  have base : Path 7538717 19 283022 9 471625 "OEEOOEOEEOEOOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (279211+524288*t)=7538717+14155776*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem B02Transfer (t : Nat)
    (ih : IH (279211+524288*t)) :
    Transfer (279211+524288*t) := by
  intro hx
  have h0 := (meeting (B02P00 t) (B02P01 t)).mp hx
  exact (meeting (B02P02 t) (B02P03 t)).mp ((payRow (r:=⟨279211,524288,837637,1572864,1048576⟩) t ih (by decide)) h0)

theorem B03P00 (t : Nat) :
    Path (X (1579+186624*t)) 8 (500+59049*t) 3 47 "OOEEEOEE" := by
  have base : Path 4739 8 500 3 47 "OOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1579+186624*t)=4739+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B03P01 (t : Nat) :
    Path (X (1579+186624*t)) 8 (500+59049*t) 3 47 "OOEEEOEE" := by
  have base : Path 4739 8 500 3 47 "OOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1579+186624*t)=4739+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B03P02 (t : Nat) :
    Path (Y (1579+186624*t)) 8 (40490+4782969*t) 5 761 "OEEOOEOO" := by
  have base : Path 42653 8 40490 5 761 "OEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1579+186624*t)=42653+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B03P03 (t : Nat) :
    Path (Y (1579+186624*t)) 8 (40490+4782969*t) 5 761 "OEEOOEOO" := by
  have base : Path 42653 8 40490 5 761 "OEEOOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1579+186624*t)=42653+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B03Transfer (t : Nat)
    (ih : IH (8875+1048576*t)) :
    Transfer (1579+186624*t) := by
  intro hx
  have h0 := (meeting (B03P00 t) (B03P01 t)).mp hx
  exact (meeting (B03P02 t) (B03P03 t)).mp ((payRow (r:=⟨8875,1048576,1579,186624,1048576⟩) t ih (by decide)) h0)

theorem B04P00 (t : Nat) :
    Path (X (3037+186624*t)) 8 (2884+177147*t) 4 151 "OEOOEEOE" := by
  have base : Path 9113 8 2884 4 151 "OEOOEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (3037+186624*t)=9113+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B04P01 (t : Nat) :
    Path (X (3417+209952*t)) 5 (2884+177147*t) 2 11 "OEEOE" := by
  have base : Path 10253 5 2884 2 11 "OEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (3417+209952*t)=10253+629856*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B04P02 (t : Nat) :
    Path (Y (3417+209952*t)) 5 (77861+4782969*t) 3 19 "OOOEE" := by
  have base : Path 92279 5 77861 3 19 "OOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3417+209952*t)=92279+5668704*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem B04P03 (t : Nat) :
    Path (X (12151+746496*t)) 10 (77861+4782969*t) 7 2579 "OOOEOOOOEE" := by
  have base : Path 36455 10 77861 7 2579 "OOOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (12151+746496*t)=36455+2239488*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B04P04 (t : Nat) :
    Path (Y (12151+746496*t)) 10 (233579+14348907*t) 6 2183 "OEOEOOEOEO" := by
  have base : Path 328097 10 233579 6 2183 "OEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (12151+746496*t)=328097+20155392*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B04P05 (t : Nat) :
    Path (X (194427+11943936*t)) 14 (233579+14348907*t) 8 38573 "OOEEOEOEOOEOEO" := by
  have base : Path 583283 14 233579 8 38573 "OOEEOEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (194427+11943936*t)=583283+35831808*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B04P06 (t : Nat) :
    Path (Y (194427+11943936*t)) 14 (8651+531441*t) 3 161 "OEEOEEEOEEEEEE" := by
  have base : Path 5249549 14 8651 3 161 "OEEOEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (194427+11943936*t)=5249549+322486272*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B04P07 (t : Nat) :
    Path (Y (3037+186624*t)) 8 (8651+531441*t) 3 143 "OOEEEEEO" := by
  have base : Path 82019 8 8651 3 143 "OOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (3037+186624*t)=82019+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B04Transfer (t : Nat)
    (ih : IH (17067+1048576*t)) :
    Transfer (3037+186624*t) := by
  intro hx
  have h0 := (meeting (B04P00 t) (B04P01 t)).mp hx
  have h1 := (meeting (B04P02 t) (B04P03 t)).mp ((payRow (r:=⟨17067,1048576,3417,209952,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (B04P04 t) (B04P05 t)).mp ((payRow (r:=⟨17067,1048576,12151,746496,1048576⟩) t ih (by decide)) h1)
  exact (meeting (B04P06 t) (B04P07 t)).mp ((payRow (r:=⟨17067,1048576,194427,11943936,1048576⟩) t ih (by decide)) h2)

theorem B05P00 (t : Nat) :
    Path (X (87601+186624*t)) 8 (27719+59049*t) 3 329 "OEEEEEOO" := by
  have base : Path 262805 8 27719 3 329 "OEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (87601+186624*t)=262805+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B05P01 (t : Nat) :
    Path (X (1245891+2654208*t)) 15 (27719+59049*t) 5 41167 "OOEOEEEEEEEEEOO" := by
  have base : Path 3737675 15 27719 5 41167 "OOEOEEEEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (1245891+2654208*t)=3737675+7962624*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem B05P02 (t : Nat) :
    Path (Y (1245891+2654208*t)) 15 (60618719+129140163*t) 10 326419 "OEEEOOOOOOOOOEE" := by
  have base : Path 33639077 15 60618719 10 326419 "OEEEOOOOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1245891+2654208*t)=33639077+71663616*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B05P03 (t : Nat) :
    Path (X (7475349+15925248*t)) 16 (60618719+129140163*t) 11 1066181 "OEOEOEEOOOOOOOEO" := by
  have base : Path 22426049 16 60618719 11 1066181 "OEOEOEEOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (7475349+15925248*t)=22426049+47775744*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem B05P04 (t : Nat) :
    Path (Y (7475349+15925248*t)) 16 (6735413+14348907*t) 7 99527 "OOEOEEEOEEEEOOEO" := by
  have base : Path 201834443 16 6735413 7 99527 "OOEOEEEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7475349+15925248*t)=201834443+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem B05P05 (t : Nat) :
    Path (Y (87601+186624*t)) 8 (6735413+14348907*t) 6 665 "OOOOOOEE" := by
  have base : Path 2365247 8 6735413 6 665 "OOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (87601+186624*t)=2365247+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B05Transfer (t : Nat)
    (ih : IH (492203+1048576*t)) :
    Transfer (87601+186624*t) := by
  intro hx
  have h0 := (meeting (B05P00 t) (B05P01 t)).mp hx
  have h1 := (meeting (B05P02 t) (B05P03 t)).mp ((payRow (r:=⟨492203,1048576,1245891,2654208,1048576⟩) t ih (by decide)) h0)
  exact (meeting (B05P04 t) (B05P05 t)).mp ((payRow (r:=⟨492203,1048576,7475349,15925248,1048576⟩) t ih (by decide)) h1)

theorem B06P00 (t : Nat) :
    Path (X (541355+1048576*t)) 20 (91459+177147*t) 10 2180101 "OOEEEOEOEOEEEOOOOEOE" := by
  have base : Path 1624067 20 91459 10 2180101 "OOEEEOEOEOEEEOOOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (541355+1048576*t)=1624067+3145728*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem B06P01 (t : Nat) :
    Path (X (2436135+4718592*t)) 19 (91459+177147*t) 8 397865 "OOOEEOEEEOEEEEOOEOE" := by
  have base : Path 7308407 19 91459 8 397865 "OOOEEOEEEOEEEEOOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (2436135+4718592*t)=7308407+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem B06P02 (t : Nat) :
    Path (Y (2436135+4718592*t)) 19 (2469373+4782969*t) 9 217229 "OEOEEEOOOEOOEOEOEEE" := by
  have base : Path 65775665 19 2469373 9 217229 "OEOEEEOOOEOOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2436135+4718592*t)=65775665+127401984*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem B06P03 (t : Nat) :
    Path (X (4624851+8957952*t)) 12 (2469373+4782969*t) 6 1213 "OOEOOEOEOEEE" := by
  have base : Path 13874555 12 2469373 6 1213 "OOEOOEOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (4624851+8957952*t)=13874555+26873856*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem B06P04 (t : Nat) :
    Path (Y (4624851+8957952*t)) 12 (274375+531441*t) 2 1027 "OEEEEEEEEEOE" := by
  have base : Path 124870997 12 274375 2 1027 "OEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (4624851+8957952*t)=124870997+241864704*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem B06P05 (t : Nat) :
    Path (X (128467+248832*t)) 10 (274375+531441*t) 6 1213 "OOEOOEOEOE" := by
  have base : Path 385403 10 274375 6 1213 "OOEOOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (128467+248832*t)=385403+746496*t by unfold X; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem B06P06 (t : Nat) :
    Path (Y (128467+248832*t)) 10 (10162+19683*t) 1 1 "OEEEEEEEEE" := by
  have base : Path 3468629 10 10162 1 1 "OEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (128467+248832*t)=3468629+6718464*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem B06P07 (t : Nat) :
    Path (X (25375+49152*t)) 14 (10162+19683*t) 7 4459 "OOOOOEEEEOOEEE" := by
  have base : Path 76127 14 10162 7 4459 "OOOOOEEEEOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (25375+49152*t)=76127+147456*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem B06P08 (t : Nat) :
    Path (Y (25375+49152*t)) 14 (91457+177147*t) 7 19373 "OEOOEEEOOEOEEO" := by
  have base : Path 685145 14 91457 7 19373 "OEOOEEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (25375+49152*t)=685145+1327104*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem B06P09 (t : Nat) :
    Path (Y (541355+1048576*t)) 20 (91457+177147*t) 8 69827 "OEEOOEOEEOEOOOEEEEEE" := by
  have base : Path 14616605 20 91457 8 69827 "OEEOOEOEEOEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (541355+1048576*t)=14616605+28311552*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem B06Transfer (t : Nat)
    (ih : IH (541355+1048576*t)) :
    Transfer (541355+1048576*t) := by
  intro hx
  have h0 := (meeting (B06P00 t) (B06P01 t)).mp hx
  have h1 := (meeting (B06P02 t) (B06P03 t)).mp ((payRow (r:=⟨541355,1048576,2436135,4718592,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (B06P04 t) (B06P05 t)).mp ((payRow (r:=⟨541355,1048576,4624851,8957952,1048576⟩) t ih (by decide)) h1)
  have h3 := (meeting (B06P06 t) (B06P07 t)).mp ((payRow (r:=⟨541355,1048576,128467,248832,1048576⟩) t ih (by decide)) h2)
  exact (meeting (B06P08 t) (B06P09 t)).mp ((payRow (r:=⟨541355,1048576,25375,49152,1048576⟩) t ih (by decide)) h3)

theorem B07P00 (t : Nat) :
    Path (X (176539+186624*t)) 8 (502726+531441*t) 5 439 "OOEEOOOE" := by
  have base : Path 529619 8 502726 5 439 "OOEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (176539+186624*t)=529619+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B07P01 (t : Nat) :
    Path (X (176539+186624*t)) 8 (502726+531441*t) 5 439 "OOEEOOOE" := by
  have base : Path 529619 8 502726 5 439 "OOEEOOOE" := by
    unfold Path
    decide +kernel
  rw [show X (176539+186624*t)=529619+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B07P02 (t : Nat) :
    Path (Y (176539+186624*t)) 8 (4524524+4782969*t) 5 905 "OEEOEOOO" := by
  have base : Path 4766573 8 4524524 5 905 "OEEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (176539+186624*t)=4766573+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B07P03 (t : Nat) :
    Path (Y (176539+186624*t)) 8 (4524524+4782969*t) 5 905 "OEEOEOOO" := by
  have base : Path 4766573 8 4524524 5 905 "OEEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (176539+186624*t)=4766573+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B07Transfer (t : Nat)
    (ih : IH (991915+1048576*t)) :
    Transfer (176539+186624*t) := by
  intro hx
  have h0 := (meeting (B07P00 t) (B07P01 t)).mp hx
  exact (meeting (B07P02 t) (B07P03 t)).mp ((payRow (r:=⟨991915,1048576,176539,186624,1048576⟩) t ih (by decide)) h0)

theorem B08P00 (t : Nat) :
    Path (X (180913+186624*t)) 8 (19081+19683*t) 2 67 "OEEEEEOE" := by
  have base : Path 542741 8 19081 2 67 "OEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (180913+186624*t)=542741+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B08P01 (t : Nat) :
    Path (X (180913+186624*t)) 8 (19081+19683*t) 2 67 "OEEEEEOE" := by
  have base : Path 542741 8 19081 2 67 "OEEEEEOE" := by
    unfold Path
    decide +kernel
  rw [show X (180913+186624*t)=542741+559872*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B08P02 (t : Nat) :
    Path (Y (180913+186624*t)) 8 (41729600+43046721*t) 7 2123 "OOOOOOEO" := by
  have base : Path 4884671 8 41729600 7 2123 "OOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (180913+186624*t)=4884671+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B08P03 (t : Nat) :
    Path (Y (180913+186624*t)) 8 (41729600+43046721*t) 7 2123 "OOOOOOEO" := by
  have base : Path 4884671 8 41729600 7 2123 "OOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (180913+186624*t)=4884671+5038848*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B08Transfer (t : Nat)
    (ih : IH (1016491+1048576*t)) :
    Transfer (180913+186624*t) := by
  intro hx
  have h0 := (meeting (B08P00 t) (B08P01 t)).mp hx
  exact (meeting (B08P02 t) (B08P03 t)).mp ((payRow (r:=⟨1016491,1048576,180913,186624,1048576⟩) t ih (by decide)) h0)

theorem B09P00 (t : Nat) :
    Path (X (83227+373248*t)) 9 (1066526+4782969*t) 7 4591 "OOEEOOOOO" := by
  have base : Path 249683 9 1066526 7 4591 "OOEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (83227+373248*t)=249683+1119744*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B09P01 (t : Nat) :
    Path (X (83227+373248*t)) 9 (1066526+4782969*t) 7 4591 "OOEEOOOOO" := by
  have base : Path 249683 9 1066526 7 4591 "OOEEOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (83227+373248*t)=249683+1119744*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B09P02 (t : Nat) :
    Path (Y (83227+373248*t)) 9 (1066520+4782969*t) 5 1033 "OEEOEOOEO" := by
  have base : Path 2247149 9 1066520 5 1033 "OEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (83227+373248*t)=2247149+10077696*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B09P03 (t : Nat) :
    Path (Y (83227+373248*t)) 9 (1066520+4782969*t) 5 1033 "OEEOEOOEO" := by
  have base : Path 2247149 9 1066520 5 1033 "OEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (83227+373248*t)=2247149+10077696*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B09Transfer (t : Nat)
    (ih : IH (467627+2097152*t)) :
    Transfer (83227+373248*t) := by
  intro hx
  have h0 := (meeting (B09P00 t) (B09P01 t)).mp hx
  exact (meeting (B09P02 t) (B09P03 t)).mp ((payRow (r:=⟨467627,2097152,83227,373248,1048576⟩) t ih (by decide)) h0)

theorem B10P00 (t : Nat) :
    Path (X (281515+373248*t)) 9 (400832+531441*t) 5 1063 "OOEEEOEOO" := by
  have base : Path 844547 9 400832 5 1063 "OOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (281515+373248*t)=844547+1119744*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B10P01 (t : Nat) :
    Path (X (281515+373248*t)) 9 (400832+531441*t) 5 1063 "OOEEEOEOO" := by
  have base : Path 844547 9 400832 5 1063 "OOEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (281515+373248*t)=844547+1119744*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B10P02 (t : Nat) :
    Path (Y (281515+373248*t)) 9 (3607472+4782969*t) 5 889 "OEEOOEOEO" := by
  have base : Path 7600925 9 3607472 5 889 "OEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (281515+373248*t)=7600925+10077696*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B10P03 (t : Nat) :
    Path (Y (281515+373248*t)) 9 (3607472+4782969*t) 5 889 "OEEOOEOEO" := by
  have base : Path 7600925 9 3607472 5 889 "OEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (281515+373248*t)=7600925+10077696*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B10Transfer (t : Nat)
    (ih : IH (1581739+2097152*t)) :
    Transfer (281515+373248*t) := by
  intro hx
  have h0 := (meeting (B10P00 t) (B10P01 t)).mp hx
  exact (meeting (B10P02 t) (B10P03 t)).mp ((payRow (r:=⟨1581739,2097152,281515,373248,1048576⟩) t ih (by decide)) h0)

theorem B11P00 (t : Nat) :
    Path (X (533163+4194304*t)) 22 (22520+177147*t) 10 7382021 "OOEEEOEOEOEEEEOOEOEOEO" := by
  have base : Path 1599491 22 22520 10 7382021 "OOEEEOEOEOEEEEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (533163+4194304*t)=1599491+12582912*t by unfold X; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem B11P01 (t : Nat) :
    Path (X (337393+2654208*t)) 15 (22520+177147*t) 6 55411 "OEEEEEEOOEOEOEO" := by
  have base : Path 1012181 15 22520 6 55411 "OEEEEEEOOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (337393+2654208*t)=1012181+7962624*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem B11P02 (t : Nat) :
    Path (Y (337393+2654208*t)) 15 (5471951+43046721*t) 9 23395 "OOOOOOOEOEEEOEE" := by
  have base : Path 9109631 15 5471951 9 23395 "OOOOOOOEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (337393+2654208*t)=9109631+71663616*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B11P03 (t : Nat) :
    Path (X (5398299+42467328*t)) 19 (5471951+43046721*t) 11 472735 "OOEEOOOOOOOEOEEEOEE" := by
  have base : Path 16194899 19 5471951 11 472735 "OOEEOOOOOOOEOEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (5398299+42467328*t)=16194899+127401984*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem B11P04 (t : Nat) :
    Path (Y (5398299+42467328*t)) 19 (1823984+14348907*t) 8 319219 "OEEOEOOEOOEEEOEEEEO" := by
  have base : Path 145754093 19 1823984 8 319219 "OEEOEOOEOOEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5398299+42467328*t)=145754093+1146617856*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B11P05 (t : Nat) :
    Path (X (4554811+35831808*t)) 14 (1823984+14348907*t) 7 34511 "OOEEOEEEOOEEOO" := by
  have base : Path 13664435 14 1823984 7 34511 "OOEEOEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (4554811+35831808*t)=13664435+107495424*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem B11P06 (t : Nat) :
    Path (Y (4554811+35831808*t)) 14 (607994+4782969*t) 4 419 "OEEOEEOOEEEEEE" := by
  have base : Path 122979917 14 607994 4 419 "OEEOEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4554811+35831808*t)=122979917+967458816*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem B11P07 (t : Nat) :
    Path (Y (533163+4194304*t)) 22 (607994+4782969*t) 11 6022289 "OEEOOEOEEOEOOEEOOEOEEO" := by
  have base : Path 14395421 22 607994 11 6022289 "OEEOOEOEEOEOOEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (533163+4194304*t)=14395421+113246208*t by unfold Y; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem B11Transfer (t : Nat)
    (ih : IH (533163+4194304*t)) :
    Transfer (533163+4194304*t) := by
  intro hx
  have h0 := (meeting (B11P00 t) (B11P01 t)).mp hx
  have h1 := (meeting (B11P02 t) (B11P03 t)).mp ((payRow (r:=⟨533163,4194304,337393,2654208,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (B11P04 t) (B11P05 t)).mp ((payRow (r:=⟨533163,4194304,5398299,42467328,1048576⟩) t ih (by decide)) h1)
  exact (meeting (B11P06 t) (B11P07 t)).mp ((payRow (r:=⟨533163,4194304,4554811,35831808,1048576⟩) t ih (by decide)) h2)

theorem B12P00 (t : Nat) :
    Path (X (468139+746496*t)) 10 (111092+177147*t) 4 269 "OOEEEOEOEE" := by
  have base : Path 1404419 10 111092 4 269 "OOEEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (468139+746496*t)=1404419+2239488*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B12P01 (t : Nat) :
    Path (X (468139+746496*t)) 10 (111092+177147*t) 4 269 "OOEEEOEOEE" := by
  have base : Path 1404419 10 111092 4 269 "OOEEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (468139+746496*t)=1404419+2239488*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B12P02 (t : Nat) :
    Path (Y (468139+746496*t)) 10 (999826+1594323*t) 4 211 "OEEOOEOEEE" := by
  have base : Path 12639773 10 999826 4 211 "OEEOOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (468139+746496*t)=12639773+20155392*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B12P03 (t : Nat) :
    Path (Y (468139+746496*t)) 10 (999826+1594323*t) 4 211 "OEEOOEOEEE" := by
  have base : Path 12639773 10 999826 4 211 "OEEOOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (468139+746496*t)=12639773+20155392*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B12Transfer (t : Nat)
    (ih : IH (2630315+4194304*t)) :
    Transfer (468139+746496*t) := by
  intro hx
  have h0 := (meeting (B12P00 t) (B12P01 t)).mp hx
  exact (meeting (B12P02 t) (B12P03 t)).mp ((payRow (r:=⟨2630315,4194304,468139,746496,1048576⟩) t ih (by decide)) h0)

theorem B13P00 (t : Nat) :
    Path (X (643099+746496*t)) 10 (4120490+4782969*t) 7 4847 "OOEEOOOOEO" := by
  have base : Path 1929299 10 4120490 7 4847 "OOEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (643099+746496*t)=1929299+2239488*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B13P01 (t : Nat) :
    Path (X (643099+746496*t)) 10 (4120490+4782969*t) 7 4847 "OOEEOOOOEO" := by
  have base : Path 1929299 10 4120490 7 4847 "OOEEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (643099+746496*t)=1929299+2239488*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B13P02 (t : Nat) :
    Path (Y (643099+746496*t)) 10 (4120487+4782969*t) 5 1289 "OEEOEOOEEO" := by
  have base : Path 17363693 10 4120487 5 1289 "OEEOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (643099+746496*t)=17363693+20155392*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B13P03 (t : Nat) :
    Path (Y (643099+746496*t)) 10 (4120487+4782969*t) 5 1289 "OEEOEOOEEO" := by
  have base : Path 17363693 10 4120487 5 1289 "OEEOEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (643099+746496*t)=17363693+20155392*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B13Transfer (t : Nat)
    (ih : IH (3613355+4194304*t)) :
    Transfer (643099+746496*t) := by
  intro hx
  have h0 := (meeting (B13P00 t) (B13P01 t)).mp hx
  exact (meeting (B13P02 t) (B13P03 t)).mp ((payRow (r:=⟨3613355,4194304,643099,746496,1048576⟩) t ih (by decide)) h0)

theorem B14P00 (t : Nat) :
    Path (X (1016347+1492992*t)) 11 (1085329+1594323*t) 6 1445 "OOEEOOOOEEE" := by
  have base : Path 3049043 11 1085329 6 1445 "OOEEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1016347+1492992*t)=3049043+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B14P01 (t : Nat) :
    Path (X (1016347+1492992*t)) 11 (1085329+1594323*t) 6 1445 "OOEEOOOOEEE" := by
  have base : Path 3049043 11 1085329 6 1445 "OOEEOOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1016347+1492992*t)=3049043+4478976*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B14P02 (t : Nat) :
    Path (Y (1016347+1492992*t)) 11 (3255986+4782969*t) 5 1801 "OEEOEOOEEEO" := by
  have base : Path 27441389 11 3255986 5 1801 "OEEOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1016347+1492992*t)=27441389+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B14P03 (t : Nat) :
    Path (Y (1016347+1492992*t)) 11 (3255986+4782969*t) 5 1801 "OEEOEOOEEEO" := by
  have base : Path 27441389 11 3255986 5 1801 "OEEOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1016347+1492992*t)=27441389+40310784*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B14Transfer (t : Nat)
    (ih : IH (5710507+8388608*t)) :
    Transfer (1016347+1492992*t) := by
  intro hx
  have h0 := (meeting (B14P00 t) (B14P01 t)).mp hx
  exact (meeting (B14P02 t) (B14P03 t)).mp ((payRow (r:=⟨5710507,8388608,1016347,1492992,1048576⟩) t ih (by decide)) h0)

theorem B15P00 (t : Nat) :
    Path (X (269851+2985984*t)) 12 (1296755+14348907*t) 8 18125 "OOEEOOOOEEOO" := by
  have base : Path 809555 12 1296755 8 18125 "OOEEOOOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (269851+2985984*t)=809555+8957952*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B15P01 (t : Nat) :
    Path (X (51811617+573308928*t)) 18 (1296755+14348907*t) 7 519209 "OEEEOOEEEEEEOOEEOO" := by
  have base : Path 155434853 18 1296755 7 519209 "OEEEOOEEEEEEOOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (51811617+573308928*t)=155434853+1719926784*t by unfold X; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem B15P02 (t : Nat) :
    Path (Y (51811617+573308928*t)) 18 (105036995+1162261467*t) 9 73523 "OOOOEEEOOOOEEEEOEE" := by
  have base : Path 1398913679 18 105036995 9 73523 "OOOOEEEOOOOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (51811617+573308928*t)=1398913679+15479341056*t by unfold Y; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) t

theorem B15P03 (t : Nat) :
    Path (X (43716051+483729408*t)) 13 (105036995+1162261467*t) 8 18085 "OOEOOEOEOEOEO" := by
  have base : Path 131148155 13 105036995 8 18085 "OOEOOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (43716051+483729408*t)=131148155+1451188224*t by unfold X; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem B15P04 (t : Nat) :
    Path (Y (43716051+483729408*t)) 13 (432251+4782969*t) 1 1 "OEEEEEEEEEEEE" := by
  have base : Path 1180333397 13 432251 1 1 "OEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (43716051+483729408*t)=1180333397+13060694016*t by unfold Y; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) t

theorem B15P05 (t : Nat) :
    Path (Y (269851+2985984*t)) 12 (432251+4782969*t) 5 2825 "OEEOEOOEEEEO" := by
  have base : Path 7285997 12 432251 5 2825 "OEEOEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (269851+2985984*t)=7285997+80621568*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B15Transfer (t : Nat)
    (ih : IH (1516203+16777216*t)) :
    Transfer (269851+2985984*t) := by
  intro hx
  have h0 := (meeting (B15P00 t) (B15P01 t)).mp hx
  have h1 := (meeting (B15P02 t) (B15P03 t)).mp ((payRow (r:=⟨1516203,16777216,51811617,573308928,1048576⟩) t ih (by decide)) h0)
  exact (meeting (B15P04 t) (B15P05 t)).mp ((payRow (r:=⟨1516203,16777216,43716051,483729408,1048576⟩) t ih (by decide)) h1)

theorem B16P00 (t : Nat) :
    Path (X (1762843+5971968*t)) 13 (1411868+4782969*t) 7 5359 "OOEEOOOOEEOEE" := by
  have base : Path 5288531 13 1411868 7 5359 "OOEEOOOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1762843+5971968*t)=5288531+17915904*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B16P01 (t : Nat) :
    Path (Y (1762843+5971968*t)) 13 (1411868+4782969*t) 5 4873 "OEEOEOOEEEEEO" := by
  have base : Path 47596781 13 1411868 5 4873 "OEEOEOOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1762843+5971968*t)=47596781+161243136*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B16Transfer (t : Nat)
    (_ih : IH (9904811+33554432*t)) :
    Transfer (1762843+5971968*t) := by
  intro hx
  exact (meeting (B16P00 t) (B16P01 t)).mp hx

theorem B17P00 (t : Nat) :
    Path (X (4748827+5971968*t)) 13 (11410058+14348907*t) 8 20173 "OOEEOOOOEEOEO" := by
  have base : Path 14246483 13 11410058 8 20173 "OOEEOOOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (4748827+5971968*t)=14246483+17915904*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B17P01 (t : Nat) :
    Path (X (1250719+1572864*t)) 19 (11410058+14348907*t) 13 3095347 "OOOOOEEOEOOOOOEEOEO" := by
  have base : Path 3752159 19 11410058 13 3095347 "OOOOOEEOEOOOOOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1250719+1572864*t)=3752159+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem B17P02 (t : Nat) :
    Path (Y (1250719+1572864*t)) 19 (422597+531441*t) 8 1286023 "OEOOEEEEEEOEEEOOOEO" := by
  have base : Path 33769433 19 422597 8 1286023 "OEOOEEEEEEOEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1250719+1572864*t)=33769433+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem B17P03 (t : Nat) :
    Path (X (131911+165888*t)) 11 (422597+531441*t) 7 6211 "OOOEEEOOOEO" := by
  have base : Path 395735 11 422597 7 6211 "OOOEEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (131911+165888*t)=395735+497664*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem B17P04 (t : Nat) :
    Path (Y (131911+165888*t)) 11 (3803354+4782969*t) 7 12613 "OEOEEOEOOOO" := by
  have base : Path 3561617 11 3803354 7 12613 "OEOEEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (131911+165888*t)=3561617+4478976*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B17P05 (t : Nat) :
    Path (X (1055293+1327104*t)) 14 (3803354+4782969*t) 9 116213 "OEOOEOEEOEOOOO" := by
  have base : Path 3165881 14 3803354 9 116213 "OEOOEOEEOEOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (1055293+1327104*t)=3165881+3981312*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem B17P06 (t : Nat) :
    Path (Y (1055293+1327104*t)) 14 (1267784+1594323*t) 6 26357 "OOEEEOEEEOEEOO" := by
  have base : Path 28492931 14 1267784 6 26357 "OOEEEOEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1055293+1327104*t)=28492931+35831808*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem B17P07 (t : Nat) :
    Path (Y (4748827+5971968*t)) 13 (1267784+1594323*t) 4 259 "OEEOEOOEEEEEE" := by
  have base : Path 128218349 13 1267784 4 259 "OEEOEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (4748827+5971968*t)=128218349+161243136*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem B17Transfer (t : Nat)
    (ih : IH (26682027+33554432*t)) :
    Transfer (4748827+5971968*t) := by
  intro hx
  have h0 := (meeting (B17P00 t) (B17P01 t)).mp hx
  have h1 := (meeting (B17P02 t) (B17P03 t)).mp ((payRow (r:=⟨26682027,33554432,1250719,1572864,1048576⟩) t ih (by decide)) h0)
  have h2 := (meeting (B17P04 t) (B17P05 t)).mp ((payRow (r:=⟨26682027,33554432,131911,165888,1048576⟩) t ih (by decide)) h1)
  exact (meeting (B17P06 t) (B17P07 t)).mp ((payRow (r:=⟨26682027,33554432,1055293,1327104,1048576⟩) t ih (by decide)) h2)

end P53Three
