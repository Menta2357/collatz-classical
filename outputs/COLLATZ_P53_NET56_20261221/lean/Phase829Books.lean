import Phase829

namespace Phase829Books
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Physical books from r0.json, SHA-256 1ee7b6e0de43227e091ff44190699145a6155d0e8507ab6a5a86e75c55cf11f2. -/
def r0_a (u : Nat) : Nat := 829+6144*u
def r0_s1 (u : Nat) : Nat := 19921+147456*u
def r0_s2 (u : Nat) : Nat := 6799981+50331648*u
def r0_s3 (u : Nat) : Nat := 44821+331776*u
def r0_s4 (u : Nat) : Nat := 2549733+18874368*u
def r0_s5 (u : Nat) : Nat := 3227017+23887872*u
def r0_s6 (u : Nat) : Nat := 81591763+603979776*u

theorem r0_p0 (u : Nat) : Path (X (r0_a u)) 11
    (296+2187*u) 5 1381 "OEOOEOEEEEO" := by
  have book : Path 2489 11 296 5 1381 "OEOOEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r0_a u)=2489+18432*u by
    unfold X r0_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r0_p1 (u : Nat) : Path (X (r0_s1 u)) 14
    (296+2187*u) 4 8699 "OEEEEOOEEEEEEO" := by
  have book : Path 59765 14 296 4 8699 "OEEEEOOEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s1 u)=59765+442368*u by
    unfold X r0_s1; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r0_p2 (u : Nat) : Path (Y (r0_s1 u)) 14
    (215399+1594323*u) 8 20609 "OOOOOEOEEEEOEO" := by
  have book : Path 537887 14 215399 8 20609 "OOOOOEOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s1 u)=537887+3981312*u by
    unfold Y r0_s1; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p3 (u : Nat) : Path (X (r0_s2 u)) 24
    (215399+1594323*u) 11 6492269 "OEOOOEEOEEOOEOEOEEEEOOEE" := by
  have book : Path 20399945 24 215399 11 6492269 "OEOOOEEOEEOOEOEOEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (r0_s2 u)=20399945+150994944*u by
    unfold X r0_s2; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r0_p4 (u : Nat) : Path (Y (r0_s2 u)) 24
    (7978+59049*u) 6 4588645 "OOEEOOEEEEEEEEEEEOEEEEOE" := by
  have book : Path 183599507 24 7978 6 4588645 "OOEEOOEEEEEEEEEEEOEEEEOE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s2 u)=183599507+1358954496*u by
    unfold Y r0_s2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r0_p5 (u : Nat) : Path (X (r0_s3 u)) 12
    (7978+59049*u) 5 2893 "OEOEOEEEEOOE" := by
  have book : Path 134465 12 7978 5 2893 "OEOEOEEEEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r0_s3 u)=134465+995328*u by
    unfold X r0_s3; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p6 (u : Nat) : Path (Y (r0_s3 u)) 12
    (23932+177147*u) 4 325 "OOEOEEEEOEEE" := by
  have book : Path 1210187 12 23932 4 325 "OOEOEEEEOEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s3 u)=1210187+8957952*u by
    unfold Y r0_s3; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r0_p7 (u : Nat) : Path (X (r0_s4 u)) 21
    (23932+177147*u) 8 2633903 "OEOEEEOEEEEEEOOEOOEOE" := by
  have book : Path 7649201 21 23932 8 2633903 "OEOEEEOEEEEEEOOEOOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r0_s4 u)=7649201+56623104*u by
    unfold X r0_s4; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r0_p8 (u : Nat) : Path (Y (r0_s4 u)) 21
    (215378+1594323*u) 8 2720485 "OOEOOEEEEEEOOEEEEEEOO" := by
  have book : Path 68842811 21 215378 8 2720485 "OOEOOEEEEEEOOEEEEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s4 u)=68842811+509607936*u by
    unfold Y r0_s4; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p9 (u : Nat) : Path (X (r0_s5 u)) 15
    (215378+1594323*u) 6 18667 "OEEOOEOOEEEEEEO" := by
  have book : Path 9681053 15 215378 6 18667 "OEEOOEOOEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s5 u)=9681053+71663616*u by
    unfold X r0_s5; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r0_p10 (u : Nat) : Path (Y (r0_s5 u)) 15
    (5815192+43046721*u) 7 40883 "OOOEOEEEEEEOOOE" := by
  have book : Path 87129479 15 5815192 7 40883 "OOOEOEEEEEEOOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s5 u)=87129479+644972544*u by
    unfold Y r0_s5; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) u

theorem r0_p11 (u : Nat) : Path (X (r0_s6 u)) 26
    (5815192+43046721*u) 13 52788895 "OOEOOEOEOEOEEOOEOEOEEEEOOE" := by
  have book : Path 244775291 26 5815192 13 52788895 "OOEOOEOEOEOEEOOEOEOEEEEOOE" := by
    unfold Path; decide +kernel
  rw [show X (r0_s6 u)=244775291+1811939328*u by
    unfold X r0_s6; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r0_p12 (u : Nat) : Path (Y (r0_s6 u)) 26
    (2659+19683*u) 4 1282075 "OEEEEEEEEEEEOEEEOEEEOEEEEE" := by
  have book : Path 2202977621 26 2659 4 1282075 "OEEEEEEEEEEEOEEEOEEEOEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s6 u)=2202977621+16307453952*u by
    unfold Y r0_s6; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p13 (u : Nat) : Path (Y (r0_a u)) 11
    (2659+19683*u) 5 1703 "OOEEEOEEOOE" := by
  have book : Path 22403 11 2659 5 1703 "OOEEEOEEOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_a u)=22403+165888*u by
    unfold Y r0_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

/-- Physical books from r1.json, SHA-256 d74a537ad9e0a5e6d37e81ea9c6c38b62ea8e5ff4942bd7e5b4568e75ddd2968. -/
def r1_a (u : Nat) : Nat := 2877+6144*u
def r1_s1 (u : Nat) : Nat := 5755+12288*u
def r1_s2 (u : Nat) : Nat := 92089+196608*u

theorem r1_p0 (u : Nat) : Path (X (r1_a u)) 11
    (1025+2187*u) 5 1381 "OEOOEOEEEEO" := by
  have book : Path 8633 11 1025 5 1381 "OEOOEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r1_a u)=8633+18432*u by
    unfold X r1_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1_p1 (u : Nat) : Path (X (r1_s1 u)) 12
    (1025+2187*u) 5 2519 "OOEEOEOEEEEO" := by
  have book : Path 17267 12 1025 5 2519 "OOEEOEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r1_s1 u)=17267+36864*u by
    unfold X r1_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1_p2 (u : Nat) : Path (Y (r1_s1 u)) 12
    (27661+59049*u) 6 9211 "OEEOEEEOOOOE" := by
  have book : Path 155405 12 27661 6 9211 "OEEOEEEOOOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r1_s1 u)=155405+331776*u by
    unfold Y r1_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r1_p3 (u : Nat) : Path (X (r1_s2 u)) 16
    (27661+59049*u) 8 190387 "OEEOEOEEEOEOOOOE" := by
  have book : Path 276269 16 27661 8 190387 "OEEOEOEEEOEOOOOE" := by
    unfold Path; decide +kernel
  rw [show X (r1_s2 u)=276269+589824*u by
    unfold X r1_s2; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r1_p4 (u : Nat) : Path (Y (r1_s2 u)) 16
    (9220+19683*u) 5 41131 "OOOEEEEEEEEEEOOE" := by
  have book : Path 2486423 16 9220 5 41131 "OOOEEEEEEEEEEOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r1_s2 u)=2486423+5308416*u by
    unfold Y r1_s2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r1_p5 (u : Nat) : Path (Y (r1_a u)) 11
    (9220+19683*u) 5 1703 "OOEEEOEEOOE" := by
  have book : Path 77699 11 9220 5 1703 "OOEEEOEEOOE" := by
    unfold Path; decide +kernel
  rw [show Y (r1_a u)=77699+165888*u by
    unfold Y r1_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

/-- Physical books from even.json, SHA-256 c87ba496ce3e08ffeecd46b93c8ea33996d68d67717901ce5b1eb7de224a0e3a. -/
def even_a (u : Nat) : Nat := 160064+209952*u
def even_s1 (u : Nat) : Nat := 1517653+1990656*u
def even_s2 (u : Nat) : Nat := 449673+589824*u

theorem even_p0 (u : Nat) : Path (X (even_a u)) 5
    (135055+177147*u) 2 14 "EOEOE" := by
  have book : Path 480194 5 135055 2 14 "EOEOE" := by
    unfold Path; decide +kernel
  rw [show X (even_a u)=480194+629856*u by
    unfold X even_a; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) u

theorem even_p1 (u : Nat) : Path (X (even_s1 u)) 13
    (135055+177147*u) 5 1037 "OEOEOEOEEOEEE" := by
  have book : Path 4552961 13 135055 5 1037 "OEOEOEOEEOEEE" := by
    unfold Path; decide +kernel
  rw [show X (even_s1 u)=4552961+5971968*u by
    unfold X even_s1; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem even_p2 (u : Nat) : Path (Y (even_s1 u)) 13
    (1215494+1594323*u) 5 655 "OOEOEEOEOEEEE" := by
  have book : Path 40976651 13 1215494 5 655 "OOEOEEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (even_s1 u)=40976651+53747712*u by
    unfold Y even_s1; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) u

theorem even_p3 (u : Nat) : Path (X (even_s2 u)) 16
    (1215494+1594323*u) 10 273755 "OEEOOEOOOOOEOEEO" := by
  have book : Path 1349021 16 1215494 10 273755 "OEEOOEOOOOOEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (even_s2 u)=1349021+1769472*u by
    unfold X even_s2; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem even_p4 (u : Nat) : Path (Y (even_s2 u)) 16
    (405164+531441*u) 7 43187 "OOOEOEEEOEEOEEEO" := by
  have book : Path 12141191 16 405164 7 43187 "OOOEOEEEOEEOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (even_s2 u)=12141191+15925248*u by
    unfold Y even_s2; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem even_p5 (u : Nat) : Path (Y (even_a u)) 5
    (405164+531441*u) 1 4 "EEOEE" := by
  have book : Path 4321748 5 405164 1 4 "EEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (even_a u)=4321748+5668704*u by
    unfold Y even_a; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) u

/-- Physical books from row308.json, SHA-256 626abb68f57591effb793d8f189355d2270d8434ddb2d7cb23b24d1e8862dd1e. -/
def row308_a (u : Nat) : Nat := 2877+147456*u
def row308_s1 (u : Nat) : Nat := 3237+165888*u
def row308_s2 (u : Nat) : Nat := 29139+1492992*u

theorem row308_p0 (u : Nat) : Path (X (row308_a u)) 14
    (1154+59049*u) 7 26765 "OEOOEOEEEEOOEO" := by
  have book : Path 8633 14 1154 7 26765 "OEOOEOEEEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (row308_a u)=8633+442368*u by
    unfold X row308_a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem row308_p1 (u : Nat) : Path (X (row308_s1 u)) 11
    (1154+59049*u) 5 3133 "OEOEEEEOOEO" := by
  have book : Path 9713 11 1154 5 3133 "OEOEEEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (row308_s1 u)=9713+497664*u by
    unfold X row308_s1; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem row308_p2 (u : Nat) : Path (Y (row308_s1 u)) 11
    (31118+1594323*u) 6 1213 "OOEOOEOEOEE" := by
  have book : Path 87419 11 31118 6 1213 "OOEOOEOEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (row308_s1 u)=87419+4478976*u by
    unfold Y row308_s1; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem row308_p3 (u : Nat) : Path (X (row308_s2 u)) 11
    (31118+1594323*u) 6 1213 "OOEOOEOEOEE" := by
  have book : Path 87419 11 31118 6 1213 "OOEOOEOEOEE" := by
    unfold Path; decide +kernel
  rw [show X (row308_s2 u)=87419+4478976*u by
    unfold X row308_s2; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem row308_p4 (u : Nat) : Path (Y (row308_s2 u)) 11
    (3458+177147*u) 2 1027 "OEEEEEEEEEO" := by
  have book : Path 786773 11 3458 2 1027 "OEEEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (row308_s2 u)=786773+40310784*u by
    unfold Y row308_s2; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) u

theorem row308_p5 (u : Nat) : Path (Y (row308_a u)) 14
    (3458+177147*u) 6 13301 "OOEEEOEEOOEEEO" := by
  have book : Path 77699 14 3458 6 13301 "OOEEEOEEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (row308_a u)=77699+3981312*u by
    unfold Y row308_a; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

end Phase829Books
