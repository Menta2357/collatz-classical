import Phase51Adapter

namespace Phase51RouteBooks
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Physical books from route_0_3.json, SHA-256 03865517c94c6a645e7ab4f231ba2fa70fcbc72b754911bec1b07ba95b697f3a. -/
def r0_a (u : Nat) : Nat := 51+6144*u
def r0_s1 (u : Nat) : Nat := 22501+2654208*u
def r0_s2 (u : Nat) : Nat := 2811+331776*u
def r0_s3 (u : Nat) : Nat := 3745+442368*u
def r0_s4 (u : Nat) : Nat := 415+49152*u

theorem r0_p0 (u : Nat) : Path (X (r0_a u)) 11
    (167+19683*u) 7 3031 "OOEOOOOEOEE" := by
  have book : Path 155 11 167 7 3031 "OOEOOOOEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r0_a u)=155+18432*u by
    unfold X r0_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r0_p1 (u : Nat) : Path (X (r0_s1 u)) 15
    (167+19683*u) 4 4351 "OEOEEEOEEEEEOEE" := by
  have book : Path 67505 15 167 4 4351 "OEOEEEOEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r0_s1 u)=67505+7962624*u by
    unfold X r0_s1; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p2 (u : Nat) : Path (Y (r0_s1 u)) 15
    (13517+1594323*u) 6 23293 "OOEOOEEEEEEOEEO" := by
  have book : Path 607547 15 13517 6 23293 "OOEOOEEEEEEOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s1 u)=607547+71663616*u by
    unfold Y r0_s1; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r0_p3 (u : Nat) : Path (X (r0_s2 u)) 12
    (13517+1594323*u) 8 23597 "OOEEOEOOOEOO" := by
  have book : Path 8435 12 13517 8 23597 "OOEEOEOOOEOO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s2 u)=8435+995328*u by
    unfold X r0_s2; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r0_p4 (u : Nat) : Path (Y (r0_s2 u)) 12
    (1502+177147*u) 4 2915 "OEEOEEEEOEEO" := by
  have book : Path 75917 12 1502 4 2915 "OEEOEEEEOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s2 u)=75917+8957952*u by
    unfold Y r0_s2; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem r0_p5 (u : Nat) : Path (X (r0_s3 u)) 14
    (1502+177147*u) 7 33449 "OEEEOOEOOEEEOO" := by
  have book : Path 11237 14 1502 7 33449 "OEEEOOEOOEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (r0_s3 u)=11237+1327104*u by
    unfold X r0_s3; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r0_p6 (u : Nat) : Path (Y (r0_s3 u)) 14
    (500+59049*u) 4 65 "OOOOEEEEEEEEEE" := by
  have book : Path 101135 14 500 4 65 "OOOOEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s3 u)=101135+11943936*u by
    unfold Y r0_s3; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r0_p7 (u : Nat) : Path (X (r0_s4 u)) 14
    (500+59049*u) 8 10433 "OOOOOEEOEOEOEE" := by
  have book : Path 1247 14 500 8 10433 "OOOOOEEOEOEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r0_s4 u)=1247+147456*u by
    unfold X r0_s4; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r0_p8 (u : Nat) : Path (Y (r0_s4 u)) 14
    (56+6561*u) 4 8279 "OEOOEEEEEEEEEO" := by
  have book : Path 11225 14 56 4 8279 "OEOOEEEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_s4 u)=11225+1327104*u by
    unfold Y r0_s4; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r0_p9 (u : Nat) : Path (Y (r0_a u)) 11
    (56+6561*u) 4 1531 "OEEEEOOEEEO" := by
  have book : Path 1397 11 56 4 1531 "OEEEEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r0_a u)=1397+165888*u by
    unfold Y r0_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

/-- Physical books from route_2_3.json, SHA-256 bcc79581199068663820e67fc2583963003db9356d45f7d7c691532c065dba3b. -/
def r2_a (u : Nat) : Nat := 4147+6144*u
def r2_s1 (u : Nat) : Nat := 4247473+6291456*u
def r2_s2 (u : Nat) : Nat := 50969683+75497472*u
def r2_s3 (u : Nat) : Nat := 12742411+18874368*u
def r2_s4 (u : Nat) : Nat := 2687833+3981312*u
def r2_s5 (u : Nat) : Nat := 298647+442368*u
def r2_s6 (u : Nat) : Nat := 1592787+2359296*u

theorem r2_p0 (u : Nat) : Path (X (r2_a u)) 11
    (13289+19683*u) 7 3031 "OOEOOOOEOEE" := by
  have book : Path 12443 11 13289 7 3031 "OOEOOOOEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r2_a u)=12443+18432*u by
    unfold X r2_a; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p1 (u : Nat) : Path (X (r2_s1 u)) 21
    (13289+19683*u) 7 1378201 "OEEEEEOEEEEOEEOOOEOEE" := by
  have book : Path 12742421 21 13289 7 1378201 "OEEEEEOEEEEOEEOOOEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s1 u)=12742421+18874368*u by
    unfold X r2_s1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) u

theorem r2_p2 (u : Nat) : Path (Y (r2_s1 u)) 21
    (9687203+14348907*u) 11 1915579 "OOOOOOEOOEEEEEEOEOEEO" := by
  have book : Path 114681791 21 9687203 11 1915579 "OOOOOOEOOEEEEEEOEOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s1 u)=114681791+169869312*u by
    unfold Y r2_s1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p3 (u : Nat) : Path (X (r2_s2 u)) 23
    (9687203+14348907*u) 12 9610933 "OOEOOEOOOOEEEEEEOOEOEEO" := by
  have book : Path 152909051 23 9687203 12 9610933 "OOEOOEOOOOEEEEEEOOEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s2 u)=152909051+226492416*u by
    unfold X r2_s2; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r2_p4 (u : Nat) : Path (Y (r2_s2 u)) 23
    (358786+531441*u) 7 6254681 "OEEEEEEOEEOEOEEEEEOOEOE" := by
  have book : Path 1376181461 23 358786 7 6254681 "OEEEEEEOEEOEOEEEEEOOEOE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s2 u)=1376181461+2038431744*u by
    unfold Y r2_s2; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p5 (u : Nat) : Path (X (r2_s3 u)) 21
    (358786+531441*u) 9 2110967 "OOEEEEOEOOEEEEOEOOEOE" := by
  have book : Path 38227235 21 358786 9 2110967 "OOEEEEOEOOEEEEOEOOEOE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s3 u)=38227235+56623104*u by
    unfold X r2_s3; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r2_p6 (u : Nat) : Path (Y (r2_s3 u)) 21
    (39865+59049*u) 5 1049 "OEEOOOEEEOEEEEEEEEEEE" := by
  have book : Path 344045117 21 39865 5 1049 "OEEOOOEEEOEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s3 u)=344045117+509607936*u by
    unfold Y r2_s3; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p7 (u : Nat) : Path (X (r2_s4 u)) 14
    (39865+59049*u) 4 4579 "OEEOEEEOEEEEOE" := by
  have book : Path 8063501 14 39865 4 4579 "OEEOEEEOEEEEOE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s4 u)=8063501+11943936*u by
    unfold X r2_s4; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r2_p8 (u : Nat) : Path (Y (r2_s4 u)) 14
    (1076348+1594323*u) 5 8459 "OOOEEOEEEEEEEO" := by
  have book : Path 72571511 14 1076348 5 8459 "OOOEEOEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s4 u)=72571511+107495424*u by
    unfold Y r2_s4; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) u

theorem r2_p9 (u : Nat) : Path (X (r2_s5 u)) 14
    (1076348+1594323*u) 9 39563 "OOOEOEOEOOOOEE" := by
  have book : Path 895943 14 1076348 9 39563 "OOOEOEOEOOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (r2_s5 u)=895943+1327104*u by
    unfold X r2_s5; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

theorem r2_p10 (u : Nat) : Path (Y (r2_s5 u)) 14
    (3229040+4782969*u) 8 40031 "OEOEOEOEOOEOEO" := by
  have book : Path 8063489 14 3229040 8 40031 "OEOEOEOEOOEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s5 u)=8063489+11943936*u by
    unfold Y r2_s5; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) u

theorem r2_p11 (u : Nat) : Path (X (r2_s6 u)) 18
    (3229040+4782969*u) 11 791399 "OOEOOEOEOEOEOOEOEO" := by
  have book : Path 4778363 18 3229040 11 791399 "OOEOOEOEOEOEOOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r2_s6 u)=4778363+7077888*u by
    unfold X r2_s6; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem r2_p12 (u : Nat) : Path (Y (r2_s6 u)) 18
    (4430+6561*u) 3 155657 "OEEEEEEEEEEEEOEEEO" := by
  have book : Path 43005269 18 4430 3 155657 "OEEEEEEEEEEEEOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_s6 u)=43005269+63700992*u by
    unfold Y r2_s6; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) u

theorem r2_p13 (u : Nat) : Path (Y (r2_a u)) 11
    (4430+6561*u) 4 1531 "OEEEEOOEEEO" := by
  have book : Path 111989 11 4430 4 1531 "OEEEEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r2_a u)=111989+165888*u by
    unfold Y r2_a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) u

end Phase51RouteBooks
