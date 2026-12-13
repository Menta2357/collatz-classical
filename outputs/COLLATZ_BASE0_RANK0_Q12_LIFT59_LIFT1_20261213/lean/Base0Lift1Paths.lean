import Base0Lift59Direct

namespace Base0Lift1Paths

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (n : Nat) := 9+162*n
def b (n : Nat) := 277+4608*n
def c (n : Nat) := 739+12288*n
def u (n : Nat) := 5917+98304*n

theorem ax (n : Nat) :
    Path (X (a n)) 1 (44+729*n) 1 1 "O" := by
  have p : Path 29 1 44 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show X (a n)=29+486*n by unfold X a; omega]
  exact liftAffine (z:=243) p (by decide) (by decide) n

theorem bx (n : Nat) :
    Path (X (b n)) 9 (44+729*n) 3 37 "OEOEOEEEE" := by
  have p : Path 833 9 44 3 37 "OEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (b n)=833+13824*n by unfold X b; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) n

theorem byPath (n : Nat) :
    Path (Y (b n)) 8 (791+13122*n) 3 23 "OOEOEEEE" := by
  have p : Path 7499 8 791 3 23 "OOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b n)=7499+124416*n by unfold Y b; omega]
  exact liftAffine (z:=486) p (by decide) (by decide) n

theorem cx (n : Nat) :
    Path (X (c n)) 11 (791+13122*n) 6 2317 "OOEOEOEOEEO" := by
  have p : Path 2219 11 791 6 2317 "OOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show X (c n)=2219+36864*n by unfold X c; omega]
  exact liftAffine (z:=18) p (by decide) (by decide) n

theorem cy (n : Nat) :
    Path (Y (c n)) 0 (19973+331776*n) 0 0 "" := by
  have p : Path 19973 0 19973 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (c n)=19973+331776*n by unfold Y c; omega]
  exact liftAffine (z:=331776) p (by decide) (by decide) n

theorem ux (n : Nat) :
    Path (X (u n)) 3 (19973+331776*n) 2 7 "OEO" := by
  have p : Path 17753 3 19973 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (u n)=17753+294912*n by unfold X u; omega]
  exact liftAffine (z:=36864) p (by decide) (by decide) n

theorem uy (n : Nat) :
    Path (Y (u n)) 15 (395+6561*n) 4 1261 "OOEEEEOEEEOEEEE" := by
  have p : Path 159779 15 395 4 1261 "OOEEEEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u n)=159779+2654208*n by unfold Y u; omega]
  exact liftAffine (z:=81) p (by decide) (by decide) n

theorem ay (n : Nat) :
    Path (Y (a n)) 1 (395+6561*n) 1 1 "O" := by
  have p : Path 263 1 395 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show Y (a n)=263+4374*n by unfold Y a; omega]
  exact liftAffine (z:=2187) p (by decide) (by decide) n

end Base0Lift1Paths
