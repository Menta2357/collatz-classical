import P53PairCore

namespace PhaseSeven

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)


set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem p00 (t : Nat) :
    Path (X (7+2048*t)) 3 (80+20736*t) 3 19 "OOO" := by
  have base : Path 23 3 80 3 19 "OOO" := by
    unfold Path
    decide +kernel
  rw [show X (7+2048*t)=23+6144*t by unfold X; omega]
  exact liftAffine (z:=768) base (by decide) (by decide) t

theorem p01 (t : Nat) :
    Path (X (1137+294912*t)) 7 (80+20736*t) 1 1 "OEEEEEE" := by
  have base : Path 3413 7 80 1 1 "OEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (1137+294912*t)=3413+884736*t by unfold X; omega]
  exact liftAffine (z:=6912) base (by decide) (by decide) t

theorem p02 (t : Nat) :
    Path (Y (1137+294912*t)) 13 (664301+172186884*t) 11 175099 "OOOOOOOOOOOEE" := by
  have base : Path 30719 13 664301 11 175099 "OOOOOOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1137+294912*t)=30719+7962624*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem p03 (t : Nat) :
    Path (X (109221+28311552*t)) 18 (664301+172186884*t) 12 7906079 "OEOEEEEOOOOOOOOOEO" := by
  have base : Path 327665 18 664301 12 7906079 "OEOEEEEOOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (109221+28311552*t)=327665+84934656*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem p04 (t : Nat) :
    Path (Y (109221+28311552*t)) 20 (18452+4782969*t) 8 20645 "OOEOOEOEOOEEEOEEEEEE" := by
  have base : Path 2948987 20 18452 8 20645 "OOEOOEOEOOEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (109221+28311552*t)=2948987+764411904*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem p05 (t : Nat) :
    Path (X (46075+11943936*t)) 14 (18452+4782969*t) 7 15119 "OOEEOEOOEOEEEO" := by
  have base : Path 138227 14 18452 7 15119 "OOEEOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (46075+11943936*t)=138227+35831808*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem p06 (t : Nat) :
    Path (Y (46075+11943936*t)) 10 (10934+2834352*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 1244045 10 10934 2 11 "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (46075+11943936*t)=1244045+322486272*t by unfold Y; omega]
  exact liftAffine (z:=314928) base (by decide) (by decide) t

theorem p07 (t : Nat) :
    Path (X (319+82944*t)) 6 (10934+2834352*t) 6 665 "OOOOOO" := by
  have base : Path 959 6 10934 6 665 "OOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (319+82944*t)=959+248832*t by unfold X; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem p08 (t : Nat) :
    Path (Y (319+82944*t)) 10 (683+177147*t) 4 119 "OEOOEOEEEE" := by
  have base : Path 8633 10 683 4 119 "OEOOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (319+82944*t)=8633+2239488*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem p09 (t : Nat) :
    Path (X (145381+37748736*t)) 22 (683+177147*t) 8 3162287 "OEOEEEOEEEEEOOEOOEEEEO" := by
  have base : Path 436145 22 683 8 3162287 "OEOEEEOEEEEEOOEOOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (145381+37748736*t)=436145+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem p10 (t : Nat) :
    Path (Y (145381+37748736*t)) 20 (2729+708588*t) 6 15101 "OOEOOEEEEEEOEOEEEEEE" := by
  have base : Path 3925307 20 2729 6 15101 "OOEOOEEEEEEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (145381+37748736*t)=3925307+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem p11 (t : Nat) :
    Path (X (2269+589824*t)) 14 (2729+708588*t) 8 38087 "OEOOEEOEOOEOEO" := by
  have base : Path 6809 14 2729 8 38087 "OEOOEEOEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (2269+589824*t)=6809+1769472*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem p12 (t : Nat) :
    Path (Y (2269+589824*t)) 14 (101+26244*t) 3 143 "OOEEEEEOEEEEEE" := by
  have base : Path 61283 14 101 3 143 "OOEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (2269+589824*t)=61283+15925248*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem p13 (t : Nat) :
    Path (Y (7+2048*t)) 9 (101+26244*t) 5 925 "OEOEEOOEO" := by
  have base : Path 209 9 101 5 925 "OEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (7+2048*t)=209+55296*t by unfold Y; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t


end PhaseSeven
