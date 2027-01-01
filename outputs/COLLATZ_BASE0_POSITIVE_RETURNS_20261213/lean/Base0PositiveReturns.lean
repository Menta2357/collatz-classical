import Base0Anchor45

namespace Base0PositiveReturns
open CollatzCharacterBridge.CoberturaInverted
open Base0Anchor45
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

def source23 (j : Nat) := 4077317+8388608*j
def target23 (j : Nat) := 1063+2187*j

theorem row23L (j : Nat) :
    Path (L (source23 j)) 23 (L (target23 j)) 7 12892792 "EEEOOEEOEEOEEEEEEEOEEOO" := by
  have book : Path 6500560271768 23 1694765726 7 12892792 "EEEOOEEOEEOEEEEEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show L (source23 j)=6500560271768+13374150672384*j by unfold L source23; omega,
      show L (target23 j)=1694765726+3486784401*j by unfold L target23; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem row23S (j : Nat) :
    Path (S (source23 j)) 23 (S (target23 j)) 7 3058180 "EEOEEOOEEEOEEEEEEOOEOEE" := by
  have book : Path 80253830516 23 20923034 7 3058180 "EEOEEOOEEEOEEEEEEOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show S (source23 j)=80253830516+165112971264*j by unfold S source23; omega,
      show S (target23 j)=20923034+43046721*j by unfold S target23; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem row23I_equiv (j : Nat) : I (source23 j) ↔ I (target23 j) := by
  constructor
  · intro old hL
    have hLs := (pathConv (row23L j)).mpr hL
    have hSs := old hLs
    exact (pathConv (row23S j)).mp hSs
  · intro new hL
    have hLt := (pathConv (row23L j)).mp hL
    have hSt := new hLt
    exact (pathConv (row23S j)).mpr hSt

theorem row23Descent (j : Nat) : target23 j < source23 j := by
  unfold source23 target23
  omega

def source24 (j : Nat) := 13147821+16777216*j
def target24 (j : Nat) := 15425+19683*j

theorem row24L (j : Nat) :
    Path (L (source24 j)) 24 (L (target24 j)) 9 31174352 "EEEEOEOEEOEEEEOOOOEEEEOO" := by
  have book : Path 20961873420560 24 24592432652 9 31174352 "EEEEOEOEEOEEEEOOOOEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show L (source24 j)=20961873420560+26748301344768*j by unfold L source24; omega,
      show L (target24 j)=24592432652+31381059609*j by unfold L target24; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem row24S (j : Nat) :
    Path (S (source24 j)) 24 (S (target24 j)) 9 6177596 "EEOOEOOOEEEOEEEEEEOOEOEE" := by
  have book : Path 258788560748 24 303610280 9 6177596 "EEOOEOOOEEEOEEEEEEOOEOEE" := by
    unfold Path
    decide +kernel
  rw [show S (source24 j)=258788560748+330225942528*j by unfold S source24; omega,
      show S (target24 j)=303610280+387420489*j by unfold S target24; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem row24I_equiv (j : Nat) : I (source24 j) ↔ I (target24 j) := by
  constructor
  · intro old hL
    have hLs := (pathConv (row24L j)).mpr hL
    have hSs := old hLs
    exact (pathConv (row24S j)).mp hSs
  · intro new hL
    have hLt := (pathConv (row24L j)).mp hL
    have hSt := new hLt
    exact (pathConv (row24S j)).mpr hSt

theorem row24Descent (j : Nat) : target24 j < source24 j := by
  unfold source24 target24
  omega

end Base0PositiveReturns
