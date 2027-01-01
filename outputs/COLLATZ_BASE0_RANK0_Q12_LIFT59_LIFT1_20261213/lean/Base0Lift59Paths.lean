import CollatzResidualBase0Rank0Q12Uniforme

namespace Base0Lift59Paths

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (n : Nat) := 46693320936577347249+93386641873154605056*n
def b (n : Nat) := 27670116110564353927+55340232221128654848*n
def r (n : Nat) := 767617776808102672357+1535235553616203874304*n
def u (n : Nat) := 409858417451005992297+819716834902011199488*n

theorem aEq (n : Nat) : a n=44721+81*2^59*(1+2*n) := by
  unfold a
  omega

theorem ax (n : Nat) :
    Path (X (a n)) 14 (2077601987473442759+4155203974946881536*n) 5 18449 "OEEEEEOEOEEOEO" := by
  have p : Path 140079962809732041749 14 2077601987473442759 5 18449 "OEEEEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a n)=140079962809732041749+280159925619463815168*n by unfold X a; omega]
  exact liftAffine (z:=17099604835172352) p (by decide) (by decide) n

theorem bx (n : Nat) :
    Path (X (b n)) 18 (2077601987473442759+4155203974946881536*n) 8 257033 "OOOEEEEEEOEOEOOOEE" := by
  have p : Path 83010348331693061783 18 2077601987473442759 8 257033 "OOOEEEEEEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b n)=83010348331693061783+166020696663385964544*n by unfold X b; omega]
  exact liftAffine (z:=633318697598976) p (by decide) (by decide) n

theorem byPath (n : Nat) :
    Path (Y (b n)) 58 (4803028329503976473+9606056659007943744*n) 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
  have p : Path 747093134985237556049 58 4803028329503976473 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b n)=747093134985237556049+1494186269970473680896*n by unfold Y b; omega]
  exact liftAffine (z:=5184) p (by decide) (by decide) n

theorem rx (n : Nat) :
    Path (X (r n)) 20 (4803028329503976473+9606056659007943744*n) 7 813797 "OEOEEEOEEEEEOOEOEEEO" := by
  have p : Path 2302853330424308017073 20 4803028329503976473 7 813797 "OEOEEEOEEEEEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (r n)=2302853330424308017073+4605706660848611622912*n by unfold X r; omega]
  exact liftAffine (z:=4392344151352512) p (by decide) (by decide) n

theorem ry (n : Nat) :
    Path (Y (r n)) 20 (389045294689822094252+778090589379643443264*n) 9 1915055 "OOEOOEEEEEEOEOEEOOEO" := by
  have p : Path 20725679973818772153659 20 389045294689822094252 9 1915055 "OOEOOEEEEEEOEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (r n)=20725679973818772153659+41451359947637504606208*n by unfold Y r; omega]
  exact liftAffine (z:=39531097362172608) p (by decide) (by decide) n

theorem ux (n : Nat) :
    Path (X (u n)) 8 (389045294689822094252+778090589379643443264*n) 4 179 "OEEOOOEE" := by
  have p : Path 1229575252353017976893 8 389045294689822094252 4 179 "OEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (u n)=1229575252353017976893+2459150504706033598464*n by unfold X u; omega]
  exact liftAffine (z:=9606056659007943744) p (by decide) (by decide) n

theorem uy (n : Nat) :
    Path (Y (u n)) 0 (11066177271177161792039+22132354542354302386176*n) 0 0 "" := by
  have p : Path 11066177271177161792039 0 11066177271177161792039 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (u n)=11066177271177161792039+22132354542354302386176*n by unfold Y u; omega]
  exact liftAffine (z:=22132354542354302386176) p (by decide) (by decide) n

theorem ay (n : Nat) :
    Path (Y (a n)) 46 (11066177271177161792039+22132354542354302386176*n) 31 2275211881719275 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEO" := by
  have p : Path 1260719665287588375743 46 11066177271177161792039 31 2275211881719275 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a n)=1260719665287588375743+2521439330575174336512*n by unfold Y a; omega]
  exact liftAffine (z:=35831808) p (by decide) (by decide) n

end Base0Lift59Paths
