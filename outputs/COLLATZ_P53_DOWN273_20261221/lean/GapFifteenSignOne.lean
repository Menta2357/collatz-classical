import GapFifteenSign16
namespace GapFifteenSignOne
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000

def src1 (t : Nat) : Nat := 4697967+6291456*t
def leaf1 (t : Nat) : Nat := 132279+177147*t
private theorem p1X (t : Nat) : Path (X (src1 t)) 21 (396839+531441*t) 10 824281 "OOOOEEOEEOOEOEEEEOOEE" := by
  have book : Path 14093903 21 396839 10 824281 "OOOOEEOEEOOEOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show X (src1 t)=14093903+18874368*t by unfold X src1; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t
private theorem p1Y (t : Nat) : Path (Y (src1 t)) 21 (3571553+4782969*t) 10 11494735 "OEOOOEEEEEEEEEOOOOOEO" := by
  have book : Path 126845129 21 3571553 10 11494735 "OEOOOEEEEEEEEEOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (src1 t)=126845129+169869312*t by unfold Y src1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t
theorem close1 (t : Nat) (h : Transfer (leaf1 t)) : Transfer (src1 t) := by
  intro hx
  have s := (converges_shift (X (src1 t)) 21).mpr hx
  have ex : TerrasClock.orbit (X (src1 t)) 21=X (leaf1 t) := by rw [(p1X t).1]; unfold X leaf1; omega
  have ey : TerrasClock.orbit (Y (src1 t)) 21=Y (leaf1 t) := by rw [(p1Y t).1]; unfold Y leaf1; omega
  rw [ex] at s
  have zz := h s
  rw [← ey] at zz
  exact (converges_shift (Y (src1 t)) 21).mp zz
#print axioms close1
def src2 (t : Nat) : Nat := 89249583+100663296*t
def leaf2 (t : Nat) : Nat := 471183+531441*t
private theorem p2X (t : Nat) : Path (X (src2 t)) 25 (1413551+1594323*t) 11 12914635 "OOOOEEEOEEEOEOOEOEEEEOOEE" := by
  have book : Path 267748751 25 1413551 11 12914635 "OOOOEEEOEEEOEOOEOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show X (src2 t)=267748751+301989888*t by unfold X src2; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t
private theorem p2Y (t : Nat) : Path (Y (src2 t)) 25 (12721961+14348907*t) 11 182986285 "OEOOOEOEEEEEEEEEEEOOOOOEO" := by
  have book : Path 2409738761 25 12721961 11 182986285 "OEOOOEOEEEEEEEEEEEOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (src2 t)=2409738761+2717908992*t by unfold Y src2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t
theorem close2 (t : Nat) (h : Transfer (leaf2 t)) : Transfer (src2 t) := by
  intro hx
  have s := (converges_shift (X (src2 t)) 25).mpr hx
  have ex : TerrasClock.orbit (X (src2 t)) 25=X (leaf2 t) := by rw [(p2X t).1]; unfold X leaf2; omega
  have ey : TerrasClock.orbit (Y (src2 t)) 25=Y (leaf2 t) := by rw [(p2Y t).1]; unfold Y leaf2; omega
  rw [ex] at s
  have zz := h s
  rw [← ey] at zz
  exact (converges_shift (Y (src2 t)) 25).mp zz
#print axioms close2
end GapFifteenSignOne
