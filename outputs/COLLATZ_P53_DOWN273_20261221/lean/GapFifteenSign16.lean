import GapFifteenNonSync
namespace GapFifteenSign16
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000

def src (t : Nat) : Nat := 451407+6291456*t
def leaf (t : Nat) : Nat := 38130+531441*t
private theorem pX (t : Nat) : Path (X (src t)) 21 (114392+1594323*t) 11 869803 "OOOOEOOOEOOEEEEEEOOEE" := by
  have book : Path 1354223 21 114392 11 869803 "OOOOEOOOEOOEEEEEEOOEE" := by unfold Path; decide +kernel
  rw [show X (src t)=1354223+18874368*t by unfold X src; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t
private theorem pY (t : Nat) : Path (Y (src t)) 21 (1029530+14348907*t) 11 11668237 "OEOOOOEEEEEEEEOOOOOEO" := by
  have book : Path 12188009 21 1029530 11 11668237 "OEOOOOEEEEEEEEOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (src t)=12188009+169869312*t by unfold Y src; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t
theorem close (t : Nat) (h : Transfer (leaf t)) : Transfer (src t) := by
  intro hx
  have s := (converges_shift (X (src t)) 21).mpr hx
  have ex : TerrasClock.orbit (X (src t)) 21=X (leaf t) := by rw [(pX t).1]; unfold X leaf; omega
  have ey : TerrasClock.orbit (Y (src t)) 21=Y (leaf t) := by rw [(pY t).1]; unfold Y leaf; omega
  rw [ex] at s
  have zz := h s
  rw [← ey] at zz
  exact (converges_shift (Y (src t)) 21).mp zz

theorem point (b d : Nat) (odd : d%2=1) :
    ∃ t v, b+d*t=4702+65536*v := by
  simpa using NormalizedBridge.pickExact 16 b d 4702 odd

#print axioms close
#print axioms point
end GapFifteenSign16
