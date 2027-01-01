import FrontierHalfFull
namespace FrontierQuarterMiddle
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def origin (t : Nat) := 143228778666546259+109561042308169728*t
def W (t : Nat) := 252053622945575+192805230237696*t
def L (t : Nat) := 20416343458591466+15617223649253376*t
theorem middle (t : Nat) (ih : Below (origin t)) : Converges (L t) → Converges (W t) := by
  have h := CentralBridge.below _ ih
  unfold origin at h
  have p0 := GapSkewFast103.paid 143228778666546259 109561042308169728 1008214491782293 771220920950784 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have p1 := GapSkewFast103.paid 143228778666546259 109561042308169728 8497215140617843 6499837226778624 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have p2 := GapSkewFast103.paid 143228778666546259 109561042308169728 2832405046872645 2166612408926208 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have m0 := shift_meet ⟨20416343458591466,15617223649253376⟩ 11 (xp ⟨1008214491782293,771220920950784⟩) 13 (by decide +kernel) t
  rw [xp_at] at m0
  have m1 := shift_meet (yp ⟨1008214491782293,771220920950784⟩) 13 (xp ⟨8497215140617843,6499837226778624⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp ⟨8497215140617843,6499837226778624⟩) 24 (xp ⟨2832405046872645,2166612408926208⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp ⟨2832405046872645,2166612408926208⟩) 24 ⟨252053622945575,192805230237696⟩ 11 (by decide +kernel) t
  rw [yp_at] at m3
  intro hl
  exact m3 (p2 (m2 (p1 (m1 (p0 (m0 hl))))))
#print axioms middle
end FrontierQuarterMiddle
