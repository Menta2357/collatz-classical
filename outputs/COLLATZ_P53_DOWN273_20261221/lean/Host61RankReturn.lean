import Frontier2047Ternary
namespace Host61RankReturn
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below)
set_option maxHeartbeats 150000000

def A (t : Nat) := 64854660759613+712483534798848*t
def B (t : Nat) := 1082131523751+11888133931008*t
def C (t : Nat) := 1351138765821+14843406974976*t

theorem transfer (t : Nat) (ih : Below (A t)) : Transfer (A t) := by
  have rest := CentralBridge.below _ ih
  have pb := GapSkewFast103.paid
    64854660759613 712483534798848 1082131523751 11888133931008 t
    rest (by decide +kernel)
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pc := GapSkewFast103.paid
    64854660759613 712483534798848 1351138765821 14843406974976 t
    rest (by decide +kernel)
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have e0 := shift_meet (xp ⟨64854660759613,712483534798848⟩) 30
    (xp ⟨1082131523751,11888133931008⟩) 13 (by decide +kernel) t
  have e1 := shift_meet (yp ⟨1082131523751,11888133931008⟩) 13
    (xp ⟨1351138765821,14843406974976⟩) 26 (by decide +kernel) t
  have e2 := shift_meet (yp ⟨1351138765821,14843406974976⟩) 22
    (yp ⟨64854660759613,712483534798848⟩) 26 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  rw [yp_at,xp_at] at e1
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (pc (e1 (pb (e0 hx))))

#print axioms transfer
end Host61RankReturn
