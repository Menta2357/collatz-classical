import Frontier512Expanded
namespace Frontier2047Direct
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def origin (t : Nat) := 18373266658387+53496602689536*t
theorem pay (t : Nat) (ih : Below (origin t)) : Transfer (origin t) := by
  have h := CentralBridge.below _ ih
  unfold origin at h
  have pj := GapSkewFast103.paid 18373266658387 53496602689536 1132873078783 3298534883328 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have c0 := shift_meet (xp ⟨18373266658387,53496602689536⟩) 0 (xp ⟨1132873078783,3298534883328⟩) 15 (by decide +kernel) t
  have c1 := shift_meet (yp ⟨1132873078783,3298534883328⟩) 22 (yp ⟨18373266658387,53496602689536⟩) 7 (by decide +kernel) t
  rw [xp_at,xp_at] at c0
  rw [yp_at,yp_at] at c1
  exact fun hx => c1 (pj (c0 hx))
#print axioms pay
end Frontier2047Direct
