import Frontier2047Ternary
namespace Port1021Minus1
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below)
set_option maxHeartbeats 150000000

def A (t : Nat) := 535713789864957+5699868278390784*t

theorem transfer (t : Nat) (ih : Below (A t)) : Transfer (A t) := by
  have rest := CentralBridge.below _ ih
  have p := GapSkewFast103.paid
    535713789864957 5699868278390784 4530298576723 48201307559424 t
    rest (by decide +kernel)
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have q := GapSkewFast103.paid
    535713789864957 5699868278390784 17877289710003 190210142896128 t
    rest (by decide +kernel)
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have e0 := shift_meet (xp ⟨535713789864957,5699868278390784⟩) 41
    (xp ⟨4530298576723,48201307559424⟩) 4 (by decide +kernel) t
  have e1 := shift_meet (yp ⟨4530298576723,48201307559424⟩) 8
    (xp ⟨17877289710003,190210142896128⟩) 29 (by decide +kernel) t
  have e2 := shift_meet (yp ⟨17877289710003,190210142896128⟩) 19
    (yp ⟨535713789864957,5699868278390784⟩) 35 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  rw [yp_at,xp_at] at e1
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (q (e1 (p (e0 hx))))

#print axioms transfer
end Port1021Minus1
