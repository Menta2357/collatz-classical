import PortV7Veto205WideR2M4
namespace PortV7Veto205WideKernel
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge
set_option maxHeartbeats 10000000
def origin (w : Nat) := 26897604577422333+45598946227126272*w
theorem transferFamily (w : Nat) (f : Transfer (71970191520171+122009559759792*w))
    (g : Transfer (67395954381943+114254951251968*w)) (c : Transfer (897599200604595+1521681143169024*w)) : Transfer (origin w) := by
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨26897604577422333,45598946227126272⟩) 49
    (Phase85Unweighted.xp ⟨71970191520171,122009559759792⟩) 4 (by decide +kernel) w
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨71970191520171,122009559759792⟩) 0
    (Phase85Unweighted.xp ⟨67395954381943,114254951251968⟩) 11 (by decide +kernel) w
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨67395954381943,114254951251968⟩) 14
    (Phase85Unweighted.xp ⟨897599200604595,1521681143169024⟩) 32 (by decide +kernel) w
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e2
  have e3 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨897599200604595,1521681143169024⟩) 19
    (Phase85Unweighted.yp ⟨26897604577422333,45598946227126272⟩) 35 (by decide +kernel) w
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e3
  exact fun hx => e3 (c (e2 (g (e1 (f (e0 hx))))))


end PortV7Veto205WideKernel

