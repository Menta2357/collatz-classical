import Phase85UnweightedChains
namespace GapSkewFast
open Phase85Unweighted
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

theorem middle729 (t : Nat) (hj : Transfer (3710277624141031+10411482432835584*t)) :
    Converges (356186651917539050+999502313552216064*t) → Converges (4397366073056039+12339534735212544*t) := by
  have l := shift_meet ⟨356186651917539050,999502313552216064⟩ 6 (xp ⟨3710277624141031,10411482432835584⟩) 1 (by decide +kernel) t
  rw [xp_at] at l
  change Converges (356186651917539050+999502313552216064*t) → _ at l
  have r := shift_meet (yp ⟨3710277624141031,10411482432835584⟩) 12 ⟨4397366073056039,12339534735212544⟩ 17 (by decide +kernel) t
  rw [yp_at] at r
  change _ → Converges (4397366073056039+12339534735212544*t) at r
  intro hc
  exact r (hj (l hc))
#print axioms middle729

theorem middle799 (t : Nat) (hj : Transfer (4066138840107091+10411482432835584*t)) :
    Converges (390349328650280810+999502313552216064*t) → Converges (4819127514200999+12339534735212544*t) := by
  have l := shift_meet ⟨390349328650280810,999502313552216064⟩ 6 (xp ⟨4066138840107091,10411482432835584⟩) 1 (by decide +kernel) t
  rw [xp_at] at l
  change Converges (390349328650280810+999502313552216064*t) → _ at l
  have r := shift_meet (yp ⟨4066138840107091,10411482432835584⟩) 12 ⟨4819127514200999,12339534735212544⟩ 17 (by decide +kernel) t
  rw [yp_at] at r
  change _ → Converges (4819127514200999+12339534735212544*t) at r
  intro hc
  exact r (hj (l hc))
#print axioms middle799
end GapSkewFast
