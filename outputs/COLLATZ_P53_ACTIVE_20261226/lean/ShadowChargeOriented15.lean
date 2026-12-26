import ShadowChargeUnits
namespace ShadowChargeOriented15
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨340282366920938463463374607431768211471,22300745198530623141535718272648361505980416⟩
def leaf : Prog := ⟨368335361566173109749022565785978011665,24139226255600720920511942871349854971363328⟩
theorem left (t : Nat) : orbit (X (root.at t)) 30=Y (leaf.at t) := by
  have E := meet_sound (xp root) 30 (yp leaf) 0 (by decide +kernel) t
  rw [xp_at,yp_at] at E
  exact E
theorem right (t : Nat) : orbit (Y (root.at t)) 30=X (leaf.at t) := by
  have E := meet_sound (yp root) 30 (xp leaf) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at E
  exact E
theorem smallerBad (t : Nat) : X (leaf.at t)<Y (root.at t) := by
  change 3*(368335361566173109749022565785978011665+24139226255600720920511942871349854971363328*t)+2<27*(340282366920938463463374607431768211471+22300745198530623141535718272648361505980416*t)+20
  omega
theorem largerIndex (t : Nat) : root.at t<leaf.at t := by
  change 340282366920938463463374607431768211471+22300745198530623141535718272648361505980416*t<368335361566173109749022565785978011665+24139226255600720920511942871349854971363328*t
  omega
/-- Actual orientation swap. The nonconvergent physical arm decreases;
    the index increases. This does not claim NewDown or close Remaining0. -/
theorem oriented (t : Nat) (hx : Converges (X (root.at t)))
    (bad : ¬Converges (Y (root.at t))) :
    Converges (Y (leaf.at t)) ∧ ¬Converges (X (leaf.at t)) ∧
    X (leaf.at t)<Y (root.at t) := by
  have H := converges_shift (X (root.at t)) 30
  rw [left] at H
  have J := converges_shift (Y (root.at t)) 30
  rw [right] at J
  exact ⟨H.mpr hx,fun c => bad (J.mp c),smallerBad t⟩
end ShadowChargeOriented15
