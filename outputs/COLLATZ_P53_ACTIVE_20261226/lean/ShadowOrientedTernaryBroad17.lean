import ShadowOrientedHeightGrowth
namespace ShadowOrientedTernaryBroad17
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
set_option maxHeartbeats 1500000

def root : Prog := ⟨17,72⟩
def terminal : Prog := ⟨161,648⟩

def yPath : List Edge := [
  ⟨.backward,⟨319,1296⟩⟩,
  ⟨.backward,⟨638,2592⟩⟩,
  ⟨.backward,⟨425,1728⟩⟩,
  ⟨.drop ⟨15,64⟩,⟨47,192⟩⟩,
  ⟨.forward,⟨71,288⟩⟩,
  ⟨.forward,⟨107,432⟩⟩,
  ⟨.forward,⟨161,648⟩⟩]

def xPath : List Edge := [
  ⟨.forward,⟨80,324⟩⟩,
  ⟨.forward,⟨40,162⟩⟩,
  ⟨.forward,⟨20,81⟩⟩,
  ⟨.lift ⟨6,27⟩,⟨182,729⟩⟩,
  ⟨.backward,⟨121,486⟩⟩,
  ⟨.backward,⟨242,972⟩⟩,
  ⟨.backward,⟨161,648⟩⟩]

def cert (r : Bool) : Cert :=
  if r then ⟨root,true,terminal,xPath,yPath⟩
  else ⟨root,false,terminal,yPath,xPath⟩

theorem ok (r : Bool) : valid (cert r)=true := by
  cases r <;> decide +kernel

/-- A whole joint dyadic/ternary family, all parameters and both orientations.
    The two paid transfers use different physical sources, with each price
    tested against the appropriate original bad arm. -/
theorem exclude (t : Nat) (r : Bool) : ¬Minimal (17+72*t) r := by
  cases r with
  | false => exact sound (cert false) (ok false) t
  | true => exact sound (cert true) (ok true) t
end ShadowOrientedTernaryBroad17
