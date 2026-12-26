import ShadowOrientedSeed216Batch06
import NexoRegion
namespace ShadowOrientedMinimumRegion
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

/-- An oriented minimum forces convergence below an explicit physical bound,
via the already established bounded reduction from paid transfers. -/
theorem region {a n : Nat} {rev : Bool} (LM : WMin a rev)
    (pos : 0<n) (bound : 18468*(n+1)+80≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges n := by
  apply CollatzCharacterBridge.NexoRegion.converges_of_le (v:=171*(n+1)) _ n pos (Nat.le_refl _)
  intro j hj
  apply payF LM
  have H := upper j false
  change ShadowOrientedPrice43NarrowDual.score j false≤4*Y j at H
  unfold Y at H
  omega

/-- Both arms of every sufficiently small representative converge under
the same hypothetical minimum, without assuming the global conjecture. -/
theorem seed {a r : Nat} {rev : Bool} (LM : WMin a rev)
    (bound : 18468*(Y r+1)+80≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (X r) ∧ Converges (Y r) := by
  have h : X r≤Y r := by unfold X Y; omega
  exact ⟨region LM (by unfold X; omega) (by omega),region LM (by unfold Y; omega) bound⟩

/-- A hypothetical minimum cannot possess a low prefix whose two verified
seed clocks fit the exact sharp dyadic budget. This applies to every
representative, not just to the finite seed inventory. -/
theorem obstruction {a r h c kx ky : Nat} {rev : Bool} (LM : WMin a rev)
    (form : a=r+2^h*c) (hc : c%2=1)
    (px : orbit (X r) kx=1) (py : orbit (Y r) ky=1) :
    ¬ShadowOrientedPositiveAllTailsSharp.ready r kx ky h := by
  intro ready
  exact ShadowOrientedPositiveAllTailsSharp.tail px py ready hc rev (form ▸ LM)

theorem conditionalObstruction {a r h c : Nat} {rev : Bool} (LM : WMin a rev)
    (form : a=r+2^h*c) (hc : c%2=1)
    (bound : 18468*(Y r+1)+80≤ShadowOrientedPrice43NarrowDual.score a rev) :
    ∃ kx ky : Nat, orbit (X r) kx=1 ∧ orbit (Y r) ky=1 ∧
       ¬ShadowOrientedPositiveAllTailsSharp.ready r kx ky h := by
  obtain ⟨⟨kx,px⟩,⟨ky,py⟩⟩ := seed LM bound
  exact ⟨kx,ky,px,py,obstruction LM form hc px py⟩

end ShadowOrientedMinimumRegion
