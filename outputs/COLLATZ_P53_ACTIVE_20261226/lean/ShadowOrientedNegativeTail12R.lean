import ShadowOrientedNegativeTail31R
import ShadowOrientedRegionEntryV2
namespace ShadowOrientedNegativeTail12R
open ShadowOrientedPrice43NarrowDual ShadowOrientedRegionEntryV2
open ShadowOrientedExternalChecker ShadowOrientedChecker Phase85Unweighted
set_option maxHeartbeats 1500000
def row : ShadowOrientedRegionEntryV2.Row := ⟨⟨8180,24576⟩,true,⟨24542,73728⟩,⟨1363,4096⟩,
  [⟨.forward,⟨12271,36864⟩⟩,⟨.forward,⟨18407,55296⟩⟩,
   ⟨.drop ⟨681,2048⟩,⟨2045,6144⟩⟩,⟨.backward,⟨1363,4096⟩⟩]⟩
theorem ok : ShadowOrientedRegionEntryV2.valid row=true := by decide +kernel
theorem excludeBase (t : Nat) : ¬WMin (8180+24576*t) true := by
  exact ShadowOrientedRegionEntryV2.exclude row ok t
theorem tail {h c : Nat} (hh : 13≤h) (guard : (2^(h-13)*c)%3=1) :
    ¬WMin (2^h*c-12) true := by
  let w:=2^(h-13)*c
  have E : w=1+3*(w/3) := by change w%3=1 at guard; omega
  have D : 2^h*c=8192*w := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 8192*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide,Nat.mul_assoc]
  rw [D,E,show 8192*(1+3*(w/3))-12=8180+24576*(w/3) by omega]
  exact excludeBase (w/3)
end ShadowOrientedNegativeTail12R
