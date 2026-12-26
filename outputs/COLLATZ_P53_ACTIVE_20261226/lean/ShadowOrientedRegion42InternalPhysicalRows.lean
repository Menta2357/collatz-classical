import ShadowOrientedRegion42InternalTransferRows
namespace ShadowOrientedRegion42InternalPhysicalRows
open ShadowOrientedRegion42VetoFrontierRows ShadowOrientedPrice43NarrowDual ShadowOrientedChecker ShadowOrientedMinimum
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowOrientedRegionEntryV2 (price priceAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def row0 : Row := ⟨⟨1294963923985,2507653251072⟩,false,⟨34964025947615,67706637778944⟩,⟨1312631459669,2541865828329⟩,⟨34964025947615,67706637778944⟩,[.physical ⟨66377018009927,128536820158464⟩ 7 0,
  .physical ⟨26223019460711,50779978334208⟩ 0 5,
  .edge ⟨.lift ⟨8741006486903,16926659444736⟩,⟨236007175146401,457019805007872⟩⟩,
  .physical ⟨31503155032055,61004779879896⟩ 14 0,
  .edge ⟨.drop ⟨1166783519705,2259436291848⟩,⟨3500350559117,6778308875544⟩⟩,
  .physical ⟨224022435783488,433811768034816⟩ 0 6,
  .physical ⟨1312631459669,2541865828329⟩ 9 0],[],[]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬WMin (row0.root.at t) row0.rev := exclude row0 ok0 t
end ShadowOrientedRegion42InternalPhysicalRows
