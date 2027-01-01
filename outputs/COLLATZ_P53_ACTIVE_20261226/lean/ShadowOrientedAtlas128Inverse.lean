import ShadowOrientedAtlas128
namespace ShadowOrientedAtlas128Inverse
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def chunk0 : List Cert := [
  ⟨⟨62,128⟩,false,⟨119,243⟩,
   [⟨.forward,⟨847,1728⟩⟩, ⟨.forward,⟨1271,2592⟩⟩, ⟨.forward,⟨1907,3888⟩⟩, ⟨.forward,⟨2861,5832⟩⟩, ⟨.forward,⟨4292,8748⟩⟩, ⟨.forward,⟨2146,4374⟩⟩, ⟨.forward,⟨1073,2187⟩⟩, ⟨.drop ⟨39,81⟩,⟨119,243⟩⟩],
   [⟨.forward,⟨94,192⟩⟩, ⟨.forward,⟨47,96⟩⟩, ⟨.lift ⟨15,32⟩,⟨425,864⟩⟩, ⟨.forward,⟨638,1296⟩⟩, ⟨.forward,⟨319,648⟩⟩, ⟨.forward,⟨479,972⟩⟩, ⟨.drop ⟨17,36⟩,⟨53,108⟩⟩, ⟨.backward,⟨35,72⟩⟩, ⟨.lift ⟨11,24⟩,⟨317,648⟩⟩, ⟨.forward,⟨476,972⟩⟩, ⟨.forward,⟨238,486⟩⟩, ⟨.forward,⟨119,243⟩⟩]⟩,
  ⟨⟨122,128⟩,false,⟨26,27⟩,
   [⟨.forward,⟨1657,1728⟩⟩, ⟨.forward,⟨2486,2592⟩⟩, ⟨.forward,⟨1243,1296⟩⟩, ⟨.forward,⟨1865,1944⟩⟩, ⟨.forward,⟨2798,2916⟩⟩, ⟨.forward,⟨1399,1458⟩⟩, ⟨.forward,⟨2099,2187⟩⟩, ⟨.drop ⟨77,81⟩,⟨233,243⟩⟩, ⟨.backward,⟨155,162⟩⟩, ⟨.drop ⟨5,6⟩,⟨17,18⟩⟩, ⟨.forward,⟨26,27⟩⟩],
   [⟨.forward,⟨184,192⟩⟩, ⟨.forward,⟨92,96⟩⟩, ⟨.forward,⟨46,48⟩⟩, ⟨.forward,⟨23,24⟩⟩, ⟨.lift ⟨7,8⟩,⟨209,216⟩⟩, ⟨.forward,⟨314,324⟩⟩, ⟨.forward,⟨157,162⟩⟩, ⟨.forward,⟨236,243⟩⟩, ⟨.drop ⟨8,9⟩,⟨26,27⟩⟩]⟩,
  ⟨⟨122,128⟩,true,⟨236,243⟩,
   [⟨.forward,⟨184,192⟩⟩, ⟨.forward,⟨92,96⟩⟩, ⟨.forward,⟨46,48⟩⟩, ⟨.forward,⟨23,24⟩⟩, ⟨.lift ⟨7,8⟩,⟨209,216⟩⟩, ⟨.forward,⟨314,324⟩⟩, ⟨.forward,⟨157,162⟩⟩, ⟨.forward,⟨236,243⟩⟩],
   [⟨.forward,⟨1657,1728⟩⟩, ⟨.forward,⟨2486,2592⟩⟩, ⟨.forward,⟨1243,1296⟩⟩, ⟨.forward,⟨1865,1944⟩⟩, ⟨.forward,⟨2798,2916⟩⟩, ⟨.forward,⟨1399,1458⟩⟩, ⟨.forward,⟨2099,2187⟩⟩, ⟨.drop ⟨77,81⟩,⟨233,243⟩⟩, ⟨.backward,⟨155,162⟩⟩, ⟨.drop ⟨5,6⟩,⟨17,18⟩⟩, ⟨.forward,⟨26,27⟩⟩, ⟨.lift ⟨8,9⟩,⟨236,243⟩⟩]⟩]
theorem chunk0OK : chunk0.all valid=true := by decide +kernel
def atlas : List Cert := chunk0
theorem atlasOK : atlas.all valid=true := by
  simp only [atlas,List.all_append,chunk0OK,Bool.and_self]
theorem count : atlas.length=3 := by decide +kernel
theorem exclude (c : Cert) (h : c∈atlas) (t : Nat) : ¬Minimal (c.root.at t) c.rev :=
  sound c (List.all_eq_true.mp atlasOK c h) t
end ShadowOrientedAtlas128Inverse
