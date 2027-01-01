import ShadowOrientedTernaryDeepCutOpt
namespace ShadowOrientedTernaryBroad9
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def chunk0 : List Cert := [
  ⟨⟨9,216⟩,false,⟨59,1296⟩,
   [⟨.backward,⟨175,3888⟩⟩, ⟨.backward,⟨350,7776⟩⟩, ⟨.backward,⟨233,5184⟩⟩, ⟨.backward,⟨155,3456⟩⟩, ⟨.drop ⟨5,128⟩,⟨17,384⟩⟩, ⟨.forward,⟨26,576⟩⟩, ⟨.lift ⟨8,192⟩,⟨236,5184⟩⟩, ⟨.forward,⟨118,2592⟩⟩, ⟨.forward,⟨59,1296⟩⟩],
   [⟨.forward,⟨44,972⟩⟩, ⟨.forward,⟨22,486⟩⟩, ⟨.forward,⟨11,243⟩⟩, ⟨.lift ⟨3,81⟩,⟨101,2187⟩⟩, ⟨.backward,⟨67,1458⟩⟩, ⟨.backward,⟨134,2916⟩⟩, ⟨.backward,⟨89,1944⟩⟩, ⟨.backward,⟨59,1296⟩⟩]⟩,
  ⟨⟨1521,3456⟩,true,⟨571,1296⟩,
   [⟨.forward,⟨6848,15552⟩⟩, ⟨.forward,⟨3424,7776⟩⟩, ⟨.forward,⟨1712,3888⟩⟩, ⟨.forward,⟨856,1944⟩⟩, ⟨.forward,⟨428,972⟩⟩, ⟨.forward,⟨214,486⟩⟩, ⟨.forward,⟨107,243⟩⟩, ⟨.lift ⟨35,81⟩,⟨965,2187⟩⟩, ⟨.backward,⟨643,1458⟩⟩, ⟨.backward,⟨1286,2916⟩⟩, ⟨.backward,⟨857,1944⟩⟩, ⟨.backward,⟨571,1296⟩⟩],
   [⟨.backward,⟨27391,62208⟩⟩, ⟨.backward,⟨54782,124416⟩⟩, ⟨.backward,⟨36521,82944⟩⟩, ⟨.backward,⟨24347,55296⟩⟩, ⟨.drop ⟨901,2048⟩,⟨2705,6144⟩⟩, ⟨.forward,⟨4058,9216⟩⟩, ⟨.forward,⟨2029,4608⟩⟩, ⟨.forward,⟨3044,6912⟩⟩, ⟨.forward,⟨1522,3456⟩⟩, ⟨.forward,⟨761,1728⟩⟩, ⟨.forward,⟨1142,2592⟩⟩, ⟨.forward,⟨571,1296⟩⟩]⟩]
theorem chunk0OK : chunk0.all valid=true := by decide +kernel
def atlas : List Cert := chunk0
theorem atlasOK : atlas.all valid=true := by
  simp only [atlas,List.all_append,chunk0OK,Bool.and_self]
theorem count : atlas.length=2 := by decide +kernel
theorem exclude (c : Cert) (h : c∈atlas) (t : Nat) : ¬Minimal (c.root.at t) c.rev :=
  sound c (List.all_eq_true.mp atlasOK c h) t
theorem forward (t : Nat) : ¬Minimal (9+216*t) false := by
  exact sound (List.get chunk0 ⟨0,by decide +kernel⟩) (by decide +kernel) t
theorem reverse (t : Nat) : ¬Minimal (1521+3456*t) true := by
  exact sound (List.get chunk0 ⟨1,by decide +kernel⟩) (by decide +kernel) t
end ShadowOrientedTernaryBroad9
