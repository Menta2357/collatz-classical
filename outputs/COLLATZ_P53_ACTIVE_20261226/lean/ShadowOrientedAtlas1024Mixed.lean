import ShadowOrientedRank
namespace ShadowOrientedAtlas1024Mixed
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def chunk0 : List Cert := [
  ⟨⟨397,1024⟩,false,⟨5096,13122⟩,
   [⟨.forward,⟨16109,41472⟩⟩, ⟨.forward,⟨24164,62208⟩⟩, ⟨.forward,⟨12082,31104⟩⟩, ⟨.forward,⟨6041,15552⟩⟩, ⟨.forward,⟨9062,23328⟩⟩, ⟨.forward,⟨4531,11664⟩⟩, ⟨.forward,⟨6797,17496⟩⟩, ⟨.drop ⟨251,648⟩,⟨755,1944⟩⟩, ⟨.backward,⟨503,1296⟩⟩, ⟨.lift ⟨167,432⟩,⟨4529,11664⟩⟩, ⟨.forward,⟨6794,17496⟩⟩, ⟨.forward,⟨3397,8748⟩⟩, ⟨.forward,⟨5096,13122⟩⟩],
   [⟨.forward,⟨1790,4608⟩⟩, ⟨.forward,⟨895,2304⟩⟩, ⟨.forward,⟨1343,3456⟩⟩, ⟨.drop ⟨49,128⟩,⟨149,384⟩⟩, ⟨.forward,⟨224,576⟩⟩, ⟨.forward,⟨112,288⟩⟩, ⟨.forward,⟨56,144⟩⟩, ⟨.backward,⟨37,96⟩⟩, ⟨.backward,⟨74,192⟩⟩, ⟨.lift ⟨24,64⟩,⟨668,1728⟩⟩, ⟨.forward,⟨334,864⟩⟩, ⟨.forward,⟨167,432⟩⟩, ⟨.forward,⟨251,648⟩⟩, ⟨.forward,⟨377,972⟩⟩, ⟨.forward,⟨566,1458⟩⟩, ⟨.lift ⟨188,486⟩,⟨5096,13122⟩⟩]⟩,
  ⟨⟨631,1024⟩,false,⟨1349,2187⟩,
   [⟨.forward,⟨25586,41472⟩⟩, ⟨.forward,⟨12793,20736⟩⟩, ⟨.forward,⟨19190,31104⟩⟩, ⟨.forward,⟨9595,15552⟩⟩, ⟨.forward,⟨14393,23328⟩⟩, ⟨.forward,⟨21590,34992⟩⟩, ⟨.forward,⟨10795,17496⟩⟩, ⟨.forward,⟨16193,26244⟩⟩, ⟨.drop ⟨599,972⟩,⟨1799,2916⟩⟩, ⟨.backward,⟨1199,1944⟩⟩, ⟨.lift ⟨399,648⟩,⟨10793,17496⟩⟩, ⟨.forward,⟨16190,26244⟩⟩, ⟨.forward,⟨8095,13122⟩⟩, ⟨.forward,⟨12143,19683⟩⟩, ⟨.drop ⟨449,729⟩,⟨1349,2187⟩⟩],
   [⟨.forward,⟨2843,4608⟩⟩, ⟨.forward,⟨4265,6912⟩⟩, ⟨.forward,⟨6398,10368⟩⟩, ⟨.forward,⟨3199,5184⟩⟩, ⟨.forward,⟨4799,7776⟩⟩, ⟨.drop ⟨177,288⟩,⟨533,864⟩⟩, ⟨.forward,⟨800,1296⟩⟩, ⟨.forward,⟨400,648⟩⟩, ⟨.forward,⟨200,324⟩⟩, ⟨.backward,⟨133,216⟩⟩, ⟨.backward,⟨266,432⟩⟩, ⟨.lift ⟨88,144⟩,⟨2396,3888⟩⟩, ⟨.forward,⟨1198,1944⟩⟩, ⟨.forward,⟨599,972⟩⟩, ⟨.forward,⟨899,1458⟩⟩, ⟨.forward,⟨1349,2187⟩⟩]⟩]
theorem chunk0OK : chunk0.all valid=true := by decide +kernel
def atlas : List Cert := chunk0
theorem atlasOK : atlas.all valid=true := by
  simp only [atlas,List.all_append,chunk0OK,Bool.and_self]
theorem count : atlas.length=2 := by decide +kernel
theorem exclude (c : Cert) (h : c∈atlas) (t : Nat) : ¬Minimal (c.root.at t) c.rev :=
  sound c (List.all_eq_true.mp atlasOK c h) t
end ShadowOrientedAtlas1024Mixed
