import CrossInverse1175Phase103Choice
open CrossInverse1175GenericTwoLeavesV2
open Phase85Unweighted
def diag (x : Row) : Nat :=
  64*CrossInverse1175VetoDiag.code x.phase x.l + CrossInverse1175VetoDiag.code x.phase x.r +
  (if meet (hi x.phase) 16 (xp x.l) x.lc then 0 else 4096) +
  (if meet (yp x.l) x.lm (xp x.r) x.rm then 0 else 8192) +
  (if meet (yp x.r) x.rc (lo x.phase) 16 then 0 else 16384)
#eval String.intercalate "," (repair103.map (fun x => toString (diag x)))
theorem diagAnchor : True := trivial
