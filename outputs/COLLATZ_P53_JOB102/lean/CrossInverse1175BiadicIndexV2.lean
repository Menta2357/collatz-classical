import CrossInverse1175BiadicBank
open CrossInverse1175GenericTwoLeavesV2
def verifiedIds : List Nat := (CrossInverse1175BiadicChoice.cand.zipIdx.filter (fun (z : Row × Nat) => decide (Good z.1))).map Prod.snd
#eval String.intercalate "," (verifiedIds.map toString)
#eval verifiedIds.length
theorem indexAnchorV2 : True := trivial
