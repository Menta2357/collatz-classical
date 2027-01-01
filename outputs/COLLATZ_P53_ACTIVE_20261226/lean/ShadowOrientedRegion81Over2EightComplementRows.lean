import ShadowOrientedRegion81Over2ExactGuardRows
namespace ShadowOrientedRegion81Over2EightComplementRows
open Phase85Unweighted ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root0 : Prog := ⟨165313830163789,320979616137216⟩
def target0 : Prog := ⟨47128851708452,91507169819844⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨743912235737054,1444408272617472⟩ 1 0,
  .physical ⟨74475222452863,144603922678272⟩ 16 0,
  .physical ⟨111712833679295,216905884017408⟩ 1 0,
  .physical ⟨74475222452863,144603922678272⟩ 0 1,
  .physical ⟨148950444905726,289207845356544⟩ 0 1,
  .edge ⟨.lift ⟨49650148301908,96402615118848⟩,⟨1340554004151536,2602870608208896⟩⟩,
  .physical ⟨670277002075768,1301435304104448⟩ 1 0,
  .physical ⟨335138501037884,650717652052224⟩ 1 0,
  .physical ⟨167569250518942,325358826026112⟩ 1 0,
  .physical ⟨83784625259471,162679413013056⟩ 1 0,
  .physical ⟨55856416839647,108452942008704⟩ 0 1,
  .physical ⟨188515406833811,366028679279376⟩ 3 0,
  .physical ⟨282773110250717,549043018919064⟩ 1 0,
  .physical ⟨424159665376076,823564528378596⟩ 1 0,
  .physical ⟨212079832688038,411782264189298⟩ 1 0,
  .physical ⟨106039916344019,205891132094649⟩ 1 0,
  .edge ⟨.drop ⟨3927404309037,7625597484987⟩,⟨11782212927113,22876792454961⟩⟩,
  .physical ⟨23564425854226,45753584909922⟩ 0 1,
  .physical ⟨47128851708452,91507169819844⟩ 0 1]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
end ShadowOrientedRegion81Over2EightComplementRows
