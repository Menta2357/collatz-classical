import ShadowBurdaDyadicGapDisjoint
namespace ShadowBurdaDyadicGapHighDisjoint
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicMultiOddNetV2 (notSingleCore)
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
theorem notTwo (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p) :
    ¬ShadowBurdaDyadicMultiOddNetV2.Guard (r.e.root.at n) ∧
    ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard (r.e.root.at n) := by
  constructor
  · rintro ⟨_,_,f,fm,s,k,b,v,w,t,eq,hl,E',ov,ow,F',_,_,_,_,_⟩
    exact notSingleCore f r fm rm s n k j b v w u p hl E' ov ow F' E ou F eq.symm
  · rintro ⟨_,_,f,fm,s,k,b,v,w,t,eq,hl,E',ov,ow,F',_,_,_,_,_⟩
    exact notSingleCore f r fm rm s n k j b v w u p hl E' ov ow F' E ou F eq.symm
theorem notThree (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p) :
    ¬ShadowBurdaDyadicTripleOddNet.Guard (r.e.root.at n) ∧
    ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard (r.e.root.at n) := by
  constructor
  · rintro ⟨_,_,f,fm,s,k,b,d,v,w,z,t,h,c,eq,hl,E',ov,ow,oz,F',_,_,_⟩
    exact notSingleCore f r fm rm s n k j b v w u p (by omega) E' ov ow F' E ou F eq.symm
  · rintro ⟨_,_,f,fm,s,k,b,d,v,w,z,t,eq,hl,E',ov,ow,oz,F',_,_,_⟩
    exact notSingleCore f r fm rm s n k j b v w u p (by omega) E' ov ow F' E ou F eq.symm
theorem notFour (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p) :
    ¬ShadowBurdaDyadicQuadOddNet.Guard (r.e.root.at n) ∧
    ¬ShadowBurdaDyadicQuadOddNegativeNetV4.Guard (r.e.root.at n) := by
  constructor
  · rintro ⟨_,_,f,fm,s,v,w,z,a,t,eq,hs,E',ov,ow,oz,oa,F',_,_,_,_⟩
    exact notSingleCore f r fm rm s n 0 j 0 v w u p (by omega) E' ov ow F' E ou F eq.symm
  · rintro ⟨_,_,f,fm,s,v,w,z,a,t,eq,hs,E',ov,ow,oz,oa,F',_,_,_,_⟩
    exact notSingleCore f r fm rm s n 0 j 0 v w u p (by omega) E' ov ow F' E ou F eq.symm
end ShadowBurdaDyadicGapHighDisjoint
