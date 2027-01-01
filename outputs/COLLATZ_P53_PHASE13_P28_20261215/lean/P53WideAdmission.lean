import P53_341_Families

namespace P53Wide

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (FlexSafe payAffine affineFlex a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem forbid2048_2047 (s : Nat) (h : s%1024≠987) :
    (29085+39366*s)%2048≠2047 := by omega

private theorem forbid32_15 (s : Nat) (h : s%16≠3) :
    (29085+39366*s)%32≠15 := by omega

private theorem forbid2048_1585 (s : Nat) (h : s%1024≠174) :
    (29085+39366*s)%2048≠1585 := by omega

private theorem forbid196608_45 (s : Nat) (h : s%8≠0) :
    (29085+39366*s)%196608≠45 := by omega

private theorem forbid128_103 (s : Nat) (h : s%64≠23) :
    (29085+39366*s)%128≠103 := by omega

private theorem forbid256_205 (s : Nat) (h : s%8≠0) :
    (29085+39366*s)%256≠205 := by omega

private theorem forbid512_343 (s : Nat) (h : s%256≠63) :
    (29085+39366*s)%512≠343 := by omega

private theorem forbid2048_443 (s : Nat) (h : s%1024≠997) :
    (29085+39366*s)%2048≠443 := by omega

private theorem forbid2048_797 (s : Nat) (h : s%8≠0) :
    (29085+39366*s)%2048≠797 := by omega

private theorem forbid2048_1387 (s : Nat) (h : s%1024≠557) :
    (29085+39366*s)%2048≠1387 := by omega

private theorem forbid2048_1431 (s : Nat) (h : s%1024≠927) :
    (29085+39366*s)%2048≠1431 := by omega

private theorem forbid2048_1563 (s : Nat) (h : s%1024≠1013) :
    (29085+39366*s)%2048≠1563 := by omega

private theorem forbid2048_1917 (s : Nat) (h : s%8≠0) :
    (29085+39366*s)%2048≠1917 := by omega

private theorem forbid2048_683 (s : Nat) (h : s%1024≠781) :
    (29085+39366*s)%2048≠683 := by omega

private theorem forbid2048_1365 (s : Nat) (h : s%1024≠372) :
    (29085+39366*s)%2048≠1365 := by omega

private theorem forbid1179648_771 (s : Nat) (h : s%8≠1) :
    (29085+39366*s)%1179648≠771 := by omega

/-- Once the exceptional routes are separated the ordinary second source is admissible. -/
theorem ordinarySafe (s : Nat)
    (not0mod8 : s%8≠0)
    (not1mod8 : s%8≠1)
    (not3mod16 : s%16≠3)
    (not987mod1024 : s%1024≠987)
    (not174mod1024 : s%1024≠174)
    (not23mod64 : s%64≠23)
    (not63mod256 : s%256≠63)
    (not997mod1024 : s%1024≠997)
    (not557mod1024 : s%1024≠557)
    (not927mod1024 : s%1024≠927)
    (not1013mod1024 : s%1024≠1013)
    (not781mod1024 : s%1024≠781)
    (not372mod1024 : s%1024≠372)
    : FlexSafe (29085+39366*s) := by
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact P53Three.affineAvoid (b:=29085) (s:=39366) (m:=2) (r:=0) (t:=s) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=39366) (m:=3) (r:=2) (t:=s) (by decide)
  · exact forbid2048_2047 s not987mod1024
  · exact forbid32_15 s not3mod16
  · exact forbid2048_1585 s not174mod1024
  · exact forbid196608_45 s not0mod8
  · exact forbid128_103 s not23mod64
  · exact P53Three.affineAvoid (b:=29085) (s:=39366) (m:=54) (r:=9) (t:=s) (by decide)
  · exact forbid256_205 s not0mod8
  · exact forbid512_343 s not63mod256
  · exact forbid2048_443 s not997mod1024
  · exact forbid2048_797 s not0mod8
  · exact forbid2048_1387 s not557mod1024
  · exact forbid2048_1431 s not927mod1024
  · exact forbid2048_1563 s not1013mod1024
  · exact forbid2048_1917 s not0mod8
  · exact forbid2048_683 s not781mod1024
  · exact forbid2048_1365 s not372mod1024
  · exact forbid1179648_771 s not1mod8

end P53Wide
