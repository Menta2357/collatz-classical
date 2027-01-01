import P53FlexAffine

namespace P53Flex

set_option maxHeartbeats 3000000

/-- The four exceptional congruences are handled by alternate physical routes. -/
theorem n81FlexL (t : Nat)
    (h1 : t%16≠1) (h8 : t%32≠8)
    (h10 : t%16≠10) (h2243 : t%4096≠2243) :
    FlexSafe (29085+314928*t) := by
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2) (r:=0) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=3) (r:=2) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=2047) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=32) (r:=15) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=1585) (t:=t) (by decide)
  · omega
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=128) (r:=103) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=54) (r:=9) (t:=t) (by decide)
  · omega
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=512) (r:=343) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=443) (t:=t) (by decide)
  · omega
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=1387) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=1431) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=1563) (t:=t) (by decide)
  · omega
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=683) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=2048) (r:=1365) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=29085) (s:=314928) (m:=1179648) (r:=771) (t:=t) (by decide)

end P53Flex
