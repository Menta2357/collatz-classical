import P53N81Books
import P53N81FlexL

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH)

set_option maxHeartbeats 3000000

theorem N81BTransfer (t : Nat) (ih : IH (3098965+33554432*t))
    (hc : FlexSafe (29085+314928*t)) : Transfer (3098965+33554432*t) := by
  have hb : FlexSafe (367699+3981312*t) := affineFlex 367699 3981312 t (by decide)
  intro hx
  have h0 := (P53Three.meeting (N81BP00 t) (N81BP01 t)).mp hx
  have h1 := (P53Three.meeting (N81BP02 t) (N81BP03 t)).mp
    ((payAffine t ih hb (by decide) (by decide)) h0)
  exact (P53Three.meeting (N81BP04 t) (N81BP05 t)).mp
    ((payAffine t ih hc (by decide) (by decide)) h1)

theorem N81A0Transfer (t : Nat) (ih : IH (36653397+536870912*t)) : Transfer (36653397+536870912*t) := by
  have hb : FlexSafe (4349011+63700992*t) := affineFlex 4349011 63700992 t (by decide)
  have hc : FlexSafe (193507+2834352*t) := affineFlex 193507 2834352 t (by decide)
  intro hx
  have h0 := (P53Three.meeting (N81A0P00 t) (N81A0P01 t)).mp hx
  have h1 := (P53Three.meeting (N81A0P02 t) (N81A0P03 t)).mp
    ((payAffine t ih hb (by decide) (by decide)) h0)
  exact (P53Three.meeting (N81A0P04 t) (N81A0P05 t)).mp
    ((payAffine t ih hc (by decide) (by decide)) h1)

theorem N81A1Transfer (t : Nat) (ih : IH (338643285+536870912*t)) : Transfer (338643285+536870912*t) := by
  have hb : FlexSafe (40180819+63700992*t) := affineFlex 40180819 63700992 t (by decide)
  have hc : FlexSafe (40180821+63700992*t) := affineFlex 40180821 63700992 t (by decide)
  intro hx
  have h0 := (P53Three.meeting (N81A1P00 t) (N81A1P01 t)).mp hx
  have h1 := (P53Three.meeting (N81A1P02 t) (N81A1P03 t)).mp
    ((payAffine t ih hb (by decide) (by decide)) h0)
  exact (P53Three.meeting (N81A1P04 t) (N81A1P05 t)).mp
    ((payAffine t ih hc (by decide) (by decide)) h1)

theorem N81A2Transfer (t : Nat) (ih : IH (271534421+1073741824*t)) : Transfer (271534421+1073741824*t) := by
  have hb : FlexSafe (32218195+127401984*t) := affineFlex 32218195 127401984 t (by decide)
  have hc : FlexSafe (4027273+15925248*t) := affineFlex 4027273 15925248 t (by decide)
  intro hx
  have h0 := (P53Three.meeting (N81A2P00 t) (N81A2P01 t)).mp hx
  have h1 := (P53Three.meeting (N81A2P02 t) (N81A2P03 t)).mp
    ((payAffine t ih hb (by decide) (by decide)) h0)
  exact (P53Three.meeting (N81A2P04 t) (N81A2P05 t)).mp
    ((payAffine t ih hc (by decide) (by decide)) h1)

theorem N81A3Transfer (t : Nat) (ih : IH (75265689941+137438953472*t)) : Transfer (75265689941+137438953472*t) := by
  have hb : FlexSafe (8476951075+15479341056*t) := affineFlex 8476951075 15479341056 t (by decide)
  have hc : FlexSafe (335270037+612220032*t) := affineFlex 335270037 612220032 t (by decide)
  intro hx
  have h0 := (P53Three.meeting (N81A3P00 t) (N81A3P01 t)).mp hx
  have h1 := (P53Three.meeting (N81A3P02 t) (N81A3P03 t)).mp
    ((payAffine t ih hb (by decide) (by decide)) h0)
  exact (P53Three.meeting (N81A3P04 t) (N81A3P05 t)).mp
    ((payAffine t ih hc (by decide) (by decide)) h1)

end P53Flex
