import GapFifteenCycle
import GapSevenPortFirst
namespace GapFifteenControl
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
private theorem pjX (t : Nat) : Path (X (15+96*t)) 5 (121+729*t) 4 65 "OOOOE" := by
  have book : Path 47 5 121 4 65 "OOOOE" := by unfold Path; decide +kernel
  rw [show X (15+96*t)=47+288*t by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) t
private theorem pjY (t : Nat) : Path (Y (15+96*t)) 5 (1079+6561*t) 4 103 "OEOOO" := by
  have book : Path 425 5 1079 4 103 "OEOOO" := by unfold Path; decide +kernel
  rw [show Y (15+96*t)=425+2592*t by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t
private theorem paX (t : Nat) : Path (X (32382776148659011669+62257761248769736704*t)) 51 (451286043479536+867623536069632*t) 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by
  have book : Path 97148328445977035009 51 451286043479536 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (32382776148659011669+62257761248769736704*t)=97148328445977035009+186773283746309210112*t by unfold X; omega]
  exact liftAffine (z:=82944) book (by decide) (by decide) t
private theorem paY (t : Nat) : Path (Y (32382776148659011669+62257761248769736704*t)) 51 (451286043479543+867623536069632*t) 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by
  have book : Path 874334956013793315083 51 451286043479543 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (32382776148659011669+62257761248769736704*t)=874334956013793315083+1680959553716782891008*t by unfold Y; omega]
  exact liftAffine (z:=746496) book (by decide) (by decide) t
theorem fromMeet (q h : Nat)
    (e : GapSelector.run h (1079+6561*q)=GapSelector.run h (121+729*q)) :
    Transfer (15+96*q) := by
  intro hx
  have J := (converges_shift (X (15+96*q)) 5).mpr hx
  rw [(pjX q).1] at J
  have H := (converges_shift (121+729*q) h).mpr J
  rw [← Every1107Transfer.same_orbit,← e,Every1107Transfer.same_orbit] at H
  have hy := (converges_shift (1079+6561*q) h).mp H
  rw [← (pjY q).1] at hy
  exact (converges_shift (Y (15+96*q)) 5).mp hy

theorem control85 (k : Nat) : ∃ t h, ∀ z, let s := t+2^h*z
    (121+729*(146903008945+282429536481*s))%8^k=0 ∧ Transfer (32382776148659011669+62257761248769736704*s) := by
  obtain ⟨t,h,H⟩ := GapFifteenCycle.select k 146903008945 282429536481 (by decide)
  refine ⟨t,h,?_⟩
  intro z
  let s := t+2^h*z
  refine ⟨(H z).1,?_⟩
  change Transfer (32382776148659011669+62257761248769736704*s)
  apply GapSevenPort.via (k:=51) (u:=7+48*(146903008945+282429536481*s))
  · rw [(paX s).1]; omega
  · rw [(paY s).1]; omega
  rw [show 1+2*(7+48*(146903008945+282429536481*s))=15+96*(146903008945+282429536481*s) by omega]
  exact fromMeet _ h (H z).2

#print axioms control85
private theorem p1107X (t : Nat) : Path (X (395879001049147702297683+680020773533228910772224*t)) 66 (40912557558897136+70277506421640192*t) 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 1187637003147443106893051 66 40912557558897136 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (395879001049147702297683+680020773533228910772224*t)=1187637003147443106893051+2040062320599686732316672*t by unfold X; omega]
  exact liftAffine (z:=27648) book (by decide) (by decide) t
private theorem p1107Y (t : Nat) : Path (Y (395879001049147702297683+680020773533228910772224*t)) 66 (40912557558897143+70277506421640192*t) 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by
  have book : Path 10688733028326987962037461 66 40912557558897143 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (395879001049147702297683+680020773533228910772224*t)=10688733028326987962037461+18360560885397180590850048*t by unfold Y; omega]
  exact liftAffine (z:=248832) book (by decide) (by decide) t
theorem control1107 (k : Nat) : ∃ t h, ∀ z, let s := t+2^h*z
    (121+729*(13317889830370+22876792454961*s))%8^k=0 ∧ Transfer (395879001049147702297683+680020773533228910772224*s) := by
  obtain ⟨t,h,H⟩ := GapFifteenCycle.select k 13317889830370 22876792454961 (by decide)
  refine ⟨t,h,?_⟩
  intro z
  let s := t+2^h*z
  refine ⟨(H z).1,?_⟩
  change Transfer (395879001049147702297683+680020773533228910772224*s)
  apply GapSevenPort.via (k:=66) (u:=7+48*(13317889830370+22876792454961*s))
  · rw [(p1107X s).1]; omega
  · rw [(p1107Y s).1]; omega
  rw [show 1+2*(7+48*(13317889830370+22876792454961*s))=15+96*(13317889830370+22876792454961*s) by omega]
  exact fromMeet _ h (H z).2

#print axioms control1107
end GapFifteenControl
