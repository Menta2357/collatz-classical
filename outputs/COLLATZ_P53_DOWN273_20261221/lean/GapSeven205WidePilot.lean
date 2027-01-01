import GapSeven205ExteriorBase
import P53M32Routes4
namespace GapSeven205WidePilot
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open GapSeven205ExteriorBase
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
theorem via547 (u : Nat) (h0:Transfer (93499+98304*u))
    (h1:Transfer (4487995+4718592*u))
    (h2:Transfer (631123+663552*u))
    (h3:Transfer (70123+73728*u))
    (h4:Transfer (420741+442368*u))
    (h5:Transfer (2243955+2359296*u))
    (h6:Transfer (140241+147456*u))
    (h7:Transfer (3786525+3981312*u))
    (h8:Transfer (1682899+1769472*u)) : Transfer (547+576*u) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row547P00 u) (P53M32.row547P01 u)).mp hx
  have x1 := (P53Three.meeting (P53M32.row547P02 u) (P53M32.row547P03 u)).mp (h0 x0)
  have x2 := (P53Three.meeting (P53M32.row547P04 u) (P53M32.row547P05 u)).mp (h1 x1)
  have x3 := (P53Three.meeting (P53M32.row547P06 u) (P53M32.row547P07 u)).mp (h2 x2)
  have x4 := (P53Three.meeting (P53M32.row547P08 u) (P53M32.row547P09 u)).mp (h3 x3)
  have x5 := (P53Three.meeting (P53M32.row547P10 u) (P53M32.row547P11 u)).mp (h4 x4)
  have x6 := (P53Three.meeting (P53M32.row547P12 u) (P53M32.row547P13 u)).mp (h5 x5)
  have x7 := (P53Three.meeting (P53M32.row547P14 u) (P53M32.row547P15 u)).mp (h6 x6)
  have x8 := (P53Three.meeting (P53M32.row547P16 u) (P53M32.row547P17 u)).mp (h7 x7)
  exact (P53Three.meeting (P53M32.row547P18 u) (P53M32.row547P19 u)).mp (h8 x8)
private theorem pX (t : Nat) : Path (X (51838326538899554389+498062089990157893632*t)) 51 (722418398501296+6940988288557056*t) 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by
  have book : Path 155514979616698663169 51 722418398501296 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (51838326538899554389+498062089990157893632*t)=155514979616698663169+1494186269970473680896*t by unfold X; omega]
  exact liftAffine (z:=663552) book (by decide) (by decide) t
private theorem pY (t : Nat) : Path (Y (51838326538899554389+498062089990157893632*t)) 51 (722418398501303+6940988288557056*t) 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by
  have book : Path 1399634816550287968523 51 722418398501303 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (51838326538899554389+498062089990157893632*t)=1399634816550287968523+13447676429734263128064*t by unfold Y; omega]
  exact liftAffine (z:=5971968) book (by decide) (by decide) t
theorem fromB (t : Nat) (lb : Transfer (12698760911155+122009559759792*t)) : Transfer (51838326538899554389+498062089990157893632*t) := by
  apply GapSevenPort.via (k:=51) (u:=11287787476582+108452942008704*t)
  · rw [(pX t).1]; omega
  · rw [(pY t).1]; omega
  have h := Base0A11Cut205.transferViaB (88185839660+847288609443*t)
    (by rw [show Base0A11Cut205.b (88185839660+847288609443*t)=12698760911155+122009559759792*t by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(11287787476582+108452942008704*t)=Base0A11Cut205.a (88185839660+847288609443*t) by unfold Base0A11Cut205.a; omega]
  exact h
theorem transfer1 (t : Nat) (ext : Anchors) : Transfer (549900416529057448021+1992248359960631574528*t) := by
  rw [show (549900416529057448021+1992248359960631574528*t)=51838326538899554389+498062089990157893632*(1+4*t) by omega]
  apply fromB
  rw [show 12698760911155+122009559759792*(1+4*t)=134708320670947+488038239039168*t by omega]
  rw [show (134708320670947+488038239039168*t)=547+576*(233868612275+847288609443*t) by omega]
  apply via547
  · rw [show 93499+98304*(233868612275+847288609443*t)=22990220061175099+83291859462684672*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 4487995+4718592*(233868612275+847288609443*t)=1103530562936404795+3998009254208864256*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 631123+663552*(233868612275+847288609443*t)=155183985412931923+562220051373121536*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 70123+73728*(233868612275+847288609443*t)=17242665045881323+62468894597013504*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 420741+442368*(233868612275+847288609443*t)=103455990275287941+374813367582081024*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 2243955+2359296*(233868612275+847288609443*t)=551765281468202355+1999004627104432128*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 140241+147456*(233868612275+847288609443*t)=34485330091762641+124937789194027008*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 3786525+3981312*(233868612275+847288609443*t)=931103912477591325+3373320308238729216*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show 1682899+1769472*(233868612275+847288609443*t)=413823961101151699+1499253470328324096*t by omega]
    exact payOutside (a:=549900416529057448021) (d:=1992248359960631574528) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
#print axioms transfer1
end GapSeven205WidePilot
