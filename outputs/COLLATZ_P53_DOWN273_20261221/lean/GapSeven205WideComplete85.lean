import GapSeven205WideLane2
import GapSeven205ExteriorCompose
namespace GapSeven205WideComplete85
open Lean
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205ExteriorBase
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
local elab "mkanchors" : term =>
  return mkConst (Name.str (Name.num (Name.str (Name.str Name.anonymous "_private") "GapSeven205Union") 0 |>.str "GapSeven205Union") "anchors")

private theorem coverNat (t m : Nat) : t = t%m+m*(t/m) := (Nat.mod_add_div t m).symm
private theorem lane0 (t : Nat) (h : Anchors) : Transfer (51838326538899554389+1992248359960631574528*t) := by
  have cases : t%32=0 ∨ t%32=1 ∨ t%32=2 ∨ t%32=3 ∨ t%32=4 ∨ t%32=5 ∨ t%32=6 ∨ t%32=7 ∨ t%32=8 ∨ t%32=9 ∨ t%32=10 ∨ t%32=11 ∨ t%32=12 ∨ t%32=13 ∨ t%32=14 ∨ t%32=15 ∨ t%32=16 ∨ t%32=17 ∨ t%32=18 ∨ t%32=19 ∨ t%32=20 ∨ t%32=21 ∨ t%32=22 ∨ t%32=23 ∨ t%32=24 ∨ t%32=25 ∨ t%32=26 ∨ t%32=27 ∨ t%32=28 ∨ t%32=29 ∨ t%32=30 ∨ t%32=31 := by omega
  rcases cases with r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r29 | r30 | r31
  · have eq : t = 0+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(0+32*(t/32)))=(51838326538899554389+63751947518740210384896*(t/32)) by omega]
    rw [show (51838326538899554389+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(0+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(0+32*(t/32)))) = (12698760911155+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=51838326538899554389) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 1+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(1+32*(t/32)))=(2044086686499531128917+63751947518740210384896*(t/32)) by omega]
    rw [show (2044086686499531128917+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(1+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(1+32*(t/32)))) = (500736999950323+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=2044086686499531128917) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 2+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(2+32*(t/32)))=(4036335046460162703445+63751947518740210384896*(t/32)) by omega]
    rw [show (4036335046460162703445+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(2+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(2+32*(t/32)))) = (988775238989491+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=4036335046460162703445) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 3+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(3+32*(t/32)))=(6028583406420794277973+63751947518740210384896*(t/32)) by omega]
    rw [show (6028583406420794277973+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(3+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(3+32*(t/32)))) = (1476813478028659+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=6028583406420794277973) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 4+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(4+32*(t/32)))=(8020831766381425852501+63751947518740210384896*(t/32)) by omega]
    exact GapSeven205ExteriorCompose.transfer1075 (t/32) h
  · have eq : t = 5+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(5+32*(t/32)))=(10013080126342057427029+63751947518740210384896*(t/32)) by omega]
    rw [show (10013080126342057427029+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(5+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(5+32*(t/32)))) = (2452889956106995+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=10013080126342057427029) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 6+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(6+32*(t/32)))=(12005328486302689001557+63751947518740210384896*(t/32)) by omega]
    rw [show (12005328486302689001557+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(6+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(6+32*(t/32)))) = (2940928195146163+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=12005328486302689001557) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 7+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(7+32*(t/32)))=(13997576846263320576085+63751947518740210384896*(t/32)) by omega]
    rw [show (13997576846263320576085+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(7+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(7+32*(t/32)))) = (3428966434185331+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=13997576846263320576085) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 8+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(8+32*(t/32)))=(15989825206223952150613+63751947518740210384896*(t/32)) by omega]
    rw [show (15989825206223952150613+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(8+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(8+32*(t/32)))) = (3917004673224499+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=15989825206223952150613) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 9+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(9+32*(t/32)))=(17982073566184583725141+63751947518740210384896*(t/32)) by omega]
    rw [show (17982073566184583725141+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(9+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(9+32*(t/32)))) = (4405042912263667+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=17982073566184583725141) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 10+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(10+32*(t/32)))=(19974321926145215299669+63751947518740210384896*(t/32)) by omega]
    rw [show (19974321926145215299669+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(10+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(10+32*(t/32)))) = (4893081151302835+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=19974321926145215299669) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 11+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(11+32*(t/32)))=(21966570286105846874197+63751947518740210384896*(t/32)) by omega]
    rw [show (21966570286105846874197+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(11+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(11+32*(t/32)))) = (5381119390342003+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=21966570286105846874197) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 12+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(12+32*(t/32)))=(23958818646066478448725+63751947518740210384896*(t/32)) by omega]
    rw [show (23958818646066478448725+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(12+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(12+32*(t/32)))) = (5869157629381171+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=23958818646066478448725) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 13+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(13+32*(t/32)))=(25951067006027110023253+63751947518740210384896*(t/32)) by omega]
    rw [show (25951067006027110023253+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(13+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(13+32*(t/32)))) = (6357195868420339+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=25951067006027110023253) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 14+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(14+32*(t/32)))=(27943315365987741597781+63751947518740210384896*(t/32)) by omega]
    rw [show (27943315365987741597781+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(14+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(14+32*(t/32)))) = (6845234107459507+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=27943315365987741597781) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 15+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(15+32*(t/32)))=(29935563725948373172309+63751947518740210384896*(t/32)) by omega]
    rw [show (29935563725948373172309+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(15+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(15+32*(t/32)))) = (7333272346498675+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=29935563725948373172309) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 16+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(16+32*(t/32)))=(31927812085909004746837+63751947518740210384896*(t/32)) by omega]
    rw [show (31927812085909004746837+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(16+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(16+32*(t/32)))) = (7821310585537843+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=31927812085909004746837) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 17+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(17+32*(t/32)))=(33920060445869636321365+63751947518740210384896*(t/32)) by omega]
    rw [show (33920060445869636321365+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(17+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(17+32*(t/32)))) = (8309348824577011+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=33920060445869636321365) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 18+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(18+32*(t/32)))=(35912308805830267895893+63751947518740210384896*(t/32)) by omega]
    rw [show (35912308805830267895893+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(18+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(18+32*(t/32)))) = (8797387063616179+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=35912308805830267895893) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 19+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(19+32*(t/32)))=(37904557165790899470421+63751947518740210384896*(t/32)) by omega]
    rw [show (37904557165790899470421+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(19+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(19+32*(t/32)))) = (9285425302655347+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=37904557165790899470421) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 20+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(20+32*(t/32)))=(39896805525751531044949+63751947518740210384896*(t/32)) by omega]
    exact GapSeven205ExteriorCompose.transfer51 (t/32) h
  · have eq : t = 21+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(21+32*(t/32)))=(41889053885712162619477+63751947518740210384896*(t/32)) by omega]
    rw [show (41889053885712162619477+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(21+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(21+32*(t/32)))) = (10261501780733683+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=41889053885712162619477) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 22+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(22+32*(t/32)))=(43881302245672794194005+63751947518740210384896*(t/32)) by omega]
    rw [show (43881302245672794194005+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(22+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(22+32*(t/32)))) = (10749540019772851+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=43881302245672794194005) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 23+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(23+32*(t/32)))=(45873550605633425768533+63751947518740210384896*(t/32)) by omega]
    rw [show (45873550605633425768533+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(23+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(23+32*(t/32)))) = (11237578258812019+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=45873550605633425768533) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 24+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(24+32*(t/32)))=(47865798965594057343061+63751947518740210384896*(t/32)) by omega]
    rw [show (47865798965594057343061+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(24+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(24+32*(t/32)))) = (11725616497851187+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=47865798965594057343061) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 25+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(25+32*(t/32)))=(49858047325554688917589+63751947518740210384896*(t/32)) by omega]
    rw [show (49858047325554688917589+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(25+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(25+32*(t/32)))) = (12213654736890355+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=49858047325554688917589) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 26+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(26+32*(t/32)))=(51850295685515320492117+63751947518740210384896*(t/32)) by omega]
    rw [show (51850295685515320492117+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(26+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(26+32*(t/32)))) = (12701692975929523+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=51850295685515320492117) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 27+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(27+32*(t/32)))=(53842544045475952066645+63751947518740210384896*(t/32)) by omega]
    rw [show (53842544045475952066645+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(27+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(27+32*(t/32)))) = (13189731214968691+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=53842544045475952066645) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 28+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(28+32*(t/32)))=(55834792405436583641173+63751947518740210384896*(t/32)) by omega]
    rw [show (55834792405436583641173+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(28+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(28+32*(t/32)))) = (13677769454007859+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=55834792405436583641173) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 29+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(29+32*(t/32)))=(57827040765397215215701+63751947518740210384896*(t/32)) by omega]
    rw [show (57827040765397215215701+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(29+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(29+32*(t/32)))) = (14165807693047027+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=57827040765397215215701) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 30+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(30+32*(t/32)))=(59819289125357846790229+63751947518740210384896*(t/32)) by omega]
    rw [show (59819289125357846790229+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(30+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(30+32*(t/32)))) = (14653845932086195+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=59819289125357846790229) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 31+32*(t/32) := by have z := coverNat t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(31+32*(t/32)))=(61811537485318478364757+63751947518740210384896*(t/32)) by omega]
    rw [show (61811537485318478364757+63751947518740210384896*(t/32))=(51838326538899554389+498062089990157893632*(4*(31+32*(t/32)))) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(4*(31+32*(t/32)))) = (15141884171125363+15617223649253376*(t/32)) by omega]
    exact payOutside (a:=61811537485318478364757) (d:=63751947518740210384896) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem first259 (t : Nat) (h : Anchors) (hx : t%16≠13) : Transfer (757454880381063+976076478078336*t) := by
  have cases : t%16=0 ∨ t%16=1 ∨ t%16=2 ∨ t%16=3 ∨ t%16=4 ∨ t%16=5 ∨ t%16=6 ∨ t%16=7 ∨ t%16=8 ∨ t%16=9 ∨ t%16=10 ∨ t%16=11 ∨ t%16=12 ∨ t%16=13 ∨ t%16=14 ∨ t%16=15 := by omega
  rcases cases with r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  · have eq : t = 0+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(0+16*(t/16)))=(757454880381063+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=1546024596509373235285) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 1+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(1+16*(t/16)))=(1733531358459399+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=3538272956470004809813) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 2+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(2+16*(t/16)))=(2709607836537735+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=5530521316430636384341) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 3+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(3+16*(t/16)))=(3685684314616071+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=7522769676391267958869) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 4+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(4+16*(t/16)))=(4661760792694407+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=9515018036351899533397) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 5+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(5+16*(t/16)))=(5637837270772743+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=11507266396312531107925) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 6+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(6+16*(t/16)))=(6613913748851079+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=13499514756273162682453) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 7+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(7+16*(t/16)))=(7589990226929415+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=15491763116233794256981) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 8+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(8+16*(t/16)))=(8566066705007751+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=17484011476194425831509) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 9+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(9+16*(t/16)))=(9542143183086087+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=19476259836155057406037) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 10+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(10+16*(t/16)))=(10518219661164423+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=21468508196115688980565) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 11+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(11+16*(t/16)))=(11494296139242759+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=23460756556076320555093) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 12+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(12+16*(t/16)))=(12470372617321095+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=25453004916036952129621) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · exact False.elim (hx r13)
  · have eq : t = 14+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(14+16*(t/16)))=(14422525573477767+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=29437501635958215278677) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t = 15+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (757454880381063+976076478078336*(15+16*(t/16)))=(15398602051556103+15617223649253376*(t/16)) by omega]
    exact payOutside (a:=31429749995918846853205) (d:=31875973759370105192448) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem lane3 (t : Nat) (h : Anchors) : Transfer (1546024596509373235285+1992248359960631574528*t) := by
  by_cases ht : t%16=13
  · have eq : t = 13+16*(t/16) := by have z := coverNat t 16; omega
    rw [eq,show (1546024596509373235285+1992248359960631574528*(13+16*(t/16)))=(27445253275997583704149+31875973759370105192448*(t/16)) by omega]
    exact GapSeven205ExteriorCompose.transfer7 (t/16) h
  · rw [show (1546024596509373235285+1992248359960631574528*t)=(51838326538899554389+498062089990157893632*(3+4*t)) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show (12698760911155+122009559759792*(3+4*t))=259+576*(657512916997+847288609443*t) by omega]
    apply GapSeven205Compose.via259
    · rw [show 519+1152*(657512916997+847288609443*t)=(757454880381063+976076478078336*t) by omega]
      exact first259 t h ht
    · rw [show 9355+20736*(657512916997+847288609443*t)=(13634187846859147+17569376605410048*t) by omega]
      exact payOutside (a:=1546024596509373235285) (d:=1992248359960631574528) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 7185241+15925248*(657512916997+847288609443*t)=(10471056266387825497+13493281232954916864*t) by omega]
      exact payOutside (a:=1546024596509373235285) (d:=1992248359960631574528) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 168403+373248*(657512916997+847288609443*t)=(245415381243464659+316248778897380864*t) by omega]
      exact payOutside (a:=1546024596509373235285) (d:=1992248359960631574528) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 88699+196608*(657512916997+847288609443*t)=(129272299585034875+166583718925369344*t) by omega]
      exact payOutside (a:=1546024596509373235285) (d:=1992248359960631574528) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 1419193+3145728*(657512916997+847288609443*t)=(2068356793360558009+2665339502805909504*t) by omega]
      exact payOutside (a:=1546024596509373235285) (d:=1992248359960631574528) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
theorem transfer (t : Nat) (ext : GapSeven205Union.Exterior) :
    Transfer (51838326538899554389+498062089990157893632*t) := by
  have h := mkanchors ext
  have cases : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases cases with r0 | r1 | r2 | r3
  · have eq : t=0+4*(t/4) := by have z := coverNat t 4; omega
    rw [eq,show (51838326538899554389+498062089990157893632*(0+4*(t/4)))=(51838326538899554389+1992248359960631574528*(t/4)) by omega]
    exact lane0 (t/4) h
  · have eq : t=1+4*(t/4) := by have z := coverNat t 4; omega
    rw [eq,show (51838326538899554389+498062089990157893632*(1+4*(t/4)))=(549900416529057448021+1992248359960631574528*(t/4)) by omega]
    exact GapSeven205WidePilot.transfer1 (t/4) h
  · have eq : t=2+4*(t/4) := by have z := coverNat t 4; omega
    rw [eq,show (51838326538899554389+498062089990157893632*(2+4*(t/4)))=(1047962506519215341653+1992248359960631574528*(t/4)) by omega]
    exact GapSeven205WideLane2.transfer2 (t/4) ext
  · have eq : t=3+4*(t/4) := by have z := coverNat t 4; omega
    rw [eq,show (51838326538899554389+498062089990157893632*(3+4*(t/4)))=(1546024596509373235285+1992248359960631574528*(t/4)) by omega]
    exact lane3 (t/4) h
#print axioms transfer
end GapSeven205WideComplete85
