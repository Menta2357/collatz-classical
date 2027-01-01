import GapSeven205PortEnvelope
import GapSeven205WidePilot
import GapSeven205PeriodicPay
import GapSeven205ExteriorCompose
import GapSeven205ExteriorOther
import GapSeven205ExteriorChunk
import GapSeven205ExteriorA
import GapSeven205ExteriorB
import GapSeven205ExteriorC
import GapSeven205ExteriorD
import GapSeven205ExteriorE
import GapSeven205ExteriorF
namespace GapSeven205Book85_21
open Lean
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205ExteriorBase GapSeven205PeriodicPay
open GapSeven205PortEnvelope (Mod3Anchors)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
local elab "mkanchors" : term =>
  let pre := Name.num (Name.str (Name.str Name.anonymous "_private") "GapSeven205Union") 0
  return mkConst (Name.str (Name.str pre "GapSeven205Union") "anchors")
local elab "aux205(" p:str ")" : term =>
  let pre := Name.num (Name.str (Name.str Name.anonymous "_private") "GapSeven205ExteriorBase") 0
  return mkConst (Name.str (Name.str pre "GapSeven205ExteriorBase") p.getString)
private theorem divEq (t n : Nat) : t=t%n+n*(t/n) := (Nat.mod_add_div t n).symm
local elab "oldFrom(" m:str "," p:str ")" : term =>
  let pre := Name.num (Name.str (Name.str Name.anonymous "_private") m.getString) 0
  return mkConst (Name.str (Name.str pre m.getString) p.getString)

private theorem fromB85_21 (t : Nat) (lb : Transfer (12698760911155+122009559759792*t)) : Transfer (51838326538899554389+498062089990157893632*t) :=
  GapSeven205WidePilot.fromB t lb

private theorem lane85_21_0 (t : Nat)  (h : Anchors) : Transfer (51838326538899554389+1992248359960631574528*t) := by
  by_cases ht0 : t%32=20
  · have eq : t=20+32*(t/32) := by have z := divEq t 32; omega
    rw [eq,show (51838326538899554389+1992248359960631574528*(20+32*(t/32)))=(39896805525751531044949+63751947518740210384896*(t/32)) by omega]
    exact GapSeven205ExteriorCompose.transfer51 (t/32) h
  ·
    by_cases ht1 : t%32=4
    · have eq : t=4+32*(t/32) := by have z := divEq t 32; omega
      rw [eq,show (51838326538899554389+1992248359960631574528*(4+32*(t/32)))=(8020831766381425852501+63751947518740210384896*(t/32)) by omega]
      exact GapSeven205ExteriorCompose.transfer1075 (t/32) h
    · rw [show (51838326538899554389+1992248359960631574528*t)=(51838326538899554389+498062089990157893632*(0+4*t)) by omega]
      apply fromB85_21
      rw [show (12698760911155+122009559759792*(0+4*t))=(12698760911155+488038239039168*t) by omega]
      exact periodic (a:=51838326538899554389) (d:=1992248359960631574528) (f:=32) (skip:=[20,4]) h t (by decide) (by decide +kernel) (by simp [ht0,ht1])
private theorem lane85_21_1 (t : Nat)  (h : Anchors) : Transfer (549900416529057448021+1992248359960631574528*t) := by
  rw [show (549900416529057448021+1992248359960631574528*t)=51838326538899554389+498062089990157893632*(1+4*t) by omega]
  apply fromB85_21
  rw [show (12698760911155+122009559759792*(1+4*t))=(134708320670947+488038239039168*t) by omega]
  rw [show (134708320670947+488038239039168*t)=547+576*(233868612275+847288609443*t) by omega]
  apply GapSeven205WidePilot.via547
  · rw [show (93499+98304*(233868612275+847288609443*t))=(22990220061175099+83291859462684672*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (4487995+4718592*(233868612275+847288609443*t))=(1103530562936404795+3998009254208864256*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (631123+663552*(233868612275+847288609443*t))=(155183985412931923+562220051373121536*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (70123+73728*(233868612275+847288609443*t))=(17242665045881323+62468894597013504*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (420741+442368*(233868612275+847288609443*t))=(103455990275287941+374813367582081024*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (2243955+2359296*(233868612275+847288609443*t))=(551765281468202355+1999004627104432128*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (140241+147456*(233868612275+847288609443*t))=(34485330091762641+124937789194027008*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (3786525+3981312*(233868612275+847288609443*t))=(931103912477591325+3373320308238729216*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
  · rw [show (1682899+1769472*(233868612275+847288609443*t))=(413823961101151699+1499253470328324096*t) by omega]
    exact direct (a:=549900416529057448021) (d:=1992248359960631574528) h t (by decide +kernel)
private theorem rare85_21 (z : Nat) (h : Anchors) : Transfer (256717880430739+488038239039168*(79169533+268435456*z)) := by
  rw [show (256717880430739+488038239039168*(79169533+268435456*z))=11239179347+17179869184*(2249013616679+7625597484987*z) by omega]
  apply GapSeven205WideRare.doubleWideFrom
  · rw [show (1778073289+2717908992*(2249013616679+7625597484987*z))=(6112614331904073350857+20725679973818752303104*z) by omega]
    exact direct (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) h z (by decide +kernel)
  · rw [show (562593499+859963392*(2249013616679+7625597484987*z))=(1934069378454023208667+6557734679216089595904*z) by omega]
    exact direct (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) h z (by decide +kernel)
  · rw [show (3086931+4718592*(2249013616679+7625597484987*z))=(10612177659555682899+35982083287879778304*z) by omega]
    exact direct (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) h z (by decide +kernel)
  · rw [show (83347185+127401984*(2249013616679+7625597484987*z))=(286528796808003438321+971516248772754014208*z) by omega]
    exact direct (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) h z (by decide +kernel)
private theorem lane85_21_2 (t : Nat) (ext : Mod3Anchors) (h : Anchors) : Transfer (1047962506519215341653+1992248359960631574528*t) := by
  rw [show (1047962506519215341653+1992248359960631574528*t)=51838326538899554389+498062089990157893632*(2+4*t) by omega]
  apply fromB85_21
  rw [show (12698760911155+122009559759792*(2+4*t))=(256717880430739+488038239039168*t) by omega]
  by_cases ht : t%268435456=79169533
  · have e : t=79169533+268435456*(t/268435456) := by have w := divEq t 268435456; omega
    rw [e]
    exact rare85_21 (t/268435456) h
  · have hn := fun hc => ht ((GapSeven205WideAllCuts.cut85_21 t).mp hc)
    have leaf := ext (256717880430739+488038239039168*t) (by omega) (by omega) (by omega) hn
    let B : Nat := 256717880430739
    let D : Nat := 488038239039168
    exact aux205("give") leaf
      (P53Flex.affineFlex B D t (by unfold P53Flex.AffineFlex B D; decide +kernel))
      (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp
        (show GapSeven205Compose.masks.all (fun p => decide (B % Nat.gcd D p.1 ≠ p.2 % Nat.gcd D p.1))=true by decide +kernel) (m,r) mem)))
      (aux205("retain") t (by decide +kernel))
private theorem lane85_21_3 (t : Nat)  (h : Anchors) : Transfer (1546024596509373235285+1992248359960631574528*t) := by
  by_cases ht : t%16=13
  · have e : t=13+16*(t/16) := by have w := divEq t 16; omega
    rw [e,show (1546024596509373235285+1992248359960631574528*(13+16*(t/16)))=(27445253275997583704149+31875973759370105192448*(t/16)) by omega]
    exact GapSeven205ExteriorCompose.transfer7 (t/16) h
  · rw [show (1546024596509373235285+1992248359960631574528*t)=51838326538899554389+498062089990157893632*(3+4*t) by omega]
    apply fromB85_21
    rw [show (12698760911155+122009559759792*(3+4*t))=259+576*(657512916997+847288609443*t) by omega]
    apply GapSeven205Compose.via259
    · rw [show (519+1152*(657512916997+847288609443*t))=(757454880381063+976076478078336*t) by omega]
      exact periodic (a:=1546024596509373235285) (d:=1992248359960631574528) (f:=16) (skip:=[13]) h t (by decide) (by decide +kernel) (by simp [ht])
    · rw [show (9355+20736*(657512916997+847288609443*t))=(13634187846859147+17569376605410048*t) by omega]
      exact direct (a:=1546024596509373235285) (d:=1992248359960631574528) h t (by decide +kernel)
    · rw [show (7185241+15925248*(657512916997+847288609443*t))=(10471056266387825497+13493281232954916864*t) by omega]
      exact direct (a:=1546024596509373235285) (d:=1992248359960631574528) h t (by decide +kernel)
    · rw [show (168403+373248*(657512916997+847288609443*t))=(245415381243464659+316248778897380864*t) by omega]
      exact direct (a:=1546024596509373235285) (d:=1992248359960631574528) h t (by decide +kernel)
    · rw [show (88699+196608*(657512916997+847288609443*t))=(129272299585034875+166583718925369344*t) by omega]
      exact direct (a:=1546024596509373235285) (d:=1992248359960631574528) h t (by decide +kernel)
    · rw [show (1419193+3145728*(657512916997+847288609443*t))=(2068356793360558009+2665339502805909504*t) by omega]
      exact direct (a:=1546024596509373235285) (d:=1992248359960631574528) h t (by decide +kernel)
theorem transfer85_21 (t : Nat) (h : Anchors) (ext : Mod3Anchors) : Transfer (51838326538899554389+498062089990157893632*t) := by
  have v : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases v with v0 | v1 | v2 | v3
  · have e : t=0+4*(t/4) := by have z := divEq t 4; omega
    rw [e,show (51838326538899554389+498062089990157893632*(0+4*(t/4)))=(51838326538899554389+1992248359960631574528*(t/4)) by omega]
    exact lane85_21_0 (t/4) h
  · have e : t=1+4*(t/4) := by have z := divEq t 4; omega
    rw [e,show (51838326538899554389+498062089990157893632*(1+4*(t/4)))=(549900416529057448021+1992248359960631574528*(t/4)) by omega]
    exact lane85_21_1 (t/4) h
  · have e : t=2+4*(t/4) := by have z := divEq t 4; omega
    rw [e,show (51838326538899554389+498062089990157893632*(2+4*(t/4)))=(1047962506519215341653+1992248359960631574528*(t/4)) by omega]
    exact lane85_21_2 (t/4) ext h
  · have e : t=3+4*(t/4) := by have z := divEq t 4; omega
    rw [e,show (51838326538899554389+498062089990157893632*(3+4*(t/4)))=(1546024596509373235285+1992248359960631574528*(t/4)) by omega]
    exact lane85_21_3 (t/4) h
#print axioms transfer85_21

end GapSeven205Book85_21
