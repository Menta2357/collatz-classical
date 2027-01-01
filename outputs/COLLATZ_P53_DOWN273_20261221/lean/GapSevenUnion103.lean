import GapSevenUnion
import GapSevenExit103Net
namespace GapSevenUnion103
open Lean
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Base0Variable620 (Path)
open Phase51RouteBooks GapSevenExit103
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
local elab "exitbook " p:str : term =>
  let nm := Name.str (Name.num (Name.str (Name.str Name.anonymous "_private") "GapSevenExit103") 0) "GapSevenExit103"
  return mkConst (Name.str nm p.getString)

private theorem give {j : Nat} (ih : Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → Transfer j) (hf : P53Flex.FlexSafe j)
    (n : ∀ m r, (m,r) ∈ Phase1107DoubleWide.masks → j%m≠r) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ih live (fun h => n 2048 1137 (by decide) (Dual51.addedPhase h))
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h




private theorem a85 {j : Nat} (h : Joint73_1107_85.Cut85 j) : j%2048=85 := by
  obtain ⟨r, mem, t, rfl⟩ := h
  have hc : Joint73_1107_85.rows.all (fun r => decide (r.a%2048=85 ∧ r.d%2048=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%2048=85 ∧ r.d%2048=0)
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
private theorem q0 {j : Nat} (h : Phase1107AdaptiveNet.Cut j) : j%16384=1107 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107AdaptiveDirect.rows.all (fun r => decide (r.a%16384=1107 ∧ r.d%16384=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%16384=1107 ∧ r.d%16384=0)
  unfold Phase1107AdaptiveNet.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
private theorem q1 {j : Nat} (h : Phase1107OvertakeNet.Cut j) : j%16384=1107 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107OvertakeNet.rows.all (fun r => decide (r.a%16384=1107 ∧ r.d%16384=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%16384=1107 ∧ r.d%16384=0)
  unfold Phase1107OvertakeNet.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
private theorem q2 {j : Nat} (h : Phase1107Bridge85Net.Cut j) : j%16384=1107 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107Bridge85Net.rows.all (fun r => decide (r.a%16384=1107 ∧ r.d%16384=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%16384=1107 ∧ r.d%16384=0)
  unfold Phase1107Bridge85Net.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
private theorem q3 {j : Nat} (h : Phase1107Reuse85Net.Cut j) : j%16384=1107 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107Reuse85Net.rows.all (fun r => decide (r.a%16384=1107 ∧ r.d%16384=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%16384=1107 ∧ r.d%16384=0)
  unfold Phase1107Reuse85Net.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp
private theorem q4 {j : Nat} (h : Phase1107Early412Net.Cut j) : j%16384=1107 := by
  obtain ⟨r,mem,t,rfl,_⟩ := h
  have hc : Phase1107Early412Net.rows.all (fun r => decide (r.a%16384=1107 ∧ r.d%16384=0))=true := by decide +kernel
  obtain ⟨hb,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp hc r mem) :
     r.a%16384=1107 ∧ r.d%16384=0)
  unfold Phase1107Early412Net.val
  rw [Nat.add_mod,Nat.mul_mod,hb,hd]
  simp

private theorem shadow {j : Nat} (h : Phase85ShadowNet.Cut j) : j%2048=85 := by
  obtain ⟨t,rfl⟩ := h
  unfold Phase85ShadowNet.b
  omega
private theorem d85 {j : Nat} (h : Every85Net.Cut j) : j%2048=85 := by
  obtain ⟨q,rfl,_,_⟩ := h
  unfold Phase85Physical.a
  omega
private theorem d1107 {j : Nat} (h : Every1107Net.Cut j) : j%16384=1107 := by
  obtain ⟨q,rfl,_,_,_⟩ := h
  unfold Phase1107Physical.a
  omega
private theorem newPh {j : Nat} (h : GapSevenPortNet.Cut j) : j%2048=85 ∨ j%16384=1107 := by
  rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  all_goals omega


private theorem wide {j : Nat} (h : Phase1107GuardedCandidate.Cut j) : j%16384=1107 := by
  obtain ⟨t,rfl,_⟩ := h
  unfold Phase1107GuardedCandidate.a
  omega

def Cut (n : Nat) : Prop :=
  (∃ t : Nat, n=857298112694858022997+7968993439842526298112*t) ∨
  (∃ t : Nat, n=4841794832616121172053+7968993439842526298112*t) ∨
  (∃ t : Nat, n=27766715135761611360879699+87042659012253300578844672*t) ∨
  (∃ t : Nat, n=71288044641888261650302035+87042659012253300578844672*t)

private theorem cutPh {j : Nat} (h : Cut j) : j%2048=85 ∨ j%16384=1107 := by
  rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  all_goals omega

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j →
    ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j →
    ¬Phase1107Reuse85Net.Cut j → ¬Phase1107Early412Net.Cut j → ¬Every1107Net.Cut j →
    ¬Every85Net.Cut j → ¬GapSevenPortNet.Cut j → ¬Cut j → Transfer j

private theorem leafFrom (ext : Exterior) {j : Nat}
    (h73 : j%2048≠73) (h85 : j%2048≠85) (h11 : j%16384≠1107)
    (hl : Live j) (ha : ¬R107Adaptive.Added135 j) (h51 : j%2048≠51)
    (h1569 : j%2048≠1569) (hr : ¬Phase829.Removed j) : Transfer j :=
  ext j hl ha h51 h1569 hr h73
    (fun h => h11 (wide h))
    (fun h => h85 (a85 h)) (fun h => h11 (q0 h)) (fun h => h85 (shadow h))
    (fun h => h11 (q1 h)) (fun h => h11 (q2 h)) (fun h => h11 (q3 h))
    (fun h => h11 (q4 h)) (fun h => h11 (d1107 h)) (fun h => h85 (d85 h))
    (fun h => (newPh h).elim h85 h11) (fun h => (cutPh h).elim h85 h11)

private theorem paid {b d : Nat} (ext : Exterior) (t : Nat)
    (hf : P53Flex.AffineFlex b d) (hm : Phase1107DoubleWide.MaskOK b d=true)
    (h73 : b%Nat.gcd d 2048≠73%Nat.gcd d 2048)
    (h85 : b%Nat.gcd d 2048≠85%Nat.gcd d 2048)
    (h11 : b%Nat.gcd d 16384≠1107%Nat.gcd d 16384) : Transfer (b+d*t) :=
  give (leafFrom ext (P53Three.affineAvoid h73) (P53Three.affineAvoid h85) (P53Three.affineAvoid h11))
    (P53Flex.affineFlex b d t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
private theorem close85_51 (ext : Exterior) (t : Nat) : Transfer (857298112694858022997+7968993439842526298112*t) := by
  apply GapSevenPort.via (k:=51) (u:=186676529631283+1735247072139264*t)
  · rw [((exitbook "p85_51X") t).1]; omega
  · rw [((exitbook "p85_51Y") t).1]; omega
  · rw [show 1+2*(186676529631283+1735247072139264*t)=103+128*(2916820775488+27113235502176*t) by omega]
    apply collapse
    rw [show 51+64*(2916820775488+27113235502176*t)=r2_a (30383549744+282429536481*t) by unfold r2_a; omega]
    apply via51
    · rw [show r2_s1 (30383549744+282429536481*t)=191156766342434737+1776893001870606336*t by unfold r2_s1; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s2 (30383549744+282429536481*t)=2293881196109216851+21322716022447276032*t by unfold r2_s2; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s3 (30383549744+282429536481*t)=573470299027304203+5330679005611819008*t by unfold r2_s3; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s4 (30383549744+282429536481*t)=120966391201071961+1124440102746243072*t by unfold r2_s4; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s5 (30383549744+282429536481*t)=13440710133452439+124937789194027008*t by unfold r2_s5; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s6 (30383549744+282429536481*t)=71683787378413011+666334875701477376*t by unfold r2_s6; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
private theorem close85_1075 (ext : Exterior) (t : Nat) : Transfer (4841794832616121172053+7968993439842526298112*t) := by
  apply GapSevenPort.via (k:=51) (u:=1054300065700915+1735247072139264*t)
  · rw [((exitbook "p85_1075X") t).1]; omega
  · rw [((exitbook "p85_1075Y") t).1]; omega
  · rw [show 1+2*(1054300065700915+1735247072139264*t)=103+128*(16473438526576+27113235502176*t) by omega]
    apply collapse
    rw [show 51+64*(16473438526576+27113235502176*t)=7219+18432*(57199439328+94143178827*t) by omega]
    apply via1075
    · rw [show 924169+2359296*(57199439328+94143178827*t)=134950408409717257+222111625233825792*t by omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show 519841+1327104*(57199439328+94143178827*t)=75909604730465953+124937789194027008*t by omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show 57759+147456*(57199439328+94143178827*t)=8434400525607327+13881976577114112*t by omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
private theorem close1107_51 (ext : Exterior) (t : Nat) : Transfer (27766715135761611360879699+87042659012253300578844672*t) := by
  apply GapSevenPort.via (k:=66) (u:=44837221734842419+140555012843280384*t)
  · rw [((exitbook "p1107_51X") t).1]; omega
  · rw [((exitbook "p1107_51Y") t).1]; omega
  · rw [show 1+2*(44837221734842419+140555012843280384*t)=103+128*(700581589606912+2196172075676256*t) by omega]
    apply collapse
    rw [show 51+64*(700581589606912+2196172075676256*t)=r2_a (7297724891738+22876792454961*t) by unfold r2_a; omega]
    apply via51
    · rw [show r2_s1 (7297724891738+22876792454961*t)=45913315056478638001+143928333151519113216*t by unfold r2_s1; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s2 (7297724891738+22876792454961*t)=550959780677743656019+1727139997818229358592*t by unfold r2_s2; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s3 (7297724891738+22876792454961*t)=137739945169435913995+431784999454557339648*t by unfold r2_s3; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s4 (7297724891738+22876792454961*t)=29054519684177888089+91079648322445688832*t by unfold r2_s4; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s5 (7297724891738+22876792454961*t)=3228279964908654231+10119960924716187648*t by unfold r2_s5; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show r2_s6 (7297724891738+22876792454961*t)=17217493146179489235+53973124931819667456*t by unfold r2_s6; omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
private theorem close1107_1075 (ext : Exterior) (t : Nat) : Transfer (71288044641888261650302035+87042659012253300578844672*t) := by
  apply GapSevenPort.via (k:=66) (u:=115114728156482611+140555012843280384*t)
  · rw [((exitbook "p1107_1075X") t).1]; omega
  · rw [((exitbook "p1107_1075Y") t).1]; omega
  · rw [show 1+2*(115114728156482611+140555012843280384*t)=103+128*(1798667627445040+2196172075676256*t) by omega]
    apply collapse
    rw [show 51+64*(1798667627445040+2196172075676256*t)=7219+18432*(6245373706406+7625597484987*t) by omega]
    apply via1075
    · rw [show 924169+2359296*(6245373706406+7625597484987*t)=14734685204029774345+17991041643939889152*t by omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show 519841+1327104*(6245373706406+7625597484987*t)=8288260427266748065+10119960924716187648*t by omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show 57759+147456*(6245373706406+7625597484987*t)=920917825251860895+1124440102746243072*t by omega]
      exact paid ext t (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h n hl ha h51 h1569 hr _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h n hl ha h51 h1569 hr
  · intro ext
    apply GapSevenUnion.remaining_iff.mpr
    intro n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew
    by_cases h : Cut n
    · rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
      · exact close85_51 ext t
      · exact close85_1075 ext t
      · exact close1107_51 ext t
      · exact close1107_1075 ext t
    · exact ext n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew h

theorem collatz_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff

#print axioms remaining_iff
#print axioms collatz_iff_exterior
end GapSevenUnion103

