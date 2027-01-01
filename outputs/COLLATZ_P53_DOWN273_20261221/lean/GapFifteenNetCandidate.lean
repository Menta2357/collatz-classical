import GapSeven205PortUnion
import GapFifteenExactControls
namespace GapFifteenNetCandidate
open Lean
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
set_option maxHeartbeats 150000000

local elab "path15 " p:str : term =>
  let nm := Name.num (Name.str (Name.str Name.anonymous "_private") "GapFifteenControl") 0
  return mkConst (Name.str (Name.str nm "GapFifteenControl") p.getString)

def Meets (q : Nat) : Prop :=
  ∃ h, GapSelector.run h (1079+6561*q)=GapSelector.run h (121+729*q)

def origin85 (s : Nat) : Nat := 32382776148659011669+62257761248769736704*s
def cut85 (n : Nat) : Prop := ∃ s, n=origin85 s ∧ Meets (146903008945+282429536481*s)

theorem close85 {n : Nat} (hc : cut85 n) : Transfer n := by
  obtain ⟨s,rfl,h,eq⟩ := hc
  unfold origin85
  apply GapSevenPort.via (k:=51) (u:=7+48*(146903008945+282429536481*s))
  · rw [((path15 "paX") s).1]; omega
  · rw [((path15 "paY") s).1]; omega
  rw [show 1+2*(7+48*(146903008945+282429536481*s))=15+96*(146903008945+282429536481*s) by omega]
  exact GapFifteenControl.fromMeet _ h eq

theorem every85 (h : Nat) : ∃ t H, ∀ z, let s := t+2^H*z
    (121+729*(146903008945+282429536481*s))%2^(h+1)=2^h ∧ cut85 (origin85 s) := by
  obtain ⟨t,H,e⟩ := GapFifteenExact.selectExact h 146903008945 282429536481 (by decide)
  exact ⟨t,H,fun z => ⟨(e z).1,_,rfl,H,(e z).2⟩⟩

def origin1107 (s : Nat) : Nat := 395879001049147702297683+680020773533228910772224*s
def cut1107 (n : Nat) : Prop := ∃ s, n=origin1107 s ∧ Meets (13317889830370+22876792454961*s)

theorem close1107 {n : Nat} (hc : cut1107 n) : Transfer n := by
  obtain ⟨s,rfl,h,eq⟩ := hc
  unfold origin1107
  apply GapSevenPort.via (k:=66) (u:=7+48*(13317889830370+22876792454961*s))
  · rw [((path15 "p1107X") s).1]; omega
  · rw [((path15 "p1107Y") s).1]; omega
  rw [show 1+2*(7+48*(13317889830370+22876792454961*s))=15+96*(13317889830370+22876792454961*s) by omega]
  exact GapFifteenControl.fromMeet _ h eq

theorem every1107 (h : Nat) : ∃ t H, ∀ z, let s := t+2^H*z
    (121+729*(13317889830370+22876792454961*s))%2^(h+1)=2^h ∧ cut1107 (origin1107 s) := by
  obtain ⟨t,H,e⟩ := GapFifteenExact.selectExact h 13317889830370 22876792454961 (by decide)
  exact ⟨t,H,fun z => ⟨(e z).1,_,rfl,H,(e z).2⟩⟩

def Cut (n : Nat) : Prop := cut85 n ∨ cut1107 n
theorem close {n : Nat} (h : Cut n) : Transfer n := h.elim close85 close1107

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j →
    ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j →
    ¬Phase1107Reuse85Net.Cut j → ¬Phase1107Early412Net.Cut j → ¬Every1107Net.Cut j →
    ¬Every85Net.Cut j → ¬GapSevenPortNet.Cut j → ¬GapSevenUnion103.Cut j →
    ¬GapSeven205Union.Cut j → ¬GapSeven205PortEnvelope.Cut j → ¬Cut j → Transfer j

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h n hl ha h51 h1569 hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h n hl ha h51 h1569 hr
  · intro ext
    apply GapSeven205PortUnion.remaining_iff.mpr
    intro n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b
    by_cases h : Cut n
    · exact close h
    · exact ext n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b h

theorem collatz_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff
#print axioms every85
#print axioms every1107
#print axioms remaining_iff
end GapFifteenNetCandidate
