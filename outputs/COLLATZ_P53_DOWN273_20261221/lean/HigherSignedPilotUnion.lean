import HigherSignedPilot
namespace HigherSignedPilotUnion
open HigherSignedPilot Lean
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open GapSeven205ExteriorBase (Anchors)
set_option maxHeartbeats 150000000

def Cut (n : Nat) : Prop :=
  (∃ t, n=a85_46_3 t) ∨ (∃ t, n=a1107_79_3 t)
theorem phases {n : Nat} (h : Cut n) : n%2048=85 ∨ n%16384=1107 := by
  rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · left; unfold a85_46_3; omega
  · right; unfold a1107_79_3; omega

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j →
    ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j →
    ¬Phase1107Reuse85Net.Cut j → ¬Phase1107Early412Net.Cut j → ¬Every1107Net.Cut j →
    ¬Every85Net.Cut j → ¬GapSevenPortNet.Cut j → ¬GapSevenUnion103.Cut j →
    ¬GapSeven205Union.Cut j → ¬GapSeven205PortEnvelope.Cut j →
    ¬GapFifteenNetCandidate.Cut j → ¬GapFifteenTwoNet.Cut j → ¬GapFifteenSignedUnion.Cut j → ¬GapFifteenSignedPackage.Cut j → ¬Cut j → Transfer j


local elab "oldRef(" m:str "," p:str ")" : term =>
  let pre := Name.num (Name.str (Name.str Name.anonymous "_private") m.getString) 0
  return mkConst (Name.str (Name.str pre m.getString) p.getString)

theorem anchors (ext : Exterior) : Anchors := by
  intro j h73 h85 h11 hl ha h51 h1569 hr
  exact ext j hl ha h51 h1569 hr h73
    (fun h => h11 (oldRef("GapSevenUnion103","wide") h))
    (fun h => h85 (oldRef("GapSevenUnion103","a85") h))
    (fun h => h11 (oldRef("GapSevenUnion103","q0") h))
    (fun h => h85 (oldRef("GapSevenUnion103","shadow") h))
    (fun h => h11 (oldRef("GapSevenUnion103","q1") h))
    (fun h => h11 (oldRef("GapSevenUnion103","q2") h))
    (fun h => h11 (oldRef("GapSevenUnion103","q3") h))
    (fun h => h11 (oldRef("GapSevenUnion103","q4") h))
    (fun h => h11 (oldRef("GapSevenUnion103","d1107") h))
    (fun h => h85 (oldRef("GapSevenUnion103","d85") h))
    (fun h => (oldRef("GapSevenUnion103","newPh") h).elim h85 h11)
    (fun h => (oldRef("GapSevenUnion103","cutPh") h).elim h85 h11)
    (fun h => (oldRef("GapSeven205Union","cutPhase") h).elim h85 h11)
    (fun h => (GapSeven205PortEnvelope.cutPhase h).elim h85 (fun q => h11 q.1))
    (fun h => (oldRef("GapFifteenSignedPackage","m21Ph") h).elim h85 h11)
    (fun h => h11 (oldRef("GapFifteenSignedPackage","mHighPh") h))
    (fun h => (oldRef("GapFifteenSignedUnion","cutPh") h).elim h85 h11)
    (fun h => (oldRef("GapFifteenSignedPackage","cutPh") h).elim h85 h11)
    (fun h => (phases h).elim h85 h11)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h n hl ha h51 h1569 hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h n hl ha h51 h1569 hr
  · intro ext
    apply GapFifteenSignedPackage.remaining_iff.mpr
    intro n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b cf cg cs cOld
    by_cases h : Cut n
    · rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩
      · exact close85_46_3 (anchors ext) t
      · exact close1107_79_3 (anchors ext) t
    · exact ext n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b cf cg cs cOld h
#print axioms remaining_iff
end HigherSignedPilotUnion

