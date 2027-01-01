import GapFifteenSignedTickets
namespace GapFifteenSignedPackage
open Lean
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open GapSeven205ExteriorBase (Anchors)
open GapFifteenSignedTicket (Ticket val)
open GapFifteenSignedTickets (rows)
set_option maxHeartbeats 150000000

def Cut (n : Nat) : Prop := ∃ r ∈ rows, ∃ t, n=val r t

abbrev SafePhase (r : Ticket) : Prop :=
  (val r 0%2048=85 ∧ (r.book.d*r.d)%2048=0) ∨
    (val r 0%16384=1107 ∧ (r.book.d*r.d)%16384=0)

private theorem allPhase : rows.all (fun r => decide (SafePhase r))=true := by
  decide +kernel

private theorem amap {a d q r : Nat} (ha : a%q=r) (hd : d%q=0) (t : Nat) : (a+d*t)%q=r := by
  calc
    (a+d*t)%q = (a%q+(d*t)%q)%q := Nat.add_mod _ _ _
    _ = r := by rw [Nat.mul_mod,hd,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,ha]

private theorem cutPh {j : Nat} (h : Cut j) : j%2048=85 ∨ j%16384=1107 := by
  obtain ⟨r,hr,t,rfl⟩ := h
  have E := (of_decide_eq_true (List.all_eq_true.mp allPhase r hr) : SafePhase r)
  have f : val r t = val r 0 + (r.book.d*r.d)*t := by simp [val]
  rw [f]
  rcases E with ⟨ha,hd⟩ | ⟨ha,hd⟩
  · exact Or.inl (amap ha hd t)
  · exact Or.inr (amap ha hd t)

private theorem m21Ph {j : Nat} (h : GapFifteenNetCandidate.Cut j) : j%2048=85 ∨ j%16384=1107 := by
  rcases h with ⟨t,rfl,_⟩ | ⟨t,rfl,_⟩
  · unfold GapFifteenNetCandidate.origin85; omega
  · unfold GapFifteenNetCandidate.origin1107; omega
private theorem mHighPh {j : Nat} (h : GapFifteenTwoNet.Cut j) : j%16384=1107 := by
  rcases h with ⟨t,rfl,_⟩ | ⟨t,rfl,_⟩
  · simp only [GapFifteenTwoNet.r30]; omega
  · simp only [GapFifteenTwoNet.r32]; omega

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j →
    ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j →
    ¬Phase1107Reuse85Net.Cut j → ¬Phase1107Early412Net.Cut j → ¬Every1107Net.Cut j →
    ¬Every85Net.Cut j → ¬GapSevenPortNet.Cut j → ¬GapSevenUnion103.Cut j →
    ¬GapSeven205Union.Cut j → ¬GapSeven205PortEnvelope.Cut j →
    ¬GapFifteenNetCandidate.Cut j → ¬GapFifteenTwoNet.Cut j → ¬GapFifteenSignedUnion.Cut j → ¬Cut j → Transfer j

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
    (fun h => (m21Ph h).elim h85 h11)
    (fun h => h11 (mHighPh h))
    (fun h => (oldRef("GapFifteenSignedUnion","cutPh") h).elim h85 h11)
    (fun h => (cutPh h).elim h85 h11)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h n hl ha h51 h1569 hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h n hl ha h51 h1569 hr
  · intro ext
    apply GapFifteenSignedUnion.remaining_iff.mpr
    intro n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b cf cg cs
    by_cases h : Cut n
    · obtain ⟨r,_,t,rfl⟩ := h
      exact GapFifteenSignedTicket.close r (anchors ext) t
    · exact ext n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b cf cg cs h
#print axioms remaining_iff
end GapFifteenSignedPackage
