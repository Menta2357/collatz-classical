import GapSixDoubleSeedUnion
import GapSixAllWordsCoverage
import GapSixAlternateCoverage

namespace GapSixDynamicUnion
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open GapSixAllWords (Trail physical)
set_option maxHeartbeats 150000000

/-- All terminal checks are arithmetic, not arbitrary assumed coalescence. -/
def Terminal (s : Nat) : Prop :=
  GapSixAllWords11.Good (s%2048) ∨
    (∃ h d v : Nat, 0<h ∧ s=8+4*(4^h*d) ∧ 3^h*d=10+64*v) ∨
    (∃ q h d v : Nat, s=96+128*q ∧ 9*q+6=4^h*d ∧ 3^h*d=10+64*v)

def Ready (s : Nat) : Prop := ∃ w r, Trail w s r ∧ Terminal r

theorem terminalMeeting {s : Nat} (exit : Terminal s) :
    ∃ k : Nat, orbit (s-6) k = orbit s k := by
  rcases exit with g | ⟨h,d,v,_,eq,out⟩ | ⟨q,h,d,v,eq,h0,out⟩
  · exact GapSixAllWords11.exitReach s _ rfl g
  · refine ⟨2+2*h+6,?_⟩
    rw [eq,show 8+4*(4^h*d)-6=2+4*(4^h*d) by omega]
    exact GapSixSecondCorridor.exit h d v out
  · refine ⟨7+2*h+6,?_⟩
    rw [eq,show 96+128*q-6=90+128*q by omega]
    exact GapSixSecondAlternate.exit q h d v h0 out

theorem readyMeeting {s : Nat} (R : Ready s) :
    ∃ k : Nat, orbit (s-6) k = orbit s k := by
  obtain ⟨w,r,b,e⟩ := R
  obtain ⟨l,r'⟩ := GapSixTwoBranches.physical (physical b)
  obtain ⟨k,E⟩ := terminalMeeting e
  exact ⟨5*w.length+k,by rwa [orbit_add,orbit_add,l,r']⟩

def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=89296063004854318552147+516973857746991213182976*t ∧
      Ready (510293682411526733624+2954312706550833698643*t)) ∨
  (∃ t : Nat, i=376503761753182770320467+1550921573240973639548928*t ∧
      Ready (2151578519384212121759+8862938119652501095929*t)) ∨
  (∃ t : Nat, i=1295568397747833815979091+4652764719722920918646784*t ∧
      Ready (7403689997696805363791+26588814358957503287787*t))

def Extra (i : Nat) : Prop := GapSixDoubleSeedUnion.Extra i ∨ Cut i

theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl,R⟩|⟨t,rfl,R⟩|⟨t,rfl,R⟩
  · obtain ⟨k,E⟩ := readyMeeting R
    exact GapSixMacroCoverage.cover8_3_0 t k E ih
  · obtain ⟨k,E⟩ := readyMeeting R
    exact GapSixMacroCoverage.cover8_26_1 t k E ih
  · obtain ⟨k,E⟩ := readyMeeting R
    exact GapSixMacroCoverage.cover8_60_2 t k E ih

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
      (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) GapFiveLowUnion.pay) GapTripleUnion.pay) GapTripleBypassUnion.pay) GapTripleTransportUnion.pay) GapTripleS8Union.pay) GapTripleGapSixUnion.pay) GapSixDoubleSeedUnion.pay) pay)
#print axioms iff_remaining
end GapSixDynamicUnion
