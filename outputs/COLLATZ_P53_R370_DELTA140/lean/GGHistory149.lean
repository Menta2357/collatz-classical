import Lean
import R370Direct64SwapDelta
import ShadowBurdaGenericCheck
namespace Early149
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals
open RebaseJointLast22GuardNo1873 (Delta)

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def a (b t : Nat) := b+2048*t
def excluded : List Nat := [1109,1437,1309,413,1465,1785,1019,273,105,5,17,1873,1793,721,1855,1001,1021,41,539,379,613,545,155,203,299,319,469,473,523,347,509,385,167,1037,1663,471,1175]
def Guard (b : Nat) : Prop :=
  ShadowBurdaGenericLiveV3.Guard b ∧
  (∀ r : Nat, r∈excluded → b≠r) ∧
  (∀ z : Nat×Nat, z∈PortNightSeparation.oldRows →
    b%Nat.gcd 2048 z.2 ≠ z.1%Nat.gcd 2048 z.2)
theorem off (b t r : Nat) (hb : Guard b) (mem : r∈excluded) :
    (a b t)%2048≠r := by
  have B := hb.1.1
  have H := hb.2.1 r mem
  unfold a
  omega
theorem old (b t : Nat) (residue : a b t%65536=51349) (hbmem : Guard b) : ¬Joint1001.Candidate (a b t) := by
  let p : Prog := ⟨b,2048⟩
  have ho : ¬Net15.Removed (a b t) := by
    intro old
    obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ old
    have D := hbmem.2.2 z hz
    apply D
    change p.a+p.d*t=z.1+z.2*u at eq
    have g := congrArg (fun x : Nat => x % Nat.gcd p.d z.2) eq
    dsimp only at g
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left p.d z.2),
        Nat.add_mod z.1 (z.2*u),Nat.mul_mod z.2 u,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right p.d z.2)] at g
    simpa only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using g
  have s1 := off b t 1109 hbmem (by decide)
  have s2 := off b t 1437 hbmem (by decide)
  have s3 := off b t 1309 hbmem (by decide)
  have s4 := off b t 413 hbmem (by decide)
  have s6 := off b t 1465 hbmem (by decide)
  have s7 := off b t 1785 hbmem (by decide)
  have s8 := off b t 1019 hbmem (by decide)
  have s273 := off b t 273 hbmem (by decide)
  have s105 := off b t 105 hbmem (by decide)
  have s5 := off b t 5 hbmem (by decide)
  have s17 := off b t 17 hbmem (by decide)
  have s1873 := off b t 1873 hbmem (by decide)
  have s1793 := off b t 1793 hbmem (by decide)
  have s721 := off b t 721 hbmem (by decide)
  have s1855 := off b t 1855 hbmem (by decide)
  have s1001 := off b t 1001 hbmem (by decide)

  generalize he : a b t=i at *
  rintro (prev|uv)
  · rcases prev with prev|⟨t,eq⟩
    · rcases prev with prev|⟨t,eq⟩
      · rcases prev with prev|⟨t,eq⟩
        · rcases prev with prev|⟨t,eq⟩
          · rcases prev with prev|⟨t,eq⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp prev with prev|⟨t,eq⟩
              · rcases prev with (((prev|net)|⟨t,eq⟩)|⟨t,eq⟩)|⟨t,eq⟩
                · exact ho prev
                · obtain ⟨⟨u,t⟩,eq⟩ := net
                  change i=Net11.target u t at eq
                  have e := congrArg (fun z : Nat => z%2048) eq
                  change i%2048=Net11.target u t%2048 at e
                  rw [Net11.target_phase] at e
                  cases u <;> simp only [Net11.phase] at e <;> first | exact s1 e | exact s2 e | exact s3 e | exact s4 e | exact s6 e | exact s7 e | exact s8 e
                · apply s273; rw [eq]; unfold Down273.J; omega
                · apply s105; rw [eq]; unfold Down273.A; omega
                · apply s5; rw [eq]; unfold Blind2.O; omega
              · apply s17; rw [eq]; omega
            · apply s17; rw [eq]; unfold Full2065.a; omega
          · apply s1873; rw [eq]; unfold Full2065.c; omega
        · apply s1793; rw [eq]; unfold No1873.k; omega
      · apply s721; rw [eq]; unfold No1793.p; omega
    · apply s1855; rw [eq]; unfold No1793.q; omega
  · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
    · apply s1001; rw [eq]; unfold No1855.u; omega
    · rw [eq] at residue; unfold No1855.v at residue; omega

theorem gate (b t : Nat) (hbmem : Guard b) : ¬Delta (a b t) := by
  rintro ((v7|six|nine)|recent)
  · exact off b t 1021 hbmem (by decide) (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p
    · apply off b t 41 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 539 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 379 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 613 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 545 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 155 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
  · obtain ⟨p,v,eq⟩ := nine
    cases p
    · apply off b t 203 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 299 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 319 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 469 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 473 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 523 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 347 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 509 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 385 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
  · rcases recent with ((⟨v,_,e⟩|⟨v,e⟩)|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)|⟨v,_,e⟩
    all_goals apply off b t 1021 hbmem (by decide)
    all_goals rw [e]
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22]
    all_goals omega
theorem fresh (b t : Nat) (residue : a b t%65536=51349) (hbmem : Guard b) (h3 : (a b t)%3≠2) (h54 : (a b t)%54≠9) : LiveNow (a b t) ∧ ¬CompressionDelta.Updated (a b t) := by
  refine ⟨ShadowBurdaGenericLiveV3.live b t hbmem.1 h3 h54,CompressionDelta.retain ?_ (off b t 167 hbmem (by decide)) (off b t 1021 hbmem (by decide))⟩
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact old b t residue hbmem x
    · exact off b t 167 hbmem (by decide) (LTwoK17.phaseAll x)
  · exact off b t 1021 hbmem (by decide) (LTwoK17.phaseJ j)
  · obtain ⟨v,e⟩ := j
    apply off b t 1021 hbmem (by decide); rw [e]; unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad; omega
  · obtain ⟨v,_,e⟩ := j
    apply off b t 1021 hbmem (by decide); rw [e]; unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad; omega
  · exact gate b t hbmem delta
  · exact off b t 167 hbmem (by decide) (JointK17.phase e)
  · unfold K17FirstTwo.Extra K17FirstTwo.First at extra
    rcases extra with (v|x|p|f)|e
    · exact off b t 167 hbmem (by decide) (V16K17.phase v)
    · exact off b t 167 hbmem (by decide) (XHK17.phase x)
    · exact off b t 167 hbmem (by decide) (PortXHK17.phase p)
    · exact off b t 167 hbmem (by decide) (FiveXHK17.phase f)
    · obtain ⟨m,e⟩ := e
      apply off b t 167 hbmem (by decide); rw [e]; unfold PartitionK17.org InputK17.org; omega

theorem net (b t : Nat) (residue : a b t%65536=51349) (hb : Guard b) (h3 : (a b t)%3≠2) (h54 : (a b t)%54≠9) :
    LiveNow (a b t) ∧ ¬CompressionDelta.Updated (a b t) ∧
    (a b t)%2048≠1037 ∧ (a b t)%2048≠1663 ∧ (a b t)%2048≠471 ∧ (a b t)%2048≠1175 :=
  ⟨(fresh b t residue hb h3 h54).1,(fresh b t residue hb h3 h54).2,
    off b t 1037 hb (by decide),off b t 1663 hb (by decide),off b t 471 hb (by decide),off b t 1175 hb (by decide)⟩
end Early149

/-! Phase 149, exact separation from No1855.v modulo 65536.
The eliminators follow K2K13Middle, K2K13Fresh and K2K13Latest, now parameterized. -/
namespace GGDyadic149
open Lean Elab Tactic in
elab "factsGG149" ids:ident* : tactic => withMainContext do
  let keep := ids.map (·.getId)
  let mut discard := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && !keep.contains decl.userName then
      if ← Meta.isProp decl.type then
        discard := discard.push decl.fvarId
  liftMetaTactic1 (·.tryClearMany discard)

open CentralBridge Phase85Unweighted
set_option maxHeartbeats 450000
def Phase (i : Nat) := i%2048=149 ∨ i%2048=149
private theorem dyadicCheck (r : ShadowBurdaDyadicAdjacent.Row) (rm : r∈ShadowBurdaDyadicAdjacent.entries) (n i : Nat)
    (E : i=r.e.root.at n) : ¬Phase i := by
  have B : ShadowBurdaDyadicAdjacent.entries.all (fun r => decide (r.e.root.a≠149 ∧ r.e.root.a≠149))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp B r rm)
  intro Q
  unfold Phase at Q
  rw [E,ShadowBurdaDyadicAdjacentNet.phase r rm n] at Q
  exact Q.elim H.1 H.2
theorem no_ShadowBurdaDyadicAdjacentNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicAdjacentNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicEvenNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicEvenNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicOddOneNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicOddOneNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicSingleOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSingleOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicSingleOddEvenEndNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMultiOddNetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMultiOddNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMultiOddNegativeNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicTripleOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicTripleOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicTripleOddNegativeNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicQuadOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicQuadOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicQuadOddNegativeNetV4 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicQuadOddNegativeNetV4.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicGapNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicGapNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicGapEvenNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicGapEvenNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicGapMeetNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicGapMeetNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicInverseNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicInverseNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicInverseWholeNetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicInverseWholeNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicEvenReturnNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicEvenReturnNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMod1NetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMod1NetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMod3Net (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMod3Net.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMod16ThreeNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMod16ThreeNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicSignedBridge19AdaptiveNetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_FacundoSignedRationalGapZeroNetV2 (i : Nat) (P : Phase i) : ¬FacundoSignedRationalGapZeroNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_SignedRationalUniversalDirectNetV2 (i : Nat) (P : Phase i) : ¬SignedRationalUniversalDirectNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem noSigned (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSignedBridge19Net.Guard i := by
  rintro ⟨w,eq⟩
  unfold Phase at P
  rw [eq] at P
  simp only [ShadowBurdaDyadicSignedBridge19V2.root,Prog.at] at P
  factsGG149 P; omega
theorem not1175 (i : Nat) (P : Phase i) : i%2048≠1175 := by unfold Phase at P; factsGG149 P; omega
private theorem offWide (i : Nat) (P : Phase i) (v : Nat) (eq : i=Forward1175ThreeDelta.a v) : False := by
  apply not1175 i P; rw [eq]; exact Forward1175ThreeDelta.phase v
private theorem off19 (i : Nat) (P : Phase i) (v : Nat) (eq : i=Forward1175ThreeDelta.a (19+256*v)) : False :=
  offWide i P _ eq
theorem off8 (i : Nat) (P : Phase i) (v : Nat) (eq : i=Forward1175V146Delta.index v) : False :=
  off19 i P (65536*v) eq
theorem beforeMiddle (i : Nat) (P : Phase i) (G : SignedUniversalDelta.Updated i) : BurdaDirectLowDelta.Updated i := by
  rcases G with ((((((((((((((((((((old|union)|prevDyadic)|mergeUnion)|q4Even)|multiOdd)|q8Triple)|quad)|q16)|gap)|meet)|q32)|q64)|inverse)|wholeQ128)|evenMod1)|mod3Mod16)|signed)|adaptiveSigned)|gapZero)|universal)
  · exact old
  · rcases union with ⟨k,_,eq⟩ | dyadic
    · exact False.elim (off8 i P _ eq)
    · exact False.elim (no_ShadowBurdaDyadicAdjacentNet i P dyadic)
  · rcases prevDyadic with even | odd
    · exact False.elim (no_ShadowBurdaDyadicEvenNet i P even)
    · exact False.elim (no_ShadowBurdaDyadicOddNet i P odd)
  · rcases mergeUnion with ⟨k,_,eq⟩ | one | single
    · exact False.elim (off8 i P _ eq)
    · exact False.elim (no_ShadowBurdaDyadicOddOneNet i P one)
    · exact False.elim (no_ShadowBurdaDyadicSingleOddNet i P single)
  · rcases q4Even with ⟨m,eq⟩ | evenEnd
    · exact False.elim (off8 i P _ eq)
    · exact False.elim (no_ShadowBurdaDyadicSingleOddEvenEndNet i P evenEnd)
  · rcases multiOdd with positive | negative
    · exact False.elim (no_ShadowBurdaDyadicMultiOddNetV2 i P positive)
    · exact False.elim (no_ShadowBurdaDyadicMultiOddNegativeNet i P negative)
  · rcases q8Triple with ⟨m,eq⟩ | triple
    · exact False.elim (off8 i P _ eq)
    · rcases triple with positive | negative
      · exact False.elim (no_ShadowBurdaDyadicTripleOddNet i P positive)
      · exact False.elim (no_ShadowBurdaDyadicTripleOddNegativeNet i P negative)
  · rcases quad with positive | negative
    · exact False.elim (no_ShadowBurdaDyadicQuadOddNet i P positive)
    · exact False.elim (no_ShadowBurdaDyadicQuadOddNegativeNetV4 i P negative)
  · obtain ⟨m,eq⟩ := q16
    exact False.elim (off8 i P _ eq)
  · rcases gap with odd | even
    · exact False.elim (no_ShadowBurdaDyadicGapNet i P odd)
    · exact False.elim (no_ShadowBurdaDyadicGapEvenNet i P even)
  · exact False.elim (no_ShadowBurdaDyadicGapMeetNet i P meet)
  · obtain ⟨m,eq⟩ := q32
    exact False.elim (off8 i P _ eq)
  · obtain ⟨m,eq⟩ := q64
    exact False.elim (off8 i P _ eq)
  · exact False.elim (no_ShadowBurdaDyadicInverseNet i P inverse)
  · rcases wholeQ128 with whole | ⟨m,eq⟩
    · exact False.elim (no_ShadowBurdaDyadicInverseWholeNetV2 i P whole)
    · exact False.elim (off8 i P _ eq)
  · rcases evenMod1 with even | mod1
    · exact False.elim (no_ShadowBurdaDyadicEvenReturnNet i P even)
    · exact False.elim (no_ShadowBurdaDyadicMod1NetV2 i P mod1)
  · rcases mod3Mod16 with mod3 | mod16
    · exact False.elim (no_ShadowBurdaDyadicMod3Net i P mod3)
    · exact False.elim (no_ShadowBurdaDyadicMod16ThreeNet i P mod16)
  · exact False.elim (noSigned i P signed)
  · exact False.elim (no_ShadowBurdaDyadicSignedBridge19AdaptiveNetV2 i P adaptiveSigned)
  · exact False.elim (no_FacundoSignedRationalGapZeroNetV2 i P gapZero)
  · exact False.elim (no_SignedRationalUniversalDirectNetV2 i P universal)
end GGDyadic149

namespace GGHistory149
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad)
open ShadowBurdaRational13 (Row entries)
set_option maxHeartbeats 450000
set_option maxRecDepth 32768
section
variable {i : Nat} (phase : i%2048=149 ∨ i%2048=149) (trit : i%3≠2 ∧ i%54≠9 ∧ i%65536=51349)
include phase trit

omit trit in
theorem noRat (e : Row) (em : e∈entries) (t : Nat) (eq : i=e.root.at t) : False := by
  have B : entries.all (fun e => decide (e.phase≠149 ∧ e.phase≠149))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp B e em)
  have ep := congrArg (fun z : Nat => z%2048) eq
  change i%2048=(e.root.at t)%2048 at ep
  rw [ShadowBurdaRational13NetV2.phase e em t] at ep
  rw [ep] at phase
  exact phase.elim H.1 H.2
omit trit in
theorem notOld : ¬ShadowBurdaRational13NetV2.Guard i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,E,_,_⟩
  exact (noRat phase) e em t eq
omit trit in
theorem notCheap : ¬ShadowBurdaRational13CheapNet.Guard i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,E,_⟩
  exact (noRat phase) e em t eq
omit trit in
theorem notLow : ¬ShadowBurdaRational13LowNetV2.Guard i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,_,E,_⟩
  exact (noRat phase) e em t eq
omit trit in
theorem notDirectLow : ¬BurdaDirectLowDelta.Added i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,E,R,hW⟩
  exact (noRat phase) e em t eq

omit trit in
theorem noThree : ¬ShadowBurdaThreeBank.Guard i := by
  rintro ⟨_,_,b,bm,f,fm,r,_,w,eq⟩
  have B : ShadowBurdaThreeBank.banks.all (fun b =>
    b.entries.all (fun f => decide (f.root.d=2048 ∧
        f.root.a%2048≠149 ∧ f.root.a%2048≠149)))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp B b bm) f (List.mem_filter.mp fm).1)
  have ep := congrArg (fun q : Nat => q%2048) eq
  dsimp only [ShadowBurdaGenericCheck.cylinder,Prog.at] at ep
  rw [H.1,Nat.add_mul_mod_self_left] at ep
  rw [ep] at phase
  exact phase.elim H.2.1 H.2.2

omit trit in
theorem noAdj (f : ShadowBurdaGenericGroup.Entry) (fm : f∈ShadowBurdaAdjacentAdaptiveV3.entries)
    (u : Nat) (eq : i=f.root.at u) : False := by
  have B : ShadowBurdaAdjacentAdaptiveV3.entries.all (fun f => decide
    (f.root.d=2048 ∧ f.root.a%2048≠149 ∧ f.root.a%2048≠149))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp B f fm)
  have ep := congrArg (fun q : Nat => q%2048) eq
  dsimp only [Prog.at] at ep
  rw [H.1,Nat.add_mul_mod_self_left] at ep
  rw [ep] at phase
  exact phase.elim H.2.1 H.2.2

set_option maxHeartbeats 2500000 in
theorem net :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ True := by
  have q3 : i%3≠2 := by factsGG149 trit; omega
  have q54 : i%54≠9 := by factsGG149 trit; omega
  have hh : Early149.Guard 149 :=
    ⟨ShadowBurdaGenericCheck.liveSound 149 (by decide +kernel),
     fun r hr => of_decide_eq_true (List.all_eq_true.mp
       (show Early149.excluded.all (fun r => decide (149≠r))=true by decide +kernel) r hr),
     fun z hz => of_decide_eq_true (List.all_eq_true.mp
       (show PortNightSeparation.oldRows.all (fun z => decide (149%Nat.gcd 2048 z.2 ≠ z.1%Nat.gcd 2048 z.2))=true by decide +kernel) z hz)⟩
  have eq : Early149.a 149 (i/2048) = i := by
    unfold Early149.a
    rw [←phase.elim id id]
    exact Nat.mod_add_div i 2048
  have pre := Early149.net _ (i/2048) (by rw [eq]; exact trit.2.2) hh
    (by rw [eq]; exact q3) (by rw [eq]; exact q54)
  rw [eq] at pre
  refine ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2.1,pre.2.2.2.2.1,pre.2.2.2.2.2,(noThree phase),?_,?_,True.intro⟩
  · rintro ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩
    exact (noAdj phase) f fm s eq
  · rintro ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_⟩
    exact (noAdj phase) f fm s eq
theorem offHigh :
    LiveNow i ∧ ¬Nine1175HighDelta.Updated i := by
  obtain ⟨live, old, p1037, p1663, p471, p1175, offBank, offOdd, offEven, _⟩ := (net phase trit)
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high)
  · exact old h
  · obtain ⟨t, eq⟩ := original1037
    exact p1037 (by rw [eq]; factsGG149; omega)
  · obtain ⟨t, eq⟩ := original471
    exact p471 (by rw [eq]; unfold Forward471Delta.a; factsGG149; omega)
  · rcases dyadic with ⟨v, _, _, eq⟩ | ⟨v, _, eq⟩
    · exact p1037 (by rw [eq]; factsGG149; omega)
    · exact p1663 (by rw [eq]; factsGG149; omega)
  · rcases complement with ⟨v, _, _, eq⟩ | ⟨v, _, _, eq⟩
    · exact p1037 (by rw [eq]; factsGG149; omega)
    · exact p1663 (by rw [eq]; factsGG149; omega)
  · obtain ⟨v, _, _, _, eq⟩ := wide471
    exact p471 (by rw [eq]; unfold ForwardDyadic471Delta.a; factsGG149; omega)
  · obtain ⟨u, _, eq⟩ := three
    exact off u eq
  · obtain ⟨u, _, eq⟩ := neighbor
    exact off u eq
  · obtain ⟨t, _, eq⟩ := t24
    exact off _ eq
  · obtain ⟨v, _, eq⟩ := v146
    exact off _ eq
  · exact off 19 point
  · obtain ⟨v, _, eq⟩ := v80
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := selector
    exact off _ eq
  · exact offBank bank
  · obtain ⟨w, _, eq⟩ := adaptive
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := minus
    exact off _ eq
  · exact offOdd adjacent
  · obtain ⟨k, _, _, eq⟩ := inverseNine
    exact off _ eq
  · exact offEven even
  · obtain ⟨t, eq⟩ := h8
    exact off _ eq

  · exact (notOld phase) rational
  · obtain ⟨_,_,f,fm,s,p,v,x,eq,hp,EE,RR⟩ := historical.1
    exact (noRat phase) f fm s eq
  · exact (notCheap phase) cheap.1
  · exact (notLow phase) low.1
  · obtain ⟨k, _, _, _, _, _, eq⟩ := high
    exact off _ eq

theorem offMiddle : ¬SignedUniversalDelta.Updated i := by
  intro h
  have H := GGDyadic149.beforeMiddle i phase h
  rcases H with (((((old|table)|reverse)|even)|odd)|direct)
  · exact (offHigh phase trit).2 old
  · obtain ⟨k,_,eq⟩ := table
    exact GGDyadic149.off8 i phase _ eq
  · obtain ⟨k,_,eq⟩ := reverse
    exact GGDyadic149.off8 i phase _ eq
  · obtain ⟨k,_,_,_,eq⟩ := even
    exact GGDyadic149.off8 i phase _ eq
  · obtain ⟨k,eq⟩ := odd
    exact GGDyadic149.off8 i phase _ eq
  · exact (notDirectLow phase) direct
theorem ready : LiveNow i := (offHigh phase trit).1
omit trit in
theorem same (t : Nat) (E : i=Q19Second.org t) : False := by
  dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at E
  factsGG149 phase E; omega
omit trit in
theorem off167 (u : Nat) (E : i=K16Q64.A.at u) : False := by
  dsimp only [K16Q64.A,Prog.at] at E
  factsGG149 phase E; omega
theorem offIndependent : ¬Independent469Delta.Updated i := by
  intro h
  exact (offMiddle phase trit) ((MinYRecCommonLateFresh.beforeLate i (GGDyadic149.not1175 i phase)).mp h)
theorem witness : LiveNow i ∧ ¬Job37CrossCycleChain229Delta.Updated i := by
  refine ⟨(ready phase trit),?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact (offIndependent phase trit) old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact (off167 phase) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    exact (same phase) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact (off167 phase) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact (off167 phase) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    exact (same phase) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h26
    exact (off167 phase) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h27
    exact (off167 phase) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h28
    exact (off167 phase) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h29
    exact (off167 phase) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h30
    exact (off167 phase) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h31
    exact (off167 phase) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h32
    exact (off167 phase) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h33
    exact (off167 phase) _ E
  · obtain ⟨⟨g,u,E⟩,_,_⟩:=h36
    exact (off167 phase) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h37
    exact (off167 phase) _ E
theorem after38 : LiveNow i ∧ ¬Job38Positive2Delta.Updated i := by
  refine ⟨(witness phase trit).1,?_⟩
  rintro (old|hit)
  · exact (witness phase trit).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact (off167 phase) _ E
    · exact (same phase) _ E
theorem after39 : LiveNow i ∧ ¬Job39HighShadowDelta.Updated i := by
  refine ⟨(after38 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after38 phase trit).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact (off167 phase) _ E
    · exact (same phase) _ E
theorem after40 : LiveNow i ∧ ¬Job40HighShadow13Delta.Updated i := by
  refine ⟨(after39 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after39 phase trit).2 old
  · obtain ⟨v,_,E⟩ := hit.1
    exact (off167 phase) _ E
theorem after51 : LiveNow i ∧ ¬Job51AllDelta.Updated i := by
  refine ⟨(after40 phase trit).1,?_⟩
  intro h
  rcases h with (((((((((((old|h41)|h42)|h43)|h44)|h45)|h46)|h47)|h48)|h49)|h50)|h51)
  · exact (after40 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := h41
    exact (same phase) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h42
    exact (off167 phase) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h43
    exact (off167 phase) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h44
    exact (off167 phase) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h45
    exact (off167 phase) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h46
    exact (off167 phase) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h47
    exact (off167 phase) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h48
    exact (off167 phase) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h49
    exact (off167 phase) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h50
    exact (off167 phase) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h51
    exact (off167 phase) _ E
theorem after53 : LiveNow i ∧ ¬Job53T45Delta1021.Updated i := by
  refine ⟨(after51 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after51 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := hit
    exact (same phase) _ E
theorem after54 : LiveNow i ∧ ¬Job54Offset17Delta1021.Updated i := by
  refine ⟨(after53 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after53 phase trit).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same phase) _ E
theorem after55 : LiveNow i ∧ ¬Job55Gap54Delta1021.Updated i := by
  refine ⟨(after54 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after54 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after56 : LiveNow i ∧ ¬Job56Gap47Delta1021.Updated i := by
  refine ⟨(after55 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after55 phase trit).2 old
  · obtain ⟨⟨e,he,c,hc,w,E⟩,_,_⟩ := hit
    exact (same phase) _ E
theorem after57 : LiveNow i ∧ ¬Job57Gap14Delta1021.Updated i := by
  refine ⟨(after56 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after56 phase trit).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same phase) _ E
theorem after58 : LiveNow i ∧ ¬Job58Gap8Delta1021.Updated i := by
  refine ⟨(after57 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after57 phase trit).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same phase) _ E
theorem after59 : LiveNow i ∧ ¬Job59Run2Delta1021.Updated i := by
  refine ⟨(after58 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after58 phase trit).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same phase) _ E
theorem after60 : LiveNow i ∧ ¬Job60ExtraEvenDelta1021.Updated i := by
  refine ⟨(after59 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after59 phase trit).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same phase) _ E
theorem after61 : LiveNow i ∧ ¬Job61RedV41Delta1021.Updated i := by
  refine ⟨(after60 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after60 phase trit).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after62 : LiveNow i ∧ ¬Job62ThreeEvenDelta1021.Updated i := by
  refine ⟨(after61 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after61 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after63 : LiveNow i ∧ ¬Job63ThreeEvenOddDelta1021.Updated i := by
  refine ⟨(after62 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after62 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after64 : LiveNow i ∧ ¬Job64RedV43Delta1021.Updated i := by
  refine ⟨(after63 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after63 phase trit).2 old
  · obtain ⟨⟨row,mem,w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after65 : LiveNow i ∧ ¬Job65H9RationalDelta.Updated i := by
  refine ⟨(after64 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after64 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after66 : LiveNow i ∧ ¬Job66RedV44Delta1021.Updated i := by
  refine ⟨(after65 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after65 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after67 : LiveNow i ∧ ¬Job67RationalHeightDelta.Updated i := by
  refine ⟨(after66 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after66 phase trit).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after68 : LiveNow i ∧ ¬Job68RedV45Delta1021.Updated i := by
  refine ⟨(after67 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after67 phase trit).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after69 : LiveNow i ∧ ¬Job69RedRecutDelta1021.Updated i := by
  refine ⟨(after68 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after68 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after70 : LiveNow i ∧ ¬Job70RedV47Delta1021.Updated i := by
  refine ⟨(after69 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after69 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after71 : LiveNow i ∧ ¬Job71RedV47JointDelta1021.Updated i := by
  refine ⟨(after70 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after70 phase trit).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after72 : LiveNow i ∧ ¬Job72RedV48Delta1021.Updated i := by
  refine ⟨(after71 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after71 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after73 : LiveNow i ∧ ¬Job73RedV49Delta1021.Updated i := by
  refine ⟨(after72 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after72 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after74 : LiveNow i ∧ ¬Job74RedV50Delta1021.Updated i := by
  refine ⟨(after73 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after73 phase trit).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after75 : LiveNow i ∧ ¬Job75RedV51Delta1021.Updated i := by
  refine ⟨(after74 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after74 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after76 : LiveNow i ∧ ¬Job76RedV52Delta1021.Updated i := by
  refine ⟨(after75 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after75 phase trit).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after77 : LiveNow i ∧ ¬Job77V73DirectDelta1021.Updated i := by
  refine ⟨(after76 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after76 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after78 : LiveNow i ∧ ¬Job78V75DirectDelta1021.Updated i := by
  refine ⟨(after77 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after77 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after79 : LiveNow i ∧ ¬Job79V76WideDelta1021.Updated i := by
  refine ⟨(after78 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after78 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after80 : LiveNow i ∧ ¬Job80V77UnionDelta1021.Updated i := by
  refine ⟨(after79 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after79 phase trit).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after81 : LiveNow i ∧ ¬Job81V78GapTwoDelta1021.Updated i := by
  refine ⟨(after80 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after80 phase trit).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after82 : LiveNow i ∧ ¬Job82V79HeightDelta1021.Updated i := by
  refine ⟨(after81 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after81 phase trit).2 old
  · obtain ⟨⟨w,⟨h,u,hp,hu,G,_⟩,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after83 : LiveNow i ∧ ¬Job83V80MinusDelta1021.Updated i := by
  refine ⟨(after82 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after82 phase trit).2 old
  · obtain ⟨⟨w,⟨G,_⟩,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after84 : LiveNow i ∧ ¬Job84V81ReverseDelta1021.Updated i := by
  refine ⟨(after83 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after83 phase trit).2 old
  · obtain ⟨⟨w,⟨G,_,_⟩,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after85 : LiveNow i ∧ ¬Job85V82SevenDelta1021.Updated i := by
  refine ⟨(after84 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after84 phase trit).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after86 : LiveNow i ∧ ¬Job86V83FiveDelta1021.Updated i := by
  refine ⟨(after85 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after85 phase trit).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same phase) _ E
theorem after87 : LiveNow i ∧ ¬Job87EarlyAnchor75Delta1021.Updated i := by
  refine ⟨(after86 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after86 phase trit).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob86EarlyAnchor75.O.at v at E
    rw [NexoJob86EarlyAnchor75.origin] at E
    exact (same phase) _ E

theorem after88 : LiveNow i ∧ ¬Job88Early75MaxDelta1021.Updated i := by
  refine ⟨(after87 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after87 phase trit).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob87Early75Max.O.at v at E
    rw [NexoJob87Early75Max.origin] at E
    dsimp only [a,ad] at E
    factsGG149 phase E; omega

theorem after89 : LiveNow i ∧ ¬Job89AnchorX50Inv3MaxDelta1021.Updated i := by
  refine ⟨(after88 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after88 phase trit).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoAnchorX50Inv3Max.O.at v at E
    dsimp only [NexoAnchorX50Inv3Max.O,Prog.at] at E
    factsGG149 phase E; omega
theorem after90 : LiveNow i ∧ ¬Job90OddRest28Anchor33Delta1021.Updated i := by
  refine ⟨(after89 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after89 phase trit).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoOddRest28Anchor33.O.at v at E
    dsimp only [NexoOddRest28Anchor33.O,Prog.at] at E
    factsGG149 phase E; omega
theorem after91 : LiveNow i ∧ ¬Job91OddRest28W23Delta1021.Updated i := by
  refine ⟨(after90 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after90 phase trit).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change i=NexoOddRest28AnchorW2.O.at v at E
      dsimp only [NexoOddRest28AnchorW2.O,Prog.at] at E
      factsGG149 phase E; omega
    · change i=NexoOddRest28AnchorW3.O.at v at E
      dsimp only [NexoOddRest28AnchorW3.O,Prog.at] at E
      factsGG149 phase E; omega
theorem after92 : LiveNow i ∧ ¬Job92Shared14BankDelta1021.Updated i := by
  refine ⟨(after91 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after91 phase trit).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoShared14Bank.lift NexoShared14Bank.O g).at v at E
    rw [NexoShared14Bank.lift_at] at E
    dsimp only [NexoShared14Bank.O,Prog.at] at E
    factsGG149 phase E; omega
theorem after93 : LiveNow i ∧ ¬Job93Shared29BankDelta1021.Updated i := by
  refine ⟨(after92 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after92 phase trit).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoShared29Bank.lift NexoShared29Bank.O g).at v at E
    rw [NexoShared29Bank.lift_at] at E
    dsimp only [NexoShared29Bank.O,Prog.at] at E
    factsGG149 phase E; omega
theorem after94 : LiveNow i ∧ ¬Job94PaletteChainDelta1021.Updated i := by
  refine ⟨(after93 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after93 phase trit).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPaletteChainBank.lift NexoPaletteChainBank.O g).at v at E
    rw [NexoPaletteChainBank.lift_at] at E
    dsimp only [NexoPaletteChainBank.O,NexoShared29Bank.O,Prog.at] at E
    factsGG149 phase E; omega
theorem after95 : LiveNow i ∧ ¬Job95PaletteHistory63Delta1021.Updated i := by
  refine ⟨(after94 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after94 phase trit).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPaletteHistoricalBridge63Variable.O g).at v at E
    dsimp only [NexoPaletteHistoricalBridge63Variable.O,Prog.at] at E
    simp only [Nat.mul_assoc] at E
    factsGG149 phase E; omega
theorem after96 : LiveNow i ∧ ¬Job96PaletteGuardedIx2Delta1021.Updated i := by
  refine ⟨(after95 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after95 phase trit).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change i=(NexoPaletteGuardedIx2Bank.O 110).at v at E
      dsimp only [NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      factsGG149 phase E; omega
    · change i=(NexoPaletteGuardedIx2Bank.O 113).at v at E
      dsimp only [NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      factsGG149 phase E; omega
theorem after97 : LiveNow i ∧ ¬Job97UniformIx2TripleDelta1021.Updated i := by
  refine ⟨(after96 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after96 phase trit).2 old
  · rcases hit.1 with ⟨g,hg,v,E⟩|⟨g,hg,v,E⟩
    · change i=(NexoUniformIx2Bridge.O g).at v at E
      dsimp only [NexoUniformIx2Bridge.O,NexoUniformIx2Bridge.lift,Prog.at] at E
      simp only [Nat.mul_assoc] at E
      factsGG149 phase E; omega
    · change i=(NexoPaletteTripleCommonBank.O g).at v at E
      dsimp only [NexoPaletteTripleCommonBank.O,NexoPaletteTripleCommonBank.lift,Prog.at] at E
      simp only [Nat.mul_assoc] at E
      factsGG149 phase E; omega
theorem after98 : LiveNow i ∧ ¬Job98WholeOddRest28Delta1021.Updated i := by
  refine ⟨(after97 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after97 phase trit).2 old
  · obtain ⟨w,E⟩:=hit.1
    change i=NexoShared29Bank.O.at w at E
    dsimp [NexoShared29Bank.O,Prog.at] at E
    factsGG149 phase E; omega
theorem after99 : LiveNow i ∧ ¬Job99WholeEvenRest28Delta1021.Updated i := by
  refine ⟨(after98 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after98 phase trit).2 old
  · obtain ⟨w,E⟩:=hit.1
    change i=NexoEvenRest28Uniform.O.at w at E
    dsimp [NexoEvenRest28Uniform.O,Prog.at] at E
    factsGG149 phase E; omega
theorem after100 : LiveNow i ∧ ¬Job100Phase1021Gap6Delta.Updated i := by
  refine ⟨(after99 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after99 phase trit).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPhase1021Gap6Direct.O g).at v at E
    dsimp only [NexoPhase1021Gap6Direct.O,Prog.at] at E
    simp only [Nat.mul_assoc] at E
    factsGG149 phase E; omega
theorem after101 : LiveNow i ∧ ¬Job101Phase1021Shadow39Delta.Updated i := by
  refine ⟨(after100 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after100 phase trit).2 old
  · obtain ⟨v,E⟩ := hit.1
    change i=NexoPhase1021Shadow39.Whole v at E
    dsimp [NexoPhase1021Shadow39.Whole] at E
    factsGG149 phase E; omega
theorem after102 : LiveNow i ∧ ¬Job102Phase1021SignedGap6Delta.Updated i := by
  refine ⟨(after101 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after101 phase trit).2 old
  · obtain ⟨v,E⟩ := hit.1
    change i=NexoPhase1021SignedGap6Direct.O.at v at E
    dsimp [NexoPhase1021SignedGap6Direct.O,Prog.at] at E
    factsGG149 phase E; omega
omit trit in
theorem noO (v : Nat) (E : i=NexoPhase1021Gap15Direct.O.at v) : False := by
  dsimp [NexoPhase1021Gap15Direct.O,Prog.at] at E
  factsGG149 phase E; omega
theorem after103 : LiveNow i ∧ ¬Job103Phase1021Gap15Delta.Updated i := by
  refine ⟨(after102 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after102 phase trit).2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    exact (noO phase) v E
theorem after104 : LiveNow i ∧ ¬Job104Phase1021Gap15EvenDelta.Updated i := by
  refine ⟨(after103 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after103 phase trit).2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    exact (noO phase) v E
theorem after105 : LiveNow i ∧ ¬Job105Phase1021Gap3ProjectionDelta.Updated i := by
  refine ⟨(after104 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after104 phase trit).2 old
  · obtain ⟨v,k,h,m,b,E,F,hh,hm,G,C,T,ec⟩ := hit.1
    exact (noO phase) v E
theorem after106 : LiveNow i ∧ ¬Job106Phase1021Gap3HeightDelta.Updated i := by
  refine ⟨(after105 phase trit).1,?_⟩
  rintro (old|hit)
  · exact (after105 phase trit).2 old
  · obtain ⟨v,a,z,k,h,m,b,E,ha,F,G,hh,hm,E2,C,T,ec⟩ := hit.1
    exact (noO phase) v E
omit trit in
theorem notHeight (w : Nat) : i ≠ R370Y58Height.a.at w := by
  intro E
  have P := congrArg (fun x : Nat => x%2048) E
  dsimp [R370Y58Height.a,Prog.at] at P
  factsGG149 phase P; omega
theorem priorHeight : ¬R370Y58HeightActive.Prior i := by
  change ¬((Job106Phase1021Gap3HeightDelta.Updated i ∨ R370Y58.Cut i) ∨ R370Y58232.Cut i)
  rintro ((old|⟨t,E⟩)|⟨t,E⟩)
  · exact (after106 phase trit).2 old
  · have P := congrArg (fun x : Nat => x%2048) E
    dsimp [R370Y58.a,Prog.at] at P
    factsGG149 phase P; omega
  · have P := congrArg (fun x : Nat => x%2048) E
    dsimp [R370Y58232.a,Prog.at] at P
    factsGG149 phase P; omega
theorem offHeight : ¬R370Y58HeightActive.Updated i := by
  rintro (old|⟨h,r,_,_,E⟩)
  · exact (priorHeight phase trit) old
  · exact (notHeight phase) _ E
theorem offGapPrincipal : ¬Gap3PrincipalAfterHeight.Updated i := by
  rintro (old|hit)
  · exact (offHeight phase trit) old
  · obtain ⟨v,a,z,t,E,F,G⟩ := hit.1
    exact (noO phase) v E
theorem offComplement : ¬R370Y58ComplementRebase.Updated i := by
  rintro (old|⟨h,r,z,_,_,_,E⟩)
  · exact (offGapPrincipal phase trit) old
  · exact (notHeight phase) _ E
theorem offResidue6 : ¬R370Y58Residue6.Updated i := by
  rintro (old|⟨h,r,_,_,E⟩)
  · exact (offComplement phase trit) old
  · exact (notHeight phase) _ E
theorem offReturn1414 : ¬R370Y58Return1414.Updated i := by
  rintro (old|⟨h,l,r,z,_,_,_,E⟩)
  · exact (offResidue6 phase trit) old
  · exact (notHeight phase) _ E
theorem fresh : LiveNow i ∧ ¬R370Y58_7046.Updated i := by
  refine ⟨(after106 phase trit).1,?_⟩
  rintro (old|⟨h,r,_,_,E⟩)
  · exact (offReturn1414 phase trit) old
  · exact (notHeight phase) _ E
theorem offH94 : ¬R370Anchor7H94.Updated i := by
  rintro (old|⟨w,E⟩)
  · exact (fresh phase trit).2 old
  · dsimp [NexoAnchor7H94.O94,Prog.at] at E
    factsGG149 phase E; omega
theorem offH69 : ¬R370Anchor7Height69.Updated i := by
  rintro (old|⟨v,z,E,_,_⟩)
  · exact (offH94 phase trit) old
  · exact (noO phase) v E
theorem fresh997Before : LiveNow i ∧ ¬R370Anchor7Height63.Updated i := by
  refine ⟨(fresh phase trit).1,?_⟩
  rintro (old|⟨v,z,E,_,_⟩)
  · exact (offH69 phase trit) old
  · exact (noO phase) v E
omit trit in
theorem notStrictLow : ¬ShadowBurdaRational13StrictLowNet.Guard i := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,_,_,EE,RR⟩
  exact (noRat phase) f fm s eq
omit trit in
theorem notStrict127 : ¬BurdaStrict127Delta.Added i := by
  rintro ⟨⟨_,_,t,u,w,E,_,_⟩,_,_⟩
  dsimp [ShadowBurdaRational13Strict.row127,Prog.at] at E
  factsGG149 phase E; omega
theorem fresh997 : LiveNow i ∧ ¬R370BurdaStrictJoint.Updated i := by
  refine ⟨(fresh997Before phase trit).1,?_⟩
  rintro (old|low|high)
  · exact (fresh997Before phase trit).2 old
  · exact (notStrictLow phase) low
  · exact (notStrict127 phase) high
omit trit in
theorem notQ5 : ¬NexoBurdaQ5.Guard i := by
  rintro ⟨f,fm,s,u,w,l,eq,_,E,_,_,_⟩
  exact (noRat phase) f fm s eq
theorem freshQ5 : LiveNow i ∧ ¬R370BurdaQ5.Updated i := by
  refine ⟨(fresh997 phase trit).1,?_⟩
  rintro (old|q5)
  · exact (fresh997 phase trit).2 old
  · exact (notQ5 phase) q5
theorem freshDirect33 : LiveNow i ∧ ¬R370232Direct33Active.Updated i := by
  refine ⟨(freshQ5 phase trit).1,?_⟩
  rintro (old|⟨v,E⟩)
  · exact (freshQ5 phase trit).2 old
  · dsimp [NexoR370232Direct33.O,Prog.at] at E
    factsGG149 phase E; omega

theorem freshScale2 : LiveNow i ∧ ¬R370Scale2RouterActive.Updated i := by
  refine ⟨(freshDirect33 phase trit).1,?_⟩
  rintro (old|⟨p,hp,r,_,_,v,E⟩)
  · exact (freshDirect33 phase trit).2 old
  · have B : NexoR370Scale2Router.routes.all (fun e =>
      decide ((27*e.a)%2048≠149 ∧ e.d%2048=0))=true := by decide +kernel
    obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp B p hp)
    obtain ⟨k,hk⟩ : ∃ k, p.d=2048*k := ⟨p.d/2048,by factsGG149 hd; omega⟩
    dsimp only [NexoR370Scale2Router.O,Prog.at] at E
    rw [hk] at E
    simp only [Nat.mul_assoc] at E
    factsGG149 phase E ha;
    omega
end
end GGHistory149
