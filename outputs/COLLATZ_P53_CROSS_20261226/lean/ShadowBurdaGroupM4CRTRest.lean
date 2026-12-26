import ShadowBurdaGroupM4CRT
import ShadowDyadicAdmissionExactV2
import PortNightLive
import CompressionDelta
namespace ShadowBurdaGroupM4SafeLiveRest
open Net15
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

private theorem before {j : Nat} (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r)
    (retain : ¬R107Adaptive.Added135 j)
    (ng : ¬Fusion701Pruned.NeighborGuard j) (direct : ¬Base0Direct27.Direct j)
    (fav : ¬CollatzResidualBase0Rank0A11Favorable.Removed j) : WasPending j := by
  have hu : P53Three.U j := uOfFlex hf ng direct fav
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
  refine ⟨live, retain,
    (n 2048 51 (by decide)), (n 2048 1569 (by decide)), ?_⟩
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h

private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp


def safePhases : List Nat := [799,953,983,1053,1173,1205,1463,1503,1643,1813,2011]
theorem phaseCases (b : Nat) (hb : b∈safePhases) : b=799 ∨ b=953 ∨ b=983 ∨ b=1053 ∨ b=1173 ∨ b=1205 ∨ b=1463 ∨ b=1503 ∨ b=1643 ∨ b=1813 ∨ b=2011 := by
  simpa [safePhases] using hb
def a (b t : Nat) := b+2048*t

theorem live (b t : Nat) (hbmem : b∈safePhases) (h3 : (a b t)%3≠2) (h54 : (a b t)%54≠9) : LiveNow (a b t) := by
  have hb := phaseCases b hbmem
  have ha : FlexSafe (b+2048*t) := by
    unfold a at h3 h54
    constructor <;> omega
  have hn : ∀ m r, (m,r) ∈ masks → (b+2048*t)%m≠r := by
    intro m r mem
    have all : safePhases.all (fun z => masks.all (fun p => decide (z%Nat.gcd 2048 p.1 ≠ p.2%Nat.gcd 2048 p.1)))=true := by decide +kernel
    have hm := List.all_eq_true.mp all b hbmem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  have allR : safePhases.all (fun z => decide (z%Nat.gcd 2048 R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd 2048 R107Adaptive.row.d))=true := by decide +kernel
  have hr' := retain (b:=b) (d:=2048) t (of_decide_eq_true (List.all_eq_true.mp allR b hbmem))
  generalize eq : b+2048*t = i at *
  have h : i%2048=b := by omega
  have old := before ha hn hr' (by
    rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega) (by
    rintro ⟨s,rev,k,c,pre,entry,odd,ph⟩
    cases pre <;> omega) (by
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega)
  change LiveNow (b+2048*t)
  rw [eq]
  refine ⟨⟨old,?_,?_⟩,?_⟩
  · rintro (p|p|p)
    · omega
    · have hp := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  · intro p
    have hp := Phase1107AfterTriple.on1107 p; omega
  · rintro ⟨v,_,_,he⟩
    unfold NineCRT.origin NineCRT.idx at he; omega
end ShadowBurdaGroupM4SafeLiveRest

namespace ShadowBurdaGroupM4FreshRest
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals
open RebaseJointLast22GuardNo1873 (Delta)
open ShadowBurdaGroupM4SafeLiveRest (a safePhases phaseCases)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem old (b t : Nat) (hbmem : b∈safePhases) : ¬Joint1001.Candidate (a b t) := by
  have hb := phaseCases b hbmem
  let p : Prog := ⟨b,2048⟩
  have ho : ¬Net15.Removed (a b t) := by
    intro old
    obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ old
    have all : safePhases.all (fun r => PortNightSeparation.oldRows.all (fun z => decide (r%Nat.gcd 2048 z.2 ≠ z.1%Nat.gcd 2048 z.2)))=true := by decide +kernel
    have hc : PortNightSeparation.oldRows.all (fun z => decide (p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2))=true := List.all_eq_true.mp all b hbmem
    have D := of_decide_eq_true (List.all_eq_true.mp hc z hz)
    apply D
    change p.a+p.d*t=z.1+z.2*u at eq
    have g := congrArg (fun x : Nat => x % Nat.gcd p.d z.2) eq
    dsimp only at g
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left p.d z.2),
        Nat.add_mod z.1 (z.2*u),Nat.mul_mod z.2 u,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right p.d z.2)] at g
    simpa only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using g
  have s1 : (a b t)%2048≠1109 := by unfold a;omega
  have s2 : (a b t)%2048≠1437 := by unfold a;omega
  have s3 : (a b t)%2048≠1309 := by unfold a;omega
  have s4 : (a b t)%2048≠413 := by unfold a;omega
  have s6 : (a b t)%2048≠1465 := by unfold a;omega
  have s7 : (a b t)%2048≠1785 := by unfold a;omega
  have s8 : (a b t)%2048≠1019 := by unfold a;omega
  have s273 : (a b t)%2048≠273 := by unfold a;omega
  have s105 : (a b t)%2048≠105 := by unfold a;omega
  have s5 : (a b t)%2048≠5 := by unfold a;omega
  have s17 : (a b t)%2048≠17 := by unfold a;omega
  have s1873 : (a b t)%2048≠1873 := by unfold a;omega
  have s1793 : (a b t)%2048≠1793 := by unfold a;omega
  have s721 : (a b t)%2048≠721 := by unfold a;omega
  have s1855 : (a b t)%2048≠1855 := by unfold a;omega
  have s1001 : (a b t)%2048≠1001 := by unfold a;omega
  have s149 : (a b t)%2048≠149 := by unfold a;omega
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
    · apply s149; rw [eq]; unfold No1855.v; omega

theorem gate (b t : Nat) (hbmem : b∈safePhases) : ¬Delta (a b t) := by
  have hb := phaseCases b hbmem
  rintro ((v7|six|nine)|recent)
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold a at H; omega
  · obtain ⟨p,v,eq⟩ := six
    cases p <;> simp only [SixGate.origin,a] at eq <;> omega
  · obtain ⟨p,v,eq⟩ := nine
    cases p <;> simp only [RankGate.origin,a] at eq <;> omega
  · rcases recent with ((⟨v,_,e⟩|⟨v,e⟩)|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)|⟨v,_,e⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22,a] at e
    all_goals omega

theorem fresh (b t : Nat) (hbmem : b∈safePhases) (h3 : (a b t)%3≠2) (h54 : (a b t)%54≠9) : LiveNow (a b t) ∧ ¬CompressionDelta.Updated (a b t) := by
  have hb := phaseCases b hbmem
  refine ⟨ShadowBurdaGroupM4SafeLiveRest.live b t hbmem h3 h54,CompressionDelta.retain ?_ (by unfold a;omega) (by unfold a;omega)⟩
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact old b t hbmem x
    · have h := LTwoK17.phaseAll x; unfold a at h;omega
  · have h := LTwoK17.phaseJ j; unfold a at h;omega
  · obtain ⟨v,e⟩ := j
    unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad a at e; omega
  · obtain ⟨v,_,e⟩ := j
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad a at e; omega
  · exact gate b t hbmem delta
  · have h := JointK17.phase e; unfold a at h;omega
  · unfold K17FirstTwo.Extra K17FirstTwo.First at extra
    rcases extra with (v|x|p|f)|e
    · have h := V16K17.phase v; unfold a at h;omega
    · have h := XHK17.phase x; unfold a at h;omega
    · have h := PortXHK17.phase p; unfold a at h;omega
    · have h := FiveXHK17.phase f; unfold a at h;omega
    · obtain ⟨m,e⟩ := e
      unfold PartitionK17.org InputK17.org a at e;omega

theorem liveIff (i : Nat) (phase : i%2048∈safePhases) :
    LiveNow i ↔ i%3≠2 ∧ i%54≠9 := by
  constructor
  · intro l
    exact ⟨(ShadowOrientedGetAdmissionWallV2.liveNecessary l).2.1,
      fun h => ShadowDyadicAdmissionExactV2.historicalVeto h l⟩
  · intro h
    let b:=i%2048
    have eq : i=b+2048*(i/2048) := by unfold b; omega
    rw [eq] at h ⊢
    exact ShadowBurdaGroupM4SafeLiveRest.live b _ phase h.1 h.2

theorem retention (i : Nat) (phase : i%2048∈safePhases) (h3 : i%3≠2) (h54 : i%54≠9) :
    LiveNow i ∧ ¬CompressionDelta.Updated i := by
  let b:=i%2048
  have E : i=b+2048*(i/2048) := by unfold b; omega
  rw [E] at h3 h54 ⊢
  exact fresh b _ phase h3 h54

open ShadowBurdaGroup1Minus4 (Entry entries PairRow pairs)
theorem entryPhase : entries.all (fun e => decide (e.root.a<2048 ∧ e.root.d=2048))=true := by decide +kernel
theorem net (e : Entry) (mem : e∈entries) (t : Nat)
    (safe : e.root.a∈safePhases)
    (h3 : (e.root.at t)%3≠2) (h54 : (e.root.at t)%54≠9)
    (r : PairRow) (pr : r∈pairs) (s : Nat) (E : e.base.at t=r.root.at s) :
    LiveNow (e.root.at t) ∧ ¬CompressionDelta.Updated (e.root.at t) ∧
    (e.root.at t)%2048∈safePhases ∧
    (¬∃ v : Nat, e.root.at t=15373+16384*v) ∧
    (¬∃ v : Nat, e.root.at t=99967+262144*v) ∧
    (¬∃ v : Nat, e.root.at t=188887+524288*v) ∧
    (e.root.at t)%2048≠1175 ∧ Transfer (e.root.at t) := by
  have chk := of_decide_eq_true (List.all_eq_true.mp entryPhase e mem)
  have phase : (e.root.at t)%2048=e.root.a := by
    unfold Prog.at
    rw [chk.2]
    omega
  have hph : (e.root.at t)%2048∈safePhases := by rw [phase]; exact safe
  have H := phaseCases _ hph
  obtain ⟨l,c⟩ := retention _ hph h3 h54
  refine ⟨l,c,hph,?_,?_,?_,by omega,ShadowBurdaGroup1Minus4.transfer e mem t r pr s E⟩
  · rintro ⟨v,e⟩; omega
  · rintro ⟨v,e⟩; omega
  · rintro ⟨v,e⟩; omega
end ShadowBurdaGroupM4FreshRest

namespace ShadowBurdaGroupM4CRTRest
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted CentralBridge
open ShadowBurdaGroup1Minus4 (Entry PairRow entries pairs)
open ShadowBurdaGroupM4SafeLiveRest (safePhases)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧
  ∃ e : Entry, e∈entries ∧ e.root.a∈safePhases ∧ i%2048=e.root.a ∧
    ∃ r : PairRow, r∈pairs ∧ (e.base.at (i/2048))%r.root.d=r.root.a

theorem affineOfMod (p : Prog) (n : Nat) (h : n%p.d=p.a) :
    n=p.at (n/p.d) := by
  unfold Prog.at
  rw [←h,Nat.mod_add_div]

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧ i%2048∈safePhases ∧
    (¬∃ v : Nat, i=15373+16384*v) ∧
    (¬∃ v : Nat, i=99967+262144*v) ∧
    (¬∃ v : Nat, i=188887+524288*v) ∧ i%2048≠1175 ∧ Transfer i := by
  obtain ⟨h3,h54,e,mem,safe,phase,r,pr,hm⟩ := g
  let t:=i/2048
  have C := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaGroupM4FreshRest.entryPhase e mem)
  have I : i=e.root.at t := by
    unfold t Prog.at
    rw [C.2,←phase,Nat.mod_add_div]
  have E := affineOfMod r.root (e.base.at t) hm
  rw [I] at h3 h54 ⊢
  exact ShadowBurdaGroupM4FreshRest.net e mem t safe h3 h54 r pr _ E
def safeEntries := entries.filter (fun e => decide (e.root.a∈safePhases))
def inv : Nat → Nat
  | 19683 => 6347
  | 729 => 7529
  | 2187 => 7971
  | 6561 => 2657
  | _ => 0
def start (e : Entry) (r : PairRow) : Nat :=
  ((r.root.a+r.root.d-e.base.a%r.root.d)*inv e.base.d)%r.root.d
def valid (e : Entry) (r : PairRow) : Bool :=
  decide ((e.base.at (start e r))%r.root.d=r.root.a ∧ start e r<r.root.d)
theorem allCRT : safeEntries.all (fun e => pairs.all (valid e))=true := by
  decide +kernel

theorem crt (e : Entry) (em : e∈entries) (safe : e.root.a∈safePhases)
    (r : PairRow) (pr : r∈pairs) (w : Nat) :
    (e.base.at (start e r+r.root.d*w))%r.root.d=r.root.a := by
  have sm : e∈safeEntries := by simp [safeEntries,em,safe]
  have ok := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allCRT e sm) r pr)
  have ex : e.base.at (start e r+r.root.d*w) =
      e.base.at (start e r)+r.root.d*(e.base.d*w) := by
    simp only [Prog.at,Nat.mul_add,Nat.add_assoc]
    ac_rfl
  rw [ex,Nat.add_mul_mod_self_left,ok.1]

def cylinder (e : Entry) (r : PairRow) (w : Nat) := e.root.at (start e r+r.root.d*w)
theorem guardOfCylinder (e : Entry) (em : e∈entries) (safe : e.root.a∈safePhases)
    (r : PairRow) (pr : r∈pairs) (w : Nat)
    (h3 : cylinder e r w%3≠2) (h54 : cylinder e r w%54≠9) : Guard (cylinder e r w) := by
  have chk := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaGroupM4FreshRest.entryPhase e em)
  have I : cylinder e r w = e.root.a+2048*(start e r+r.root.d*w) := by
    unfold cylinder Prog.at
    rw [chk.2]
  have D : cylinder e r w/2048=start e r+r.root.d*w := by rw [I]; omega
  have M : cylinder e r w%2048=e.root.a := by rw [I]; omega
  refine ⟨h3,h54,e,em,safe,M,r,pr,?_⟩
  rw [D]
  exact crt e em safe r pr w

theorem witness : Guard 148255 := by
  let e : Entry := ⟨⟨799,2048⟩,⟨2562,6561⟩,false⟩
  let r : PairRow := ⟨⟨10,64⟩,6,⟨2,9⟩⟩
  exact ⟨by decide,by decide,e,by decide +kernel,by decide +kernel,by decide +kernel,r,by decide +kernel,by decide +kernel⟩
end ShadowBurdaGroupM4CRTRest
