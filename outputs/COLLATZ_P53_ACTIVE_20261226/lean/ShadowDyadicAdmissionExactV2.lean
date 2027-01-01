import ShadowDyadic1037Complement
import ShadowDyadic1663Active
import PortNightLive
namespace ShadowDyadic1663ComplementLive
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
set_option maxRecDepth 262144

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


def a (t : Nat) := 99967+262144*t

theorem live (t : Nat) (h3 : (a t)%3≠2) (h54 : (a t)%54≠9) : LiveNow (a t) := by
  have ha : FlexSafe (99967+262144*t) := by
    unfold a at h3 h54
    constructor <;> omega
  have hn : ∀ m r, (m,r) ∈ masks → (99967+262144*t)%m≠r := by
    intro m r mem
    have hm : masks.all (fun p => decide (99967%Nat.gcd 262144 p.1 ≠ p.2%Nat.gcd 262144 p.1))=true := by decide +kernel
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  have hr' := retain (b:=99967) (d:=262144) t (by decide +kernel)
  generalize eq : 99967+262144*t = i at *
  have h : i%2048=1663 := by omega
  have old := before ha hn hr' (by
    rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega) (by
    rintro ⟨s,rev,k,c,pre,entry,odd,ph⟩
    cases pre <;> omega) (by
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega)
  change LiveNow (99967+262144*t)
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
end ShadowDyadic1663ComplementLive

namespace ShadowDyadic1663Complement
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals
open RebaseJointLast22GuardNo1873 (Delta)
open ShadowDyadic1663ComplementLive (a)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem old (t : Nat) : ¬Joint1001.Candidate (a t) := by
  let p : Prog := ⟨99967,262144⟩
  have ho : ¬Net15.Removed (a t) := by
    intro old
    obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ old
    have hc : PortNightSeparation.oldRows.all (fun z => decide (p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2))=true := by decide +kernel
    have D := of_decide_eq_true (List.all_eq_true.mp hc z hz)
    apply D
    change p.a+p.d*t=z.1+z.2*u at eq
    have g := congrArg (fun x : Nat => x % Nat.gcd p.d z.2) eq
    dsimp only at g
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left p.d z.2),
        Nat.add_mod z.1 (z.2*u),Nat.mul_mod z.2 u,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right p.d z.2)] at g
    simpa only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using g
  have s1 : (a t)%2048≠1109 := by unfold a;omega
  have s2 : (a t)%2048≠1437 := by unfold a;omega
  have s3 : (a t)%2048≠1309 := by unfold a;omega
  have s4 : (a t)%2048≠413 := by unfold a;omega
  have s6 : (a t)%2048≠1465 := by unfold a;omega
  have s7 : (a t)%2048≠1785 := by unfold a;omega
  have s8 : (a t)%2048≠1019 := by unfold a;omega
  have s273 : (a t)%2048≠273 := by unfold a;omega
  have s105 : (a t)%2048≠105 := by unfold a;omega
  have s5 : (a t)%2048≠5 := by unfold a;omega
  have s17 : (a t)%2048≠17 := by unfold a;omega
  have s1873 : (a t)%2048≠1873 := by unfold a;omega
  have s1793 : (a t)%2048≠1793 := by unfold a;omega
  have s721 : (a t)%2048≠721 := by unfold a;omega
  have s1855 : (a t)%2048≠1855 := by unfold a;omega
  have s1001 : (a t)%2048≠1001 := by unfold a;omega
  have s149 : (a t)%2048≠149 := by unfold a;omega
  generalize he : a t=i at *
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

theorem gate (t : Nat) : ¬Delta (a t) := by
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

theorem fresh (t : Nat) (h3 : (a t)%3≠2) (h54 : (a t)%54≠9) : LiveNow (a t) ∧ ¬CompressionDelta.Updated (a t) := by
  refine ⟨ShadowDyadic1663ComplementLive.live t h3 h54,CompressionDelta.retain ?_ (by unfold a;omega) (by unfold a;omega)⟩
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact old t x
    · have h := LTwoK17.phaseAll x; unfold a at h;omega
  · have h := LTwoK17.phaseJ j; unfold a at h;omega
  · obtain ⟨v,e⟩ := j
    unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad a at e; omega
  · obtain ⟨v,_,e⟩ := j
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad a at e; omega
  · exact gate t delta
  · have h := JointK17.phase e; unfold a at h;omega
  · unfold K17FirstTwo.Extra K17FirstTwo.First at extra
    rcases extra with (v|x|p|f)|e
    · have h := V16K17.phase v; unfold a at h;omega
    · have h := XHK17.phase x; unfold a at h;omega
    · have h := PortXHK17.phase p; unfold a at h;omega
    · have h := FiveXHK17.phase f; unfold a at h;omega
    · obtain ⟨m,e⟩ := e
      unfold PartitionK17.org InputK17.org a at e;omega


theorem complement (u : Nat) (h : u%3=2) (h9 : u%27≠23) :
    LiveNow (99967+262144*u) ∧ ¬CompressionDelta.Updated (99967+262144*u) ∧
    (¬∃ t : Nat, 99967+262144*u=2334134123533+2507653251072*t) ∧
    (¬∃ t : Nat, 99967+262144*u=1237946393047+2507653251072*t) ∧
    Transfer (99967+262144*u) := by
  have H := fresh u (by unfold a; omega) (by unfold a; omega)
  refine ⟨H.1,H.2,?_,?_,?_⟩
  · rintro ⟨t,eq⟩; omega
  · rintro ⟨t,eq⟩; omega
  · apply ShadowOrientedForwardDyadicExtension.transfer
    right
    omega
end ShadowDyadic1663Complement

namespace ShadowDyadicAdmissionExactV2
open CentralBridge Phase85Unweighted

theorem historicalVeto {i : Nat} (h : i%54=9) : ¬LiveNow i := by
  intro live
  have L : P53Local521.Live i := live.1.1.1.1
  have P : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i :=
    ((P53Local521.liveSpec i).mp L).1.1.1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,no1,no63,no117⟩ := P
  have E : i%162=9 ∨ i%162=63 ∨ i%162=117 := by omega
  rcases E with E|E|E
  · apply no1 (i/162)
    unfold Base0Lift1Direct.a1
    omega
  · exact no63 ⟨i/162, by unfold CollatzResidualBase0Rank0Phase63.a; omega⟩
  · exact no117 ⟨i/162, by unfold CollatzResidualBase0Rank0Phase117.a; omega⟩

theorem live1037 (u : Nat) :
    LiveNow (15373+16384*u) ↔ u%3≠1 ∧ u%27≠11 := by
  constructor
  · intro l
    exact ⟨fun h => ShadowDyadic1037Active.vetoTrit2 u h l,
      fun h => historicalVeto (by omega) l⟩
  · rintro ⟨h,h9⟩
    exact ShadowDyadic1037ComplementLive.live u (by unfold ShadowDyadic1037ComplementLive.a; omega)
      (by unfold ShadowDyadic1037ComplementLive.a; omega)

theorem live1663 (u : Nat) :
    LiveNow (99967+262144*u) ↔ u%3≠1 ∧ u%27≠23 := by
  constructor
  · intro l
    exact ⟨fun h => ShadowDyadic1663Active.vetoTrit2 u h l,
      fun h => historicalVeto (by omega) l⟩
  · rintro ⟨h,h9⟩
    exact ShadowDyadic1663ComplementLive.live u (by unfold ShadowDyadic1663ComplementLive.a; omega)
      (by unfold ShadowDyadic1663ComplementLive.a; omega)
end ShadowDyadicAdmissionExactV2
