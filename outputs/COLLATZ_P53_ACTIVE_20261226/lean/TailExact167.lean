import TailFlattenBudget
namespace TailExact167
open Mask167
open RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown newRank weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 800000000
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




open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 800000000
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)

open Rest28Triple (Get)

def neq (p : Prog) (n : Nat) : Prop := p.a%Nat.gcd p.d 2048 ≠ n%Nat.gcd p.d 2048
instance (p : Prog) (n : Nat) : Decidable (neq p n) := by unfold neq; infer_instance
theorem notPhase {p : Prog} {n : Nat} (w : Nat) (h : neq p n) : (p.at w)%2048≠n := by
  intro e
  apply P53Three.affineAvoid (t:=w) h
  exact e
def off (p : Prog) : Prop := neq p 73 ∧ neq p 85 ∧ p.a%Nat.gcd p.d 1594323 ≠ 199290%Nat.gcd p.d 1594323 ∧ neq p 1793 ∧ p.a%Nat.gcd p.d 39582418599936 ≠ 176277%Nat.gcd p.d 39582418599936
instance (p : Prog) : Decidable (off p) := by unfold off; infer_instance
def checkLeaf (p : Prog) : Prop :=
   AffineFlex p.a p.d ∧
   masks.all (fun z => decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1))=true ∧
   p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d ∧
   off p
instance (p : Prog) : Decidable (checkLeaf p) := by unfold checkLeaf; infer_instance


def PointFresh (i : Nat) : Prop :=
  ¬Net15.Removed i ∧ ¬Phase1107GuardedCandidate.Cut i ∧ ¬Phase1107AdaptiveNet.Cut i ∧ ¬NineCRT.Cut i

private theorem disjoint (p : Prog) (b d t u : Nat)
    (h : p.a%Nat.gcd p.d d ≠ b%Nat.gcd p.d d) : p.at t ≠ b+d*u := by
  intro eq
  apply h
  have g := congrArg (fun x : Nat => x % Nat.gcd p.d d) eq
  change (p.a+p.d*t)%Nat.gcd p.d d = (b+d*u)%Nat.gcd p.d d at g
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left p.d d) (Nat.dvd_mul_right p.d t)),
      Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right p.d d) (Nat.dvd_mul_right d u)),
      Nat.add_zero, Nat.mod_mod] at g
  exact g

theorem fresh (p : Prog) (t : Nat)
    (old : (PortNightSeparation.oldRows.all fun z => decide
      (p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2 ∨ z=(461188698735007,5066549580791808)))=true)
    (no415 : ¬∃ u, p.at t=HostMulti.J415 u)
    (guard : p.a%Nat.gcd p.d 17179869184 ≠ 11239179347%Nat.gcd p.d 17179869184)
    (adaptive : Phase1107AdaptiveDirect.rows.all (fun r => decide
      (p.a%Nat.gcd p.d r.d ≠ r.a%Nat.gcd p.d r.d))=true)
    (nine : p.a%Nat.gcd p.d 219122084616339456 ≠ 88448257512461395%Nat.gcd p.d 219122084616339456)
    : PointFresh (p.at t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hn
    obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ hn
    rcases of_decide_eq_true (List.all_eq_true.mp old z hz) with dis|e
    · exact disjoint p z.1 z.2 t u dis eq
    · apply no415
      refine ⟨u,?_⟩
      rw [e] at eq
      exact eq
  · rintro ⟨u,eq,_⟩
    exact disjoint p 11239179347 17179869184 t u guard eq
  · rintro ⟨r,hr,u,eq,_⟩
    exact disjoint p r.a r.d t u (of_decide_eq_true (List.all_eq_true.mp adaptive r hr)) eq
  · rintro ⟨u,_,_,eq⟩
    apply disjoint p 88448257512461395 219122084616339456 t u nine
    unfold NineCRT.origin NineCRT.idx at eq
    omega

theorem port {w : Nat} {p : Prog} (s : checkLeaf p) (sep : Q19Exact.separate p) (point : PointFresh (p.at w))
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → i=p.at w →
       Transfer i) : Transfer (p.at w) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (p.at w)
  · exact P53Flex.neighborTransfer ng
  by_cases dr : Base0Direct27.Direct (p.at w)
  · exact Base0Direct27.transfer _ dr
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (p.at w)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fv
  obtain ⟨hf,hm,hr,hp⟩ := s
  obtain ⟨ho,noGuard,noAdaptive,noNine⟩ := point
  have hn : ∀ m n, (m,n) ∈ masks → (p.at w)%m≠n :=
    fun m n mem => P53Three.affineAvoid (t:=w) (of_decide_eq_true (List.all_eq_true.mp hm (m,n) mem))
  have old : WasPending (p.at w) := before (affineFlex _ _ w hf) hn (retain w hr) ng dr fv
  obtain ⟨a73,a85,_,a1793,a149⟩ := hp
  have avoidRow := Q19Exact.avoids sep w
  have s73 := notPhase (p:=p) (n:=73) w a73
  have s85 := notPhase (p:=p) (n:=85) w a85
  have s1793 := notPhase (p:=p) (n:=1793) w a1793
  have s149 : ∀ t, p.at w ≠ 176277+39582418599936*t := by
    intro t eq
    apply a149
    have g := congrArg (fun x : Nat => x % Nat.gcd p.d 39582418599936) eq
    change (p.a+p.d*w)%Nat.gcd p.d 39582418599936 = (176277+39582418599936*t)%Nat.gcd p.d 39582418599936 at g
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left p.d _) (Nat.dvd_mul_right p.d w)),
        Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right p.d _) (Nat.dvd_mul_right _ t)),
        Nat.add_zero, Nat.mod_mod] at g
    exact g
  refine get _ ?_ ?_ rfl
  all_goals clear ng dr fv hn hr hm hf get
  all_goals generalize eqi : p.at w = i at *
  · refine ⟨⟨old,?_,?_⟩,?_⟩
    · rintro (e|e|e)
      · exact s73 (by omega)
      · exact noGuard e
      · exact not85 s85 e
    · exact noAdaptive
    · exact noNine
  · rintro (prev|uv)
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
                    cases u
                    · exact avoidRow 113749 196608 t (by decide) eq
                    · exact avoidRow 15445 196608 t (by decide) eq
                    · exact avoidRow 198045 221184 t (by decide) eq
                    · exact avoidRow 187677 221184 t (by decide) eq
                    · exact avoidRow 170397 221184 t (by decide) eq
                    · exact avoidRow 133533 221184 t (by decide) eq
                    · exact avoidRow 40221 221184 t (by decide) eq
                    · exact avoidRow 15801 221184 t (by decide) eq
                    · exact avoidRow 14073 221184 t (by decide) eq
                    · exact avoidRow 17403 294912 t (by decide) eq
                    · exact avoidRow 52219 1769472 t (by decide) eq
                  · exact avoidRow 342289 463856467968 t (by decide) eq
                  · exact avoidRow 105 143327232 t (by decide) eq
                  · exact avoidRow 2053 463856467968 t (by decide) eq
                · exact avoidRow 2065 1020031160299843366158336 t (by decide) eq
              · exact avoidRow 2065 463856467968 t (by decide) eq
            · exact avoidRow 3921 880602513408 t (by decide) eq
          · apply s1793; rw [eq]; unfold No1873.k; omega
        · exact avoidRow 21201 4760622968832 t (by decide) eq
      · exact avoidRow 22335 5015306502144 t (by decide) eq
    · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
      · exact avoidRow 23529 5283615080448 t (by decide) eq
      · exact s149 t (eq.trans (by unfold No1855.v; omega))

private theorem outsideDelta (b d t : Nat) (hg : AvoidGate b d)
    (ph : (b+d*t)%2048≠1021) : ¬Delta (b+d*t) := by
  have no (x y v : Nat) (mem : (x,y) ∈ gateRows) (hxy : x<y) (eq : b+d*t=x+y*v) : False := by
    apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hg (x,y) mem))
    rw [eq]
    rw [Nat.add_mod x (y*v) y, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hxy
  rintro ((v7|six|nine)|recent)
  · exact ph (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p <;> simp only [SixGate.origin] at eq
    · exact no 2089 7247757312 v (by decide) (by decide) eq
    · exact no 2587 463856467968 v (by decide) (by decide) eq
    · exact no 2427 28991029248 v (by decide) (by decide) eq
    · exact no 2661 463856467968 v (by decide) (by decide) eq
    · exact no 2593 463856467968 v (by decide) (by decide) eq
    · exact no 2203 463856467968 v (by decide) (by decide) eq
  · obtain ⟨p,v,eq⟩ := nine
    cases p <;> simp only [RankGate.origin] at eq
    · exact no 2251 463856467968 v (by decide) (by decide) eq
    · exact no 2347 463856467968 v (by decide) (by decide) eq
    · exact no 2367 463856467968 v (by decide) (by decide) eq
    · exact no 2517 463856467968 v (by decide) (by decide) eq
    · exact no 2521 463856467968 v (by decide) (by decide) eq
    · exact no 2571 463856467968 v (by decide) (by decide) eq
    · exact no 2395 463856467968 v (by decide) (by decide) eq
    · exact no 2557 463856467968 v (by decide) (by decide) eq
    · exact no 2433 463856467968 v (by decide) (by decide) eq

  · apply ph
    rcases recent with ((⟨t,_,e⟩|⟨t,e⟩)|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩)|⟨t,_,e⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22] at e
    all_goals omega

private theorem prior_extra_residue {i : Nat} (h : K17FirstTwo.Extra i) : i%1594323=199290 := by
  rcases h with (⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl,_⟩|⟨n,rfl⟩)|⟨n,rfl⟩ <;>
    unfold PartitionK17.org InputK17.org <;> omega
private theorem joint_residue {i : Nat} (h : JointK17.Extra i) : i%1594323=199290 := by
  rcases h with ⟨t,rfl,_⟩|⟨t,rfl,_⟩
  · unfold LNewK17.org; omega
  · unfold LPortK17.org; omega

private theorem new_extra_phase {i : Nat} (h : Rest28Triple.Extra i) : i%2048=1021 := by
  obtain ⟨n,_,rfl⟩ := h
  unfold a ad
  omega

theorem payExact {a w : Nat} {p : Prog}
    (ok : checkLeaf p) (sep : Q19Exact.separate p) (point : PointFresh (p.at w))
    (price : NewDown a (p.at w))
    (off : p.at w%1594323≠199290 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : Get a) : Transfer (p.at w) := by
  apply port ok sep point
  rintro i live old rfl
  apply get _ live
  · rintro ((prior|priorExtra)|newExtra)
    · rcases prior with ((((c|j)|j|j)|delta)|e)
      · rcases LTwoK17.splitAll c with x|y
        · exact old x
        · exact off.1 (LTwoK17.residue y)
      · exact off.2 (LTwoK17.phaseJ j)
      · obtain ⟨v,e⟩ := j
        apply off.2
        unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
        omega
      · obtain ⟨v,_,e⟩ := j
        apply off.2
        unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
        omega
      · exact outsideDelta p.a p.d w gate off.2 delta
      · exact off.1 (joint_residue e)
    · exact off.1 (prior_extra_residue priorExtra)
    · exact off.2 (new_extra_phase newExtra)
  · exact price





#print axioms payExact
end TailExact167
