import Q19Exact
namespace NexoQ19Strict
open Mask167
open RankedUnion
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
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
open Rest28Shadow34 (a ad m)
open P53Balance (newRank)
open Q19Exact (checkLeaf separate port)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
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

private theorem prior_extra_phase {i : Nat} (h : K17FirstTwo.Extra i) : i%2048=167 := by
  rcases h with (v|x|p|f)|⟨n,rfl⟩
  · exact V16K17.phase v
  · exact XHK17.phase x
  · exact PortXHK17.phase p
  · exact FiveXHK17.phase f
  · dsimp [PartitionK17.org,InputK17.org,Early146.mt]
    omega

private theorem new_extra_phase {i : Nat} (h : Rest28Triple.Extra i) : i%2048=1021 := by
  obtain ⟨n,_,rfl⟩ := h
  unfold a ad
  omega

theorem payExactStrict {a w : Nat} {p : Prog}
    (ok : checkLeaf p) (sep : separate p)
    (price : newRank (p.at w) < newRank a)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank a → Transfer j) : Transfer (p.at w) := by
  apply port ok sep
  rintro i live old rfl
  apply get _ live
  · rintro ((prior|priorExtra)|newExtra)
    · rcases prior with ((((c|j)|j|j)|delta)|e)
      · rcases LTwoK17.splitAll c with x|y
        · exact old x
        · exact off.1 (LTwoK17.phaseAll y)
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
      · exact off.1 (JointK17.phase e)
    · exact off.1 (prior_extra_phase priorExtra)
    · exact off.2 (new_extra_phase newExtra)
  · exact price




end NexoQ19Strict
#print axioms NexoQ19Strict.payExactStrict
