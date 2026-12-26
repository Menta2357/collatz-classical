import J22HistoricalGuardRoutes
import CollatzResidualBase0Rank0P53No1001_149

namespace J22HistoricalGuardResidual
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock GapSkewFast103
open P53Balance (Live)
open GapSeven205Compose (masks)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (NewlyRemoved)
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

private theorem give {j : Nat} (ih : Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → Transfer j) (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (retain : ¬R107Adaptive.Added135 j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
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
  refine ih live retain
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_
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

private theorem not56 (b d t : Nat)
    (h : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152) :
    ¬ Phase1107AdaptiveNet.Cut (b+d*t) := by
  rintro ⟨r, hr, u, eq, _⟩
  have all : Phase1107AdaptiveDirect.rows.all (fun r =>
    decide (r.a%49152=1107 ∧ r.d%49152=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply P53Three.affineAvoid (t:=t) h
  change b+d*t=r.a+r.d*u at eq
  have he : (r.a+r.d*u)%49152=1107 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hd]
    simp
  rw [eq]
  exact he

private theorem notNine (b d t : Nat)
    (h : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456) :
    ¬ NineCRT.Cut (b+d*t) := by
  rintro ⟨v,_,_,eq⟩
  have eq' : b+d*t=88448257512461395+219122084616339456*v := by
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  apply P53Three.affineAvoid (t:=t) h
  omega

private theorem localPay (b d t : Nat) (ext : LiveNow (b+d*t) → Transfer (b+d*t))
    (hf : AffineFlex b d)
    (hm : masks.all (fun p => decide (b%Nat.gcd d p.1 ≠ p.2%Nat.gcd d p.1))=true)
    (hr : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d)
    (h73 : b%Nat.gcd d 2048 ≠ 73%Nat.gcd d 2048)
    (h85 : b%Nat.gcd d 2048 ≠ 85%Nat.gcd d 2048)
    (h56 : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152)
    (hN : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456)
    (h17 : ¬Phase1107GuardedCandidate.Cut (b+d*t)) : Transfer (b+d*t) := by
  apply give
  · intro l a p q c
    apply ext
    refine ⟨⟨⟨l,a,p,q,c⟩,?_,not56 b d t h56⟩, notNine b d t hN⟩
    rintro (e|e|e)
    · exact P53Three.affineAvoid (t:=t) h73 e
    · exact h17 e
    · have h' : (b+d*t)%2048≠85 := by
        intro he
        exact P53Three.affineAvoid (t:=t) h85 he
      exact not85 h' e
  · exact affineFlex b d t hf
  · intro m r mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  · exact retain t hr






def Proposed (i : Nat) := (∃ t, i=619063729490312902831101+765023370224882524618752*t) ∨
    (∃ t, i=4019306113716673932285+765023370224882524618752*t)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
def late : List (Nat×Nat) := [(880602513408,3921),(60183678025728,268033),(4760622968832,21201),(5015306502144,22335),(5283615080448,23529),(39582418599936,176277)]
abbrev LateOK (b d : Nat) : Prop := late.all (fun r => decide (b%Nat.gcd d r.1 ≠ r.2%Nat.gcd d r.1))=true
private theorem noLate (b d t m r v : Nat) (ok : LateOK b d)
    (mem : (m,r) ∈ late) (lt : r<m) (eq : b+d*t=r+m*v) : False := by
  apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp ok (m,r) mem))
  rw [eq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt lt

private theorem pay (a da b d t : Nat) (rst : Rest Cut)
    (h : PortV7WideMainChecks.leafOK a da b d=true)
    (hFull : JointGate92V7Last22Guard.Avoid42 b d) (hLate : LateOK b d) :
    Transfer (b+d*t) := by
  simp only [PortV7WideMainChecks.leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, _⟩ := h
  have hist := PortV7ExteriorGuard.notRemoved b d t hOut
  have ph := P53Three.affineAvoid (t:=t) hPhase
  have outside : ¬ Cut (b+d*t) := by
    rintro (active | recent)
    · rcases active with active|hUV
      · rcases active with active|⟨v,e⟩
        · rcases active with active|⟨v,e⟩
          · rcases active with active|⟨v,e⟩
            · rcases active with active|⟨v,e⟩
              · rcases active with level|new
                · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp level with historical|⟨k,eq⟩
                  · exact hist historical
                  · exact JointGate92V7Last22Guard.avoid42 b d t hFull ⟨2^41*k, by unfold Full2065.a; omega⟩
                · exact JointGate92V7Last22Guard.avoid42 b d t hFull new
              · exact noLate b d t 880602513408 3921 v hLate (by decide) (by decide) e
            · exact noLate b d t 60183678025728 268033 v hLate (by decide) (by decide) e
          · exact noLate b d t 4760622968832 21201 v hLate (by decide) (by decide) e
        · exact noLate b d t 5015306502144 22335 v hLate (by decide) (by decide) e
      · rcases hUV with ⟨v,e⟩|⟨v,e⟩
        · exact noLate b d t 5283615080448 23529 v hLate (by decide) (by decide) e
        · exact noLate b d t 39582418599936 176277 v hLate (by decide) (by decide) e
    · rcases recent with ⟨v, e⟩|⟨v,e⟩ <;> apply ph <;> omega
  apply localPay b d t (fun live => rst _ live outside) hf hm hr h73 h85 h56 hN
  intro hc
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ hc)
theorem route2 (t : Nat) (rst : Rest Cut) : Transfer (619063729490312902831101+765023370224882524618752*t) :=
  J22HistoricalGuardRoutes.branch2 t
    (pay 619063729490312902831101 765023370224882524618752 11180936635563897082609 13817119982545834868736 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 619063729490312902831101 765023370224882524618752 50314214860037536871743 62177039921456256909312 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 619063729490312902831101 765023370224882524618752 67085619813383382495649 82902719895275009212416 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 619063729490312902831101 765023370224882524618752 89447493084511176660859 110536959860366678949888 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 619063729490312902831101 765023370224882524618752 4716957643128519081721 5829097492636524085248 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
theorem route5 (t : Nat) (rst : Rest Cut) : Transfer (4019306113716673932285+765023370224882524618752*t) :=
  J22HistoricalGuardRoutes.branch5 t
    (pay 4019306113716673932285 765023370224882524618752 290371442135047097305 55268479930183339474944 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 4019306113716673932285 765023370224882524618752 27222322700160665371 5181419993454688075776 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 4019306113716673932285 765023370224882524618752 183750678226084491259 34974584955819144511488 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 4019306113716673932285 765023370224882524618752 13611161350080332683 2590709996727344037888 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 4019306113716673932285 765023370224882524618752 108889290800642661469 20725679973818752303104 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (pay 4019306113716673932285 765023370224882524618752 40833484050240998049 7772129990182032113664 t rst (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := by
  constructor
  · intro rst i hl ho
    exact rst i hl (fun z => ho (.inl z))
  · intro rst i hl ho
    by_cases h : Proposed i
    · rcases h with ⟨t,rfl⟩|⟨t,rfl⟩
      · exact route2 t rst
      · exact route5 t rst
    · exact rst i hl (fun z => z.elim ho h)

end J22HistoricalGuardResidual
