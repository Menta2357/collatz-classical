import J22HistoricalGuardResidual
namespace J22HistoricalGuardExact
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22HistoricalGuardResidual (Cut Proposed)
theorem edge_alive_fresh (t : Nat) :
    LiveNow (JointGate92V7Last22Guard.edge22 t) ∧
    ¬Joint1001.Candidate (JointGate92V7Last22Guard.edge22 t) := by
  refine ⟨JointGate92V7Last22Guard.aliveLast22 t, ?_⟩
  have hp : JointGate92V7Last22Guard.edge22 t%2048=1021 := by
    unfold JointGate92V7Last22Guard.edge22
    omega
  rintro (((((old|⟨s,e⟩)|⟨s,e⟩)|⟨s,e⟩)|⟨s,e⟩)|⟨s,e⟩|⟨s,e⟩)
  · exact JointGate92V7Last22Guard.freshLast22 t old
  · have hh := congrArg (fun x : Nat => x%2048) e
    change JointGate92V7Last22Guard.edge22 t%2048=Full2065.c s%2048 at hh
    unfold Full2065.c at hh
    omega
  · have hh := congrArg (fun x : Nat => x%2048) e
    change JointGate92V7Last22Guard.edge22 t%2048=No1873.k s%2048 at hh
    unfold No1873.k at hh
    omega
  · have hh := congrArg (fun x : Nat => x%2048) e
    change JointGate92V7Last22Guard.edge22 t%2048=No1793.p s%2048 at hh
    unfold No1793.p at hh
    omega
  · have hh := congrArg (fun x : Nat => x%2048) e
    change JointGate92V7Last22Guard.edge22 t%2048=No1793.q s%2048 at hh
    unfold No1793.q at hh
    omega
  · have hh := congrArg (fun x : Nat => x%2048) e
    change JointGate92V7Last22Guard.edge22 t%2048=No1855.u s%2048 at hh
    unfold No1855.u at hh
    omega
  · have hh := congrArg (fun x : Nat => x%2048) e
    change JointGate92V7Last22Guard.edge22 t%2048=No1855.v s%2048 at hh
    unfold No1855.v at hh
    omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · intro p
    have H : LiveNow i ∧ ¬Joint1001.Candidate i := by
      rcases p with ⟨t,rfl⟩|⟨t,rfl⟩
      · have eq : JointGate92V7Last22Guard.edge22 (3394068+4194304*t) = 619063729490312902831101+765023370224882524618752*t := by
          unfold JointGate92V7Last22Guard.edge22
          omega
        rw [←eq]
        exact edge_alive_fresh _
      · have eq : JointGate92V7Last22Guard.edge22 (22036+4194304*t) = 4019306113716673932285+765023370224882524618752*t := by
          unfold JointGate92V7Last22Guard.edge22
          omega
        rw [←eq]
        exact edge_alive_fresh _
    exact ⟨H.1,H.2,Or.inr p⟩

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Cut :=
  CollatzResidualBase0Rank0P53No1001_149.convergence_iff_remaining.trans
    J22HistoricalGuardResidual.remaining_iff

end J22HistoricalGuardExact
