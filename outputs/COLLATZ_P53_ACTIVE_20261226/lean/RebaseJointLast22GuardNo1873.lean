import JointGate92V7Last22Guard
import CollatzResidualBase0Rank0P53No1873
namespace RebaseJointLast22GuardNo1873
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open No1873 (j k)
abbrev J512 := JointGate92V7Last22Guard.Cut
def Cut (i : Nat) := J512 i ∨ No1873.Cut i

private theorem meet_cj (t : Nat) : Converges (X (Full2065.c t)) → Converges (X (j t)) := by
  have h := shift_meet (xp ⟨3921,880602513408⟩) 27 (xp ⟨183,41278242816⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_jk (t : Nat) : Converges (Y (j t)) → Converges (X (k t)) := by
  have h := shift_meet (yp ⟨183,41278242816⟩) 21 (xp ⟨268033,60183678025728⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_kc (t : Nat) : Converges (Y (k t)) → Converges (Y (Full2065.c t)) := by
  have h := shift_meet (yp ⟨268033,60183678025728⟩) 22 (yp ⟨3921,880602513408⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route_c (t : Nat) (pj : Transfer (j t)) (pk : Transfer (k t)) : Transfer (Full2065.c t) :=
  fun hx => meet_kc t (pk (meet_jk t (pj (meet_cj t hx))))


private theorem phaseAvoid (i : Nat) (h : i%2048=183 ∨ i%2048=1793)
    (out : ¬Full2065.Candidate i) : ¬ J512 i := by
  rintro ((prior|((old|v7)|six|nine))|j2)
  · exact out prior
  · exact out (.inl ((CollatzResidualBase0Rank0P53Level41.accumulated i).mpr (.inl old)))
  · have := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] at h <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] at h <;> omega
  · rcases j2 with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
    · unfold JointGate92V7Bridge6_22.target at h
      omega
    · unfold JointGate92V7Bridge6_22.target3 at h
      omega
    · unfold JointGate92V7Bridge6_22.target6 at h
      omega
    · unfold JointGate92V7Bridge6_22.target54 at h
      omega
    · unfold JointGate92V7Bridge6_22.target86 at h
      omega
    · unfold JointGate92V7Bridge6_22.target118 at h
      omega
    · unfold JointGate92V7Last22Guard.edge22 at h
      omega

theorem restore_joint : Rest J512 ↔ Rest Cut := by
  constructor
  · intro prev i hi hout
    exact prev i hi (fun hj => hout (.inl hj))
  · intro rest i hi hout
    by_cases h : No1873.Cut i
    · obtain ⟨t,rfl⟩ := h
      have hj := No1873.available_j t
      have hk := No1873.available_k t
      exact route_c t
        (rest (j t) hj.1 (fun z => z.elim (phaseAvoid _ (.inl (by unfold j; omega)) (fun o => hj.2 (.inl o))) (fun o => hj.2 (.inr o))))
        (rest (k t) hk.1 (fun z => z.elim (phaseAvoid _ (.inr (by unfold k; omega)) (fun o => hk.2 (.inl o))) (fun o => hk.2 (.inr o))))
    · exact rest i hi (fun z => z.elim hout h)

theorem remaining_iff : CollatzResidualBase0Rank0P53No1873.Remaining0 ↔ Rest Cut :=
  CollatzResidualBase0Rank0P53No1873.remaining_iff.symm.trans
    (JointGate92V7Last22Guard.remaining_iff.trans restore_joint)

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Cut :=
  CollatzResidualBase0Rank0P53No1873.convergence_iff_remaining.trans remaining_iff

abbrev Delta (i : Nat) :=
  (PortV7TerminalWideUnion.Candidate i ∨ SixGate.Cut i ∨ RankGate.Cut i) ∨ JointGate92V7Last22Guard.Candidate i

theorem delta_disjoint_1873 (i : Nat) (h : Delta i) : ¬ No1873.Cut i := by
  rintro ⟨t,rfl⟩
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold Full2065.c at H
    omega
  · obtain ⟨p,u,eq⟩ := six
    have H := congrArg (fun x : Nat => x%2048) eq
    change Full2065.c t%2048=SixGate.origin p u%2048 at H
    cases p <;> simp only [Full2065.c,SixGate.origin] at H <;> omega
  · obtain ⟨p,u,eq⟩ := nine
    have H := congrArg (fun x : Nat => x%2048) eq
    change Full2065.c t%2048=RankGate.origin p u%2048 at H
    cases p <;> simp only [Full2065.c,RankGate.origin] at H <;> omega
  · rcases j2 with ((⟨u,_,eq⟩|⟨u,eq⟩)|⟨u,eq⟩|⟨u,eq⟩|⟨u,eq⟩|⟨u,eq⟩)|⟨u,_,eq⟩
    · have H := congrArg (fun x : Nat => x%2048) eq
      change Full2065.c t%2048=JointGate92V7Bridge6_22.target u%2048 at H
      unfold Full2065.c JointGate92V7Bridge6_22.target at H
      omega
    · have H := congrArg (fun x : Nat => x%2048) eq
      change Full2065.c t%2048=JointGate92V7Bridge6_22.target3 u%2048 at H
      unfold Full2065.c JointGate92V7Bridge6_22.target3 at H
      omega
    · have H := congrArg (fun x : Nat => x%2048) eq
      change Full2065.c t%2048=JointGate92V7Bridge6_22.target6 u%2048 at H
      unfold Full2065.c JointGate92V7Bridge6_22.target6 at H
      omega
    · have H := congrArg (fun x : Nat => x%2048) eq
      change Full2065.c t%2048=JointGate92V7Bridge6_22.target54 u%2048 at H
      unfold Full2065.c JointGate92V7Bridge6_22.target54 at H
      omega
    · have H := congrArg (fun x : Nat => x%2048) eq
      change Full2065.c t%2048=JointGate92V7Bridge6_22.target86 u%2048 at H
      unfold Full2065.c JointGate92V7Bridge6_22.target86 at H
      omega
    · have H := congrArg (fun x : Nat => x%2048) eq
      change Full2065.c t%2048=JointGate92V7Bridge6_22.target118 u%2048 at H
      unfold Full2065.c JointGate92V7Bridge6_22.target118 at H
      omega
    · have H := congrArg (fun x : Nat => x%2048) eq
      change Full2065.c t%2048=JointGate92V7Last22Guard.edge22 u%2048 at H
      unfold Full2065.c JointGate92V7Last22Guard.edge22 at H
      omega

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬ No1873.Candidate i ∧ Cut i) ↔ Delta i := by
  constructor
  · rintro ⟨hl,hn,h|old⟩
    · exact (JointGate92V7Last22Guard.exact_delta i).mp ⟨hl,fun o => hn (.inl o),h⟩
    · exact (hn (.inr old)).elim
  · intro h
    obtain ⟨hl,hfull,hjoint⟩ := (JointGate92V7Last22Guard.exact_delta i).mpr h
    exact ⟨hl,fun o => o.elim hfull (delta_disjoint_1873 i h),.inl hjoint⟩
end RebaseJointLast22GuardNo1873
