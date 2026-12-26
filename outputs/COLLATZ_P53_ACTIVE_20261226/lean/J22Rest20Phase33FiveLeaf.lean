import J22Rest20Lag3K17Bridge
namespace J22Rest20Phase33FiveLeaf
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def a : Nat := 3680513171025914877
def ad : Nat := 5836665117072162816
def leaves : List Prog := [⟨98368788516756063,155996093442686976⟩,⟨99710859943644255,158124389448690432⟩,⟨531791253032769363,843330077059682304⟩,⟨51815658148743931,82170781731127296⟩,⟨2593708290969153,4113178245070848⟩]
def checks (p : Prog) : Bool :=
  J22Rest28RankedCore.leafCore a ad p.a p.d &&
  @decide (PortV7ExteriorGuard.Avoids p.a p.d) (by unfold PortV7ExteriorGuard.Avoids; infer_instance) &&
  decide (JointGate92V7Last22Guard.Avoid42 p.a p.d) &&
  decide (J22Rest28RankedCore.LateOK p.a p.d)
theorem checked : leaves.all checks=true := by decide +kernel
private theorem pay (w : Nat) (p : Prog) (mem : p∈leaves)
    (ih : RankedUnion.Lower Joint1001.Candidate (a+ad*w)) : Transfer (p.a+p.d*w) := by
  have hc : checks p=true := List.all_eq_true.mp checked _ mem
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,ho⟩,h42⟩,hlate⟩ := hc
  exact J22Rest28RankedCore.pay a ad p.a p.d w ih hl (PortV7ExteriorGuard.notRemoved _ _ _ ho) h42 hlate
theorem route (w : Nat) (ih : RankedUnion.Lower Joint1001.Candidate (a+ad*w)) : Transfer (a+ad*w) := by
  have p0 := pay w ⟨98368788516756063,155996093442686976⟩ (by simp [leaves]) ih
  have p1 := pay w ⟨99710859943644255,158124389448690432⟩ (by simp [leaves]) ih
  have p2 := pay w ⟨531791253032769363,843330077059682304⟩ (by simp [leaves]) ih
  have p3 := pay w ⟨51815658148743931,82170781731127296⟩ (by simp [leaves]) ih
  have p4 := pay w ⟨2593708290969153,4113178245070848⟩ (by simp [leaves]) ih
  have H0 := shift_meet (xp ⟨3680513171025914877,5836665117072162816⟩) 53 (xp ⟨98368788516756063,155996093442686976⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨98368788516756063,155996093442686976⟩) 19 (xp ⟨99710859943644255,158124389448690432⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨99710859943644255,158124389448690432⟩) 0 (xp ⟨531791253032769363,843330077059682304⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨531791253032769363,843330077059682304⟩) 11 (xp ⟨51815658148743931,82170781731127296⟩) 33 (by decide +kernel) w
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨51815658148743931,82170781731127296⟩) 26 (xp ⟨2593708290969153,4113178245070848⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨2593708290969153,4113178245070848⟩) 17 (yp ⟨3680513171025914877,5836665117072162816⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at H5
  exact fun hx => H5 (p4 (H4 (p3 (H3 (p2 (H2 (p1 (H1 (p0 (H0 (hx)))))))))))
def Proposed (i : Nat) : Prop := ∃ w, i=a+ad*w
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨w,rfl⟩ _ _ ih
  exact route w ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem bridge_subset (i : Nat) (h : J22Rest20Lag3K17Bridge.Proposed i) : Proposed i := by
  rcases h with ⟨r,w,hr,_,rfl⟩
  simp [J22Rest20Lag3K17Bridge.selected] at hr
  rcases hr with rfl|rfl
  · exact ⟨8+32*w,by unfold a ad J22Rest20Lag3K17Bridge.a J22Rest20Lag3K17Bridge.ad JointGate92V7Last22Guard.edge22; omega⟩
  · exact ⟨23+32*w,by unfold a ad J22Rest20Lag3K17Bridge.a J22Rest20Lag3K17Bridge.ad JointGate92V7Last22Guard.edge22; omega⟩
theorem active_remaining_iff : Rest J22Rest20Lag3K17Bridge.Cut ↔ Rest Cut :=
  J22Rest20Lag3K17Bridge.remaining_iff.symm.trans remaining_iff
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬J22Rest20Lag3K17Bridge.Cut i ∧ Cut i) ↔
      (Proposed i ∧ ¬J22Rest20Lag3K17Bridge.Proposed i) := by
  constructor
  · rintro ⟨_,out,old|p⟩
    · exact (out (.inl old)).elim
    · exact ⟨p,fun b=>out (.inr b)⟩
  rintro ⟨⟨w,rfl⟩,out⟩
  have e : JointGate92V7Last22Guard.edge22 (20+32*w) = a+ad*w := by
    unfold a ad JointGate92V7Last22Guard.edge22
    omega
  have live := J22HistoricalGuardExact.edge_alive_fresh (20+32*w)
  rw [e] at live
  exact ⟨live.1,fun h => h.elim live.2 out,.inr ⟨w,rfl⟩⟩
end J22Rest20Phase33FiveLeaf
