import PortV7J1OddBlind2
import Blind2
import Net11
import Down273
import PortNightSeparation
import PortNightLive
import Port1021Sister19
namespace PortV7Veto205Blind2
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock
open GapSkewFast103
open P53Balance (Live)
open GapSeven205Compose (masks)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (NewlyRemoved)
set_option maxHeartbeats 150000000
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





private theorem noNewPort (i : Nat) (h : i%2048=1021 ∨ i%2048=435) : ¬Net11.PortCut i := by
  rintro ⟨⟨p,u⟩,eq⟩
  have hp := Net11.target_phase p u
  change i=Net11.target p u at eq
  rw [←eq] at hp
  cases p <;> simp [Net11.phase] at hp <;> omega

private theorem blindAvoid (i : Nat) (h : i%2048=1021 ∨ i%2048=435) :
    ¬ Blind2.Cut i := by
  rintro ⟨t,rfl⟩
  rcases h with h|h <;> unfold Blind2.O at h <;> omega

private theorem retainedBase (i : Nat) (h : i%2048=1021 ∨ i%2048=435) :
    Blind2.Removed i → Net11.Removed i := by
  rintro (((old|⟨t,rfl⟩)|⟨t,rfl⟩)|b)
  · exact old
  · rcases h with h|h <;> unfold Down273.J at h <;> omega
  · rcases h with h|h <;> unfold Down273.A at h <;> omega
  · exact (blindAvoid i h b).elim


def srcOrigin (w : Nat) := 619683905530063869+1459166279268040704*w
def Candidate (i : Nat) : Prop := ∃ w, i=srcOrigin w
def Cut (i : Nat) : Prop := Blind2.Removed i ∨ Candidate i

def Exterior : Prop := ∀ j, LiveNow j → ¬Blind2.Removed j → j%2048≠1021 → Transfer j

theorem priceF (w : Nat) : P53Balance.NewDown (srcOrigin w) (1658094468397467+3904305912313344*w) := by
  unfold srcOrigin
  exact AutoRank.sound _ ⟨619683905530063869,1459166279268040704,1658094468397467,3904305912313344⟩ (by decide +kernel) w

private theorem transferF (ext : Exterior) (w : Nat) : Transfer (1658094468397467+3904305912313344*w) := by
  apply localPay 1658094468397467 3904305912313344 w
  · intro hl
    apply ext _ hl
    · rintro (((old|⟨u,eq⟩)|⟨u,eq⟩)|⟨u,eq⟩)
      · rcases old with old|new
        · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 1658094468397467 3904305912313344 w
            (by decide +kernel) (PortNightSeparation.old_in _ old)
        · rcases new with ⟨⟨p,u⟩,eq⟩
          have hp := Net11.target_phase p u
          change 1658094468397467+3904305912313344*w=Net11.target p u at eq
          rw [←eq] at hp
          cases p <;> simp [Net11.phase] at hp <;> omega
      · unfold Down273.J at eq; omega
      · unfold Down273.A at eq; omega
      · unfold Blind2.O at eq; omega
    · omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    have := Phase1107GuardedCandidate.cut_phase _ h
    omega

theorem priceG (w : Nat) : P53Balance.NewDown (srcOrigin w) (1552710320657527+3656158440062976*w) := by
  unfold srcOrigin
  exact AutoRank.sound _ ⟨619683905530063869,1459166279268040704,1552710320657527,3656158440062976⟩ (by decide +kernel) w

private theorem transferG (ext : Exterior) (w : Nat) : Transfer (1552710320657527+3656158440062976*w) := by
  apply localPay 1552710320657527 3656158440062976 w
  · intro hl
    apply ext _ hl
    · rintro (((old|⟨u,eq⟩)|⟨u,eq⟩)|⟨u,eq⟩)
      · rcases old with old|new
        · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 1552710320657527 3656158440062976 w
            (by decide +kernel) (PortNightSeparation.old_in _ old)
        · rcases new with ⟨⟨p,u⟩,eq⟩
          have hp := Net11.target_phase p u
          change 1552710320657527+3656158440062976*w=Net11.target p u at eq
          rw [←eq] at hp
          cases p <;> simp [Net11.phase] at hp <;> omega
      · unfold Down273.J at eq; omega
      · unfold Down273.A at eq; omega
      · unfold Blind2.O at eq; omega
    · omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    have := Phase1107GuardedCandidate.cut_phase _ h
    omega

theorem priceC (w : Nat) : P53Balance.NewDown (srcOrigin w) (20679454061801907+48693796581408768*w) := by
  unfold srcOrigin
  exact AutoRank.sound _ ⟨619683905530063869,1459166279268040704,20679454061801907,48693796581408768⟩ (by decide +kernel) w

private theorem transferC (ext : Exterior) (w : Nat) : Transfer (20679454061801907+48693796581408768*w) := by
  apply localPay 20679454061801907 48693796581408768 w
  · intro hl
    apply ext _ hl
    · rintro (((old|⟨u,eq⟩)|⟨u,eq⟩)|⟨u,eq⟩)
      · rcases old with old|new
        · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 20679454061801907 48693796581408768 w
            (by decide +kernel) (PortNightSeparation.old_in _ old)
        · rcases new with ⟨⟨p,u⟩,eq⟩
          have hp := Net11.target_phase p u
          change 20679454061801907+48693796581408768*w=Net11.target p u at eq
          rw [←eq] at hp
          cases p <;> simp [Net11.phase] at hp <;> omega
      · unfold Down273.J at eq; omega
      · unfold Down273.A at eq; omega
      · unfold Blind2.O at eq; omega
    · omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    have := Phase1107GuardedCandidate.cut_phase _ h
    omega

theorem transferFamily (ext : Exterior) (w : Nat) : Transfer (srcOrigin w) := by
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨619683905530063869,1459166279268040704⟩) 49
    (Phase85Unweighted.xp ⟨1658094468397467,3904305912313344⟩) 4 (by decide +kernel) w
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1658094468397467,3904305912313344⟩) 0
    (Phase85Unweighted.xp ⟨1552710320657527,3656158440062976⟩) 11 (by decide +kernel) w
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1552710320657527,3656158440062976⟩) 14
    (Phase85Unweighted.xp ⟨20679454061801907,48693796581408768⟩) 32 (by decide +kernel) w
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e2
  have e3 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨20679454061801907,48693796581408768⟩) 19
    (Phase85Unweighted.yp ⟨619683905530063869,1459166279268040704⟩) 35 (by decide +kernel) w
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e3
  exact fun hx => e3 (transferC ext w (e2 (transferG ext w (e1 (transferF ext w (e0 hx))))))

theorem remaining_iff : Rest Blind2.Removed ↔ Rest Cut := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (Or.inl h))
  · intro ext i live old
    by_cases h : Candidate i
    · obtain ⟨w,rfl⟩ := h
      apply transferFamily _ w
      intro j hj ho ph
      apply ext j hj
      rintro (removed|⟨u,eq⟩)
      · exact ho removed
      · unfold srcOrigin at eq; omega
    · exact ext i live (fun e => e.elim old h)

private theorem alive (w : Nat) : LiveNow (srcOrigin w) ∧ ¬Blind2.Removed (srcOrigin w) := by
  have hp : PortNightLive.InPhase ((srcOrigin w)%2048) := by
    unfold PortNightLive.InPhase srcOrigin
    omega
  obtain ⟨hl,_⟩ := PortNightLive.alive 619683905530063869 1459166279268040704 w (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  refine ⟨hl,?_⟩
  intro removed
  rcases retainedBase (srcOrigin w) (Or.inl (by unfold srcOrigin; omega)) removed with old|new
  · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 619683905530063869 1459166279268040704 w
      (by decide +kernel) (PortNightSeparation.old_in _ old)
  · exact noNewPort (srcOrigin w) (Or.inl (by unfold srcOrigin; omega)) new

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Blind2.Removed i ∧ Cut i) ↔ Candidate i := by
  constructor
  · rintro ⟨_,hn,h⟩
    exact h.resolve_left hn
  · rintro ⟨w,rfl⟩
    exact ⟨(alive w).1,(alive w).2,Or.inr ⟨w,rfl⟩⟩
end PortV7Veto205Blind2

