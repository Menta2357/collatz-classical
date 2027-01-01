import PortNightSeparation
import PortNightLive
import Port1021Sister19
namespace Port1021HoldoutV5H3
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge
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




def a (t : Nat) := 22266461601229821+22799473113563136*t
def Candidate (i : Nat) : Prop := ∃ t, i=a t
def Cut (i : Nat) : Prop := Net15.Removed i ∨ Candidate i
theorem ranks (t : Nat) : P53Balance.NewDown (a t) (1190227965768865+1218719480020992*t) ∧ P53Balance.NewDown (a t) (743053459501491+760840571584512*t) := by
  unfold a
  exact ⟨AutoRank.sound _ ⟨22266461601229821,22799473113563136,1190227965768865,1218719480020992⟩ (by decide +kernel) t,
    AutoRank.sound _ ⟨22266461601229821,22799473113563136,743053459501491,760840571584512⟩ (by decide +kernel) t⟩

private theorem close (ext : Rest Cut) (t : Nat) : Transfer (a t) := by
  have u0 : Transfer (1190227965768865+1218719480020992*t) := by
    apply localPay 1190227965768865 1218719480020992 t
    · intro hl
      apply ext _ hl
      rintro (old|⟨u,eq⟩)
      · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 1190227965768865 1218719480020992 t
          (by decide +kernel) (PortNightSeparation.old_in _ old)
      · unfold a at eq; omega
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
  have u1 : Transfer (743053459501491+760840571584512*t) := by
    apply localPay 743053459501491 760840571584512 t
    · intro hl
      apply ext _ hl
      rintro (old|⟨u,eq⟩)
      · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 743053459501491 760840571584512 t
          (by decide +kernel) (PortNightSeparation.old_in _ old)
      · unfold a at eq; omega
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
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨22266461601229821,22799473113563136⟩) 28
    (Phase85Unweighted.xp ⟨1190227965768865,1218719480020992⟩) 0 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1190227965768865,1218719480020992⟩) 19
    (Phase85Unweighted.xp ⟨743053459501491,760840571584512⟩) 31 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨743053459501491,760840571584512⟩) 19
    (Phase85Unweighted.yp ⟨22266461601229821,22799473113563136⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (e1 (u0 (e0 (hx)))))

private theorem alive (t : Nat) : LiveNow (a t) ∧ ¬Net15.Removed (a t) := by
  have hp : PortNightLive.InPhase ((a t)%2048) := by unfold PortNightLive.InPhase a; omega
  obtain ⟨hl,_⟩ := PortNightLive.alive 22266461601229821 22799473113563136 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  exact ⟨hl,fun h => PortNightSeparation.disjoint PortNightSeparation.oldRows 22266461601229821 22799473113563136 t
      (by decide +kernel) (PortNightSeparation.old_in _ h)⟩



theorem remaining_iff : Rest Net15.Removed ↔ Rest Cut := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (Or.inl h))
  · intro ext i live old
    by_cases h : Candidate i
    · obtain ⟨t,rfl⟩ := h
      exact close ext t
    · exact ext i live (fun e => e.elim old h)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Net15.Removed i ∧ Cut i) ↔ Candidate i := by
  constructor
  · rintro ⟨_,hn,h⟩
    exact h.resolve_left hn
  · rintro ⟨t,rfl⟩
    exact ⟨(alive t).1,(alive t).2,Or.inr ⟨t,rfl⟩⟩
end Port1021HoldoutV5H3
