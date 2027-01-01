import PortV7QuadBlind2
import Blind2
import Net11
import Down273
import PortNightSeparation
import PortNightLive
import Port1021Sister19
namespace PortV7TerminalBlind2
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

def Exterior435 : Prop := ∀ j, LiveNow j → ¬Blind2.Removed j → j%2048=435 → Transfer j

private theorem pay435 (ext : Exterior435) (b d t : Nat) (phase : (b+d*t)%2048=435)
    (sep : PortNightSeparation.oldRows.all
      (fun r => decide (b%Nat.gcd d r.2 ≠ r.1%Nat.gcd d r.2)) = true)
    (h : LiveNow (b+d*t)) : Transfer (b+d*t) := by
  refine ext _ h ?_ phase
  intro removed
  rcases retainedBase (b+d*t) (Or.inr phase) removed with old|new
  · exact PortNightSeparation.disjoint PortNightSeparation.oldRows b d t
      sep (PortNightSeparation.old_in _ old)
  · exact noNewPort (b+d*t) (Or.inr phase) new


def a0 (t : Nat) := 9797999742249981+364791569817010176*t

theorem rank0 (t : Nat) : P53Balance.NewDown (a0 t) (326968771916211+12173449145352192*t) := by
  unfold a0
  exact AutoRank.sound _ ⟨9797999742249981,364791569817010176,326968771916211,12173449145352192⟩ (by decide +kernel) t

private theorem close0 (ext : Exterior435) (t : Nat) : Transfer (a0 t) := by
  have aux : Transfer (326968771916211+12173449145352192*t) := by
    apply localPay 326968771916211 12173449145352192 t
    · exact pay435 ext 326968771916211 12173449145352192 t (by omega) (by decide +kernel)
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
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨9797999742249981,364791569817010176⟩) 46
    (Phase85Unweighted.xp ⟨13108303305124,488038239039168⟩) 0 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have terminal := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨13108303305124,488038239039168⟩) 6
    (Phase85Unweighted.yp ⟨13108303305124,488038239039168⟩) 6 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.yp_at] at terminal
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨13108303305124,488038239039168⟩) 0
    (Phase85Unweighted.xp ⟨326968771916211,12173449145352192⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨326968771916211,12173449145352192⟩) 19
    (Phase85Unweighted.yp ⟨9797999742249981,364791569817010176⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (aux (e1 (terminal (e0 hx))))

private theorem alive0 (t : Nat) : LiveNow (a0 t) ∧ ¬Blind2.Removed (a0 t) := by
  have hp : PortNightLive.InPhase ((a0 t)%2048) := by unfold PortNightLive.InPhase a0; omega
  obtain ⟨hl,_⟩ := PortNightLive.alive 9797999742249981 364791569817010176 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  refine ⟨hl,?_⟩
  intro removed
  rcases retainedBase (a0 t) (Or.inl (by unfold a0; omega)) removed with old|new
  · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 9797999742249981 364791569817010176 t
      (by decide +kernel) (PortNightSeparation.old_in _ old)
  · exact noNewPort (a0 t) (Or.inl (by unfold a0; omega)) new

def a1 (t : Nat) := 283391677105007613+729583139634020352*t

theorem rank1 (t : Nat) : P53Balance.NewDown (a1 t) (9457055630930355+24346898290704384*t) := by
  unfold a1
  exact AutoRank.sound _ ⟨283391677105007613,729583139634020352,9457055630930355,24346898290704384⟩ (by decide +kernel) t

private theorem close1 (ext : Exterior435) (t : Nat) : Transfer (a1 t) := by
  have aux : Transfer (9457055630930355+24346898290704384*t) := by
    apply localPay 9457055630930355 24346898290704384 t
    · exact pay435 ext 9457055630930355 24346898290704384 t (by omega) (by decide +kernel)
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
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨283391677105007613,729583139634020352⟩) 46
    (Phase85Unweighted.xp ⟨379136982584500,976076478078336⟩) 0 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have terminal := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨379136982584500,976076478078336⟩) 7
    (Phase85Unweighted.yp ⟨379136982584500,976076478078336⟩) 7 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.yp_at] at terminal
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨379136982584500,976076478078336⟩) 0
    (Phase85Unweighted.xp ⟨9457055630930355,24346898290704384⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨9457055630930355,24346898290704384⟩) 19
    (Phase85Unweighted.yp ⟨283391677105007613,729583139634020352⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (aux (e1 (terminal (e0 hx))))

private theorem alive1 (t : Nat) : LiveNow (a1 t) ∧ ¬Blind2.Removed (a1 t) := by
  have hp : PortNightLive.InPhase ((a1 t)%2048) := by unfold PortNightLive.InPhase a1; omega
  obtain ⟨hl,_⟩ := PortNightLive.alive 283391677105007613 729583139634020352 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  refine ⟨hl,?_⟩
  intro removed
  rcases retainedBase (a1 t) (Or.inl (by unfold a1; omega)) removed with old|new
  · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 283391677105007613 729583139634020352 t
      (by decide +kernel) (PortNightSeparation.old_in _ old)
  · exact noNewPort (a1 t) (Or.inl (by unfold a1; omega)) new

def a2 (t : Nat) := 3538016464066145277+11673330234144325632*t

theorem rank2 (t : Nat) : P53Balance.NewDown (a2 t) (118067047224619443+389550372651270144*t) := by
  unfold a2
  exact AutoRank.sound _ ⟨3538016464066145277,11673330234144325632,118067047224619443,389550372651270144⟩ (by decide +kernel) t

private theorem close2 (ext : Exterior435) (t : Nat) : Transfer (a2 t) := by
  have aux : Transfer (118067047224619443+389550372651270144*t) := by
    apply localPay 118067047224619443 389550372651270144 t
    · exact pay435 ext 118067047224619443 389550372651270144 t (by omega) (by decide +kernel)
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
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨3538016464066145277,11673330234144325632⟩) 46
    (Phase85Unweighted.xp ⟨4733353146512077,15617223649253376⟩) 0 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have terminal := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨4733353146512077,15617223649253376⟩) 11
    (Phase85Unweighted.yp ⟨4733353146512077,15617223649253376⟩) 11 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.yp_at] at terminal
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨4733353146512077,15617223649253376⟩) 0
    (Phase85Unweighted.xp ⟨118067047224619443,389550372651270144⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨118067047224619443,389550372651270144⟩) 19
    (Phase85Unweighted.yp ⟨3538016464066145277,11673330234144325632⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (aux (e1 (terminal (e0 hx))))

private theorem alive2 (t : Nat) : LiveNow (a2 t) ∧ ¬Blind2.Removed (a2 t) := by
  have hp : PortNightLive.InPhase ((a2 t)%2048) := by unfold PortNightLive.InPhase a2; omega
  obtain ⟨hl,_⟩ := PortNightLive.alive 3538016464066145277 11673330234144325632 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  refine ⟨hl,?_⟩
  intro removed
  rcases retainedBase (a2 t) (Or.inl (by unfold a2; omega)) removed with old|new
  · exact PortNightSeparation.disjoint PortNightSeparation.oldRows 3538016464066145277 11673330234144325632 t
      (by decide +kernel) (PortNightSeparation.old_in _ old)
  · exact noNewPort (a2 t) (Or.inl (by unfold a2; omega)) new

def TerminalCandidate (i : Nat) : Prop := (∃ t, i=a0 t) ∨ (∃ t, i=a1 t) ∨ (∃ t, i=a2 t)
def Candidate (i : Nat) : Prop := PortV7QuadBlind2.Candidate i ∨ TerminalCandidate i
def Cut (i : Nat) : Prop := Blind2.Removed i ∨ Candidate i

theorem candidatePhase (i : Nat) (h : Candidate i) : i%2048=1021 := by
  rcases h with h|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact PortV7QuadBlind2.candidatePhase i h
  · unfold a0; omega
  · unfold a1; omega
  · unfold a2; omega

theorem transferExterior (ext : Exterior435) (i : Nat) (h : Candidate i) : Transfer i := by
  rcases h with h|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact PortV7QuadBlind2.transferExterior ext i h
  · exact close0 ext t
  · exact close1 ext t
  · exact close2 ext t

theorem remaining_iff : Rest Blind2.Removed ↔ Rest Cut := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (Or.inl h))
  · intro ext i live old
    by_cases h : Candidate i
    · apply transferExterior _ i h
      intro j hj ho hp
      exact ext j hj (fun e => e.elim ho (fun c => by have hc := candidatePhase j c; omega))
    · exact ext i live (fun e => e.elim old h)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Blind2.Removed i ∧ Cut i) ↔ Candidate i := by
  constructor
  · rintro ⟨_,hn,h⟩
    exact h.resolve_left hn
  · rintro (h|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)
    · have R := (PortV7QuadBlind2.exact_delta i).mpr h
      exact ⟨R.1,R.2.1,Or.inr (Or.inl h)⟩
    · exact ⟨(alive0 t).1,(alive0 t).2,Or.inr (Or.inr (Or.inl ⟨t,rfl⟩))⟩
    · exact ⟨(alive1 t).1,(alive1 t).2,Or.inr (Or.inr (Or.inr (Or.inl ⟨t,rfl⟩)))⟩
    · exact ⟨(alive2 t).1,(alive2 t).2,Or.inr (Or.inr (Or.inr (Or.inr ⟨t,rfl⟩)))⟩
end PortV7TerminalBlind2
