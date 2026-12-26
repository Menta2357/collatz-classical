import Net15
namespace PortNightLive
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

private theorem old_phase {i : Nat} (h : HostMulti.Removed i) : OldPhase (i%2048) := by
  change HostAll.Cut i ∨ HostMulti.P295 i ∨
    HostMulti.P109 i ∨
    HostMulti.P627 i ∨
    HostMulti.P567 i ∨
    HostMulti.P141 i ∨
    HostMulti.P619 i ∨
    HostMulti.P345 i ∨
    HostMulti.P415 i ∨
    HostMulti.P2009 i at h
  rcases h with hH | h295 | h109 | h627 | h567 | h141 | h619 | h345 | h415 | h2009
  · rcases hH with ⟨t,rfl⟩
    unfold OldPhase Frontier2047HostPartition.H
    omega
  · rcases h295 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J295
    omega
  · rcases h109 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J109
    omega
  · rcases h627 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J627
    omega
  · rcases h567 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J567
    omega
  · rcases h141 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J141
    omega
  · rcases h619 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J619
    omega
  · rcases h345 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J345
    omega
  · rcases h415 with ⟨t,rfl⟩
    unfold OldPhase HostMulti.J415
    omega
  · rcases h2009 with ⟨t,rfl⟩
    unfold OldPhase Host24.J
    omega


def InPhase (q : Nat) := q=167 ∨ q=1021

theorem alive (b e t : Nat) (hf : AffineFlex b e)
    (hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true)
    (hr : b%Nat.gcd e R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd e R107Adaptive.row.d)
    (h : InPhase ((b+e*t)%2048))
    (h167 : (b+e*t)%2048=167 → (b+e*t)%8192=2215) :
    LiveNow (b+e*t) ∧ ¬HostPorts61Joint.Cut (b+e*t) := by
  have ha := affineFlex b e t hf
  have hn : ∀ m r, (m,r) ∈ masks → (b+e*t)%m≠r :=
    fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  have hr' := retain t hr
  generalize eq : b+e*t = i at *
  unfold InPhase at h
  have old := before ha hn hr' (by
    rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega) (by
    rintro ⟨s,rev,k,c,pre,entry,odd,ph⟩
    cases pre <;> try omega
    all_goals
      have hh := h167 (by omega)
      rename_i q
      have hs : (239+729*q+1)%16=4 := by omega
      cases k with
      | zero => simp at entry ph; omega
      | succ k =>
        cases k with
        | zero => simp at entry ph; omega
        | succ k =>
          cases k with
          | zero => simp at entry ph; omega
          | succ k =>
            rw [show k+1+1+1=k+3 by omega, Nat.pow_add, show (2:Nat)^3=8 by decide, Nat.mul_comm (2^k) 8, Nat.mul_assoc] at entry
            omega) (by
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega)
  refine ⟨⟨⟨old,?_,?_⟩,?_⟩,?_⟩
  · rintro (p|p|p)
    · omega
    · have hp := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  · intro p
    have hp := Phase1107AfterTriple.on1107 p; omega
  · rintro ⟨v,_,_,he⟩
    unfold NineCRT.origin NineCRT.idx at he; omega
  · rintro ((ho|⟨⟨p,v⟩,he⟩)|⟨v,he⟩)
    · have hp := old_phase ho
      unfold OldPhase at hp
      omega
    · have hp := Ports45.target_phase p v
      have dis : ¬InPhase (Ports45.phase p) := by cases p <;> unfold InPhase <;> decide
      change i = Ports45.target p v at he
      apply dis
      rw [←hp,←he]
      exact h
    · unfold HostMulti.J61 at he; omega


def Candidate (i : Nat) : Prop :=
  (∃ t : Nat, i=97079583812135079+146081389744226304*t) ∨
  (∃ t : Nat, i=535713789864957+1424967069597696*t) ∨
  (∃ t : Nat, i=12647933881445373+45598946227126272*t) ∨
  (∃ t : Nat, i=15854109788040189+22799473113563136*t)

theorem all_live (i : Nat) (hc : Candidate i) : LiveNow i ∧ ¬Net15.Removed i := by
  have sep {i : Nat} (h : InPhase (i%2048)) (ho : ¬HostPorts61Joint.Cut i) :
      ¬Net15.Removed i := by
    rintro (old|⟨⟨p,t⟩,eq⟩)
    · exact ho old
    · change i=Net15.target p t at eq
      have hp := Net15.target_phase p t
      have dis : ¬InPhase (Net15.phase p) := by cases p <;> unfold InPhase Net15.phase <;> decide
      apply dis
      rw [←hp,←eq]
      exact h
  rcases hc with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · have h : InPhase ((97079583812135079+146081389744226304*t)%2048) := by unfold InPhase; omega
    obtain ⟨live,old⟩ := alive 97079583812135079 146081389744226304 t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h (by omega)
    exact ⟨live,sep h old⟩
  · have h : InPhase ((535713789864957+1424967069597696*t)%2048) := by unfold InPhase; omega
    obtain ⟨live,old⟩ := alive 535713789864957 1424967069597696 t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h (by omega)
    exact ⟨live,sep h old⟩
  · have h : InPhase ((12647933881445373+45598946227126272*t)%2048) := by unfold InPhase; omega
    obtain ⟨live,old⟩ := alive 12647933881445373 45598946227126272 t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h (by omega)
    exact ⟨live,sep h old⟩
  · have h : InPhase ((15854109788040189+22799473113563136*t)%2048) := by unfold InPhase; omega
    obtain ⟨live,old⟩ := alive 15854109788040189 22799473113563136 t (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h (by omega)
    exact ⟨live,sep h old⟩

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Net15.Removed i ∧ (Net15.Removed i ∨ Candidate i)) ↔ Candidate i := by
  constructor
  · rintro ⟨_,h,h'⟩
    exact h'.resolve_left h
  · intro h
    obtain ⟨hl,hn⟩ := all_live i h
    exact ⟨hl,hn,Or.inr h⟩

#print axioms all_live
#print axioms exact_delta
end PortNightLive
