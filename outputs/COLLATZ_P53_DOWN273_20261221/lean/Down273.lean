import Net11Down
namespace Down273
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

def A (t : Nat) := 105+143327232*t
def J (t : Nat) := 342289+463856467968*t
def B (t : Nat) := 9049+12230590464*t
def C (t : Nat) := 24057+32614907904*t
def JCut (i : Nat) : Prop := ∃ t, i=J t
def ACut (i : Nat) : Prop := ∃ t, i=A t
def Removed (i : Nat) : Prop := (Net11.Removed i ∨ JCut i) ∨ ACut i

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

def OldPhase (q : Nat) : Prop :=
  q=1107 ∨
  q=295 ∨
  q=109 ∨
  q=627 ∨
  q=567 ∨
  q=141 ∨
  q=619 ∨
  q=345 ∨
  q=415 ∨
  q=2009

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

private theorem phase_separate (i q : Nat) (h : i%2048=q)
    (oldAvoid : ¬OldPhase q)
    (portAvoid : ∀ p : Ports45.Port, Ports45.phase p≠q)
    (not61 : q≠61) (netAvoid : ∀ p : Net15.Port, Net15.phase p≠q)
    (newAvoid : ∀ p : Net11.Port, Net11.phase p≠q) : ¬Net11.Removed i := by
  intro cut
  change ((Ports45.Removed i ∨ (∃ t, i=HostMulti.J61 t)) ∨ Net15.PortCut i) ∨ Net11.PortCut i at cut
  rcases cut with old | hnew
  · rcases old with parent | hnet
    · rcases parent with portOld | h61
      · rcases portOld with hold | hport
        · have hp := old_phase hold
          rw [h] at hp
          exact oldAvoid hp
        · rcases hport with ⟨⟨p,t⟩,eq⟩
          have e := congrArg (fun x : Nat => x%2048) eq
          dsimp [Ports45.dst] at e
          have tp := Ports45.target_phase p t
          exact portAvoid p (by omega)
      · rcases h61 with ⟨t,eq⟩
        have e := congrArg (fun x : Nat => x%2048) eq
        have ph : HostMulti.J61 t%2048=61 := by unfold HostMulti.J61; omega
        omega
    · rcases hnet with ⟨⟨p,t⟩,eq⟩
      have e := congrArg (fun x : Nat => x%2048) eq
      dsimp [Net15.dst] at e
      have tp := Net15.target_phase p t
      exact netAvoid p (by omega)
  · rcases hnew with ⟨⟨p,t⟩,eq⟩
    have e := congrArg (fun x : Nat => x%2048) eq
    dsimp [Net11.dst] at e
    have tp := Net11.target_phase p t
    exact newAvoid p (by omega)


private theorem separate857 (i : Nat) (h : i%2048=857) : ¬Removed i := by
  intro cut
  rcases cut with (old | ⟨t,eq⟩) | ⟨t,eq⟩
  · exact (phase_separate i 857 h (by unfold OldPhase; decide)
      (by intro p; cases p <;> decide) (by decide)
      (by intro p; cases p <;> decide)
      (by intro p; cases p <;> decide)) old
  · have e := congrArg (fun x : Nat => x%2048) eq
    have pj : J t%2048=273 := by unfold J; omega
    change i%2048=J t%2048 at e
    omega
  · have e := congrArg (fun x : Nat => x%2048) eq
    have pa : A t%2048=105 := by unfold A; omega
    change i%2048=A t%2048 at e
    omega

private theorem separate1529 (i : Nat) (h : i%2048=1529) : ¬Removed i := by
  intro cut
  rcases cut with (old | ⟨t,eq⟩) | ⟨t,eq⟩
  · exact (phase_separate i 1529 h (by unfold OldPhase; decide)
      (by intro p; cases p <;> decide) (by decide)
      (by intro p; cases p <;> decide)
      (by intro p; cases p <;> decide)) old
  · have e := congrArg (fun x : Nat => x%2048) eq
    have pj : J t%2048=273 := by unfold J; omega
    change i%2048=J t%2048 at e
    omega
  · have e := congrArg (fun x : Nat => x%2048) eq
    have pa : A t%2048=105 := by unfold A; omega
    change i%2048=A t%2048 at e
    omega

theorem externalB (ext : Rest Removed) (t : Nat) : Transfer (B t) := by
  let b := 9049
  let e := 12230590464
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=857 := by unfold b e; omega
  have pn : ¬ NewlyRemoved (b+e*t) := by
    rintro (p|p|p)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*t) := by
    intro p
    have := Phase1107AfterTriple.on1107 p
    omega
  have live : LiveNow (b+e*t) := by
    refine ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩
    rintro ⟨v,_,_,eq⟩
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  exact ext _ live (by apply separate857 _; exact phase)

theorem externalC (ext : Rest Removed) (t : Nat) : Transfer (C t) := by
  let b := 24057
  let e := 32614907904
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1529 := by unfold b e; omega
  have pn : ¬ NewlyRemoved (b+e*t) := by
    rintro (p|p|p)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*t) := by
    intro p
    have := Phase1107AfterTriple.on1107 p
    omega
  have live : LiveNow (b+e*t) := by
    refine ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩
    rintro ⟨v,_,_,eq⟩
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  exact ext _ live (by apply separate1529 _; exact phase)


theorem downB (t : Nat) : NewDown (J t) (B t) := by
  change 4096*AutoRank.rank weights522 (9049+12230590464*t) <
    729*AutoRank.rank weights522 (342289+463856467968*t)
  exact AutoRank.sound weights522 ⟨342289,463856467968,9049,12230590464⟩
    (by decide +kernel) t

theorem downC (t : Nat) : NewDown (J t) (C t) := by
  change 4096*AutoRank.rank weights522 (24057+32614907904*t) <
    729*AutoRank.rank weights522 (342289+463856467968*t)
  exact AutoRank.sound weights522 ⟨342289,463856467968,24057,32614907904⟩
    (by decide +kernel) t

theorem bridgeJ (t : Nat) (pB : Transfer (B t)) (pC : Transfer (C t)) :
    Transfer (J t) := by
  have x := shift_meet (xp ⟨342289,463856467968⟩) 22
    (xp ⟨9049,12230590464⟩) 12 (by decide +kernel) t
  have m := shift_meet (yp ⟨9049,12230590464⟩) 22
    (xp ⟨24057,32614907904⟩) 25 (by decide +kernel) t
  have y := shift_meet (yp ⟨24057,32614907904⟩) 21
    (yp ⟨342289,463856467968⟩) 28 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,xp_at] at m
  rw [yp_at,yp_at] at y
  unfold B at pB
  unfold C at pC
  change Transfer (342289+463856467968*t)
  exact fun hx => y (pC (m (pB (x hx))))

theorem bridgeA (t : Nat) (pJ : Transfer (J t)) : Transfer (A t) := by
  have x := shift_meet (xp ⟨105,143327232⟩) 1
    (xp ⟨342289,463856467968⟩) 19 (by decide +kernel) t
  have y := shift_meet (yp ⟨342289,463856467968⟩) 31
    (yp ⟨105,143327232⟩) 13 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold J at pJ
  change Transfer (105+143327232*t)
  exact fun hx => y (pJ (x hx))

theorem transferJ (ext : Rest Removed) (t : Nat) : Transfer (J t) :=
  bridgeJ t (externalB ext t) (externalC ext t)

theorem transferA (ext : Rest Removed) (t : Nat) : Transfer (A t) :=
  bridgeA t (transferJ ext t)

theorem remaining_iff : Rest Net11.Removed ↔ Rest Removed := by
  constructor
  · intro old i live h
    exact old i live (fun base => h (.inl (.inl base)))
  · intro ext i live hbase
    by_cases hj : JCut i
    · rcases hj with ⟨t,rfl⟩
      exact transferJ ext t
    by_cases ha : ACut i
    · rcases ha with ⟨t,rfl⟩
      exact transferA ext t
    exact ext i live (by
      intro cut
      rcases cut with (base | jcut) | acut
      · exact hbase base
      · exact hj jcut
      · exact ha acut)

#print axioms remaining_iff
#print axioms downB
#print axioms downC
end Down273
