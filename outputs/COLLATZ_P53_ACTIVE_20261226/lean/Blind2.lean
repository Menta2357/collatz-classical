import Down273
namespace Blind2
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

def O (t : Nat) := 2053+463856467968*t
def Cut (i : Nat) : Prop := ∃ t, i=O t
def Removed (i : Nat) : Prop := Down273.Removed i ∨ Cut i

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



private theorem phase_separate2 (i q : Nat) (h : i%2048=q)
    (oldAvoid : ¬OldPhase q)
    (portAvoid : ∀ p : Ports45.Port, Ports45.phase p≠q)
    (not61 : q≠61) (netAvoid : ∀ p : Net15.Port, Net15.phase p≠q)
    (newAvoid : ∀ p : Net11.Port, Net11.phase p≠q)
    (notJ : q≠273) (notA : q≠105) (notO : q≠5) : ¬Removed i := by
  intro cut
  rcases cut with down | ⟨t,eq⟩
  · change (Net11.Removed i ∨ Down273.JCut i) ∨ Down273.ACut i at down
    rcases down with (old | ⟨t,eq⟩) | ⟨t,eq⟩
    · exact (phase_separate i q h oldAvoid portAvoid not61 netAvoid newAvoid) old
    · have e := congrArg (fun x : Nat => x%2048) eq
      have ph : Down273.J t%2048=273 := by unfold Down273.J; omega
      change i%2048=Down273.J t%2048 at e
      exact notJ (by omega)
    · have e := congrArg (fun x : Nat => x%2048) eq
      have ph : Down273.A t%2048=105 := by unfold Down273.A; omega
      change i%2048=Down273.A t%2048 at e
      exact notA (by omega)
  · have e := congrArg (fun x : Nat => x%2048) eq
    have ph : O t%2048=5 := by unfold O; omega
    change i%2048=O t%2048 at e
    exact notO (by omega)

def Root0 (t : Nat) := 2053+927712935936*t
def Leaf0 (t : Nat) := 165+73383542784*t
def Root1 (t : Nat) := 463856470021+1855425871872*t
def Leaf1 (t : Nat) := 73383543115+293534171136*t
def Root2 (t : Nat) := 1391569405957+7421703487488*t
def Leaf2 (t : Nat) := 115964117715+618475290624*t
def Leaf3 (t : Nat) := 86973087877+463856467968*t
def Root3 (t : Nat) := 5102421149701+7421703487488*t
def Leaf4 (t : Nat) := 717527974099+1043677052928*t
def Leaf5 (t : Nat) := 807218970835+1174136684544*t
def Root4 (t : Nat) := 3246995277829+3710851743744*t
def Leaf6 (t : Nat) := 256842400507+293534171136*t
def Leaf7 (t : Nat) := 270582939825+309237645312*t

theorem external0 (ext : Rest Removed) (t : Nat) : Transfer (Leaf0 t) := by
  let b := 165
  let e := 73383542784
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=165 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 165 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem external1 (ext : Rest Removed) (t : Nat) : Transfer (Leaf1 t) := by
  let b := 73383543115
  let e := 293534171136
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=331 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 331 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem external2 (ext : Rest Removed) (t : Nat) : Transfer (Leaf2 t) := by
  let b := 115964117715
  let e := 618475290624
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=723 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 723 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem external3 (ext : Rest Removed) (t : Nat) : Transfer (Leaf3 t) := by
  let b := 86973087877
  let e := 463856467968
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=133 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 133 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem external4 (ext : Rest Removed) (t : Nat) : Transfer (Leaf4 t) := by
  let b := 717527974099
  let e := 1043677052928
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=211 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 211 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem external5 (ext : Rest Removed) (t : Nat) : Transfer (Leaf5 t) := by
  let b := 807218970835
  let e := 1174136684544
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=211 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 211 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem external6 (ext : Rest Removed) (t : Nat) : Transfer (Leaf6 t) := by
  let b := 256842400507
  let e := 293534171136
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=763 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 763 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem external7 (ext : Rest Removed) (t : Nat) : Transfer (Leaf7 t) := by
  let b := 270582939825
  let e := 309237645312
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=177 := by unfold b e; omega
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
  exact ext _ live (phase_separate2 _ 177 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide) (by decide) (by decide) (by decide))

theorem root0_eq (t : Nat) : O (0+2*t)=Root0 t := by
  unfold O Root0
  omega

theorem down0 (t : Nat) : NewDown (Root0 t) (Leaf0 t) := by
  change 4096*AutoRank.rank weights522 (165+73383542784*t) <
    729*AutoRank.rank weights522 (2053+927712935936*t)
  exact AutoRank.sound weights522 ⟨2053,927712935936,165,73383542784⟩
    (by decide +kernel) t

theorem root1_eq (t : Nat) : O (1+4*t)=Root1 t := by
  unfold O Root1
  omega

theorem down1 (t : Nat) : NewDown (Root1 t) (Leaf1 t) := by
  change 4096*AutoRank.rank weights522 (73383543115+293534171136*t) <
    729*AutoRank.rank weights522 (463856470021+1855425871872*t)
  exact AutoRank.sound weights522 ⟨463856470021,1855425871872,73383543115,293534171136⟩
    (by decide +kernel) t

theorem root2_eq (t : Nat) : O (3+16*t)=Root2 t := by
  unfold O Root2
  omega

theorem down2 (t : Nat) : NewDown (Root2 t) (Leaf2 t) := by
  change 4096*AutoRank.rank weights522 (115964117715+618475290624*t) <
    729*AutoRank.rank weights522 (1391569405957+7421703487488*t)
  exact AutoRank.sound weights522 ⟨1391569405957,7421703487488,115964117715,618475290624⟩
    (by decide +kernel) t

theorem down3 (t : Nat) : NewDown (Root2 t) (Leaf3 t) := by
  change 4096*AutoRank.rank weights522 (86973087877+463856467968*t) <
    729*AutoRank.rank weights522 (1391569405957+7421703487488*t)
  exact AutoRank.sound weights522 ⟨1391569405957,7421703487488,86973087877,463856467968⟩
    (by decide +kernel) t

theorem root3_eq (t : Nat) : O (11+16*t)=Root3 t := by
  unfold O Root3
  omega

theorem down4 (t : Nat) : NewDown (Root3 t) (Leaf4 t) := by
  change 4096*AutoRank.rank weights522 (717527974099+1043677052928*t) <
    729*AutoRank.rank weights522 (5102421149701+7421703487488*t)
  exact AutoRank.sound weights522 ⟨5102421149701,7421703487488,717527974099,1043677052928⟩
    (by decide +kernel) t

theorem down5 (t : Nat) : NewDown (Root3 t) (Leaf5 t) := by
  change 4096*AutoRank.rank weights522 (807218970835+1174136684544*t) <
    729*AutoRank.rank weights522 (5102421149701+7421703487488*t)
  exact AutoRank.sound weights522 ⟨5102421149701,7421703487488,807218970835,1174136684544⟩
    (by decide +kernel) t

theorem root4_eq (t : Nat) : O (7+8*t)=Root4 t := by
  unfold O Root4
  omega

theorem down6 (t : Nat) : NewDown (Root4 t) (Leaf6 t) := by
  change 4096*AutoRank.rank weights522 (256842400507+293534171136*t) <
    729*AutoRank.rank weights522 (3246995277829+3710851743744*t)
  exact AutoRank.sound weights522 ⟨3246995277829,3710851743744,256842400507,293534171136⟩
    (by decide +kernel) t

theorem down7 (t : Nat) : NewDown (Root4 t) (Leaf7 t) := by
  change 4096*AutoRank.rank weights522 (270582939825+309237645312*t) <
    729*AutoRank.rank weights522 (3246995277829+3710851743744*t)
  exact AutoRank.sound weights522 ⟨3246995277829,3710851743744,270582939825,309237645312⟩
    (by decide +kernel) t

theorem branch0 (ext : Rest Removed) (t : Nat) : Transfer (Root0 t) := by
  have h0 := shift_meet (xp ⟨2053,927712935936⟩) 17 (xp ⟨165,73383542784⟩) 7 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨165,73383542784⟩) 25 (yp ⟨2053,927712935936⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p0 := external0 ext t
  unfold Leaf0 at p0
  change Transfer (2053+927712935936*t)
  exact fun hx => h1 (p0 (h0 hx))

theorem branch1 (ext : Rest Removed) (t : Nat) : Transfer (Root1 t) := by
  have h0 := shift_meet (xp ⟨463856470021,1855425871872⟩) 17 (xp ⟨73383543115,293534171136⟩) 8 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨73383543115,293534171136⟩) 27 (yp ⟨463856470021,1855425871872⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p1 := external1 ext t
  unfold Leaf1 at p1
  change Transfer (463856470021+1855425871872*t)
  exact fun hx => h1 (p1 (h0 hx))

theorem branch2 (ext : Rest Removed) (t : Nat) : Transfer (Root2 t) := by
  have h0 := shift_meet (xp ⟨1391569405957,7421703487488⟩) 38 (xp ⟨115964117715,618475290624⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨115964117715,618475290624⟩) 35 (xp ⟨86973087877,463856467968⟩) 33 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨86973087877,463856467968⟩) 34 (yp ⟨1391569405957,7421703487488⟩) 38 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p2 := external2 ext t
  unfold Leaf2 at p2
  have p3 := external3 ext t
  unfold Leaf3 at p3
  change Transfer (1391569405957+7421703487488*t)
  exact fun hx => h2 (p3 (h1 (p2 (h0 hx))))

theorem branch3 (ext : Rest Removed) (t : Nat) : Transfer (Root3 t) := by
  have h0 := shift_meet (xp ⟨5102421149701,7421703487488⟩) 38 (xp ⟨717527974099,1043677052928⟩) 32 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨717527974099,1043677052928⟩) 26 (xp ⟨807218970835,1174136684544⟩) 23 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨807218970835,1174136684544⟩) 29 (yp ⟨5102421149701,7421703487488⟩) 38 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p4 := external4 ext t
  unfold Leaf4 at p4
  have p5 := external5 ext t
  unfold Leaf5 at p5
  change Transfer (5102421149701+7421703487488*t)
  exact fun hx => h2 (p5 (h1 (p4 (h0 hx))))

theorem branch4 (ext : Rest Removed) (t : Nat) : Transfer (Root4 t) := by
  have h0 := shift_meet (xp ⟨3246995277829,3710851743744⟩) 37 (xp ⟨256842400507,293534171136⟩) 27 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨256842400507,293534171136⟩) 23 (xp ⟨270582939825,309237645312⟩) 31 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨270582939825,309237645312⟩) 35 (yp ⟨3246995277829,3710851743744⟩) 37 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p6 := external6 ext t
  unfold Leaf6 at p6
  have p7 := external7 ext t
  unfold Leaf7 at p7
  change Transfer (3246995277829+3710851743744*t)
  exact fun hx => h2 (p7 (h1 (p6 (h0 hx))))

theorem classes_cover (t : Nat) :
    t%2=0 ∨ t%4=1 ∨ t%16=3 ∨ t%16=11 ∨ t%8=7 := by omega

theorem transferFamily (ext : Rest Removed) (t : Nat) : Transfer (O t) := by
  by_cases h0 : t%2=0
  · have eq : O t=Root0 (t/2) := by unfold O Root0; omega
    rw [eq]
    exact branch0 ext (t/2)
  by_cases h1 : t%4=1
  · have eq : O t=Root1 (t/4) := by unfold O Root1; omega
    rw [eq]
    exact branch1 ext (t/4)
  by_cases h7 : t%8=7
  · have eq : O t=Root4 (t/8) := by unfold O Root4; omega
    rw [eq]
    exact branch4 ext (t/8)
  by_cases h3 : t%16=3
  · have eq : O t=Root2 (t/16) := by unfold O Root2; omega
    rw [eq]
    exact branch2 ext (t/16)
  have h11 : t%16=11 := by omega
  have eq : O t=Root3 (t/16) := by unfold O Root3; omega
  rw [eq]
  exact branch3 ext (t/16)

theorem remaining_iff : Rest Down273.Removed ↔ Rest Removed := by
  constructor
  · intro old i live h
    exact old i live (fun base => h (.inl base))
  · intro ext i live hbase
    by_cases hc : Cut i
    · rcases hc with ⟨t,rfl⟩
      exact transferFamily ext t
    · exact ext i live (fun r => r.elim hbase hc)

#print axioms remaining_iff
#print axioms transferFamily
end Blind2
