import Net15
namespace Net11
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

def F0 (t : Nat) := 10663+18432*t
def F1 (t : Nat) := 1447+18432*t
def F2 (t : Nat) := 16503+18432*t
def F3 (t : Nat) := 15639+18432*t
def F4 (t : Nat) := 14199+18432*t
def F5 (t : Nat) := 11127+18432*t
def F6 (t : Nat) := 3351+18432*t
def F7 (t : Nat) := 877+12288*t
def F8 (t : Nat) := 781+12288*t
def F9 (t : Nat) := 2899+49152*t
def F10 (t : Nat) := 2899+98304*t

inductive Port where
  | p0
  | p1
  | p2
  | p3
  | p4
  | p5
  | p6
  | p7
  | p8
  | p9
  | p10

def target : Port → Nat → Nat
  | .p0, t => 113749+196608*t
  | .p1, t => 15445+196608*t
  | .p2, t => 198045+221184*t
  | .p3, t => 187677+221184*t
  | .p4, t => 170397+221184*t
  | .p5, t => 133533+221184*t
  | .p6, t => 40221+221184*t
  | .p7, t => 15801+221184*t
  | .p8, t => 14073+221184*t
  | .p9, t => 17403+294912*t
  | .p10, t => 52219+1769472*t

def source : Port → Nat → Nat
  | .p0, t => F0 t
  | .p1, t => F1 t
  | .p2, t => F2 t
  | .p3, t => F3 t
  | .p4, t => F4 t
  | .p5, t => F5 t
  | .p6, t => F6 t
  | .p7, t => F7 t
  | .p8, t => F8 t
  | .p9, t => F9 t
  | .p10, t => F10 t

def phase : Port → Nat
  | .p0 => 1109
  | .p1 => 1109
  | .p2 => 1437
  | .p3 => 1309
  | .p4 => 413
  | .p5 => 413
  | .p6 => 1309
  | .p7 => 1465
  | .p8 => 1785
  | .p9 => 1019
  | .p10 => 1019

def dst (k : Port × Nat) : Nat := target k.1 k.2
def src (k : Port × Nat) : Nat := source k.1 k.2
def PortCut (i : Nat) : Prop := ∃ k : Port × Nat, i=dst k
def Removed (i : Nat) : Prop := Net15.Removed i ∨ PortCut i

theorem target_phase (p : Port) (t : Nat) : target p t%2048=phase p := by
  cases p <;> dsimp [target, phase] <;> omega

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
    (newAvoid : ∀ p : Port, phase p≠q) : ¬Removed i := by
  intro cut
  change ((Ports45.Removed i ∨ (∃ t, i=HostMulti.J61 t)) ∨ Net15.PortCut i) ∨ PortCut i at cut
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
    dsimp [dst] at e
    have tp := target_phase p t
    exact newAvoid p (by omega)

private theorem separate119 (i : Nat) (h : i%2048=119) : ¬Removed i :=
  phase_separate i 119 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate423 (i : Nat) (h : i%2048=423) : ¬Removed i :=
  phase_separate i 423 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate781 (i : Nat) (h : i%2048=781) : ¬Removed i :=
  phase_separate i 781 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate851 (i : Nat) (h : i%2048=851) : ¬Removed i :=
  phase_separate i 851 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate877 (i : Nat) (h : i%2048=877) : ¬Removed i :=
  phase_separate i 877 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate887 (i : Nat) (h : i%2048=887) : ¬Removed i :=
  phase_separate i 887 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate1303 (i : Nat) (h : i%2048=1303) : ¬Removed i :=
  phase_separate i 1303 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate1447 (i : Nat) (h : i%2048=1447) : ¬Removed i :=
  phase_separate i 1447 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

private theorem separate1911 (i : Nat) (h : i%2048=1911) : ¬Removed i :=
  phase_separate i 1911 h (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)

theorem external0 (ext : Rest Removed) (t : Nat) : Transfer (F0 t) := by
  let b := 10663
  let e := 18432
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=423 := by unfold b e; omega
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
  exact ext _ live (by apply separate423 _; exact phase)

theorem external1 (ext : Rest Removed) (t : Nat) : Transfer (F1 t) := by
  let b := 1447
  let e := 18432
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1447 := by unfold b e; omega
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
  exact ext _ live (by apply separate1447 _; exact phase)

theorem external2 (ext : Rest Removed) (t : Nat) : Transfer (F2 t) := by
  let b := 16503
  let e := 18432
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=119 := by unfold b e; omega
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
  exact ext _ live (by apply separate119 _; exact phase)

theorem external3 (ext : Rest Removed) (t : Nat) : Transfer (F3 t) := by
  let b := 15639
  let e := 18432
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1303 := by unfold b e; omega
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
  exact ext _ live (by apply separate1303 _; exact phase)

theorem external4 (ext : Rest Removed) (t : Nat) : Transfer (F4 t) := by
  let b := 14199
  let e := 18432
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1911 := by unfold b e; omega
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
  exact ext _ live (by apply separate1911 _; exact phase)

theorem external5 (ext : Rest Removed) (t : Nat) : Transfer (F5 t) := by
  let b := 11127
  let e := 18432
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=887 := by unfold b e; omega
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
  exact ext _ live (by apply separate887 _; exact phase)

theorem external6 (ext : Rest Removed) (t : Nat) : Transfer (F6 t) := by
  let b := 3351
  let e := 18432
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1303 := by unfold b e; omega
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
  exact ext _ live (by apply separate1303 _; exact phase)

theorem external7 (ext : Rest Removed) (t : Nat) : Transfer (F7 t) := by
  let b := 877
  let e := 12288
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=877 := by unfold b e; omega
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
  exact ext _ live (by apply separate877 _; exact phase)

theorem external8 (ext : Rest Removed) (t : Nat) : Transfer (F8 t) := by
  let b := 781
  let e := 12288
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=781 := by unfold b e; omega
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
  exact ext _ live (by apply separate781 _; exact phase)

theorem external9 (ext : Rest Removed) (t : Nat) : Transfer (F9 t) := by
  let b := 2899
  let e := 49152
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=851 := by unfold b e; omega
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
  exact ext _ live (by apply separate851 _; exact phase)

theorem external10 (ext : Rest Removed) (t : Nat) : Transfer (F10 t) := by
  let b := 2899
  let e := 98304
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=851 := by unfold b e; omega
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
  exact ext _ live (by apply separate851 _; exact phase)

theorem bridge0 (t : Nat) (p : Transfer (F0 t)) : Transfer (target .p0 t) := by
  have x := shift_meet (xp ⟨113749,196608⟩) 13 (xp ⟨10663,18432⟩) 8 (by decide +kernel) t
  have y := shift_meet (yp ⟨10663,18432⟩) 10 (yp ⟨113749,196608⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F0 at p
  change Transfer (113749+196608*t)
  exact fun hx => y (p (x hx))

theorem bridge1 (t : Nat) (p : Transfer (F1 t)) : Transfer (target .p1 t) := by
  have x := shift_meet (xp ⟨15445,196608⟩) 13 (xp ⟨1447,18432⟩) 8 (by decide +kernel) t
  have y := shift_meet (yp ⟨1447,18432⟩) 10 (yp ⟨15445,196608⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1 at p
  change Transfer (15445+196608*t)
  exact fun hx => y (p (x hx))

theorem bridge2 (t : Nat) (p : Transfer (F2 t)) : Transfer (target .p2 t) := by
  have x := shift_meet (xp ⟨198045,221184⟩) 13 (xp ⟨16503,18432⟩) 11 (by decide +kernel) t
  have y := shift_meet (yp ⟨16503,18432⟩) 8 (yp ⟨198045,221184⟩) 10 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F2 at p
  change Transfer (198045+221184*t)
  exact fun hx => y (p (x hx))

theorem bridge3 (t : Nat) (p : Transfer (F3 t)) : Transfer (target .p3 t) := by
  have x := shift_meet (xp ⟨187677,221184⟩) 13 (xp ⟨15639,18432⟩) 11 (by decide +kernel) t
  have y := shift_meet (yp ⟨15639,18432⟩) 7 (yp ⟨187677,221184⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F3 at p
  change Transfer (187677+221184*t)
  exact fun hx => y (p (x hx))

theorem bridge4 (t : Nat) (p : Transfer (F4 t)) : Transfer (target .p4 t) := by
  have x := shift_meet (xp ⟨170397,221184⟩) 12 (xp ⟨14199,18432⟩) 10 (by decide +kernel) t
  have y := shift_meet (yp ⟨14199,18432⟩) 8 (yp ⟨170397,221184⟩) 10 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F4 at p
  change Transfer (170397+221184*t)
  exact fun hx => y (p (x hx))

theorem bridge5 (t : Nat) (p : Transfer (F5 t)) : Transfer (target .p5 t) := by
  have x := shift_meet (xp ⟨133533,221184⟩) 12 (xp ⟨11127,18432⟩) 10 (by decide +kernel) t
  have y := shift_meet (yp ⟨11127,18432⟩) 8 (yp ⟨133533,221184⟩) 10 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F5 at p
  change Transfer (133533+221184*t)
  exact fun hx => y (p (x hx))

theorem bridge6 (t : Nat) (p : Transfer (F6 t)) : Transfer (target .p6 t) := by
  have x := shift_meet (xp ⟨40221,221184⟩) 13 (xp ⟨3351,18432⟩) 11 (by decide +kernel) t
  have y := shift_meet (yp ⟨3351,18432⟩) 7 (yp ⟨40221,221184⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F6 at p
  change Transfer (40221+221184*t)
  exact fun hx => y (p (x hx))

theorem bridge7 (t : Nat) (p : Transfer (F7 t)) : Transfer (target .p7 t) := by
  have x := shift_meet (xp ⟨15801,221184⟩) 12 (xp ⟨877,12288⟩) 11 (by decide +kernel) t
  have y := shift_meet (yp ⟨877,12288⟩) 12 (yp ⟨15801,221184⟩) 13 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F7 at p
  change Transfer (15801+221184*t)
  exact fun hx => y (p (x hx))

theorem bridge8 (t : Nat) (p : Transfer (F8 t)) : Transfer (target .p8 t) := by
  have x := shift_meet (xp ⟨14073,221184⟩) 13 (xp ⟨781,12288⟩) 12 (by decide +kernel) t
  have y := shift_meet (yp ⟨781,12288⟩) 10 (yp ⟨14073,221184⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F8 at p
  change Transfer (14073+221184*t)
  exact fun hx => y (p (x hx))

theorem bridge9 (t : Nat) (p : Transfer (F9 t)) : Transfer (target .p9 t) := by
  have x := shift_meet (xp ⟨17403,294912⟩) 15 (xp ⟨2899,49152⟩) 14 (by decide +kernel) t
  have y := shift_meet (yp ⟨2899,49152⟩) 9 (yp ⟨17403,294912⟩) 10 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F9 at p
  change Transfer (17403+294912*t)
  exact fun hx => y (p (x hx))

theorem bridge10 (t : Nat) (p : Transfer (F10 t)) : Transfer (target .p10 t) := by
  have x := shift_meet (xp ⟨52219,1769472⟩) 16 (xp ⟨2899,98304⟩) 15 (by decide +kernel) t
  have y := shift_meet (yp ⟨2899,98304⟩) 11 (yp ⟨52219,1769472⟩) 12 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F10 at p
  change Transfer (52219+1769472*t)
  exact fun hx => y (p (x hx))

theorem external (ext : Rest Removed) (k : Port × Nat) : Transfer (src k) := by
  rcases k with ⟨p,t⟩
  cases p with
  | p0 => exact external0 ext t
  | p1 => exact external1 ext t
  | p2 => exact external2 ext t
  | p3 => exact external3 ext t
  | p4 => exact external4 ext t
  | p5 => exact external5 ext t
  | p6 => exact external6 ext t
  | p7 => exact external7 ext t
  | p8 => exact external8 ext t
  | p9 => exact external9 ext t
  | p10 => exact external10 ext t

theorem bridge (k : Port × Nat) (p : Transfer (src k)) : Transfer (dst k) := by
  rcases k with ⟨r,t⟩
  cases r with
  | p0 => exact bridge0 t p
  | p1 => exact bridge1 t p
  | p2 => exact bridge2 t p
  | p3 => exact bridge3 t p
  | p4 => exact bridge4 t p
  | p5 => exact bridge5 t p
  | p6 => exact bridge6 t p
  | p7 => exact bridge7 t p
  | p8 => exact bridge8 t p
  | p9 => exact bridge9 t p
  | p10 => exact bridge10 t p

theorem remaining_iff : Rest Net15.Removed ↔ Rest Removed := by
  exact Ports45.indexed_union Net15.Removed src dst external bridge

#print axioms remaining_iff
end Net11
