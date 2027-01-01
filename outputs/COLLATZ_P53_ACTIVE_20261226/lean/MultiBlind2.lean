import Blind2
namespace MultiBlind2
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

inductive Family where
  | p0 | p1 | p2 | p3

def target : Family → Nat → Nat
  | .p0, t => 2089+7247757312*t
  | .p1, t => 2587+463856467968*t
  | .p2, t => 2427+28991029248*t
  | .p3, t => 2661+463856467968*t

def phase : Family → Nat
  | .p0 => 41
  | .p1 => 539
  | .p2 => 379
  | .p3 => 613

def dst (k : Family × Nat) : Nat := target k.1 k.2
def Cut (i : Nat) : Prop := ∃ k : Family × Nat, i=dst k
def Removed (i : Nat) : Prop := Blind2.Removed i ∨ Cut i

theorem target_phase (p : Family) (t : Nat) : target p t%2048=phase p := by
  cases p <;> dsimp [target, phase] <;> omega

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




private theorem phase_separate_all (i q : Nat) (h : i%2048=q)
    (oldAvoid : ¬OldPhase q)
    (portAvoid : ∀ p : Ports45.Port, Ports45.phase p≠q)
    (not61 : q≠61) (netAvoid : ∀ p : Net15.Port, Net15.phase p≠q)
    (newAvoid : ∀ p : Net11.Port, Net11.phase p≠q)
    (notJ : q≠273) (notA : q≠105) (notO : q≠5)
    (familyAvoid : ∀ p : Family, phase p≠q) : ¬Removed i := by
  intro cut
  rcases cut with blind | ⟨⟨p,t⟩,eq⟩
  · change Down273.Removed i ∨ Blind2.Cut i at blind
    rcases blind with down | ⟨t,eq⟩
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
      have ph : Blind2.O t%2048=5 := by unfold Blind2.O; omega
      change i%2048=Blind2.O t%2048 at e
      exact notO (by omega)
  · have e := congrArg (fun x : Nat => x%2048) eq
    dsimp [dst] at e
    have ph := target_phase p t
    exact familyAvoid p (by omega)

def Root0 (t : Nat) := 2089+7247757312*t
def Leaf0 (t : Nat) := 219+764411904*t
def Leaf1 (t : Nat) := 313+1088391168*t
def Root1 (t : Nat) := 2587+463856467968*t
def Leaf2 (t : Nat) := 327+57982058496*t
def Leaf3 (t : Nat) := 135+24461180928*t
def Root2 (t : Nat) := 2427+260919263232*t
def Leaf4 (t : Nat) := 261+28991029248*t
def Root3 (t : Nat) := 86973090171+260919263232*t
def Leaf5 (t : Nat) := 6442451115+19327352832*t
def Root4 (t : Nat) := 173946177915+260919263232*t
def Leaf6 (t : Nat) := 12884902059+19327352832*t
def Root5 (t : Nat) := 28991031675+86973087744*t
def Leaf7 (t : Nat) := 3221225733+9663676416*t
def Root6 (t : Nat) := 57982060923+86973087744*t
def Leaf8 (t : Nat) := 4294967467+6442450944*t
def Root7 (t : Nat) := 2661+3710851743744*t
def Leaf9 (t : Nat) := 315+440301256704*t
def Leaf10 (t : Nat) := 189+264479053824*t
def Root8 (t : Nat) := 1855425874533+3710851743744*t
def Leaf11 (t : Nat) := 220150628667+440301256704*t
def Leaf12 (t : Nat) := 132239527101+264479053824*t
def Root9 (t : Nat) := 927712938597+3710851743744*t
def Leaf13 (t : Nat) := 110075314491+440301256704*t
def Leaf14 (t : Nat) := 66119763645+264479053824*t
def Root10 (t : Nat) := 2783138810469+3710851743744*t
def Leaf15 (t : Nat) := 330225942843+440301256704*t
def Leaf16 (t : Nat) := 198359290557+264479053824*t
def Root11 (t : Nat) := 463856470629+3710851743744*t
def Leaf17 (t : Nat) := 55037657403+440301256704*t
def Leaf18 (t : Nat) := 33059881917+264479053824*t
def Root12 (t : Nat) := 2319282342501+3710851743744*t
def Leaf19 (t : Nat) := 275188285755+440301256704*t
def Leaf20 (t : Nat) := 165299408829+264479053824*t
def Root13 (t : Nat) := 1391569406565+3710851743744*t
def Leaf21 (t : Nat) := 165112971579+440301256704*t
def Leaf22 (t : Nat) := 99179645373+264479053824*t
def Root14 (t : Nat) := 3246995278437+3710851743744*t
def Leaf23 (t : Nat) := 385263599931+440301256704*t
def Leaf24 (t : Nat) := 231419172285+264479053824*t

theorem external0 (ext : Rest Removed) (t : Nat) : Transfer (Leaf0 t) := by
  let b := 219
  let e := 764411904
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=219 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 219 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external1 (ext : Rest Removed) (t : Nat) : Transfer (Leaf1 t) := by
  let b := 313
  let e := 1088391168
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=313 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 313 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external2 (ext : Rest Removed) (t : Nat) : Transfer (Leaf2 t) := by
  let b := 327
  let e := 57982058496
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=327 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 327 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external3 (ext : Rest Removed) (t : Nat) : Transfer (Leaf3 t) := by
  let b := 135
  let e := 24461180928
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=135 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 135 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external4 (ext : Rest Removed) (t : Nat) : Transfer (Leaf4 t) := by
  let b := 261
  let e := 28991029248
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=261 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 261 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external5 (ext : Rest Removed) (t : Nat) : Transfer (Leaf5 t) := by
  let b := 6442451115
  let e := 19327352832
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=171 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 171 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external6 (ext : Rest Removed) (t : Nat) : Transfer (Leaf6 t) := by
  let b := 12884902059
  let e := 19327352832
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=171 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 171 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external7 (ext : Rest Removed) (t : Nat) : Transfer (Leaf7 t) := by
  let b := 3221225733
  let e := 9663676416
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=261 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 261 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external8 (ext : Rest Removed) (t : Nat) : Transfer (Leaf8 t) := by
  let b := 4294967467
  let e := 6442450944
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=171 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 171 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external9 (ext : Rest Removed) (t : Nat) : Transfer (Leaf9 t) := by
  let b := 315
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external10 (ext : Rest Removed) (t : Nat) : Transfer (Leaf10 t) := by
  let b := 189
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=189 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 189 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external11 (ext : Rest Removed) (t : Nat) : Transfer (Leaf11 t) := by
  let b := 220150628667
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external12 (ext : Rest Removed) (t : Nat) : Transfer (Leaf12 t) := by
  let b := 132239527101
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1213 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 1213 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external13 (ext : Rest Removed) (t : Nat) : Transfer (Leaf13 t) := by
  let b := 110075314491
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external14 (ext : Rest Removed) (t : Nat) : Transfer (Leaf14 t) := by
  let b := 66119763645
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1725 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 1725 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external15 (ext : Rest Removed) (t : Nat) : Transfer (Leaf15 t) := by
  let b := 330225942843
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external16 (ext : Rest Removed) (t : Nat) : Transfer (Leaf16 t) := by
  let b := 198359290557
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=701 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 701 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external17 (ext : Rest Removed) (t : Nat) : Transfer (Leaf17 t) := by
  let b := 55037657403
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external18 (ext : Rest Removed) (t : Nat) : Transfer (Leaf18 t) := by
  let b := 33059881917
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=957 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 957 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external19 (ext : Rest Removed) (t : Nat) : Transfer (Leaf19 t) := by
  let b := 275188285755
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external20 (ext : Rest Removed) (t : Nat) : Transfer (Leaf20 t) := by
  let b := 165299408829
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1981 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 1981 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external21 (ext : Rest Removed) (t : Nat) : Transfer (Leaf21 t) := by
  let b := 165112971579
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external22 (ext : Rest Removed) (t : Nat) : Transfer (Leaf22 t) := by
  let b := 99179645373
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=445 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 445 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external23 (ext : Rest Removed) (t : Nat) : Transfer (Leaf23 t) := by
  let b := 385263599931
  let e := 440301256704
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=315 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 315 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem external24 (ext : Rest Removed) (t : Nat) : Transfer (Leaf24 t) := by
  let b := 231419172285
  let e := 264479053824
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*t)%2048=1469 := by unfold b e; omega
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
  exact ext _ live (phase_separate_all _ 1469 phase
    (by unfold OldPhase; decide) (by intro p; cases p <;> decide)
    (by decide) (by intro p; cases p <;> decide)
    (by intro p; cases p <;> decide)
    (by decide) (by decide) (by decide)
    (by intro p; cases p <;> decide))

theorem down0 (t : Nat) : NewDown (Root0 t) (Leaf0 t) := by
  change 4096*AutoRank.rank weights522 (219+764411904*t) <
    729*AutoRank.rank weights522 (2089+7247757312*t)
  exact AutoRank.sound weights522 ⟨2089,7247757312,219,764411904⟩
    (by decide +kernel) t

theorem down1 (t : Nat) : NewDown (Root0 t) (Leaf1 t) := by
  change 4096*AutoRank.rank weights522 (313+1088391168*t) <
    729*AutoRank.rank weights522 (2089+7247757312*t)
  exact AutoRank.sound weights522 ⟨2089,7247757312,313,1088391168⟩
    (by decide +kernel) t

theorem down2 (t : Nat) : NewDown (Root1 t) (Leaf2 t) := by
  change 4096*AutoRank.rank weights522 (327+57982058496*t) <
    729*AutoRank.rank weights522 (2587+463856467968*t)
  exact AutoRank.sound weights522 ⟨2587,463856467968,327,57982058496⟩
    (by decide +kernel) t

theorem down3 (t : Nat) : NewDown (Root1 t) (Leaf3 t) := by
  change 4096*AutoRank.rank weights522 (135+24461180928*t) <
    729*AutoRank.rank weights522 (2587+463856467968*t)
  exact AutoRank.sound weights522 ⟨2587,463856467968,135,24461180928⟩
    (by decide +kernel) t

theorem down4 (t : Nat) : NewDown (Root2 t) (Leaf4 t) := by
  change 4096*AutoRank.rank weights522 (261+28991029248*t) <
    729*AutoRank.rank weights522 (2427+260919263232*t)
  exact AutoRank.sound weights522 ⟨2427,260919263232,261,28991029248⟩
    (by decide +kernel) t

theorem down5 (t : Nat) : NewDown (Root3 t) (Leaf5 t) := by
  change 4096*AutoRank.rank weights522 (6442451115+19327352832*t) <
    729*AutoRank.rank weights522 (86973090171+260919263232*t)
  exact AutoRank.sound weights522 ⟨86973090171,260919263232,6442451115,19327352832⟩
    (by decide +kernel) t

theorem down6 (t : Nat) : NewDown (Root4 t) (Leaf6 t) := by
  change 4096*AutoRank.rank weights522 (12884902059+19327352832*t) <
    729*AutoRank.rank weights522 (173946177915+260919263232*t)
  exact AutoRank.sound weights522 ⟨173946177915,260919263232,12884902059,19327352832⟩
    (by decide +kernel) t

theorem down7 (t : Nat) : NewDown (Root5 t) (Leaf7 t) := by
  change 4096*AutoRank.rank weights522 (3221225733+9663676416*t) <
    729*AutoRank.rank weights522 (28991031675+86973087744*t)
  exact AutoRank.sound weights522 ⟨28991031675,86973087744,3221225733,9663676416⟩
    (by decide +kernel) t

theorem down8 (t : Nat) : NewDown (Root6 t) (Leaf8 t) := by
  change 4096*AutoRank.rank weights522 (4294967467+6442450944*t) <
    729*AutoRank.rank weights522 (57982060923+86973087744*t)
  exact AutoRank.sound weights522 ⟨57982060923,86973087744,4294967467,6442450944⟩
    (by decide +kernel) t

theorem down9 (t : Nat) : NewDown (Root7 t) (Leaf9 t) := by
  change 4096*AutoRank.rank weights522 (315+440301256704*t) <
    729*AutoRank.rank weights522 (2661+3710851743744*t)
  exact AutoRank.sound weights522 ⟨2661,3710851743744,315,440301256704⟩
    (by decide +kernel) t

theorem down10 (t : Nat) : NewDown (Root7 t) (Leaf10 t) := by
  change 4096*AutoRank.rank weights522 (189+264479053824*t) <
    729*AutoRank.rank weights522 (2661+3710851743744*t)
  exact AutoRank.sound weights522 ⟨2661,3710851743744,189,264479053824⟩
    (by decide +kernel) t

theorem down11 (t : Nat) : NewDown (Root8 t) (Leaf11 t) := by
  change 4096*AutoRank.rank weights522 (220150628667+440301256704*t) <
    729*AutoRank.rank weights522 (1855425874533+3710851743744*t)
  exact AutoRank.sound weights522 ⟨1855425874533,3710851743744,220150628667,440301256704⟩
    (by decide +kernel) t

theorem down12 (t : Nat) : NewDown (Root8 t) (Leaf12 t) := by
  change 4096*AutoRank.rank weights522 (132239527101+264479053824*t) <
    729*AutoRank.rank weights522 (1855425874533+3710851743744*t)
  exact AutoRank.sound weights522 ⟨1855425874533,3710851743744,132239527101,264479053824⟩
    (by decide +kernel) t

theorem down13 (t : Nat) : NewDown (Root9 t) (Leaf13 t) := by
  change 4096*AutoRank.rank weights522 (110075314491+440301256704*t) <
    729*AutoRank.rank weights522 (927712938597+3710851743744*t)
  exact AutoRank.sound weights522 ⟨927712938597,3710851743744,110075314491,440301256704⟩
    (by decide +kernel) t

theorem down14 (t : Nat) : NewDown (Root9 t) (Leaf14 t) := by
  change 4096*AutoRank.rank weights522 (66119763645+264479053824*t) <
    729*AutoRank.rank weights522 (927712938597+3710851743744*t)
  exact AutoRank.sound weights522 ⟨927712938597,3710851743744,66119763645,264479053824⟩
    (by decide +kernel) t

theorem down15 (t : Nat) : NewDown (Root10 t) (Leaf15 t) := by
  change 4096*AutoRank.rank weights522 (330225942843+440301256704*t) <
    729*AutoRank.rank weights522 (2783138810469+3710851743744*t)
  exact AutoRank.sound weights522 ⟨2783138810469,3710851743744,330225942843,440301256704⟩
    (by decide +kernel) t

theorem down16 (t : Nat) : NewDown (Root10 t) (Leaf16 t) := by
  change 4096*AutoRank.rank weights522 (198359290557+264479053824*t) <
    729*AutoRank.rank weights522 (2783138810469+3710851743744*t)
  exact AutoRank.sound weights522 ⟨2783138810469,3710851743744,198359290557,264479053824⟩
    (by decide +kernel) t

theorem down17 (t : Nat) : NewDown (Root11 t) (Leaf17 t) := by
  change 4096*AutoRank.rank weights522 (55037657403+440301256704*t) <
    729*AutoRank.rank weights522 (463856470629+3710851743744*t)
  exact AutoRank.sound weights522 ⟨463856470629,3710851743744,55037657403,440301256704⟩
    (by decide +kernel) t

theorem down18 (t : Nat) : NewDown (Root11 t) (Leaf18 t) := by
  change 4096*AutoRank.rank weights522 (33059881917+264479053824*t) <
    729*AutoRank.rank weights522 (463856470629+3710851743744*t)
  exact AutoRank.sound weights522 ⟨463856470629,3710851743744,33059881917,264479053824⟩
    (by decide +kernel) t

theorem down19 (t : Nat) : NewDown (Root12 t) (Leaf19 t) := by
  change 4096*AutoRank.rank weights522 (275188285755+440301256704*t) <
    729*AutoRank.rank weights522 (2319282342501+3710851743744*t)
  exact AutoRank.sound weights522 ⟨2319282342501,3710851743744,275188285755,440301256704⟩
    (by decide +kernel) t

theorem down20 (t : Nat) : NewDown (Root12 t) (Leaf20 t) := by
  change 4096*AutoRank.rank weights522 (165299408829+264479053824*t) <
    729*AutoRank.rank weights522 (2319282342501+3710851743744*t)
  exact AutoRank.sound weights522 ⟨2319282342501,3710851743744,165299408829,264479053824⟩
    (by decide +kernel) t

theorem down21 (t : Nat) : NewDown (Root13 t) (Leaf21 t) := by
  change 4096*AutoRank.rank weights522 (165112971579+440301256704*t) <
    729*AutoRank.rank weights522 (1391569406565+3710851743744*t)
  exact AutoRank.sound weights522 ⟨1391569406565,3710851743744,165112971579,440301256704⟩
    (by decide +kernel) t

theorem down22 (t : Nat) : NewDown (Root13 t) (Leaf22 t) := by
  change 4096*AutoRank.rank weights522 (99179645373+264479053824*t) <
    729*AutoRank.rank weights522 (1391569406565+3710851743744*t)
  exact AutoRank.sound weights522 ⟨1391569406565,3710851743744,99179645373,264479053824⟩
    (by decide +kernel) t

theorem down23 (t : Nat) : NewDown (Root14 t) (Leaf23 t) := by
  change 4096*AutoRank.rank weights522 (385263599931+440301256704*t) <
    729*AutoRank.rank weights522 (3246995278437+3710851743744*t)
  exact AutoRank.sound weights522 ⟨3246995278437,3710851743744,385263599931,440301256704⟩
    (by decide +kernel) t

theorem down24 (t : Nat) : NewDown (Root14 t) (Leaf24 t) := by
  change 4096*AutoRank.rank weights522 (231419172285+264479053824*t) <
    729*AutoRank.rank weights522 (3246995278437+3710851743744*t)
  exact AutoRank.sound weights522 ⟨3246995278437,3710851743744,231419172285,264479053824⟩
    (by decide +kernel) t

theorem branch0 (ext : Rest Removed) (t : Nat) : Transfer (Root0 t) := by
  have h0 := shift_meet (xp ⟨2089,7247757312⟩) 17 (xp ⟨219,764411904⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨219,764411904⟩) 12 (xp ⟨313,1088391168⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨313,1088391168⟩) 8 (yp ⟨2089,7247757312⟩) 25 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p0 := external0 ext t
  unfold Leaf0 at p0
  have p1 := external1 ext t
  unfold Leaf1 at p1
  change Transfer (2089+7247757312*t)
  exact fun hx => h2 (p1 (h1 (p0 (h0 hx))))

theorem branch1 (ext : Rest Removed) (t : Nat) : Transfer (Root1 t) := by
  have h0 := shift_meet (xp ⟨2587,463856467968⟩) 25 (xp ⟨327,57982058496⟩) 22 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨327,57982058496⟩) 18 (xp ⟨135,24461180928⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨135,24461180928⟩) 25 (yp ⟨2587,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p2 := external2 ext t
  unfold Leaf2 at p2
  have p3 := external3 ext t
  unfold Leaf3 at p3
  change Transfer (2587+463856467968*t)
  exact fun hx => h2 (p3 (h1 (p2 (h0 hx))))

theorem branch2 (ext : Rest Removed) (t : Nat) : Transfer (Root2 t) := by
  have h0 := shift_meet (xp ⟨2427,260919263232⟩) 20 (xp ⟨261,28991029248⟩) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨261,28991029248⟩) 27 (yp ⟨2427,260919263232⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p4 := external4 ext t
  unfold Leaf4 at p4
  change Transfer (2427+260919263232*t)
  exact fun hx => h1 (p4 (h0 hx))

theorem branch3 (ext : Rest Removed) (t : Nat) : Transfer (Root3 t) := by
  have h0 := shift_meet (xp ⟨86973090171,260919263232⟩) 20 (xp ⟨6442451115,19327352832⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨6442451115,19327352832⟩) 31 (yp ⟨86973090171,260919263232⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p5 := external5 ext t
  unfold Leaf5 at p5
  change Transfer (86973090171+260919263232*t)
  exact fun hx => h1 (p5 (h0 hx))

theorem branch4 (ext : Rest Removed) (t : Nat) : Transfer (Root4 t) := by
  have h0 := shift_meet (xp ⟨173946177915,260919263232⟩) 20 (xp ⟨12884902059,19327352832⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨12884902059,19327352832⟩) 31 (yp ⟨173946177915,260919263232⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p6 := external6 ext t
  unfold Leaf6 at p6
  change Transfer (173946177915+260919263232*t)
  exact fun hx => h1 (p6 (h0 hx))

theorem branch5 (ext : Rest Removed) (t : Nat) : Transfer (Root5 t) := by
  have h0 := shift_meet (xp ⟨28991031675,86973087744⟩) 20 (xp ⟨3221225733,9663676416⟩) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨3221225733,9663676416⟩) 27 (yp ⟨28991031675,86973087744⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p7 := external7 ext t
  unfold Leaf7 at p7
  change Transfer (28991031675+86973087744*t)
  exact fun hx => h1 (p7 (h0 hx))

theorem branch6 (ext : Rest Removed) (t : Nat) : Transfer (Root6 t) := by
  have h0 := shift_meet (xp ⟨57982060923,86973087744⟩) 20 (xp ⟨4294967467,6442450944⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨4294967467,6442450944⟩) 31 (yp ⟨57982060923,86973087744⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p8 := external8 ext t
  unfold Leaf8 at p8
  change Transfer (57982060923+86973087744*t)
  exact fun hx => h1 (p8 (h0 hx))

theorem branch7 (ext : Rest Removed) (t : Nat) : Transfer (Root7 t) := by
  have h0 := shift_meet (xp ⟨2661,3710851743744⟩) 22 (xp ⟨315,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨315,440301256704⟩) 18 (xp ⟨189,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨189,264479053824⟩) 0 (yp ⟨2661,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p9 := external9 ext t
  unfold Leaf9 at p9
  have p10 := external10 ext t
  unfold Leaf10 at p10
  change Transfer (2661+3710851743744*t)
  exact fun hx => h2 (p10 (h1 (p9 (h0 hx))))

theorem branch8 (ext : Rest Removed) (t : Nat) : Transfer (Root8 t) := by
  have h0 := shift_meet (xp ⟨1855425874533,3710851743744⟩) 22 (xp ⟨220150628667,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨220150628667,440301256704⟩) 18 (xp ⟨132239527101,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨132239527101,264479053824⟩) 0 (yp ⟨1855425874533,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p11 := external11 ext t
  unfold Leaf11 at p11
  have p12 := external12 ext t
  unfold Leaf12 at p12
  change Transfer (1855425874533+3710851743744*t)
  exact fun hx => h2 (p12 (h1 (p11 (h0 hx))))

theorem branch9 (ext : Rest Removed) (t : Nat) : Transfer (Root9 t) := by
  have h0 := shift_meet (xp ⟨927712938597,3710851743744⟩) 22 (xp ⟨110075314491,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨110075314491,440301256704⟩) 18 (xp ⟨66119763645,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨66119763645,264479053824⟩) 0 (yp ⟨927712938597,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p13 := external13 ext t
  unfold Leaf13 at p13
  have p14 := external14 ext t
  unfold Leaf14 at p14
  change Transfer (927712938597+3710851743744*t)
  exact fun hx => h2 (p14 (h1 (p13 (h0 hx))))

theorem branch10 (ext : Rest Removed) (t : Nat) : Transfer (Root10 t) := by
  have h0 := shift_meet (xp ⟨2783138810469,3710851743744⟩) 22 (xp ⟨330225942843,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨330225942843,440301256704⟩) 18 (xp ⟨198359290557,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨198359290557,264479053824⟩) 0 (yp ⟨2783138810469,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p15 := external15 ext t
  unfold Leaf15 at p15
  have p16 := external16 ext t
  unfold Leaf16 at p16
  change Transfer (2783138810469+3710851743744*t)
  exact fun hx => h2 (p16 (h1 (p15 (h0 hx))))

theorem branch11 (ext : Rest Removed) (t : Nat) : Transfer (Root11 t) := by
  have h0 := shift_meet (xp ⟨463856470629,3710851743744⟩) 22 (xp ⟨55037657403,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨55037657403,440301256704⟩) 18 (xp ⟨33059881917,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨33059881917,264479053824⟩) 0 (yp ⟨463856470629,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p17 := external17 ext t
  unfold Leaf17 at p17
  have p18 := external18 ext t
  unfold Leaf18 at p18
  change Transfer (463856470629+3710851743744*t)
  exact fun hx => h2 (p18 (h1 (p17 (h0 hx))))

theorem branch12 (ext : Rest Removed) (t : Nat) : Transfer (Root12 t) := by
  have h0 := shift_meet (xp ⟨2319282342501,3710851743744⟩) 22 (xp ⟨275188285755,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨275188285755,440301256704⟩) 18 (xp ⟨165299408829,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨165299408829,264479053824⟩) 0 (yp ⟨2319282342501,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p19 := external19 ext t
  unfold Leaf19 at p19
  have p20 := external20 ext t
  unfold Leaf20 at p20
  change Transfer (2319282342501+3710851743744*t)
  exact fun hx => h2 (p20 (h1 (p19 (h0 hx))))

theorem branch13 (ext : Rest Removed) (t : Nat) : Transfer (Root13 t) := by
  have h0 := shift_meet (xp ⟨1391569406565,3710851743744⟩) 22 (xp ⟨165112971579,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨165112971579,440301256704⟩) 18 (xp ⟨99179645373,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨99179645373,264479053824⟩) 0 (yp ⟨1391569406565,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p21 := external21 ext t
  unfold Leaf21 at p21
  have p22 := external22 ext t
  unfold Leaf22 at p22
  change Transfer (1391569406565+3710851743744*t)
  exact fun hx => h2 (p22 (h1 (p21 (h0 hx))))

theorem branch14 (ext : Rest Removed) (t : Nat) : Transfer (Root14 t) := by
  have h0 := shift_meet (xp ⟨3246995278437,3710851743744⟩) 22 (xp ⟨385263599931,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨385263599931,440301256704⟩) 18 (xp ⟨231419172285,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨231419172285,264479053824⟩) 0 (yp ⟨3246995278437,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p23 := external23 ext t
  unfold Leaf23 at p23
  have p24 := external24 ext t
  unfold Leaf24 at p24
  change Transfer (3246995278437+3710851743744*t)
  exact fun hx => h2 (p24 (h1 (p23 (h0 hx))))

theorem transferFamily (ext : Rest Removed) (p : Family) (t : Nat) : Transfer (target p t) := by
  cases p with
  | p0 =>
    change Transfer (Root0 t)
    exact branch0 ext t
  | p1 =>
    change Transfer (Root1 t)
    exact branch1 ext t
  | p2 =>
    by_cases h1 : t%3=1
    · have eq : target .p2 t=Root5 (t/3) := by
        change 2427+28991029248*t=28991031675+86973087744*(t/3)
        omega
      rw [eq]
      exact branch5 ext (t/3)
    by_cases h2 : t%3=2
    · have eq : target .p2 t=Root6 (t/3) := by
        change 2427+28991029248*t=57982060923+86973087744*(t/3)
        omega
      rw [eq]
      exact branch6 ext (t/3)
    have h0 : t%3=0 := by omega
    by_cases h00 : t%9=0
    · have eq : target .p2 t=Root2 (t/9) := by
        change 2427+28991029248*t=2427+260919263232*(t/9)
        omega
      rw [eq]
      exact branch2 ext (t/9)
    by_cases h03 : t%9=3
    · have eq : target .p2 t=Root3 (t/9) := by
        change 2427+28991029248*t=86973090171+260919263232*(t/9)
        omega
      rw [eq]
      exact branch3 ext (t/9)
    have h06 : t%9=6 := by omega
    have eq : target .p2 t=Root4 (t/9) := by
      change 2427+28991029248*t=173946177915+260919263232*(t/9)
      omega
    rw [eq]
    exact branch4 ext (t/9)
  | p3 =>
    by_cases h0 : t%8=0
    · have eq : target .p3 t=Root7 (t/8) := by
        change 2661+463856467968*t=2661+3710851743744*(t/8)
        omega
      rw [eq]
      exact branch7 ext (t/8)
    by_cases h4 : t%8=4
    · have eq : target .p3 t=Root8 (t/8) := by
        change 2661+463856467968*t=1855425874533+3710851743744*(t/8)
        omega
      rw [eq]
      exact branch8 ext (t/8)
    by_cases h2 : t%8=2
    · have eq : target .p3 t=Root9 (t/8) := by
        change 2661+463856467968*t=927712938597+3710851743744*(t/8)
        omega
      rw [eq]
      exact branch9 ext (t/8)
    by_cases h6 : t%8=6
    · have eq : target .p3 t=Root10 (t/8) := by
        change 2661+463856467968*t=2783138810469+3710851743744*(t/8)
        omega
      rw [eq]
      exact branch10 ext (t/8)
    by_cases h1 : t%8=1
    · have eq : target .p3 t=Root11 (t/8) := by
        change 2661+463856467968*t=463856470629+3710851743744*(t/8)
        omega
      rw [eq]
      exact branch11 ext (t/8)
    by_cases h5 : t%8=5
    · have eq : target .p3 t=Root12 (t/8) := by
        change 2661+463856467968*t=2319282342501+3710851743744*(t/8)
        omega
      rw [eq]
      exact branch12 ext (t/8)
    by_cases h3 : t%8=3
    · have eq : target .p3 t=Root13 (t/8) := by
        change 2661+463856467968*t=1391569406565+3710851743744*(t/8)
        omega
      rw [eq]
      exact branch13 ext (t/8)
    have h7 : t%8=7 := by omega
    have eq : target .p3 t=Root14 (t/8) := by
      change 2661+463856467968*t=3246995278437+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch14 ext (t/8)

theorem remaining_iff : Rest Blind2.Removed ↔ Rest Removed := by
  constructor
  · intro old i live h
    exact old i live (fun base => h (.inl base))
  · intro ext i live hbase
    by_cases hc : Cut i
    · rcases hc with ⟨⟨p,t⟩,eq⟩
      subst i
      exact transferFamily ext p t
    · exact ext i live (fun r => r.elim hbase hc)

#print axioms remaining_iff
#print axioms transferFamily
end MultiBlind2
