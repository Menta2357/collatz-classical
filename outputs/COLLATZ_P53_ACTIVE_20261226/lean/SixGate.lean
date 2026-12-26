import RankedUnion
namespace SixGate
open RankedUnion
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
    (notJ : q≠273) (notA : q≠105) (notO : q≠5) : ¬Blind2.Removed i := by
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
    have ph : Blind2.O t%2048=5 := by unfold Blind2.O; omega
    change i%2048=Blind2.O t%2048 at e
    exact notO (by omega)


abbrev Base := PortV7TerminalWideUnion.Cut

def sep (q : Nat) : Prop :=
  q≠73 ∧ q≠85 ∧
  ¬ OldPhase q ∧ (∀ p : Ports45.Port, Ports45.phase p ≠ q) ∧ q≠61 ∧
  (∀ p : Net15.Port, Net15.phase p ≠ q) ∧ (∀ p : Net11.Port, Net11.phase p ≠ q) ∧
  q≠273 ∧ q≠105 ∧ q≠5 ∧ q≠1021

theorem guardedSource (b d q t : Nat) (phase : (b+d*t)%2048=q) (hs : sep q)
    (hf : AffineFlex b d)
    (hm : masks.all (fun p => decide (b % Nat.gcd d p.1 ≠ p.2 % Nat.gcd d p.1)) = true)
    (hr : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d)
    (ng : ¬ Fusion701Pruned.NeighborGuard (b+d*t))
    (dr : ¬ Base0Direct27.Direct (b+d*t))
    (fv : ¬ CollatzResidualBase0Rank0A11Favorable.Removed (b+d*t)) :
    LiveNow (b+d*t) ∧ ¬ Base (b+d*t) := by
  have ha := affineFlex b d t hf
  have hn : ∀ m r, (m,r) ∈ masks → (b+d*t)%m≠r :=
    fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  have old := before ha hn (retain t hr) ng dr fv
  rcases hs with ⟨s73,s85,so,sp,s61,s15,s11,sj,sa,s5,s1021⟩
  generalize eq : b+d*t = i at *
  refine ⟨⟨⟨old,?_,?_⟩,?_⟩,?_⟩
  · rintro (p|p|p)
    · exact s73 (by omega)
    · have hp := Phase1107GuardedCandidate.cut_phase _ p; exact so (.inl (by omega))
    · exact not85 (by omega) p
  · intro p
    have hp := Phase1107AfterTriple.on1107 p
    exact so (.inl (by omega))
  · rintro ⟨v,_,_,he⟩
    unfold NineCRT.origin NineCRT.idx at he
    exact so (.inl (by omega))
  · rintro (p | p)
    · exact phase_separate2 i q phase so sp s61 s15 s11 sj sa s5 p
    · exact s1021 (by have := PortV7TerminalWideUnion.candidatePhase i p; omega)

inductive Family where
  | p0 | p1 | p2 | p3 | p4 | p5

def origin : Family → Nat → Nat
  | .p0, t => 2089+7247757312*t
  | .p1, t => 2587+463856467968*t
  | .p2, t => 2427+28991029248*t
  | .p3, t => 2661+463856467968*t
  | .p4, t => 2593+463856467968*t
  | .p5, t => 2203+463856467968*t

def Part (p : Family) (i : Nat) := ∃ t, i=origin p t
def Cut (i : Nat) := ∃ p, Part p i
def Removed (i : Nat) := Base i ∨ Cut i


theorem safe0 (t : Nat) : LiveNow (2089+7247757312*t) ∧ ¬Base (2089+7247757312*t) := by
  apply guardedSource 2089 7247757312 41 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2089+7247757312*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2089+7247757312*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe1 (t : Nat) : LiveNow (219+764411904*t) ∧ ¬Base (219+764411904*t) := by
  apply guardedSource 219 764411904 219 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 219+764411904*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 219+764411904*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe2 (t : Nat) : LiveNow (313+1088391168*t) ∧ ¬Base (313+1088391168*t) := by
  apply guardedSource 313 1088391168 313 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 313+1088391168*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 313+1088391168*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe3 (t : Nat) : LiveNow (2587+463856467968*t) ∧ ¬Base (2587+463856467968*t) := by
  apply guardedSource 2587 463856467968 539 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2587+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2587+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe4 (t : Nat) : LiveNow (327+57982058496*t) ∧ ¬Base (327+57982058496*t) := by
  apply guardedSource 327 57982058496 327 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 327+57982058496*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 327+57982058496*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe5 (t : Nat) : LiveNow (135+24461180928*t) ∧ ¬Base (135+24461180928*t) := by
  apply guardedSource 135 24461180928 135 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 135+24461180928*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 135+24461180928*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe6 (t : Nat) : LiveNow (2427+28991029248*t) ∧ ¬Base (2427+28991029248*t) := by
  apply guardedSource 2427 28991029248 379 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2427+28991029248*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2427+28991029248*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe7 (t : Nat) : LiveNow (261+28991029248*t) ∧ ¬Base (261+28991029248*t) := by
  apply guardedSource 261 28991029248 261 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 261+28991029248*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 261+28991029248*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe8 (t : Nat) : LiveNow (6442451115+19327352832*t) ∧ ¬Base (6442451115+19327352832*t) := by
  apply guardedSource 6442451115 19327352832 171 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 6442451115+19327352832*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 6442451115+19327352832*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe9 (t : Nat) : LiveNow (12884902059+19327352832*t) ∧ ¬Base (12884902059+19327352832*t) := by
  apply guardedSource 12884902059 19327352832 171 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 12884902059+19327352832*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 12884902059+19327352832*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe10 (t : Nat) : LiveNow (3221225733+9663676416*t) ∧ ¬Base (3221225733+9663676416*t) := by
  apply guardedSource 3221225733 9663676416 261 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 3221225733+9663676416*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 3221225733+9663676416*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe11 (t : Nat) : LiveNow (4294967467+6442450944*t) ∧ ¬Base (4294967467+6442450944*t) := by
  apply guardedSource 4294967467 6442450944 171 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 4294967467+6442450944*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 4294967467+6442450944*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe12 (t : Nat) : LiveNow (2661+463856467968*t) ∧ ¬Base (2661+463856467968*t) := by
  apply guardedSource 2661 463856467968 613 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2661+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2661+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe13 (t : Nat) : LiveNow (315+440301256704*t) ∧ ¬Base (315+440301256704*t) := by
  apply guardedSource 315 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 315+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 315+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe14 (t : Nat) : LiveNow (189+264479053824*t) ∧ ¬Base (189+264479053824*t) := by
  apply guardedSource 189 264479053824 189 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 189+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 189+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe15 (t : Nat) : LiveNow (220150628667+440301256704*t) ∧ ¬Base (220150628667+440301256704*t) := by
  apply guardedSource 220150628667 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 220150628667+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 220150628667+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe16 (t : Nat) : LiveNow (132239527101+264479053824*t) ∧ ¬Base (132239527101+264479053824*t) := by
  apply guardedSource 132239527101 264479053824 1213 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 132239527101+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 132239527101+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe17 (t : Nat) : LiveNow (110075314491+440301256704*t) ∧ ¬Base (110075314491+440301256704*t) := by
  apply guardedSource 110075314491 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 110075314491+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 110075314491+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe18 (t : Nat) : LiveNow (66119763645+264479053824*t) ∧ ¬Base (66119763645+264479053824*t) := by
  apply guardedSource 66119763645 264479053824 1725 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 66119763645+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 66119763645+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe19 (t : Nat) : LiveNow (330225942843+440301256704*t) ∧ ¬Base (330225942843+440301256704*t) := by
  apply guardedSource 330225942843 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 330225942843+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 330225942843+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe20 (t : Nat) : LiveNow (198359290557+264479053824*t) ∧ ¬Base (198359290557+264479053824*t) := by
  apply guardedSource 198359290557 264479053824 701 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 198359290557+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 198359290557+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe21 (t : Nat) : LiveNow (55037657403+440301256704*t) ∧ ¬Base (55037657403+440301256704*t) := by
  apply guardedSource 55037657403 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 55037657403+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 55037657403+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe22 (t : Nat) : LiveNow (33059881917+264479053824*t) ∧ ¬Base (33059881917+264479053824*t) := by
  apply guardedSource 33059881917 264479053824 957 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 33059881917+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 33059881917+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe23 (t : Nat) : LiveNow (275188285755+440301256704*t) ∧ ¬Base (275188285755+440301256704*t) := by
  apply guardedSource 275188285755 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 275188285755+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 275188285755+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe24 (t : Nat) : LiveNow (165299408829+264479053824*t) ∧ ¬Base (165299408829+264479053824*t) := by
  apply guardedSource 165299408829 264479053824 1981 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 165299408829+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 165299408829+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe25 (t : Nat) : LiveNow (165112971579+440301256704*t) ∧ ¬Base (165112971579+440301256704*t) := by
  apply guardedSource 165112971579 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 165112971579+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 165112971579+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe26 (t : Nat) : LiveNow (99179645373+264479053824*t) ∧ ¬Base (99179645373+264479053824*t) := by
  apply guardedSource 99179645373 264479053824 445 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 99179645373+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 99179645373+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe27 (t : Nat) : LiveNow (385263599931+440301256704*t) ∧ ¬Base (385263599931+440301256704*t) := by
  apply guardedSource 385263599931 440301256704 315 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 385263599931+440301256704*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 385263599931+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe28 (t : Nat) : LiveNow (231419172285+264479053824*t) ∧ ¬Base (231419172285+264479053824*t) := by
  apply guardedSource 231419172285 264479053824 1469 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 231419172285+264479053824*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 231419172285+264479053824*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe29 (t : Nat) : LiveNow (2593+463856467968*t) ∧ ¬Base (2593+463856467968*t) := by
  apply guardedSource 2593 463856467968 545 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2593+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2593+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe30 (t : Nat) : LiveNow (373+51539607552*t) ∧ ¬Base (373+51539607552*t) := by
  apply guardedSource 373 51539607552 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 373+51539607552*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 373+51539607552*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe31 (t : Nat) : LiveNow (373+57982058496*t) ∧ ¬Base (373+57982058496*t) := by
  apply guardedSource 373 57982058496 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 373+57982058496*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 373+57982058496*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe32 (t : Nat) : LiveNow (373+65229815808*t) ∧ ¬Base (373+65229815808*t) := by
  apply guardedSource 373 65229815808 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 373+65229815808*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 373+65229815808*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe33 (t : Nat) : LiveNow (2203+463856467968*t) ∧ ¬Base (2203+463856467968*t) := by
  apply guardedSource 2203 463856467968 155 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2203+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2203+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe34 (t : Nat) : LiveNow (219+154618822656*t) ∧ ¬Base (219+154618822656*t) := by
  apply guardedSource 219 154618822656 219 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 219+154618822656*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 219+154618822656*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe35 (t : Nat) : LiveNow (375+260919263232*t) ∧ ¬Base (375+260919263232*t) := by
  apply guardedSource 375 260919263232 375 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 375+260919263232*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 375+260919263232*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe36 (t : Nat) : LiveNow (183+154618822656*t) ∧ ¬Base (183+154618822656*t) := by
  apply guardedSource 183 154618822656 183 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 183+154618822656*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 183+154618822656*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe37 (t : Nat) : LiveNow (219+185752092672*t) ∧ ¬Base (219+185752092672*t) := by
  apply guardedSource 219 185752092672 219 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 219+185752092672*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 219+185752092672*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe38 (t : Nat) : LiveNow (65229816057+260919263232*t) ∧ ¬Base (65229816057+260919263232*t) := by
  apply guardedSource 65229816057 260919263232 249 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 65229816057+260919263232*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 65229816057+260919263232*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe39 (t : Nat) : LiveNow (97844724087+391378894848*t) ∧ ¬Base (97844724087+391378894848*t) := by
  apply guardedSource 97844724087 391378894848 375 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 97844724087+391378894848*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 97844724087+391378894848*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe40 (t : Nat) : LiveNow (77309411511+309237645312*t) ∧ ¬Base (77309411511+309237645312*t) := by
  apply guardedSource 77309411511 309237645312 183 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 77309411511+309237645312*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 77309411511+309237645312*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe41 (t : Nat) : LiveNow (92876046555+371504185344*t) ∧ ¬Base (92876046555+371504185344*t) := by
  apply guardedSource 92876046555 371504185344 219 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 92876046555+371504185344*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 92876046555+371504185344*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe42 (t : Nat) : LiveNow (231928234167+618475290624*t) ∧ ¬Base (231928234167+618475290624*t) := by
  apply guardedSource 231928234167 618475290624 183 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 231928234167+618475290624*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 231928234167+618475290624*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe43 (t : Nat) : LiveNow (278628139227+743008370688*t) ∧ ¬Base (278628139227+743008370688*t) := by
  apply guardedSource 278628139227 743008370688 219 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 278628139227+743008370688*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 278628139227+743008370688*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe44 (t : Nat) : LiveNow (456608710791+521838526464*t) ∧ ¬Base (456608710791+521838526464*t) := by
  apply guardedSource 456608710791 521838526464 135 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 456608710791+521838526464*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 456608710791+521838526464*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe45 (t : Nat) : LiveNow (462838344349+528958107648*t) ∧ ¬Base (462838344349+528958107648*t) := by
  apply guardedSource 462838344349 528958107648 669 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 462838344349+528958107648*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 462838344349+528958107648*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe46 (t : Nat) : LiveNow (1632586759+3265173504*t) ∧ ¬Base (1632586759+3265173504*t) := by
  apply guardedSource 1632586759 3265173504 1031 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 1632586759+3265173504*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 1632586759+3265173504*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe47 (t : Nat) : LiveNow (46438023387+92876046336*t) ∧ ¬Base (46438023387+92876046336*t) := by
  apply guardedSource 46438023387 92876046336 219 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 46438023387+92876046336*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 46438023387+92876046336*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem fresh (i : Nat) (c : Cut i) : LiveNow i ∧ ¬Base i := by
  rcases c with ⟨p,t,rfl⟩
  cases p
  · exact safe0 t
  · exact safe3 t
  · exact safe6 t
  · exact safe12 t
  · exact safe29 t
  · exact safe33 t

theorem branch0_0 (t : Nat) (ih : Lower Base (2089+7247757312*t)) : Transfer (2089+7247757312*t) := by
  have p0 := ih (219+764411904*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2089,7247757312,219,764411904⟩ (by decide +kernel) t)
  have p1 := ih (313+1088391168*t) (safe2 t).1 (safe2 t).2 (AutoRank.sound weights522 ⟨2089,7247757312,313,1088391168⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2089,7247757312⟩) 17 (xp ⟨219,764411904⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨219,764411904⟩) 12 (xp ⟨313,1088391168⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨313,1088391168⟩) 8 (yp ⟨2089,7247757312⟩) 25 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem solved0 : Solves Base (Part .p0) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch0_0 t

theorem branch1_0 (t : Nat) (ih : Lower Base (2587+463856467968*t)) : Transfer (2587+463856467968*t) := by
  have p0 := ih (327+57982058496*t) (safe4 t).1 (safe4 t).2 (AutoRank.sound weights522 ⟨2587,463856467968,327,57982058496⟩ (by decide +kernel) t)
  have p1 := ih (135+24461180928*t) (safe5 t).1 (safe5 t).2 (AutoRank.sound weights522 ⟨2587,463856467968,135,24461180928⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2587,463856467968⟩) 25 (xp ⟨327,57982058496⟩) 22 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨327,57982058496⟩) 18 (xp ⟨135,24461180928⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨135,24461180928⟩) 25 (yp ⟨2587,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem solved1 : Solves Base (Part .p1) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch1_0 t

theorem branch2_0 (t : Nat) (ih : Lower Base (2427+260919263232*t)) : Transfer (2427+260919263232*t) := by
  have p0 := ih (261+28991029248*t) (safe7 t).1 (safe7 t).2 (AutoRank.sound weights522 ⟨2427,260919263232,261,28991029248⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2427,260919263232⟩) 20 (xp ⟨261,28991029248⟩) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨261,28991029248⟩) 27 (yp ⟨2427,260919263232⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem branch2_1 (t : Nat) (ih : Lower Base (86973090171+260919263232*t)) : Transfer (86973090171+260919263232*t) := by
  have p0 := ih (6442451115+19327352832*t) (safe8 t).1 (safe8 t).2 (AutoRank.sound weights522 ⟨86973090171,260919263232,6442451115,19327352832⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨86973090171,260919263232⟩) 20 (xp ⟨6442451115,19327352832⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨6442451115,19327352832⟩) 31 (yp ⟨86973090171,260919263232⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem branch2_2 (t : Nat) (ih : Lower Base (173946177915+260919263232*t)) : Transfer (173946177915+260919263232*t) := by
  have p0 := ih (12884902059+19327352832*t) (safe9 t).1 (safe9 t).2 (AutoRank.sound weights522 ⟨173946177915,260919263232,12884902059,19327352832⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨173946177915,260919263232⟩) 20 (xp ⟨12884902059,19327352832⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨12884902059,19327352832⟩) 31 (yp ⟨173946177915,260919263232⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem branch2_3 (t : Nat) (ih : Lower Base (28991031675+86973087744*t)) : Transfer (28991031675+86973087744*t) := by
  have p0 := ih (3221225733+9663676416*t) (safe10 t).1 (safe10 t).2 (AutoRank.sound weights522 ⟨28991031675,86973087744,3221225733,9663676416⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨28991031675,86973087744⟩) 20 (xp ⟨3221225733,9663676416⟩) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨3221225733,9663676416⟩) 27 (yp ⟨28991031675,86973087744⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem branch2_4 (t : Nat) (ih : Lower Base (57982060923+86973087744*t)) : Transfer (57982060923+86973087744*t) := by
  have p0 := ih (4294967467+6442450944*t) (safe11 t).1 (safe11 t).2 (AutoRank.sound weights522 ⟨57982060923,86973087744,4294967467,6442450944⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨57982060923,86973087744⟩) 20 (xp ⟨4294967467,6442450944⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨4294967467,6442450944⟩) 31 (yp ⟨57982060923,86973087744⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem solved2 : Solves Base (Part .p2) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%9=0
  · have eq : origin .p2 t=2427+260919263232*(t/9) := by
      change 2427+28991029248*t=2427+260919263232*(t/9)
      omega
    rw [eq]
    exact branch2_0 (t/9)
  by_cases h1 : t%9=3
  · have eq : origin .p2 t=86973090171+260919263232*(t/9) := by
      change 2427+28991029248*t=86973090171+260919263232*(t/9)
      omega
    rw [eq]
    exact branch2_1 (t/9)
  by_cases h2 : t%9=6
  · have eq : origin .p2 t=173946177915+260919263232*(t/9) := by
      change 2427+28991029248*t=173946177915+260919263232*(t/9)
      omega
    rw [eq]
    exact branch2_2 (t/9)
  by_cases h3 : t%3=1
  · have eq : origin .p2 t=28991031675+86973087744*(t/3) := by
      change 2427+28991029248*t=28991031675+86973087744*(t/3)
      omega
    rw [eq]
    exact branch2_3 (t/3)
  have eq : origin .p2 t=57982060923+86973087744*(t/3) := by
    change 2427+28991029248*t=57982060923+86973087744*(t/3)
    omega
  rw [eq]
  exact branch2_4 (t/3)
theorem branch3_0 (t : Nat) (ih : Lower Base (2661+3710851743744*t)) : Transfer (2661+3710851743744*t) := by
  have p0 := ih (315+440301256704*t) (safe13 t).1 (safe13 t).2 (AutoRank.sound weights522 ⟨2661,3710851743744,315,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (189+264479053824*t) (safe14 t).1 (safe14 t).2 (AutoRank.sound weights522 ⟨2661,3710851743744,189,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2661,3710851743744⟩) 22 (xp ⟨315,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨315,440301256704⟩) 18 (xp ⟨189,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨189,264479053824⟩) 0 (yp ⟨2661,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch3_1 (t : Nat) (ih : Lower Base (1855425874533+3710851743744*t)) : Transfer (1855425874533+3710851743744*t) := by
  have p0 := ih (220150628667+440301256704*t) (safe15 t).1 (safe15 t).2 (AutoRank.sound weights522 ⟨1855425874533,3710851743744,220150628667,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (132239527101+264479053824*t) (safe16 t).1 (safe16 t).2 (AutoRank.sound weights522 ⟨1855425874533,3710851743744,132239527101,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨1855425874533,3710851743744⟩) 22 (xp ⟨220150628667,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨220150628667,440301256704⟩) 18 (xp ⟨132239527101,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨132239527101,264479053824⟩) 0 (yp ⟨1855425874533,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch3_2 (t : Nat) (ih : Lower Base (927712938597+3710851743744*t)) : Transfer (927712938597+3710851743744*t) := by
  have p0 := ih (110075314491+440301256704*t) (safe17 t).1 (safe17 t).2 (AutoRank.sound weights522 ⟨927712938597,3710851743744,110075314491,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (66119763645+264479053824*t) (safe18 t).1 (safe18 t).2 (AutoRank.sound weights522 ⟨927712938597,3710851743744,66119763645,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨927712938597,3710851743744⟩) 22 (xp ⟨110075314491,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨110075314491,440301256704⟩) 18 (xp ⟨66119763645,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨66119763645,264479053824⟩) 0 (yp ⟨927712938597,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch3_3 (t : Nat) (ih : Lower Base (2783138810469+3710851743744*t)) : Transfer (2783138810469+3710851743744*t) := by
  have p0 := ih (330225942843+440301256704*t) (safe19 t).1 (safe19 t).2 (AutoRank.sound weights522 ⟨2783138810469,3710851743744,330225942843,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (198359290557+264479053824*t) (safe20 t).1 (safe20 t).2 (AutoRank.sound weights522 ⟨2783138810469,3710851743744,198359290557,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2783138810469,3710851743744⟩) 22 (xp ⟨330225942843,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨330225942843,440301256704⟩) 18 (xp ⟨198359290557,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨198359290557,264479053824⟩) 0 (yp ⟨2783138810469,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch3_4 (t : Nat) (ih : Lower Base (463856470629+3710851743744*t)) : Transfer (463856470629+3710851743744*t) := by
  have p0 := ih (55037657403+440301256704*t) (safe21 t).1 (safe21 t).2 (AutoRank.sound weights522 ⟨463856470629,3710851743744,55037657403,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (33059881917+264479053824*t) (safe22 t).1 (safe22 t).2 (AutoRank.sound weights522 ⟨463856470629,3710851743744,33059881917,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨463856470629,3710851743744⟩) 22 (xp ⟨55037657403,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨55037657403,440301256704⟩) 18 (xp ⟨33059881917,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨33059881917,264479053824⟩) 0 (yp ⟨463856470629,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch3_5 (t : Nat) (ih : Lower Base (2319282342501+3710851743744*t)) : Transfer (2319282342501+3710851743744*t) := by
  have p0 := ih (275188285755+440301256704*t) (safe23 t).1 (safe23 t).2 (AutoRank.sound weights522 ⟨2319282342501,3710851743744,275188285755,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (165299408829+264479053824*t) (safe24 t).1 (safe24 t).2 (AutoRank.sound weights522 ⟨2319282342501,3710851743744,165299408829,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2319282342501,3710851743744⟩) 22 (xp ⟨275188285755,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨275188285755,440301256704⟩) 18 (xp ⟨165299408829,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨165299408829,264479053824⟩) 0 (yp ⟨2319282342501,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch3_6 (t : Nat) (ih : Lower Base (1391569406565+3710851743744*t)) : Transfer (1391569406565+3710851743744*t) := by
  have p0 := ih (165112971579+440301256704*t) (safe25 t).1 (safe25 t).2 (AutoRank.sound weights522 ⟨1391569406565,3710851743744,165112971579,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (99179645373+264479053824*t) (safe26 t).1 (safe26 t).2 (AutoRank.sound weights522 ⟨1391569406565,3710851743744,99179645373,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨1391569406565,3710851743744⟩) 22 (xp ⟨165112971579,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨165112971579,440301256704⟩) 18 (xp ⟨99179645373,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨99179645373,264479053824⟩) 0 (yp ⟨1391569406565,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch3_7 (t : Nat) (ih : Lower Base (3246995278437+3710851743744*t)) : Transfer (3246995278437+3710851743744*t) := by
  have p0 := ih (385263599931+440301256704*t) (safe27 t).1 (safe27 t).2 (AutoRank.sound weights522 ⟨3246995278437,3710851743744,385263599931,440301256704⟩ (by decide +kernel) t)
  have p1 := ih (231419172285+264479053824*t) (safe28 t).1 (safe28 t).2 (AutoRank.sound weights522 ⟨3246995278437,3710851743744,231419172285,264479053824⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨3246995278437,3710851743744⟩) 22 (xp ⟨385263599931,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨385263599931,440301256704⟩) 18 (xp ⟨231419172285,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨231419172285,264479053824⟩) 0 (yp ⟨3246995278437,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem solved3 : Solves Base (Part .p3) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%8=0
  · have eq : origin .p3 t=2661+3710851743744*(t/8) := by
      change 2661+463856467968*t=2661+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch3_0 (t/8)
  by_cases h1 : t%8=4
  · have eq : origin .p3 t=1855425874533+3710851743744*(t/8) := by
      change 2661+463856467968*t=1855425874533+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch3_1 (t/8)
  by_cases h2 : t%8=2
  · have eq : origin .p3 t=927712938597+3710851743744*(t/8) := by
      change 2661+463856467968*t=927712938597+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch3_2 (t/8)
  by_cases h3 : t%8=6
  · have eq : origin .p3 t=2783138810469+3710851743744*(t/8) := by
      change 2661+463856467968*t=2783138810469+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch3_3 (t/8)
  by_cases h4 : t%8=1
  · have eq : origin .p3 t=463856470629+3710851743744*(t/8) := by
      change 2661+463856467968*t=463856470629+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch3_4 (t/8)
  by_cases h5 : t%8=5
  · have eq : origin .p3 t=2319282342501+3710851743744*(t/8) := by
      change 2661+463856467968*t=2319282342501+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch3_5 (t/8)
  by_cases h6 : t%8=3
  · have eq : origin .p3 t=1391569406565+3710851743744*(t/8) := by
      change 2661+463856467968*t=1391569406565+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch3_6 (t/8)
  have eq : origin .p3 t=3246995278437+3710851743744*(t/8) := by
    change 2661+463856467968*t=3246995278437+3710851743744*(t/8)
    omega
  rw [eq]
  exact branch3_7 (t/8)
theorem branch4_0 (t : Nat) (ih : Lower Base (2593+463856467968*t)) : Transfer (2593+463856467968*t) := by
  have p0 := ih (373+51539607552*t) (safe30 t).1 (safe30 t).2 (AutoRank.sound weights522 ⟨2593,463856467968,373,51539607552⟩ (by decide +kernel) t)
  have p1 := ih (373+57982058496*t) (safe31 t).1 (safe31 t).2 (AutoRank.sound weights522 ⟨2593,463856467968,373,57982058496⟩ (by decide +kernel) t)
  have p2 := ih (373+65229815808*t) (safe32 t).1 (safe32 t).2 (AutoRank.sound weights522 ⟨2593,463856467968,373,65229815808⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2593,463856467968⟩) 30 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 28 (xp ⟨373,57982058496⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,57982058496⟩) 28 (xp ⟨373,65229815808⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨373,65229815808⟩) 28 (yp ⟨2593,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h3
  exact fun hx => (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))

theorem solved4 : Solves Base (Part .p4) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch4_0 t

theorem branch5_0 (t : Nat) (ih : Lower Base (2203+1855425871872*t)) : Transfer (2203+1855425871872*t) := by
  have p0 := ih (219+154618822656*t) (safe34 t).1 (safe34 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,219,154618822656⟩ (by decide +kernel) t)
  have p1 := ih (375+260919263232*t) (safe35 t).1 (safe35 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,375,260919263232⟩ (by decide +kernel) t)
  have p2 := ih (183+154618822656*t) (safe36 t).1 (safe36 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,183,154618822656⟩ (by decide +kernel) t)
  have p3 := ih (219+185752092672*t) (safe37 t).1 (safe37 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,219,185752092672⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2203,1855425871872⟩) 36 (xp ⟨219,154618822656⟩) 34 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨219,154618822656⟩) 26 (xp ⟨375,260919263232⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨375,260919263232⟩) 23 (xp ⟨183,154618822656⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨183,154618822656⟩) 25 (xp ⟨219,185752092672⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨219,185752092672⟩) 15 (yp ⟨2203,1855425871872⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem branch5_1 (t : Nat) (ih : Lower Base (927712938139+3710851743744*t)) : Transfer (927712938139+3710851743744*t) := by
  have p0 := ih (65229816057+260919263232*t) (safe38 t).1 (safe38 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,65229816057,260919263232⟩ (by decide +kernel) t)
  have p1 := ih (97844724087+391378894848*t) (safe39 t).1 (safe39 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,97844724087,391378894848⟩ (by decide +kernel) t)
  have p2 := ih (77309411511+309237645312*t) (safe40 t).1 (safe40 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,77309411511,309237645312⟩ (by decide +kernel) t)
  have p3 := ih (92876046555+371504185344*t) (safe41 t).1 (safe41 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,92876046555,371504185344⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨927712938139,3710851743744⟩) 37 (xp ⟨65229816057,260919263232⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨65229816057,260919263232⟩) 29 (xp ⟨97844724087,391378894848⟩) 28 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨97844724087,391378894848⟩) 25 (xp ⟨77309411511,309237645312⟩) 31 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨77309411511,309237645312⟩) 25 (xp ⟨92876046555,371504185344⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨92876046555,371504185344⟩) 15 (yp ⟨927712938139,3710851743744⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem branch5_2 (t : Nat) (ih : Lower Base (2783138810011+7421703487488*t)) : Transfer (2783138810011+7421703487488*t) := by
  have p0 := ih (231928234167+618475290624*t) (safe42 t).1 (safe42 t).2 (AutoRank.sound weights522 ⟨2783138810011,7421703487488,231928234167,618475290624⟩ (by decide +kernel) t)
  have p1 := ih (278628139227+743008370688*t) (safe43 t).1 (safe43 t).2 (AutoRank.sound weights522 ⟨2783138810011,7421703487488,278628139227,743008370688⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2783138810011,7421703487488⟩) 38 (xp ⟨231928234167,618475290624⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨231928234167,618475290624⟩) 25 (xp ⟨278628139227,743008370688⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨278628139227,743008370688⟩) 15 (yp ⟨2783138810011,7421703487488⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch5_3 (t : Nat) (ih : Lower Base (6493990553755+7421703487488*t)) : Transfer (6493990553755+7421703487488*t) := by
  have p0 := ih (456608710791+521838526464*t) (safe44 t).1 (safe44 t).2 (AutoRank.sound weights522 ⟨6493990553755,7421703487488,456608710791,521838526464⟩ (by decide +kernel) t)
  have p1 := ih (462838344349+528958107648*t) (safe45 t).1 (safe45 t).2 (AutoRank.sound weights522 ⟨6493990553755,7421703487488,462838344349,528958107648⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨6493990553755,7421703487488⟩) 29 (xp ⟨456608710791,521838526464⟩) 22 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨456608710791,521838526464⟩) 29 (xp ⟨462838344349,528958107648⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨462838344349,528958107648⟩) 12 (yp ⟨6493990553755,7421703487488⟩) 38 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch5_4 (t : Nat) (ih : Lower Base (463856470171+927712935936*t)) : Transfer (463856470171+927712935936*t) := by
  have p0 := ih (1632586759+3265173504*t) (safe46 t).1 (safe46 t).2 (AutoRank.sound weights522 ⟨463856470171,927712935936,1632586759,3265173504⟩ (by decide +kernel) t)
  have p1 := ih (46438023387+92876046336*t) (safe47 t).1 (safe47 t).2 (AutoRank.sound weights522 ⟨463856470171,927712935936,46438023387,92876046336⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨463856470171,927712935936⟩) 25 (xp ⟨1632586759,3265173504⟩) 1 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨1632586759,3265173504⟩) 0 (xp ⟨46438023387,92876046336⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨46438023387,92876046336⟩) 15 (yp ⟨463856470171,927712935936⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem solved5 : Solves Base (Part .p5) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%4=0
  · have eq : origin .p5 t=2203+1855425871872*(t/4) := by
      change 2203+463856467968*t=2203+1855425871872*(t/4)
      omega
    rw [eq]
    exact branch5_0 (t/4)
  by_cases h1 : t%8=2
  · have eq : origin .p5 t=927712938139+3710851743744*(t/8) := by
      change 2203+463856467968*t=927712938139+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch5_1 (t/8)
  by_cases h2 : t%16=6
  · have eq : origin .p5 t=2783138810011+7421703487488*(t/16) := by
      change 2203+463856467968*t=2783138810011+7421703487488*(t/16)
      omega
    rw [eq]
    exact branch5_2 (t/16)
  by_cases h3 : t%16=14
  · have eq : origin .p5 t=6493990553755+7421703487488*(t/16) := by
      change 2203+463856467968*t=6493990553755+7421703487488*(t/16)
      omega
    rw [eq]
    exact branch5_3 (t/16)
  have eq : origin .p5 t=463856470171+927712935936*(t/2) := by
    change 2203+463856467968*t=463856470171+927712935936*(t/2)
    omega
  rw [eq]
  exact branch5_4 (t/2)

theorem solved : Solves Base Cut := by
  apply RankedUnion.union Part
  intro p
  cases p
  · exact solved0
  · exact solved1
  · exact solved2
  · exact solved3
  · exact solved4
  · exact solved5

theorem remaining_iff : Rest Blind2.Removed ↔ Rest Removed :=
  PortV7TerminalWideUnion.remaining_iff.trans (RankedUnion.cut solved)

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Removed :=
  CollatzResidualBase0Rank0P53Blind2.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Blind2.Removed i ∧ Removed i) ↔
      (PortV7TerminalWideUnion.Candidate i ∨ Cut i) := by
  constructor
  · rintro ⟨hl,old,(base|new)⟩
    · exact .inl ((PortV7TerminalWideUnion.exact_delta i).mp ⟨hl,old,base⟩)
    · exact .inr new
  · rintro (prior|new)
    · obtain ⟨hl,ho,h⟩ := (PortV7TerminalWideUnion.exact_delta i).mpr prior
      exact ⟨hl,ho,.inl h⟩
    · obtain ⟨hl,ho⟩ := fresh i new
      exact ⟨hl,fun h => ho (.inl h),.inr new⟩

theorem disjoint (i : Nat) (c : Cut i) : ¬PortV7TerminalWideUnion.Candidate i :=
  fun h => (fresh i c).2 (.inr h)

#print axioms solved
#print axioms convergence_iff
#print axioms disjoint
#print axioms exact_delta
end SixGate
