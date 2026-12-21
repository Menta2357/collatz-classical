import HostAll
namespace HostMulti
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

def J295 (u : Nat) := 291845973418279+3206175906594816*u
def J109 (u : Nat) := 115297174683757+1266637395197952*u
def J61 (u : Nat) := 64854660759613+712483534798848*u
def J627 (u : Nat) := 691783048102515+7599824371187712*u
def J567 (u : Nat) := 518837286076983+5699868278390784*u
def J141 (u : Nat) := 129709321519245+1424967069597696*u
def J619 (u : Nat) := 614918264980075+6755399441055744*u
def J345 (u : Nat) := 345891524051289+3799912185593856*u
def J415 (u : Nat) := 461188698735007+5066549580791808*u
def P2009 (i : Nat) : Prop := ∃ t, i=Host24.J t
def P295 (i : Nat) : Prop := ∃ u, i=J295 u
def P109 (i : Nat) : Prop := ∃ u, i=J109 u
def P627 (i : Nat) : Prop := ∃ u, i=J627 u
def P567 (i : Nat) : Prop := ∃ u, i=J567 u
def P141 (i : Nat) : Prop := ∃ u, i=J141 u
def P619 (i : Nat) : Prop := ∃ u, i=J619 u
def P345 (i : Nat) : Prop := ∃ u, i=J345 u
def P415 (i : Nat) : Prop := ∃ u, i=J415 u

/-- Exactly nine additional progressions: the eight table rows other than
    phase 61, plus the phase-2009 Host24 row. -/
def Removed (i : Nat) : Prop :=
  HostAll.Cut i ∨ P295 i ∨
  P109 i ∨
  P627 i ∨
  P567 i ∨
  P141 i ∨
  P619 i ∨
  P345 i ∨
  P415 i ∨
  P2009 i

theorem separate61 (u : Nat) : ¬Removed (J61 u) := by
  have ph : J61 u%2048=61 := by unfold J61; omega
  intro h
  change HostAll.Cut (J61 u) ∨ P295 (J61 u) ∨
    P109 (J61 u) ∨
    P627 (J61 u) ∨
    P567 (J61 u) ∨
    P141 (J61 u) ∨
    P619 (J61 u) ∨
    P345 (J61 u) ∨
    P415 (J61 u) ∨
    P2009 (J61 u) at h
  rcases h with hH | h295 | h109 | h627 | h567 | h141 | h619 | h345 | h415 | h2009
  · rcases hH with ⟨v,eq⟩
    have q : (Frontier2047HostPartition.H v)%2048=1107 := by unfold Frontier2047HostPartition.H; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h295 with ⟨v,eq⟩
    have q : J295 v%2048=295 := by unfold J295; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h109 with ⟨v,eq⟩
    have q : J109 v%2048=109 := by unfold J109; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h627 with ⟨v,eq⟩
    have q : J627 v%2048=627 := by unfold J627; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h567 with ⟨v,eq⟩
    have q : J567 v%2048=567 := by unfold J567; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h141 with ⟨v,eq⟩
    have q : J141 v%2048=141 := by unfold J141; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h619 with ⟨v,eq⟩
    have q : J619 v%2048=619 := by unfold J619; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h345 with ⟨v,eq⟩
    have q : J345 v%2048=345 := by unfold J345; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h415 with ⟨v,eq⟩
    have q : J415 v%2048=415 := by unfold J415; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega
  · rcases h2009 with ⟨v,eq⟩
    have q : Host24.J v%2048=2009 := by unfold Host24.J; omega
    have e := congrArg (fun x : Nat => x%2048) eq
    omega

theorem external61 (ext : Rest Removed) (u : Nat) : Transfer (J61 u) := by
  let b := 64854660759613
  let e := 712483534798848
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*u)
  apply give _ (affineFlex b e u hf)
    (fun m r mem => P53Three.affineAvoid (t:=u) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain u (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*u)%2048=61 := by unfold b e; omega
  have pn : ¬ NewlyRemoved (b+e*u) := by
    rintro (p|p|p)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*u) := by
    intro p
    have := Phase1107AfterTriple.on1107 p
    omega
  have live : LiveNow (b+e*u) := by
    refine ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩
    rintro ⟨v,_,_,eq⟩
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  exact ext _ live (by change ¬Removed (J61 u); exact separate61 u)

theorem transferH (ext : Rest Removed) (u : Nat) : Transfer (H u) := by
  have p := external61 ext u
  unfold J61 at p
  have x := shift_meet (xp ⟨541065761875,5944066965504⟩) 12 (xp ⟨64854660759613,712483534798848⟩) 30 (by decide +kernel) u
  have y := shift_meet (yp ⟨64854660759613,712483534798848⟩) 26 (yp ⟨541065761875,5944066965504⟩) 8 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl]
  exact fun hx => y (p (x hx))

theorem transfer295 (ext : Rest Removed) (u : Nat) : Transfer (J295 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨291845973418279,3206175906594816⟩) 29 (xp ⟨541065761875,5944066965504⟩) 12 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨291845973418279,3206175906594816⟩) 25 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (291845973418279+3206175906594816*u)
  exact fun hx => y (p (x hx))

theorem transfer109 (ext : Rest Removed) (u : Nat) : Transfer (J109 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨115297174683757,1266637395197952⟩) 34 (xp ⟨541065761875,5944066965504⟩) 12 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨115297174683757,1266637395197952⟩) 30 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (115297174683757+1266637395197952*u)
  exact fun hx => y (p (x hx))

theorem transfer627 (ext : Rest Removed) (u : Nat) : Transfer (J627 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨691783048102515,7599824371187712⟩) 35 (xp ⟨541065761875,5944066965504⟩) 12 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨691783048102515,7599824371187712⟩) 31 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (691783048102515+7599824371187712*u)
  exact fun hx => y (p (x hx))

theorem transfer567 (ext : Rest Removed) (u : Nat) : Transfer (J567 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨518837286076983,5699868278390784⟩) 44 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨518837286076983,5699868278390784⟩) 29 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (518837286076983+5699868278390784*u)
  exact fun hx => y (p (x hx))

theorem transfer141 (ext : Rest Removed) (u : Nat) : Transfer (J141 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨129709321519245,1424967069597696⟩) 42 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨129709321519245,1424967069597696⟩) 27 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (129709321519245+1424967069597696*u)
  exact fun hx => y (p (x hx))

theorem transfer619 (ext : Rest Removed) (u : Nat) : Transfer (J619 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨614918264980075,6755399441055744⟩) 49 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨614918264980075,6755399441055744⟩) 34 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (614918264980075+6755399441055744*u)
  exact fun hx => y (p (x hx))

theorem transfer345 (ext : Rest Removed) (u : Nat) : Transfer (J345 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨345891524051289,3799912185593856⟩) 45 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨345891524051289,3799912185593856⟩) 30 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (345891524051289+3799912185593856*u)
  exact fun hx => y (p (x hx))

theorem transfer415 (ext : Rest Removed) (u : Nat) : Transfer (J415 u) := by
  have p := transferH ext u
  have x := shift_meet (xp ⟨461188698735007,5066549580791808⟩) 47 (xp ⟨541065761875,5944066965504⟩) 23 (by decide +kernel) u
  have y := shift_meet (yp ⟨541065761875,5944066965504⟩) 8 (yp ⟨461188698735007,5066549580791808⟩) 32 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl] at p
  change Transfer (461188698735007+5066549580791808*u)
  exact fun hx => y (p (x hx))

theorem transfer2009 (ext : Rest Removed) (t : Nat) : Transfer (Host24.J t) := by
  have p := transferH ext (24+27*t)
  have x := shift_meet (xp ⟨3390510517714905,3799912185593856⟩) 22 (xp ⟨143198672933971,160489808068608⟩) 0 (by decide +kernel) t
  have y := shift_meet (yp ⟨143198672933971,160489808068608⟩) 10 (yp ⟨3390510517714905,3799912185593856⟩) 32 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H (24+27*t)=143198672933971+160489808068608*t by unfold H; omega] at p
  unfold Host24.J
  exact fun hx => y (p (x hx))

theorem remaining_iff : Rest HostAll.Cut ↔ Rest Removed := by
  refine ⟨?_,?_⟩
  · intro old i live hnot
    exact old i live (fun h => hnot (.inl h))
  · intro ext i live hnotH
    by_cases h : Removed i
    · change HostAll.Cut i ∨ P295 i ∨
        P109 i ∨
        P627 i ∨
        P567 i ∨
        P141 i ∨
        P619 i ∨
        P345 i ∨
        P415 i ∨
        P2009 i at h
      rcases h with hH | h295 | h109 | h627 | h567 | h141 | h619 | h345 | h415 | h2009
      · exact False.elim (hnotH hH)
      · rcases h295 with ⟨u,rfl⟩
        exact transfer295 ext u
      · rcases h109 with ⟨u,rfl⟩
        exact transfer109 ext u
      · rcases h627 with ⟨u,rfl⟩
        exact transfer627 ext u
      · rcases h567 with ⟨u,rfl⟩
        exact transfer567 ext u
      · rcases h141 with ⟨u,rfl⟩
        exact transfer141 ext u
      · rcases h619 with ⟨u,rfl⟩
        exact transfer619 ext u
      · rcases h345 with ⟨u,rfl⟩
        exact transfer345 ext u
      · rcases h415 with ⟨u,rfl⟩
        exact transfer415 ext u
      · rcases h2009 with ⟨t,rfl⟩
        exact transfer2009 ext t
    · exact ext i live h

#print axioms transferH
#print axioms remaining_iff
end HostMulti
