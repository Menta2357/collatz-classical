import HostMulti
namespace Ports45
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

/-- One union lemma, with all representatives paid from the same narrowed exterior. -/
theorem indexed_union {ι : Type} (P : Nat → Prop) (src dst : ι → Nat)
    (external : ∀ (_ext : Rest (fun i => P i ∨ ∃ k, i=dst k)) (k : ι), Transfer (src k))
    (bridge : ∀ k, Transfer (src k) → Transfer (dst k)) :
    Rest P ↔ Rest (fun i => P i ∨ ∃ k, i=dst k) := by
  constructor
  · intro old i live hnot
    exact old i live (fun h => hnot (.inl h))
  · intro ext i live hnotP
    by_cases h : ∃ k, i=dst k
    · rcases h with ⟨k,eq⟩
      subst i
      exact bridge k (external ext k)
    · exact ext i live (fun hs => hs.elim hnotP h)

def F167 (u : Nat) := 1082131523751+11888133931008*u
def F1021 (u : Nat) := 1351138765821+14843406974976*u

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
  | p11
  | p12
  | p13
  | p14
  | p15
  | p16
  | p17
  | p18
  | p19
  | p20
  | p21
  | p22
  | p23
  | p24
  | p25
  | p26
  | p27
  | p28
  | p29
  | p30
  | p31
  | p32
  | p33
  | p34
  | p35
  | p36
  | p37
  | p38
  | p39
  | p40
  | p41
  | p42
  | p43
  | p44

def target : Port → Nat → Nat
  | .p0, u => 9120186669405+100192997081088*u
  | .p1, u => 13680280003849+150289495621632*u
  | .p2, u => 16213665190227+178120883699712*u
  | .p3, u => 19216195780411+211106232532992*u
  | .p4, u => 21618220253449+237494511599616*u
  | .p5, u => 21618220253437+237494511599616*u
  | .p6, u => 21618220252891+237494511599616*u
  | .p7, u => 24320497785117+267181325549568*u
  | .p8, u => 24320497785189+267181325549568*u
  | .p9, u => 32427330380455+356241767399424*u
  | .p10, u => 32427330379891+356241767399424*u
  | .p11, u => 38432391562267+422212465065984*u
  | .p12, u => 38432391560749+422212465065984*u
  | .p13, u => 43236440507287+474989023199232*u
  | .p14, u => 43236440506507+474989023199232*u
  | .p15, u => 43236440505993+474989023199232*u
  | .p16, u => 48640995570247+534362651099136*u
  | .p17, u => 48640995569821+534362651099136*u
  | .p18, u => 57648587342521+633318697598976*u
  | .p19, u => 57648587342011+633318697598976*u
  | .p20, u => 76864783122709+844424930131968*u
  | .p21, u => 82081680025555+901736973729792*u
  | .p22, u => 86472881014557+949978046398464*u
  | .p23, u => 97281991140523+1068725302198272*u
  | .p24, u => 115297174685229+1266637395197952*u
  | .p25, u => 115297174685029+1266637395197952*u
  | .p26, u => 115297174685001+1266637395197952*u
  | .p27, u => 115297174684065+1266637395197952*u
  | .p28, u => 115297174683181+1266637395197952*u
  | .p29, u => 129709321520697+1424967069597696*u
  | .p30, u => 129709321521013+1424967069597696*u
  | .p31, u => 145922986709079+1603087953297408*u
  | .p32, u => 153729566244955+1688849860263936*u
  | .p33, u => 153729566244793+1688849860263936*u
  | .p34, u => 153729566244769+1688849860263936*u
  | .p35, u => 164163360051111+1803473947459584*u
  | .p36, u => 230594349367441+2533274790395904*u
  | .p37, u => 291845973418165+3206175906594816*u
  | .p38, u => 328326720095443+3606947894919168*u
  | .p39, u => 345891524051157+3799912185593856*u
  | .p40, u => 345891524051067+3799912185593856*u
  | .p41, u => 437768960127243+4809263859892224*u
  | .p42, u => 437768960127133+4809263859892224*u
  | .p43, u => 778255929115099+8549802417586176*u
  | .p44, u => 922377397469575+10133099161583616*u

def source : Port → Nat → Nat
  | .p0, u => F1021 u
  | .p1, u => F1021 u
  | .p2, u => F1021 u
  | .p3, u => F1021 u
  | .p4, u => F1021 u
  | .p5, u => F1021 u
  | .p6, u => F1021 u
  | .p7, u => F1021 u
  | .p8, u => F1021 u
  | .p9, u => F1021 u
  | .p10, u => F1021 u
  | .p11, u => F1021 u
  | .p12, u => F1021 u
  | .p13, u => F1021 u
  | .p14, u => F1021 u
  | .p15, u => F1021 u
  | .p16, u => F1021 u
  | .p17, u => F1021 u
  | .p18, u => F1021 u
  | .p19, u => F1021 u
  | .p20, u => F1021 u
  | .p21, u => F1021 u
  | .p22, u => F1021 u
  | .p23, u => F1021 u
  | .p24, u => F1021 u
  | .p25, u => F1021 u
  | .p26, u => F1021 u
  | .p27, u => F1021 u
  | .p28, u => F1021 u
  | .p29, u => F1021 u
  | .p30, u => F1021 u
  | .p31, u => F167 u
  | .p32, u => F167 u
  | .p33, u => F167 u
  | .p34, u => F167 u
  | .p35, u => F1021 u
  | .p36, u => F167 u
  | .p37, u => F167 u
  | .p38, u => F167 u
  | .p39, u => F167 u
  | .p40, u => F167 u
  | .p41, u => F167 u
  | .p42, u => F167 u
  | .p43, u => F167 u
  | .p44, u => F167 u

def phase : Port → Nat
  | .p0 => 349
  | .p1 => 1289
  | .p2 => 339
  | .p3 => 1851
  | .p4 => 265
  | .p5 => 253
  | .p6 => 1755
  | .p7 => 285
  | .p8 => 357
  | .p9 => 679
  | .p10 => 115
  | .p11 => 1051
  | .p12 => 1581
  | .p13 => 919
  | .p14 => 139
  | .p15 => 1673
  | .p16 => 583
  | .p17 => 157
  | .p18 => 697
  | .p19 => 187
  | .p20 => 277
  | .p21 => 2003
  | .p22 => 1821
  | .p23 => 1195
  | .p24 => 1581
  | .p25 => 1381
  | .p26 => 1353
  | .p27 => 417
  | .p28 => 1581
  | .p29 => 1593
  | .p30 => 1909
  | .p31 => 87
  | .p32 => 91
  | .p33 => 1977
  | .p34 => 1953
  | .p35 => 1959
  | .p36 => 145
  | .p37 => 181
  | .p38 => 1235
  | .p39 => 213
  | .p40 => 123
  | .p41 => 267
  | .p42 => 157
  | .p43 => 475
  | .p44 => 391

def dst (k : Port × Nat) : Nat := target k.1 k.2
def src (k : Port × Nat) : Nat := source k.1 k.2
def PortCut (i : Nat) : Prop := ∃ k : Port × Nat, i=dst k
def Removed (i : Nat) : Prop := HostMulti.Removed i ∨ PortCut i

theorem target_phase (p : Port) (u : Nat) : target p u%2048=phase p := by
  cases p <;> dsimp [target, phase] <;> omega
theorem phase_not61 (p : Port) : phase p ≠ 61 := by cases p <;> decide
theorem phase_not167 (p : Port) : phase p ≠ 167 := by cases p <;> decide
theorem phase_not1021 (p : Port) : phase p ≠ 1021 := by cases p <;> decide

private theorem old_phase {i : Nat} (h : HostMulti.Removed i) :
    i%2048=1107 ∨
    i%2048=295 ∨
    i%2048=109 ∨
    i%2048=627 ∨
    i%2048=567 ∨
    i%2048=141 ∨
    i%2048=619 ∨
    i%2048=345 ∨
    i%2048=415 ∨
    i%2048=2009 := by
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
  · rcases hH with ⟨u,rfl⟩
    unfold Frontier2047HostPartition.H
    omega
  · rcases h295 with ⟨u,rfl⟩
    unfold HostMulti.J295
    omega
  · rcases h109 with ⟨u,rfl⟩
    unfold HostMulti.J109
    omega
  · rcases h627 with ⟨u,rfl⟩
    unfold HostMulti.J627
    omega
  · rcases h567 with ⟨u,rfl⟩
    unfold HostMulti.J567
    omega
  · rcases h141 with ⟨u,rfl⟩
    unfold HostMulti.J141
    omega
  · rcases h619 with ⟨u,rfl⟩
    unfold HostMulti.J619
    omega
  · rcases h345 with ⟨u,rfl⟩
    unfold HostMulti.J345
    omega
  · rcases h415 with ⟨u,rfl⟩
    unfold HostMulti.J415
    omega
  · rcases h2009 with ⟨u,rfl⟩
    unfold Host24.J
    omega

theorem source61_separate (u : Nat) : ¬Removed (HostMulti.J61 u) := by
  have ph : HostMulti.J61 u%2048=61 := by unfold HostMulti.J61; omega
  intro h
  change HostMulti.Removed _ ∨ PortCut _ at h
  rcases h with old | ⟨k,eq⟩
  · exact HostMulti.separate61 u old
  · rcases k with ⟨p,v⟩
    have e := congrArg (fun x : Nat => x%2048) eq
    dsimp [dst] at e
    have tp := target_phase p v
    have neq := phase_not61 p
    omega

theorem source167_separate (u : Nat) : ¬Removed (F167 u) := by
  have ph : F167 u%2048=167 := by unfold F167; omega
  intro h
  change HostMulti.Removed _ ∨ PortCut _ at h
  rcases h with old | ⟨k,eq⟩
  · have op := old_phase old
    omega
  · rcases k with ⟨p,v⟩
    have e := congrArg (fun x : Nat => x%2048) eq
    dsimp [dst] at e
    have tp := target_phase p v
    have neq := phase_not167 p
    omega

theorem source1021_separate (u : Nat) : ¬Removed (F1021 u) := by
  have ph : F1021 u%2048=1021 := by unfold F1021; omega
  intro h
  change HostMulti.Removed _ ∨ PortCut _ at h
  rcases h with old | ⟨k,eq⟩
  · have op := old_phase old
    omega
  · rcases k with ⟨p,v⟩
    have e := congrArg (fun x : Nat => x%2048) eq
    dsimp [dst] at e
    have tp := target_phase p v
    have neq := phase_not1021 p
    omega

theorem external167 (ext : Rest Removed) (u : Nat) : Transfer (F167 u) := by
  let b := 1082131523751
  let e := 11888133931008
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*u)
  apply give _ (affineFlex b e u hf)
    (fun m r mem => P53Three.affineAvoid (t:=u) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain u (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*u)%2048=167 := by unfold b e; omega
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
  exact ext _ live (by change ¬Removed (F167 u); exact source167_separate u)

theorem external1021 (ext : Rest Removed) (u : Nat) : Transfer (F1021 u) := by
  let b := 1351138765821
  let e := 14843406974976
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*u)
  apply give _ (affineFlex b e u hf)
    (fun m r mem => P53Three.affineAvoid (t:=u) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain u (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*u)%2048=1021 := by unfold b e; omega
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
  exact ext _ live (by change ¬Removed (F1021 u); exact source1021_separate u)

theorem bridge0 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p0 u) := by
  have x := shift_meet (xp ⟨9120186669405,100192997081088⟩) 31 (xp ⟨1351138765821,14843406974976⟩) 33 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 39 (yp ⟨9120186669405,100192997081088⟩) 37 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (9120186669405+100192997081088*u)
  exact fun hx => y (p (x hx))

theorem bridge1 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p1 u) := by
  have x := shift_meet (xp ⟨13680280003849,150289495621632⟩) 28 (xp ⟨1351138765821,14843406974976⟩) 31 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 28 (yp ⟨13680280003849,150289495621632⟩) 25 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (13680280003849+150289495621632*u)
  exact fun hx => y (p (x hx))

theorem bridge2 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p2 u) := by
  have x := shift_meet (xp ⟨16213665190227,178120883699712⟩) 38 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 32 (yp ⟨16213665190227,178120883699712⟩) 34 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (16213665190227+178120883699712*u)
  exact fun hx => y (p (x hx))

theorem bridge3 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p3 u) := by
  have x := shift_meet (xp ⟨19216195780411,211106232532992⟩) 38 (xp ⟨1351138765821,14843406974976⟩) 31 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 24 (yp ⟨19216195780411,211106232532992⟩) 31 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (19216195780411+211106232532992*u)
  exact fun hx => y (p (x hx))

theorem bridge4 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p4 u) := by
  have x := shift_meet (xp ⟨21618220253449,237494511599616⟩) 40 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 30 (yp ⟨21618220253449,237494511599616⟩) 34 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (21618220253449+237494511599616*u)
  exact fun hx => y (p (x hx))

theorem bridge5 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p5 u) := by
  have x := shift_meet (xp ⟨21618220253437,237494511599616⟩) 40 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 39 (yp ⟨21618220253437,237494511599616⟩) 43 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (21618220253437+237494511599616*u)
  exact fun hx => y (p (x hx))

theorem bridge6 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p6 u) := by
  have x := shift_meet (xp ⟨21618220252891,237494511599616⟩) 35 (xp ⟨1351138765821,14843406974976⟩) 31 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 24 (yp ⟨21618220252891,237494511599616⟩) 28 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (21618220252891+237494511599616*u)
  exact fun hx => y (p (x hx))

theorem bridge7 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p7 u) := by
  have x := shift_meet (xp ⟨24320497785117,267181325549568⟩) 37 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 39 (yp ⟨24320497785117,267181325549568⟩) 40 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (24320497785117+267181325549568*u)
  exact fun hx => y (p (x hx))

theorem bridge8 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p8 u) := by
  have x := shift_meet (xp ⟨24320497785189,267181325549568⟩) 35 (xp ⟨1351138765821,14843406974976⟩) 34 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 39 (yp ⟨24320497785189,267181325549568⟩) 40 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (24320497785189+267181325549568*u)
  exact fun hx => y (p (x hx))

theorem bridge9 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p9 u) := by
  have x := shift_meet (xp ⟨32427330380455,356241767399424⟩) 39 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 32 (yp ⟨32427330380455,356241767399424⟩) 35 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (32427330380455+356241767399424*u)
  exact fun hx => y (p (x hx))

theorem bridge10 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p10 u) := by
  have x := shift_meet (xp ⟨32427330379891,356241767399424⟩) 36 (xp ⟨1351138765821,14843406974976⟩) 33 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 25 (yp ⟨32427330379891,356241767399424⟩) 28 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (32427330379891+356241767399424*u)
  exact fun hx => y (p (x hx))

theorem bridge11 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p11 u) := by
  have x := shift_meet (xp ⟨38432391562267,422212465065984⟩) 45 (xp ⟨1351138765821,14843406974976⟩) 37 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 35 (yp ⟨38432391562267,422212465065984⟩) 43 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (38432391562267+422212465065984*u)
  exact fun hx => y (p (x hx))

theorem bridge12 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p12 u) := by
  have x := shift_meet (xp ⟨38432391560749,422212465065984⟩) 39 (xp ⟨1351138765821,14843406974976⟩) 31 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 24 (yp ⟨38432391560749,422212465065984⟩) 32 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (38432391560749+422212465065984*u)
  exact fun hx => y (p (x hx))

theorem bridge13 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p13 u) := by
  have x := shift_meet (xp ⟨43236440507287,474989023199232⟩) 41 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 32 (yp ⟨43236440507287,474989023199232⟩) 37 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (43236440507287+474989023199232*u)
  exact fun hx => y (p (x hx))

theorem bridge14 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p14 u) := by
  have x := shift_meet (xp ⟨43236440506507,474989023199232⟩) 38 (xp ⟨1351138765821,14843406974976⟩) 33 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 25 (yp ⟨43236440506507,474989023199232⟩) 30 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (43236440506507+474989023199232*u)
  exact fun hx => y (p (x hx))

theorem bridge15 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p15 u) := by
  have x := shift_meet (xp ⟨43236440505993,474989023199232⟩) 36 (xp ⟨1351138765821,14843406974976⟩) 31 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 28 (yp ⟨43236440505993,474989023199232⟩) 33 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (43236440505993+474989023199232*u)
  exact fun hx => y (p (x hx))

theorem bridge16 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p16 u) := by
  have x := shift_meet (xp ⟨48640995570247,534362651099136⟩) 38 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 30 (yp ⟨48640995570247,534362651099136⟩) 32 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (48640995570247+534362651099136*u)
  exact fun hx => y (p (x hx))

theorem bridge17 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p17 u) := by
  have x := shift_meet (xp ⟨48640995569821,534362651099136⟩) 35 (xp ⟨1351138765821,14843406974976⟩) 33 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 25 (yp ⟨48640995569821,534362651099136⟩) 27 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (48640995569821+534362651099136*u)
  exact fun hx => y (p (x hx))

theorem bridge18 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p18 u) := by
  have x := shift_meet (xp ⟨57648587342521,633318697598976⟩) 43 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 30 (yp ⟨57648587342521,633318697598976⟩) 37 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (57648587342521+633318697598976*u)
  exact fun hx => y (p (x hx))

theorem bridge19 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p19 u) := by
  have x := shift_meet (xp ⟨57648587342011,633318697598976⟩) 40 (xp ⟨1351138765821,14843406974976⟩) 33 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 25 (yp ⟨57648587342011,633318697598976⟩) 32 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (57648587342011+633318697598976*u)
  exact fun hx => y (p (x hx))

theorem bridge20 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p20 u) := by
  have x := shift_meet (xp ⟨76864783122709,844424930131968⟩) 42 (xp ⟨1351138765821,14843406974976⟩) 33 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 25 (yp ⟨76864783122709,844424930131968⟩) 34 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (76864783122709+844424930131968*u)
  exact fun hx => y (p (x hx))

theorem bridge21 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p21 u) := by
  have x := shift_meet (xp ⟨82081680025555,901736973729792⟩) 34 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 32 (yp ⟨82081680025555,901736973729792⟩) 30 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (82081680025555+901736973729792*u)
  exact fun hx => y (p (x hx))

theorem bridge22 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p22 u) := by
  have x := shift_meet (xp ⟨86472881014557,949978046398464⟩) 42 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 32 (yp ⟨86472881014557,949978046398464⟩) 38 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (86472881014557+949978046398464*u)
  exact fun hx => y (p (x hx))

theorem bridge23 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p23 u) := by
  have x := shift_meet (xp ⟨97281991140523,1068725302198272⟩) 39 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 30 (yp ⟨97281991140523,1068725302198272⟩) 33 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (97281991140523+1068725302198272*u)
  exact fun hx => y (p (x hx))

theorem bridge24 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p24 u) := by
  have x := shift_meet (xp ⟨115297174685229,1266637395197952⟩) 44 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 39 (yp ⟨115297174685229,1266637395197952⟩) 47 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (115297174685229+1266637395197952*u)
  exact fun hx => y (p (x hx))

theorem bridge25 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p25 u) := by
  have x := shift_meet (xp ⟨115297174685029,1266637395197952⟩) 44 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 30 (yp ⟨115297174685029,1266637395197952⟩) 38 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (115297174685029+1266637395197952*u)
  exact fun hx => y (p (x hx))

theorem bridge26 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p26 u) := by
  have x := shift_meet (xp ⟨115297174685001,1266637395197952⟩) 44 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 39 (yp ⟨115297174685001,1266637395197952⟩) 47 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (115297174685001+1266637395197952*u)
  exact fun hx => y (p (x hx))

theorem bridge27 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p27 u) := by
  have x := shift_meet (xp ⟨115297174684065,1266637395197952⟩) 41 (xp ⟨1351138765821,14843406974976⟩) 33 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 25 (yp ⟨115297174684065,1266637395197952⟩) 33 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (115297174684065+1266637395197952*u)
  exact fun hx => y (p (x hx))

theorem bridge28 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p28 u) := by
  have x := shift_meet (xp ⟨115297174683181,1266637395197952⟩) 39 (xp ⟨1351138765821,14843406974976⟩) 31 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 20 (yp ⟨115297174683181,1266637395197952⟩) 28 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (115297174683181+1266637395197952*u)
  exact fun hx => y (p (x hx))

theorem bridge29 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p29 u) := by
  have x := shift_meet (xp ⟨129709321520697,1424967069597696⟩) 41 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 30 (yp ⟨129709321520697,1424967069597696⟩) 35 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (129709321520697+1424967069597696*u)
  exact fun hx => y (p (x hx))

theorem bridge30 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p30 u) := by
  have x := shift_meet (xp ⟨129709321521013,1424967069597696⟩) 39 (xp ⟨1351138765821,14843406974976⟩) 34 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 39 (yp ⟨129709321521013,1424967069597696⟩) 44 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (129709321521013+1424967069597696*u)
  exact fun hx => y (p (x hx))

theorem bridge31 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p31 u) := by
  have x := shift_meet (xp ⟨145922986709079,1603087953297408⟩) 21 (xp ⟨1082131523751,11888133931008⟩) 6 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨145922986709079,1603087953297408⟩) 25 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (145922986709079+1603087953297408*u)
  exact fun hx => y (p (x hx))

theorem bridge32 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p32 u) := by
  have x := shift_meet (xp ⟨153729566244955,1688849860263936⟩) 29 (xp ⟨1082131523751,11888133931008⟩) 6 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨153729566244955,1688849860263936⟩) 33 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (153729566244955+1688849860263936*u)
  exact fun hx => y (p (x hx))

theorem bridge33 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p33 u) := by
  have x := shift_meet (xp ⟨153729566244793,1688849860263936⟩) 28 (xp ⟨1082131523751,11888133931008⟩) 5 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 13 (yp ⟨153729566244793,1688849860263936⟩) 36 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (153729566244793+1688849860263936*u)
  exact fun hx => y (p (x hx))

theorem bridge34 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p34 u) := by
  have x := shift_meet (xp ⟨153729566244769,1688849860263936⟩) 28 (xp ⟨1082131523751,11888133931008⟩) 5 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 13 (yp ⟨153729566244769,1688849860263936⟩) 36 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (153729566244769+1688849860263936*u)
  exact fun hx => y (p (x hx))

theorem bridge35 (u : Nat) (p : Transfer (F1021 u)) : Transfer (target .p35 u) := by
  have x := shift_meet (xp ⟨164163360051111,1803473947459584⟩) 35 (xp ⟨1351138765821,14843406974976⟩) 36 (by decide +kernel) u
  have y := shift_meet (yp ⟨1351138765821,14843406974976⟩) 32 (yp ⟨164163360051111,1803473947459584⟩) 31 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F1021 at p
  change Transfer (164163360051111+1803473947459584*u)
  exact fun hx => y (p (x hx))

theorem bridge36 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p36 u) := by
  have x := shift_meet (xp ⟨230594349367441,2533274790395904⟩) 30 (xp ⟨1082131523751,11888133931008⟩) 8 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨230594349367441,2533274790395904⟩) 32 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (230594349367441+2533274790395904*u)
  exact fun hx => y (p (x hx))

theorem bridge37 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p37 u) := by
  have x := shift_meet (xp ⟨291845973418165,3206175906594816⟩) 24 (xp ⟨1082131523751,11888133931008⟩) 8 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨291845973418165,3206175906594816⟩) 26 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (291845973418165+3206175906594816*u)
  exact fun hx => y (p (x hx))

theorem bridge38 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p38 u) := by
  have x := shift_meet (xp ⟨328326720095443,3606947894919168⟩) 21 (xp ⟨1082131523751,11888133931008⟩) 8 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨328326720095443,3606947894919168⟩) 23 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (328326720095443+3606947894919168*u)
  exact fun hx => y (p (x hx))

theorem bridge39 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p39 u) := by
  have x := shift_meet (xp ⟨345891524051157,3799912185593856⟩) 29 (xp ⟨1082131523751,11888133931008⟩) 8 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨345891524051157,3799912185593856⟩) 31 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (345891524051157+3799912185593856*u)
  exact fun hx => y (p (x hx))

theorem bridge40 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p40 u) := by
  have x := shift_meet (xp ⟨345891524051067,3799912185593856⟩) 22 (xp ⟨1082131523751,11888133931008⟩) 1 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 3 (yp ⟨345891524051067,3799912185593856⟩) 24 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (345891524051067+3799912185593856*u)
  exact fun hx => y (p (x hx))

theorem bridge41 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p41 u) := by
  have x := shift_meet (xp ⟨437768960127243,4809263859892224⟩) 23 (xp ⟨1082131523751,11888133931008⟩) 8 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨437768960127243,4809263859892224⟩) 25 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (437768960127243+4809263859892224*u)
  exact fun hx => y (p (x hx))

theorem bridge42 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p42 u) := by
  have x := shift_meet (xp ⟨437768960127133,4809263859892224⟩) 16 (xp ⟨1082131523751,11888133931008⟩) 1 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 3 (yp ⟨437768960127133,4809263859892224⟩) 18 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (437768960127133+4809263859892224*u)
  exact fun hx => y (p (x hx))

theorem bridge43 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p43 u) := by
  have x := shift_meet (xp ⟨778255929115099,8549802417586176⟩) 27 (xp ⟨1082131523751,11888133931008⟩) 8 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 10 (yp ⟨778255929115099,8549802417586176⟩) 29 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (778255929115099+8549802417586176*u)
  exact fun hx => y (p (x hx))

theorem bridge44 (u : Nat) (p : Transfer (F167 u)) : Transfer (target .p44 u) := by
  have x := shift_meet (xp ⟨922377397469575,10133099161583616⟩) 26 (xp ⟨1082131523751,11888133931008⟩) 2 (by decide +kernel) u
  have y := shift_meet (yp ⟨1082131523751,11888133931008⟩) 7 (yp ⟨922377397469575,10133099161583616⟩) 31 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  unfold F167 at p
  change Transfer (922377397469575+10133099161583616*u)
  exact fun hx => y (p (x hx))

theorem external (ext : Rest Removed) (k : Port × Nat) : Transfer (src k) := by
  rcases k with ⟨p,u⟩
  cases p with
  | p0 => exact external1021 ext u
  | p1 => exact external1021 ext u
  | p2 => exact external1021 ext u
  | p3 => exact external1021 ext u
  | p4 => exact external1021 ext u
  | p5 => exact external1021 ext u
  | p6 => exact external1021 ext u
  | p7 => exact external1021 ext u
  | p8 => exact external1021 ext u
  | p9 => exact external1021 ext u
  | p10 => exact external1021 ext u
  | p11 => exact external1021 ext u
  | p12 => exact external1021 ext u
  | p13 => exact external1021 ext u
  | p14 => exact external1021 ext u
  | p15 => exact external1021 ext u
  | p16 => exact external1021 ext u
  | p17 => exact external1021 ext u
  | p18 => exact external1021 ext u
  | p19 => exact external1021 ext u
  | p20 => exact external1021 ext u
  | p21 => exact external1021 ext u
  | p22 => exact external1021 ext u
  | p23 => exact external1021 ext u
  | p24 => exact external1021 ext u
  | p25 => exact external1021 ext u
  | p26 => exact external1021 ext u
  | p27 => exact external1021 ext u
  | p28 => exact external1021 ext u
  | p29 => exact external1021 ext u
  | p30 => exact external1021 ext u
  | p31 => exact external167 ext u
  | p32 => exact external167 ext u
  | p33 => exact external167 ext u
  | p34 => exact external167 ext u
  | p35 => exact external1021 ext u
  | p36 => exact external167 ext u
  | p37 => exact external167 ext u
  | p38 => exact external167 ext u
  | p39 => exact external167 ext u
  | p40 => exact external167 ext u
  | p41 => exact external167 ext u
  | p42 => exact external167 ext u
  | p43 => exact external167 ext u
  | p44 => exact external167 ext u

theorem bridge (k : Port × Nat) (p : Transfer (src k)) : Transfer (dst k) := by
  rcases k with ⟨r,u⟩
  cases r with
  | p0 => exact bridge0 u p
  | p1 => exact bridge1 u p
  | p2 => exact bridge2 u p
  | p3 => exact bridge3 u p
  | p4 => exact bridge4 u p
  | p5 => exact bridge5 u p
  | p6 => exact bridge6 u p
  | p7 => exact bridge7 u p
  | p8 => exact bridge8 u p
  | p9 => exact bridge9 u p
  | p10 => exact bridge10 u p
  | p11 => exact bridge11 u p
  | p12 => exact bridge12 u p
  | p13 => exact bridge13 u p
  | p14 => exact bridge14 u p
  | p15 => exact bridge15 u p
  | p16 => exact bridge16 u p
  | p17 => exact bridge17 u p
  | p18 => exact bridge18 u p
  | p19 => exact bridge19 u p
  | p20 => exact bridge20 u p
  | p21 => exact bridge21 u p
  | p22 => exact bridge22 u p
  | p23 => exact bridge23 u p
  | p24 => exact bridge24 u p
  | p25 => exact bridge25 u p
  | p26 => exact bridge26 u p
  | p27 => exact bridge27 u p
  | p28 => exact bridge28 u p
  | p29 => exact bridge29 u p
  | p30 => exact bridge30 u p
  | p31 => exact bridge31 u p
  | p32 => exact bridge32 u p
  | p33 => exact bridge33 u p
  | p34 => exact bridge34 u p
  | p35 => exact bridge35 u p
  | p36 => exact bridge36 u p
  | p37 => exact bridge37 u p
  | p38 => exact bridge38 u p
  | p39 => exact bridge39 u p
  | p40 => exact bridge40 u p
  | p41 => exact bridge41 u p
  | p42 => exact bridge42 u p
  | p43 => exact bridge43 u p
  | p44 => exact bridge44 u p

theorem remaining_iff : Rest HostMulti.Removed ↔ Rest Removed := by
  exact indexed_union HostMulti.Removed src dst external bridge

#print axioms remaining_iff
end Ports45
