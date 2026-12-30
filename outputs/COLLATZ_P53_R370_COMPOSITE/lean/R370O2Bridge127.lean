import NexoR370CommonRouter
import R370OrbitAdapter
import NexoPhase1021Live

/-! O2 at c = 127, and the progression c = 127 + 2^30 (61 + 128 n).
The only open leaf on the progression is Transfer (d n) at the original price. -/
namespace R370O2Bridge127
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Phase85Unweighted (Prog)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open CentralBridge (LiveNow)
open P53Balance (NewDown newRank weights522)

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def w (n : Nat) := 61 + 128*n
def c (n : Nat) := 127 + 2^30*w n
def a (n : Nat) := 2*c n + 1
def x (n : Nat) := 8 + 4*3^15*w n
def d (n : Nat) := 1 + 8*3^13*w n
def terminal (n : Nat) := 1661670695 + 3^20*n
def source : Prog := ⟨778029625, 1632586752⟩

theorem forms (n : Nat) :
    a n = 130996502783 + 274877906944*n ∧
    x n = 3501133316 + 7346640384*n ∧
    d n = source.at n ∧ 9*d n + 7 = 2*x n ∧
    c n % 128 = 127 ∧ a n % 4 = 3 := by
  simp only [a,c,x,d,w,source,Prog.at,Nat.reducePow]
  omega

theorem originX (n : Nat) :
    Path (a n) 29 (x n) 15 635996011 "OOOOOOOOEEEEEOEEOEEOEEOOEOEEO" := by
  have book : Path 130996502783 29 3501133316 15 635996011 "OOOOOOOOEEEEEOEEOEEOEEOOEOEEO" := by
    unfold Path
    decide +kernel
  have start : a n = 130996502783 + 274877906944*n := by
    simp only [a,c,w,Nat.reducePow]
    omega
  rw [start,(forms n).2.1]
  exact liftAffine (z := 512) book (by decide) (by decide) n

theorem originY (n : Nat) :
    Path (3*a n-2) 38 (terminal n) 19 184788841031 "OOEOOEOOOEOEOEOOOEEEEEOEOEOOOEEEEOEEEO" := by
  have book : Path 392989508347 38 1661670695 19 184788841031 "OOEOOEOOOEOEOEOOOEEEEEOEOEOOOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  have start : 3*a n-2 = 392989508347 + 824633720832*n := by
    simp only [a,c,w,Nat.reducePow]
    omega
  rw [start,show terminal n = 1661670695 + 3486784401*n by rfl]
  exact liftAffine (z := 3) book (by decide) (by decide) n

theorem leafX (n : Nat) :
    Path (X (d n)) 1 (x n) 1 1 "O" := by
  have book : Path 2334088877 1 3501133316 1 1 "O" := by
    unfold Path
    decide +kernel
  have start : X (d n) = 2334088877 + 4897760256*n := by
    simp only [X,d,w,Nat.reducePow]
    omega
  rw [start,(forms n).2.1]
  exact liftAffine (z := 2448880128) book (by decide) (by decide) n

theorem leafY (n : Nat) :
    Path (Y (d n)) 10 (terminal n) 4 185 "OOOEEEEOEE" := by
  have book : Path 21006799895 10 1661670695 4 185 "OOOEEEEOEE" := by
    unfold Path
    decide +kernel
  have start : Y (d n) = 21006799895 + 44079842304*n := by
    simp only [Y,d,w,Nat.reducePow]
    omega
  rw [start,show terminal n = 1661670695 + 3486784401*n by rfl]
  exact liftAffine (z := 43046721) book (by decide) (by decide) n

theorem cutY (n : Nat) :
    Path (9*x n-10) 9 (terminal n) 3 322 "EOEEOEEEO" := by
  have book : Path 31510199834 9 1661670695 3 322 "EOEEOEEEO" := by
    unfold Path
    decide +kernel
  have start : 9*x n-10 = 31510199834 + 66119763456*n := by
    simp only [x,w,Nat.reducePow]
    omega
  rw [start,show terminal n = 1661670695 + 3486784401*n by rfl]
  exact liftAffine (z := 129140163) book (by decide) (by decide) n

theorem pointLeft :
    Path 255 31 2 15 635996011 "OOOOOOOOEEEEEOEEOEEOEEOOEOEEOEE" := by
  unfold Path
  decide +kernel

theorem pointRight :
    Path 763 96 2 55 25351577028569978555784803831 "OOEOOEOOOEOEOEOOOEEEEEOEOEOOOEEOOOOEOEOOEOOOEOOOOEOEEOOOEOOEOOOOOOEEOOOOEEEOEOEOEEEOEEOOOEEEEOEE" := by
  unfold Path
  decide +kernel

theorem pointCutLeft :
    Path 8 2 2 0 0 "EE" := by
  unfold Path
  decide +kernel

theorem pointCutRight :
    Path 62 67 2 39 43889485692176297302 "EOOOOOEOEOOEOOOEOOOOEOEEOOOEOOEOOOOOOEEOOOOEEEOEOEOEEEOEEOOOEEEEOEE" := by
  unfold Path
  decide +kernel

theorem meets (n : Nat) :
    orbit (a n) 29 = orbit (X (d n)) 1 ∧
    orbit (3*a n-2) 38 = orbit (Y (d n)) 10 ∧
    orbit (9*x n-10) 9 = orbit (Y (d n)) 10 :=
  ⟨(originX n).1.trans (leafX n).1.symm,
   (originY n).1.trans (leafY n).1.symm,
   (cutY n).1.trans (leafY n).1.symm⟩

theorem point : orbit 255 31 = 2 ∧ orbit 763 96 = 2 ∧
    orbit 8 2 = 2 ∧ orbit 62 67 = 2 :=
  ⟨pointLeft.1, pointRight.1, pointCutLeft.1, pointCutRight.1⟩

theorem pointPaid : NexoR370CommonRouter.Paid ⟨.o2, 2*127+1⟩ := by
  change Pruned370.Conv 255 → Pruned370.Conv 763
  rw [R370OrbitAdapter.conv_eq, R370OrbitAdapter.conv_eq]
  exact (P53Three.meeting pointLeft pointRight).mp

/-- Both cuts use the same implication from X(d) to Y(d). -/
theorem cut (n : Nat) (leaf : Transfer (d n)) :
    Converges (x n) → Converges (9*x n-10) := by
  intro hx
  have hx' := (converges_shift (X (d n)) 1).mp (by rwa [(leafX n).1])
  exact (P53Three.meeting (leafY n) (cutY n)).mp (leaf hx')

theorem physical (n : Nat) (leaf : Transfer (d n)) :
    Converges (a n) → Converges (3*a n-2) := by
  intro ha
  have hx := (P53Three.meeting (originX n) (leafX n)).mp ha
  exact (P53Three.meeting (leafY n) (originY n)).mp (leaf hx)

/- Historical admission is proved as a proposition, independently of the callback. -/
theorem checks : Q19Exact.checkLeaf source ∧ Q19Exact.separate source ∧
    JointGate92V7Last22Guard.AvoidGate source.a source.d := by
  decide +kernel

theorem phase (n : Nat) :
    d n % 1024 = 569 ∧ d n % 54 = 1 ∧
    (d n % 2048 = 569 ∨ d n % 2048 = 1593) := by
  rw [(forms n).2.2.1]
  dsimp only [source,Prog.at]
  have binary : (778029625+1632586752*n)%1024 = 569 := by
    rw [Nat.add_mod, Nat.mul_mod, show 1632586752%1024 = 0 by decide, Nat.zero_mul]
  have ternary : (778029625+1632586752*n)%54 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show 1632586752%54 = 0 by decide, Nat.zero_mul]
  refine ⟨binary, ternary, ?_⟩
  clear ternary
  generalize 778029625+1632586752*n = i at *
  omega

private theorem exclusions (i : Nat) (ph : i%1024 = 569) :
    ¬Fusion701Pruned.NeighborGuard i ∧ ¬Base0Direct27.Direct i ∧
    ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨j,k,u,eq,_,_⟩ | ⟨j,k,u,eq,h,_⟩)
    · omega
    · rw [Nat.mul_assoc] at h
      omega
  · rintro ⟨s,rev,h,u,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,s,h,u,bank,_,_,_⟩
    cases bank <;> unfold A11Favorable.a at * <;> omega

private theorem early (n : Nat) :
    LiveNow (d n) ∧ ¬Joint1001.Candidate (d n) := by
  have ph := (phase n).1
  rw [(forms n).2.2.1] at ph ⊢
  obtain ⟨ng,dr,fv⟩ := exclusions _ ph
  exact NexoPhase1021Live.alive checks.1 checks.2.1 ng dr fv

private theorem outsideGate (n : Nat) :
    ¬RebaseJointLast22GuardNo1873.Delta (d n) := by
  have ph := (phase n).1
  rintro ((v7|six|nine)|recent)
  · have eq := PortV7TerminalWideUnion.candidatePhase _ v7
    omega
  · obtain ⟨p,v,eq⟩ := six
    cases p <;> simp only [SixGate.origin] at eq <;> omega
  · obtain ⟨p,v,eq⟩ := nine
    cases p <;> simp only [RankGate.origin] at eq <;> omega
  · rcases recent with ((⟨t,_,e⟩|⟨t,e⟩)|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩)|⟨t,_,e⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22] at e
    all_goals omega

private theorem priorPhase {i : Nat} (h : K17FirstTwo.Extra i) : i%2048 = 167 := by
  rcases h with (v|x|p|f)|⟨n,rfl⟩
  · exact V16K17.phase v
  · exact XHK17.phase x
  · exact PortXHK17.phase p
  · exact FiveXHK17.phase f
  · dsimp [PartitionK17.org,InputK17.org,Early146.mt]
    omega

theorem admitted (n : Nat) :
    LiveNow (d n) ∧ ¬Rest28Triple.Candidate (d n) := by
  refine ⟨(early n).1, ?_⟩
  have ph := (phase n).1
  have off167 : d n % 2048 ≠ 167 := by omega
  have off1021 : d n % 2048 ≠ 1021 := by omega
  rintro ((prior|extra)|last)
  · rcases prior with ((((base|j)|j|j)|delta)|e)
    · rcases LTwoK17.splitAll base with old|new
      · exact (early n).2 old
      · exact off167 (LTwoK17.phaseAll new)
    · exact off1021 (LTwoK17.phaseJ j)
    · obtain ⟨v,e⟩ := j
      dsimp only [J22Rest20Phase33FiveLeaf.a,J22Rest20Phase33FiveLeaf.ad] at e
      omega
    · obtain ⟨v,_,e⟩ := j
      dsimp only [J22Rest28Phase33Q64.a,J22Rest28Phase33Q64.ad] at e
      omega
    · exact outsideGate n delta
    · exact off167 (JointK17.phase e)
  · exact off167 (priorPhase extra)
  · obtain ⟨v,_,e⟩ := last
    dsimp only [Rest28Shadow34.a,Rest28Shadow34.ad] at e
    omega

private theorem unitWeight (b s n : Nat) (h : AutoRank.high weights522 b s = 1) :
    AutoRank.wt weights522 (b+s*n) = 1 := by
  have bound := AutoRank.upper weights522 b s n
  rw [h] at bound
  exact Nat.le_antisymm bound (AutoRank.baseBound _ _)

theorem margin (n : Nat) :
    729*newRank (a n) = 4096*newRank (d n) + 184619282366247 + 387397837651968*n := by
  rw [(forms n).1, (forms n).2.2.1]
  dsimp only [newRank,AutoRank.rank,source,Prog.at]
  rw [unitWeight 130996502783 274877906944 n (by decide +kernel),
      unitWeight 778029625 1632586752 n (by decide +kernel)]
  omega

theorem price (n : Nat) : NewDown (a n) (d n) := by
  unfold NewDown
  rw [margin]
  omega

theorem fromLeaf (n : Nat) (leaf : Transfer (d n)) :
    NexoR370CommonRouter.Paid ⟨.o2, a n⟩ := by
  change Pruned370.Conv (a n) → Pruned370.Conv (3*a n-2)
  rw [R370OrbitAdapter.conv_eq, R370OrbitAdapter.conv_eq]
  exact physical n leaf

theorem rule (n : Nat) (get : Rest28Triple.Get (a n)) :
    NexoR370CommonRouter.Paid ⟨.o2, a n⟩ :=
  fromLeaf n (get (d n) (admitted n).1 (admitted n).2 (price n))

end R370O2Bridge127
