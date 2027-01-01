import A1563ReturnChain

/-! Oriented first-hit induction. Local to row 1563. No hypothesis that X converges
at every index, or that a transfer can be used in the opposite direction. -/
namespace A1563Clock
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

/-- Only defined as a graph on inputs reaching 1. -/
def First (x t : Nat) : Prop := orbit x t = 1 ∧ ∀ j, j < t → orbit x j ≠ 1

theorem first_exists {x : Nat} (hx : Converges x) : ∃ t, First x t := by
  obtain ⟨k,hk⟩ := hx
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j, j < k ∧ orbit x j = 1
    · obtain ⟨j,hj,h⟩ := earlier
      exact ih j hj h
    · exact ⟨k,hk,fun j hj he => earlier ⟨j,hj,he⟩⟩

private theorem after_one (n : Nat) : orbit 1 n ≤ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [orbit_succ]
    unfold shortcut
    split <;> omega

private theorem no_first_before {x k : Nat} (big : 2 < orbit x k)
    (j : Nat) (hj : j ≤ k) : orbit x j ≠ 1 := by
  intro eq
  have e : orbit x k = orbit 1 (k-j) := by
    calc
      _ = orbit x (j+(k-j)) := congrArg (orbit x) (by omega)
      _ = _ := by rw [orbit_add,eq]
  rw [e] at big
  exact Nat.not_lt_of_ge (after_one _) big

theorem clock_split {x k t : Nat} (ht : First x t) (big : 2 < orbit x k) :
    ∃ r, First (orbit x k) r ∧ t = k+r := by
  have lt : k < t := by
    apply Nat.lt_of_not_ge
    intro h
    exact no_first_before big t h ht.1
  refine ⟨t-k,⟨?_,?_⟩,by omega⟩
  · rw [← orbit_add,show k+(t-k)=t by omega]
    exact ht.1
  · intro j hj
    rw [← orbit_add]
    exact ht.2 _ (by omega)

theorem clock_join {x k r : Nat} (ht : First (orbit x k) r)
    (big : 2 < orbit x k) : First x (k+r) := by
  refine ⟨by rw [orbit_add]; exact ht.1, ?_⟩
  intro j hj
  by_cases small : j ≤ k
  · exact no_first_before big j small
  · have eq : orbit x j = orbit (orbit x k) (j-k) := by
      rw [← orbit_add,show k+(j-k)=j by omega]
    rw [eq]
    exact ht.2 _ (by omega)

/-- Exact debit on the antecedent, even when the new source is numerically larger. -/
theorem first_meeting {x u k l t : Nat} (ht : First x t)
    (same : orbit x k = orbit u l) (big : 2 < orbit x k) :
    ∃ s, First u s ∧ t+l = s+k := by
  obtain ⟨r,hr,e⟩ := clock_split ht big
  rw [same] at hr big
  exact ⟨l+r,clock_join hr big,by omega⟩

/-- Reserve with the entire row removed. A change of source cannot borrow from it. -/
def Reserve : Prop :=
  Outside (fun i => (JointHit i ∨ Phase797 i) ∨ i%2048=1563)

theorem safe_sources (E : Reserve) : A1563Bridge.Sources := by
  apply CollatzResidualBase0Rank0A111431.sourcesFor E
  intro i hi
  rintro (old | row)
  · exact A797Prelude.safe_disjoint i hi old
  · unfold A1563Bridge.Safe at hi
    omega

/-- A pointwise terminal for the 205 source and for the earlier Q exit. -/
def Free (i : Nat) : Prop :=
  (i%16=3 ∧ i%3=1) ∨ (i%8192=5763 ∧ i%27=24)

theorem free_transfer (E : Reserve) (i : Nat) (f : Free i) : Transfer i := by
  unfold Free at f
  by_cases ng : Fusion701Pruned.NeighborGuard i
  · rcases ng with ⟨c,k,d,eq,h,p⟩ | ⟨c,k,d,eq,h,p⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable c k d h p).mp
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have el : Eligible0 i := by
    refine ⟨?_,?_,ng⟩
    · rintro ⟨s,e⟩; omega
    · rintro ⟨s,e⟩; omega
  have no58 : ¬ Base0Corte58Q12.Removed58 i := by
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  have ha := A7971387.priorNo54 i (by omega) el (by omega) direct
    (by omega) (by omega) (by omega) no58
  apply E i ha fav (by omega) (by omega) (by omega)
  · intro h
    have := A1563R38.support h
    omega
  · rintro ((hit | h797) | h1563)
    · rcases hit with h | rows
      · have := CollatzResidualBase0Rank0A111431.support h
        omega
      · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
          A11OrderedRestoration.Row1387 at rows
        omega
    · unfold Phase797 at h797
      omega
    · omega

/-- Independently justified transport. No constructor accepts an arbitrary transfer.
Stairs discharge a fixed finite number of steps using only Safe sources. -/
inductive Paid : Nat → Nat → Prop where
  | meet {x y : Nat} (k l : Nat) (h : orbit x k = orbit y l) : Paid x y
  | outside (i : Nat) (h : Free i) : Paid (X i) (Y i)
  | up (n d m : Nat) (hn : 16 ≤ n) (hd : 0 < d) :
      Paid (3^n*d-1) (3^(n+m)*d-1)
  | down (d : Nat) (hd : 0 < d) : Paid (3^34*d-1) (3^26*d-1)
  | trans {x y z : Nat} (p : Paid x y) (q : Paid y z) : Paid x z

theorem paid_sound {x y : Nat} (E : Reserve) (p : Paid x y) :
    Converges x → Converges y := by
  induction p with
  | @meet x y k l h =>
    intro hx
    have hc := (converges_shift x k).mpr hx
    rw [h] at hc
    exact (converges_shift y l).mp hc
  | outside i h => exact free_transfer E i h
  | up n d m hn hd => exact A1563R38.iterate (safe_sources E) n d m hn hd
  | down d hd => exact A1563Bridge.step8 (safe_sources E) hd
  | trans _ _ left right => exact fun hx => right (left hx)

/-- x is always the actual antecedent. The right edge is consumed in reverse
order of recursion, but only in the proved direction v → y. -/
def Move (x y u v : Nat) : Prop :=
  (∃ k l, l < k ∧ orbit x k = orbit u l ∧ 2 < orbit x k) ∧ Paid v y

theorem common_rank {x y u v t : Nat} (e : Move x y u v) (ht : First x t) :
    ∃ s, First u s ∧ s < t := by
  obtain ⟨⟨k,l,lt,h,big⟩,_⟩ := e
  obtain ⟨s,hs,diff⟩ := first_meeting ht h big
  exact ⟨s,hs,by omega⟩

/-- This selector, rather than termination of just one itinerary, is the coverage
obligation. It does not take a convergence premise or its own conclusion. -/
def Covers (D : Nat → Nat → Prop) : Prop :=
  ∀ x y, D x y → Paid x y ∨ ∃ u v, D u v ∧ Move x y u v

theorem discharge {D : Nat → Nat → Prop} (E : Reserve) (cover : Covers D)
    {x y : Nat} (inD : D x y) (hx : Converges x) : Converges y := by
  obtain ⟨t,ht⟩ := first_exists hx
  clear hx
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    rcases cover x y inD with p | ⟨u,v,next,e⟩
    · exact paid_sound E p ⟨t,ht.1⟩
    · obtain ⟨s,hs,lt⟩ := common_rank e ht
      exact paid_sound E e.2 (ih s lt next hs)

def a97 (v : Nat) := 1792302606828527803479579 + 2^97*v

theorem a97X (v : Nat) :
    Path (X (a97 v)) 97 (17758786090430908547849+1570042899082081611640534563*v) 56 918725931784920975704030042509
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOOEOEEEEOOOOOOOOOOOOOEEEOEOEOOOOEOOEEEEEO" := by
  have p : Path 5376907820485583410438739 97 17758786090430908547849 56 918725931784920975704030042509
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOOEOEEEEOOOOOOOOOOOOOEEEOEOEOOOOEOOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a97 v)=5376907820485583410438739+475368975085586025561263702016*v by
    unfold X a97; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=3) p (by decide) (by decide) v

theorem a97Y (v : Nat) :
    Path (Y (a97 v)) 97 (17758786090430908547849+1570042899082081611640534563*v) 54 918609632310914895584649262171
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOOEEEOOOOOOOOOOOOOOOOEOEEOEEEEOOEEOOEOOEE" := by
  have p : Path 48392170384370250693948653 97 17758786090430908547849 54 918609632310914895584649262171
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOOEEEOOOOOOOOOOOOOOOOEOEEOEEEEOOEEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a97 v)=48392170384370250693948653+4278320775770274230051373318144*v by
    unfold Y a97; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) v

def a81 (v : Nat) := 2399913424688983310644763 + 2^81*v

theorem a81X (v : Nat) :
    Path (X (a81 v)) 81 (977464816305645235088+984770902183611232881*v) 43 3543899895178439160799519
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOEOEEEEOEEOOOOEEOOEEOOOEE" := by
  have p : Path 7199740274066949931934291 81 977464816305645235088 43 3543899895178439160799519
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOEOEEEEOEEOOOOEEOOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a81 v)=7199740274066949931934291+7253554917687775048237056*v by
    unfold X a81; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=3) p (by decide) (by decide) v

theorem a81Y (v : Nat) :
    Path (Y (a81 v)) 77 (5213145686963441253797+5252111478312593242032*v) 40 324953194168199274325363
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOEEEOOOOEOOEOOOEEOOEE" := by
  have p : Path 64797662466602549387408621 77 5213145686963441253797 40 324953194168199274325363
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOEEEOOOOEOOEOOOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a81 v)=64797662466602549387408621+65281994259189975434133504*v by
    unfold Y a81; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=432) p (by decide) (by decide) v

def b81 (v : Nat) := 193079469887534861251 + 16*3^40*v

theorem b81X (v : Nat) :
    Path (X (b81 v)) 4 (977464816305645235088+984770902183611232881*v) 3 23
      "OOEO" := by
  have p : Path 579238409662604583755 4 977464816305645235088 3 23
      "OOEO" := by
    unfold Path
    decide +kernel
  rw [show X (b81 v)=579238409662604583755+583567942034732582448*v by
    unfold X b81; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=36472996377170786403) p (by decide) (by decide) v

theorem b81Y (v : Nat) :
    Path (Y (b81 v)) 0 (5213145686963441253797+5252111478312593242032*v) 0 0
      "" := by
  have p : Path 5213145686963441253797 0 5213145686963441253797 0 0
      "" := by
    unfold Path
    decide +kernel
  rw [show Y (b81 v)=5213145686963441253797+5252111478312593242032*v by
    unfold Y b81; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=5252111478312593242032) p (by decide) (by decide) v

def a78 (v : Nat) := 130029604858412688258587 + 2^79*v

theorem a78X (v : Nat) :
    Path (X (a78 v)) 78 (102954198571618856380316+478598658461235059180166*v) 48 118693889174907573317988461
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOOEOEEEEOOOOOOOOOOOOOO" := by
  have p : Path 390088814575238064775763 78 102954198571618856380316 48 118693889174907573317988461
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOOEOEEEEOOOOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (a78 v)=390088814575238064775763+1813388729421943762059264*v by
    unfold X a78; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=6) p (by decide) (by decide) v

theorem a78Y (v : Nat) :
    Path (Y (a78 v)) 78 (308862595714856569140950+1435795975383705177540498*v) 47 356632952805812119534742897
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOOEEEOOOOOOOOOOOOOOOOO" := by
  have p : Path 3510799331177142582981869 78 308862595714856569140950 47 356632952805812119534742897
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOOEEEOOOOOOOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (a78 v)=3510799331177142582981869+16320498564797493858533376*v by
    unfold Y a78; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=54) p (by decide) (by decide) v

def a89 (v : Nat) := 1358689062181189147 + 7083549724304467820544*v

theorem a89X (v : Nat) :
    Path (X (a89 v)) 36 (5584063503973271024+29112614942648014209024*v) 23 3886706768303
      "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEO" := by
  have p : Path 4076067186543567443 36 5584063503973271024 23 3886706768303
      "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a89 v)=4076067186543567443+21250649172913403461632*v by
    unfold X a89; omega]
  exact liftAffine (z:=309237645312) p (by decide) (by decide) v

theorem a89Y (v : Nat) :
    Path (Y (a89 v)) 36 (620451500441474558+3234734993627557134336*v) 19 414260789825
      "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEE" := by
  have p : Path 36684604678892106989 36 620451500441474558 19 414260789825
      "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a89 v)=36684604678892106989+191255842556220631154688*v by
    unfold Y a89; omega]
  exact liftAffine (z:=2783138807808) p (by decide) (by decide) v


def terminal (v : Nat) := 17758786090430908547849+3^57*v

/-- All natural v. No exterior, admission or convergence premise. -/
theorem meeting97 (v : Nat) :
    orbit (X (a97 v)) 97 = terminal v ∧
    orbit (Y (a97 v)) 97 = terminal v ∧
    0 < terminal v ∧ terminal v < a97 v ∧
    2^97 * terminal v = 3^56 * X (a97 v) + 918725931784920975704030042509 ∧
    2^97 * terminal v = 3^54 * Y (a97 v) + 918609632310914895584649262171 := by
  refine ⟨(a97X v).1, (a97Y v).1, ?_⟩
  unfold terminal X Y a97
  simp only [Nat.reducePow]
  omega

theorem transfer97 (v : Nat) : Transfer (a97 v) := by
  obtain ⟨x,y,_⟩ := meeting97 v
  intro hx
  have h := (converges_shift _ 97).mpr hx
  rw [x,← y] at h
  exact (converges_shift _ 97).mp h

theorem shift81 (v : Nat) :
    Move (X (a81 v)) (Y (a81 v)) (X (b81 v)) (Y (b81 v)) ∧
    Free (b81 v) ∧ b81 v < a81 v := by
  refine ⟨⟨⟨81,4,by decide,(a81X v).1.trans (b81X v).1.symm,?_⟩,
    .meet 0 77 ((b81Y v).1.trans (a81Y v).1.symm)⟩,Or.inl ?_,?_⟩
  · rw [(a81X v).1]; omega
  · unfold b81; simp only [Nat.reducePow]; omega
  · unfold a81 b81; simp only [Nat.reducePow]; omega

theorem debit77 (v t : Nat) (ht : First (X (a81 v)) t) :
    ∃ r, First (X (b81 v)) r ∧ t=r+77 := by
  obtain ⟨r,h,e⟩ := first_meeting ht
    ((a81X v).1.trans (b81X v).1.symm) (by rw [(a81X v).1]; omega)
  exact ⟨r,h,by omega⟩

def g (v : Nat) := 2391685038486877+11118121133111046*v

theorem stair78 (v : Nat) : Paid (X (a78 v)) (Y (a78 v)) := by
  have ax : orbit (X (a78 v)) 78 = 3^16*g v-1 := by
    rw [(a78X v).1]; unfold g; simp only [Nat.reducePow]; omega
  have ay : orbit (Y (a78 v)) 78 = 3^17*g v-1 := by
    rw [(a78Y v).1]; unfold g; simp only [Nat.reducePow]; omega
  have p := Paid.up 16 (g v) 1 (by decide) (by unfold g; omega)
  exact .trans (.meet 78 0 ax) (.trans p (.meet 0 78 ay.symm))

theorem move66 (n : Nat) :
    Move (X (A1563ReturnChain.a n)) (Y (A1563ReturnChain.a n))
      (X (A1563ReturnChain.z n)) (Y (A1563ReturnChain.z n)) := by
  obtain ⟨bx,byy⟩ := A1563ReturnChain.books n
  exact ⟨⟨66,0,by decide,bx.1,by
    rw [bx.1]; unfold X A1563ReturnChain.z; omega⟩, .meet 0 66 byy.1.symm⟩

/-- Decidable arithmetic generators plus finite pullbacks by the actual
66-step pair. Neither Converges nor Transfer occurs in this definition. -/
inductive Hit : Nat → Prop where
  | direct (v : Nat) : Hit (a97 v)
  | change (v : Nat) : Hit (a81 v)
  | ascend (v : Nat) : Hit (a78 v)
  | exit (n : Nat) (h : Free (A1563ReturnChain.z n)) : Hit (A1563ReturnChain.a n)
  | via (n : Nat) (h : Hit (A1563ReturnChain.z n)) : Hit (A1563ReturnChain.a n)

theorem support {i : Nat} (h : Hit i) : i%2048=1563 := by
  cases h <;> simp only [a97,a81,a78,A1563ReturnChain.a,Nat.reducePow] <;> omega

/-- No need to count the initial Q family twice. -/
theorem includesQ {i : Nat} (h : A1563InitialQ.HitQ i) : Hit i := by
  obtain ⟨l,rfl⟩ := h
  rw [← A1563ReturnChain.a_on_Q]
  apply Hit.exit
  right
  have eq : A1563ReturnChain.z (4096*l)=A1563InitialQ.Z l := by
    unfold A1563ReturnChain.z A1563InitialQ.Z; simp only [Nat.reducePow]; omega
  rw [eq]
  have p := A1563InitialQ.z_phase l
  exact ⟨p.1,p.2.2⟩

def Nodes (x y : Nat) : Prop :=
  ∃ i, (Hit i ∨ Free i) ∧ x=X i ∧ y=Y i

theorem covered : Covers Nodes := by
  rintro _ _ ⟨i,hi,rfl,rfl⟩
  rcases hi with h | f
  · cases h with
    | direct v =>
      exact Or.inl (.meet 97 97 ((a97X v).1.trans (a97Y v).1.symm))
    | change v =>
      have e := shift81 v
      exact Or.inr ⟨_,_,⟨_,Or.inr e.2.1,rfl,rfl⟩,e.1⟩
    | ascend v => exact Or.inl (stair78 v)
    | exit n h =>
      exact Or.inr ⟨_,_,⟨_,Or.inr h,rfl,rfl⟩,move66 n⟩
    | via n h =>
      exact Or.inr ⟨_,_,⟨_,Or.inl h,rfl,rfl⟩,move66 n⟩
  · exact Or.inl (.outside i f)

theorem paid_family (E : Reserve) {i : Nat} (h : Hit i) : Transfer i :=
  discharge E covered (show Nodes (X i) (Y i) from ⟨i,Or.inl h,rfl,rfl⟩)

/-- The only external transfers are outside the entire row 1563. -/
def Reduced : Prop := Outside (fun i => (JointHit i ∨ Phase797 i) ∨ Hit i)

theorem reserve_of_reduced (R : Reduced) : Reserve :=
  A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim Or.inl (fun he => Or.inr (support he))) R

theorem restore (R : Reduced) : CollatzResidualBase0Rank0A11797.Remaining0 := by
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases hit : Hit i
  · exact paid_family (reserve_of_reduced R) hit
  · exact R _ prior nf n443 n205 n343 n38 (fun h => h.elim notOld hit)

theorem remaining_iff :
    CollatzResidualBase0Rank0A11797.Remaining0 ↔ Reduced :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h),restore⟩

theorem convergence_iff_reduced :
    (∀ n : Nat, 0<n → Converges n) ↔ Reduced :=
  CollatzResidualBase0Rank0A11797.convergence_iff_remaining.trans remaining_iff

/-- A nonempty fusion of a 66-step source change and a 78-step staircase.
The second parameter identity is solved in the integers, with no division in Lean. -/
def pre (v : Nat) := 192788930253026893901420+2^78*v
def post (v : Nat) := 10638125077149830+3^34*v

theorem splice (v : Nat) : A1563ReturnChain.z (pre v) = a78 (post v) := by
  unfold A1563ReturnChain.z pre a78 post
  simp only [Nat.reducePow]
  omega

theorem fused_hit (v : Nat) : Hit (A1563ReturnChain.a (pre v)) := by
  apply Hit.via
  rw [splice]
  exact Hit.ascend _

open Base0Direct27 (Book)
open A1563History (compose fromPath)

/-- Both full costs include the prefix. -/
theorem fused_books (v : Nat) :
    Book (X (A1563ReturnChain.a (pre v))) 144 (3^16*g (post v)-1)
      82 (3^48*15511645512457218965+2^66*118693889174907573317988461) ∧
    Book (Y (A1563ReturnChain.a (pre v))) 144 (3^17*g (post v)-1)
      81 (3^47*287145407838392050475+2^66*356632952805812119534742897) := by
  obtain ⟨xl,yr⟩ := A1563ReturnChain.books (pre v)
  rw [splice] at xl yr
  have xx := compose (fromPath xl) (fromPath (a78X (post v)))
  have yy := compose (fromPath yr) (fromPath (a78Y (post v)))
  have ex (i : Nat) : 102954198571618856380316+478598658461235059180166*i =
      3^16*g i-1 := by unfold g; simp only [Nat.reducePow]; omega
  have ey (i : Nat) : 308862595714856569140950+1435795975383705177540498*i =
      3^17*g i-1 := by unfold g; simp only [Nat.reducePow]; omega
  rw [ex] at xx
  rw [ey] at yy
  exact ⟨xx,yy⟩

theorem fused_clock (v t : Nat) (ht : First (X (A1563ReturnChain.a (pre v))) t) :
    ∃ r, First (X (a78 (post v))) r ∧ t=r+66 := by
  have eq := (A1563ReturnChain.books (pre v)).1.1
  rw [splice] at eq
  have big : 2 < orbit (X (A1563ReturnChain.a (pre v))) 66 := by
    rw [eq]; unfold X a78; omega
  obtain ⟨r,h,e⟩ := clock_split ht big
  rw [eq] at h
  exact ⟨r,h,by omega⟩

theorem fused_transfer (E : Reserve) (v : Nat) :
    Transfer (A1563ReturnChain.a (pre v)) := paid_family E (fused_hit v)


theorem r3X13 (v : Nat) :
    Path (X (a89 v)) 13 (3264535743519573488+17019715481382426771456*v) 8 20173 "OOEEOOOOEEOEO" := by
  have p : Path 4076067186543567443 13 3264535743519573488 8 20173 "OOEEOOOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (a89 v)=4076067186543567443+21250649172913403461632*v by unfold X a89; omega]
  exact liftAffine (z:=2594073385365405696) p (by decide) (by decide) v

theorem r3Y13 (v : Nat) :
    Path (Y (a89 v)) 13 (362726193724397054+1891079497931380752384*v) 4 259 "OEEOEOOEEEEEE" := by
  have p : Path 36684604678892106989 13 362726193724397054 4 259 "OEEOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (a89 v)=36684604678892106989+191255842556220631154688*v by unfold Y a89; omega]
  exact liftAffine (z:=23346660468288651264) p (by decide) (by decide) v

theorem r3X24 (v : Nat) :
    Path (X (a89 v)) 24 (387344817224246270+2019429131824184426496*v) 13 32558231 "OOEEOOOOEEOEOEEEEOOOOOEE" := by
  have p : Path 4076067186543567443 24 387344817224246270 13 32558231 "OOEEOOOOEEOEOEEEEOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (a89 v)=4076067186543567443+21250649172913403461632*v by unfold X a89; omega]
  exact liftAffine (z:=1266637395197952) p (by decide) (by decide) v

theorem r3Y24 (v : Nat) :
    Path (Y (a89 v)) 24 (3486103355018216432+18174862186417659838464*v) 13 323389865 "OEEOEOOEEEEEEEOOOOOOOOEO" := by
  have p : Path 36684604678892106989 24 3486103355018216432 13 323389865 "OEEOEOOEEEEEEEOOOOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (a89 v)=36684604678892106989+191255842556220631154688*v by unfold Y a89; omega]
  exact liftAffine (z:=11399736556781568) p (by decide) (by decide) v

/-- The order of the physical arms changes twice. At 24 the new first coordinate
is not the smaller coordinate chosen by sorting: it is the image of X. -/
theorem order89 (v : Nat) :
    orbit (X (a89 v)) 13 = 9*orbit (Y (a89 v)) 13+2 ∧
    orbit (Y (a89 v)) 24 = 9*orbit (X (a89 v)) 24+2 ∧
    orbit (X (a89 v)) 36 = 9*orbit (Y (a89 v)) 36+2 ∧
    orbit (Y (a89 v)) 13 < orbit (Y (a89 v)) 36 := by
  rw [(r3X13 v).1,(r3Y13 v).1,(r3X24 v).1,(r3Y24 v).1,(a89X v).1,(a89Y v).1]
  omega

/-- This congruence is the exact valuation 20, at both endpoints. -/
theorem old_rank_ties (v : Nat) :
    (139*orbit (Y (a89 v)) 13+3862)%2097152=1048576 ∧
    (139*orbit (Y (a89 v)) 36+3862)%2097152=1048576 := by
  rw [(r3Y13 v).1,(a89Y v).1]
  omega

theorem clock89 (v t : Nat) (ht : First (X (a89 v)) t) :
    ∃ r s u, First (orbit (X (a89 v)) 13) r ∧ First (orbit (X (a89 v)) 24) s ∧
      First (orbit (X (a89 v)) 36) u ∧ r=s+11 ∧ s=u+12 ∧ r=u+23 := by
  obtain ⟨r,hr,er⟩ := clock_split (k:=13) ht (by rw [(r3X13 v).1]; omega)
  obtain ⟨s,hs,es⟩ := clock_split (k:=24) ht (by rw [(r3X24 v).1]; omega)
  obtain ⟨u,hu,eu⟩ := clock_split (k:=36) ht (by rw [(a89X v).1]; omega)
  exact ⟨r,s,u,hr,hs,hu,by omega,by omega,by omega⟩

/-- A common physical prefix moves the same implication through either ordering.
Its endpoint still needs a proof. -/
theorem prefix_move (x y k : Nat) (pos : 0<k) (big : 2<orbit x k) :
    Move x y (orbit x k) (orbit y k) :=
  ⟨⟨k,0,pos,rfl,big⟩, .meet 0 k rfl⟩

theorem exit89 (v : Nat) :
    Move (X (a89 v)) (Y (a89 v))
      (9*orbit (Y (a89 v)) 36+2) (orbit (Y (a89 v)) 36) := by
  rw [← (order89 v).2.2.1]
  exact prefix_move _ _ 36 (by decide) (by rw [(a89X v).1]; omega)

def Live (i : Nat) : Prop :=
  A11OrderedRestoration.Admitted i ∧ ¬JointHit i ∧ ¬Phase797 i

private theorem bank_phase {i s : Nat} (hi : i%8192=5659)
    (b : A11Favorable.Bank i s) : (s+1)%4=1 := by
  cases b <;> unfold A11Favorable.a at hi <;> omega

private theorem noPrefix {i s : Nat} {b : Bool} (hr : i%2048=1563)
    (p : Base0Direct27.Prefix i s b) : False := by
  cases p <;> omega

private theorem liveAt {i : Nat} (hi : i%8192=5659) (ter : i%3≠2) (no9 : i%54≠9)
    (r38 : ¬A1563R38.Hit i) : Live i := by
  have hr : i%2048=1563 := by omega
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,e⟩; omega
    · rintro ⟨u,e⟩; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;> omega
  have direct : ¬Base0Direct27.Direct i := by
    rintro ⟨_,_,_,_,p,_,_,_⟩
    exact noPrefix hr p
  have no58 : ¬Base0Corte58Q12.Removed58 i := by
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  have prior := A7971387.priorNo54 i (by omega) eligible (by omega)
    direct (by omega) (by omega) no9 no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
    rintro ⟨_,_,s,h,u,row,entry,_,phase⟩
    have residue := bank_phase hi row
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry phase; omega
    | succ h =>
      rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
      omega
  have nj : ¬ JointHit i := by
    rintro (h|h)
    · have := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at h
      omega
  exact ⟨⟨prior,notFav,by omega,by omega,by omega,r38⟩,nj,by unfold Phase797; omega⟩

theorem fresh97 (v : Nat) (h3 : v%3≠1) (h27 : v%27≠3) :
    Live (a97 v) ∧ Hit (a97 v) ∧ ¬A1563InitialQ.HitQ (a97 v) := by
  refine ⟨liveAt ?_ ?_ ?_ ?_,.direct v,?_⟩
  · unfold a97
    rw [Nat.add_mod, Nat.mul_mod]
    change (5659+(0*(v%8192))%8192)%8192=5659
    rw [Nat.zero_mul]
  · unfold a97
    rw [Nat.add_mod, Nat.mul_mod]
    change (0+(2*(v%3))%3)%3≠2
    omega
  · unfold a97
    rw [Nat.add_mod, Nat.mul_mod]
    change (3+(20*(v%54))%54)%54≠9
    omega
  · rintro ⟨t,eq,_⟩
    have q := congrArg (fun x => x%(2^67)) eq
    simp only [A1563History.seed,a97,Nat.reducePow] at q
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod 1358689062181189147,
        Nat.mul_mod 3541774862152233910272] at q
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.add_zero] at q
    contradiction
  · rintro ⟨t,eq⟩
    have q := congrArg (fun x => x%(2^67)) eq
    simp only [A1563InitialQ.Q,a97,Nat.reducePow] at q
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod 65807675665483609627,
        Nat.mul_mod 604462909807314587353088] at q
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.add_zero] at q
    contradiction

theorem fresh_fusion :
    Live (A1563ReturnChain.a (pre 1)) ∧ Hit (A1563ReturnChain.a (pre 1)) ∧
    ¬A1563InitialQ.HitQ (A1563ReturnChain.a (pre 1)) := by
  refine ⟨liveAt (by decide) (by decide) (by decide) ?_,fused_hit _,?_⟩
  · rintro ⟨t,eq,_⟩
    unfold A1563History.seed A1563ReturnChain.a pre at eq
    simp only [Nat.reducePow, Nat.mul_one] at eq; omega
  · rintro ⟨t,eq⟩
    unfold A1563InitialQ.Q A1563ReturnChain.a pre at eq
    simp only [Nat.reducePow, Nat.mul_one] at eq; omega

/-- An admissible counterexample to extending just the 97-step equality
to all j in the row. It is not a counterexample to convergence. -/
theorem fails97 :
    Live 3001228426443156978185755 ∧
    orbit (X 3001228426443156978185755) 97 = 267635365186640738765102 ∧
    orbit (Y 3001228426443156978185755) 97 = 29737262798515637640566 ∧
    orbit (X 3001228426443156978185755) 97 ≠ orbit (Y 3001228426443156978185755) 97 := by
  refine ⟨liveAt (by decide) (by decide) (by decide) ?_,?_⟩
  · rintro ⟨t,eq,_⟩
    unfold A1563History.seed at eq; omega
  · decide +kernel

/-- The order uses only the converging antecedent. The argument works even for
a putative infinite sequence of different kinds of Move. -/
theorem finite_moves (x y : Nat → Nat) (hx : Converges (x 0))
    (chain : ∀ n : Nat, Move (x n) (y n) (x (n+1)) (y (n+1))) : False := by
  obtain ⟨t,ht⟩ := first_exists hx
  have bound : ∀ n : Nat, ∃ s, First (x n) s ∧ s+n ≤ t := by
    intro n
    induction n with
    | zero => exact ⟨t,ht,by omega⟩
    | succ n ih =>
      obtain ⟨s,hs,le⟩ := ih
      obtain ⟨r,hr,lt⟩ := common_rank (chain n) hs
      exact ⟨r,hr,by omega⟩
  obtain ⟨s,_,bad⟩ := bound (t+1)
  omega

/-- This witness is outside the new reduction, independently of whether it
converges. It is an instance of the 8,9 regression. -/
theorem pending89 : Live (a89 0) ∧ ¬Hit (a89 0) := by
  refine ⟨liveAt (by decide) (by decide) (by decide) ?_,?_⟩
  · rintro ⟨t,eq,div⟩
    have eq0 : t = 0 := by unfold a89 A1563History.seed at eq; omega
    subst t
    exact (by decide : ¬ 2^38 ∣ A1563History.w 0 + 1) div
  · have lower (i : Nat) (h : Hit i) : 65807675665483609627 ≤ i := by
      cases h <;> simp only [a97,a81,a78,A1563ReturnChain.a,Nat.reducePow] <;> omega
    exact fun h => (by decide : ¬ 65807675665483609627 ≤ a89 0) (lower _ h)

end A1563Clock
