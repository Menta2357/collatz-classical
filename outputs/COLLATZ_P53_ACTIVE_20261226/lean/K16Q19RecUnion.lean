import Rec167
import K16Rest28Q19PreRecUnion

namespace K16Q19RecUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

open K16Q64 (A B I J P z)

def Extra (i : Nat) : Prop := ∃ u h a b t, i=A.at u ∧ Rec167.Domain u h a b t

def Candidate (i : Nat) : Prop := K16Rest28Q19PreRecUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨u,h,s,b,t,rfl,dom⟩ := h
  exact K16ExpandedFresh.fresh u

private theorem phase (u : Nat) : A.at u%2048=167 := by dsimp only [A,Prog.at]; omega

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|⟨u,h,s,b,t,rfl,dom⟩)
  · exact K16Rest28Q19PreRecUnion.retained old off167 off1021 prev
  · exact off167 (phase u)

theorem retained_leaves (u : Nat) :
    (¬K17FirstTwo.Candidate (B.at u) → ¬Candidate (B.at u)) ∧
    (¬K17FirstTwo.Candidate (I.at u) → ¬Candidate (I.at u)) ∧
    (¬K17FirstTwo.Candidate (J.at u) → ¬Candidate (J.at u)) ∧
    (¬K17FirstTwo.Candidate (P.at u) → ¬Candidate (P.at u)) := by
  obtain ⟨hb,hi,hj,hp⟩ := K16Rest28Union.k16_leaf_phases u
  exact ⟨fun old => retained old (by omega) (by omega),fun old => retained old (by omega) (by omega),
    fun old => retained old (by omega) (by omega),fun old => retained old (by omega) (by omega)⟩

private theorem localK16 (i : Nat) (h : K16Rest28Union.K16 i)
    (get : ExpandedK16.BelowParent i) : Transfer i := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩
  · exact ExpandedK16.transfer u h a b t dom get
  · exact ThirdK16.transfer u h a b t l dom get
  · exact TerminalK16.transfer u h a b t dom get

theorem restore (rem : RemainingCandidate) : K17FirstTwo.Remaining0 := by
  have pay : ∀ r : Nat, ∀ i, newRank i = r → LiveNow i →
      ¬K17FirstTwo.Candidate i → Transfer i := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih i eq live outside
    have lookup (j : Nat) (lj : LiveNow j) (oj : ¬K17FirstTwo.Candidate j)
        (down : NewDown i j) : Transfer j := by
      have lt : newRank j < r := by
        unfold NewDown at down
        omega
      exact ih (newRank j) lt j rfl lj oj
    by_cases k : K16Rest28Union.K16 i
    · exact localK16 i k (fun j lj oj _ down => lookup j lj oj down)
    by_cases r28 : Rest28Triple.Extra i
    · obtain ⟨w,g,rfl⟩ := r28
      exact Rest28Triple.route w (Rest28Triple.bridge g)
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases rec : Rest28Recursive.Extra i
    · obtain ⟨w,g,rfl⟩ := rec
      exact Rest28Recursive.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases varCut : Rest28Variable.Extra i
    · obtain ⟨w,g,rfl⟩ := varCut
      exact Rest28Variable.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases oddCut : Rest28Odd.Extra i
    · obtain ⟨w,g,rfl⟩ := oddCut
      exact Rest28Odd.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases mixedCut : Rest28Mixed.Extra i
    · obtain ⟨w,g,rfl⟩ := mixedCut
      exact Rest28Mixed.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases mergeCut : Rest28Merge.Extra i
    · obtain ⟨w,g,rfl⟩ := mergeCut
      exact Rest28Merge.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases autoCut : Rest28Auto.Extra i
    · obtain ⟨w,g,rfl⟩ := autoCut
      exact Rest28Auto.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases shadow : ShadowPort.Extra i
    · obtain ⟨u,rfl⟩ := shadow
      exact ShadowPort.transfer u
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases heights : ShadowHeights.Extra i
    · obtain ⟨w,⟨H,K,B,_,hk,dom⟩,rfl⟩ := heights
      exact ShadowHeights.transfer hk dom
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases sister : ShadowSister.Extra i
    · obtain ⟨w,g,rfl⟩ := sister
      exact ShadowSister.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases qOdd : ShadowQOdd.Extra i
    · obtain ⟨w,g,rfl⟩ := qOdd
      exact ShadowQOdd.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases qEven : ShadowQEven.Extra i
    · obtain ⟨w,g,rfl⟩ := qEven
      exact ShadowQEven.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases low : ShadowLow.Extra i
    · obtain ⟨w,g,rfl⟩ := low
      exact ShadowLow.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases val3 : ShadowVal3.Extra i
    · obtain ⟨w,g,rfl⟩ := val3
      exact ShadowVal3.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases changeCut : ShadowChange.Extra i
    · obtain ⟨w,g,rfl⟩ := changeCut
      exact ShadowChange.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases directCut : K16Rest28DirectEntryHUnion.DirectCut i
    · obtain ⟨w,g,rfl⟩ := directCut
      exact ShadowDirect.transfer g.1
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases entryCut : K16Rest28DirectEntryHUnion.EntryCut i
    · obtain ⟨w,g,rfl⟩ := entryCut
      exact EntryHeights.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases productiveCut : K16Rest28ProductiveUnion.Extra i
    · obtain ⟨w,g,rfl⟩ := productiveCut
      exact Productive.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases q19 : K16Rest28Q19PointUnion.Extra i
    · obtain ⟨u,g,rfl⟩ := q19
      exact Q19Point.transfer u g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases qgood : K16Rest28Q19GoodUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := qgood
      exact (Q19Good.combined t g).2.2
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases pivot : K16PivotUnion.Extra i
    · obtain ⟨v,rfl⟩ := pivot
      exact K16Pivot.family v (fun j lj oj _ down => lookup j lj oj down)
    by_cases second : K16Rest28Q19SecondUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := second
      exact Q19Second.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases evenCut : K16Rest28Q19EvenUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := evenCut
      exact Q19Even.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases z1 : K16Rest28Q19Z1Union.Extra i
    · obtain ⟨t,g,rfl⟩ := z1
      exact Q19Z1.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases add : K16Rest28Q19PreRecUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := add
      have get : Rest28Triple.Get (Q19Second.org t) :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      exact g.elim (fun pre => Q19Pre.transfer t pre get) (fun rec => Q19Rec.transfer t rec get)
    by_cases returned : Extra i
    · obtain ⟨u,h,s,b,t,rfl,g⟩ := returned
      exact Rec167.transfer u h s b t g
        (fun j lj oj _ down => lookup j lj oj down)
    apply rem i live
    rintro (((((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ)|pr)|rt) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28Q19PreRecUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28Q19PreRecUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28Q19PreRecUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19PreRecUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28Q19PreRecUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩



def parameter (v : Nat) : Nat := 33455641374+34359738368*v
def index (v : Nat) : Nat := A.at (parameter v)
private def oddPart (v : Nat) := 85797245154941970168779662579+88115808727729692341711142912*v
private def seed (v : Nat) := 72391425599482287329907840301+74347713614021927913318776832*v

private theorem odd_right {x y : Nat} (h : x*y%2=1) : y%2=1 := by
  by_cases hn : y%2=1
  · exact hn
  have e : y%2=0 := by omega
  rw [Nat.mul_mod,e,Nat.mul_zero,Nat.zero_mod] at h
  contradiction

private theorem first_odd {h a b t : Nat} (e : 3^(h+2)*b=1+2^(5+2*a)*t) :
    b%2=1 := by
  apply odd_right (x := 3^(h+2))
  rw [e, show 5+2*a=(4+2*a)+1 by omega, Nat.pow_succ]
  rw [show 1+2^(4+2*a)*2*t = 1+2*(2^(4+2*a)*t) by congr 1; ac_rfl]
  omega

set_option maxHeartbeats 1500000 in
private theorem seed_unique {v h s b t : Nat}
    (e : 243*z.at (parameter v)+86=2^(5+2*h)*b)
    (f : 3^(h+2)*b=1+2^(5+2*s)*t) (odd : (3^s*t)%2=1) :
    3^s*t=seed v := by
  have e' : 243*z.at (parameter v)+86=2^7*oddPart v := by
    dsimp only [z,Prog.at,parameter,oddPart]
    omega
  have bOdd : oddPart v%2=1 := by unfold oddPart; omega
  have eh : 5+2*h=7 :=
    Base0K1L15.uniqueOddPow (5+2*h) 7 b (oddPart v) (first_odd f) bOdd (e.symm.trans e')
  have hh : h=1 := by omega
  subst h
  have eb : b=oddPart v := Nat.eq_of_mul_eq_mul_left (by decide : 0<2^7) (e.symm.trans e')
  subst b
  have f' : 3^(1+2)*oddPart v=1+2^5*seed v := by unfold oddPart seed; omega
  have hpow : 2^(5+2*s)*t=2^5*seed v := Nat.add_left_cancel (f.symm.trans f')
  have tOdd : t%2=1 := odd_right odd
  have seedOdd : seed v%2=1 := by unfold seed; omega
  have es : 5+2*s=5 := Base0K1L15.uniqueOddPow (5+2*s) 5 t (seed v) tOdd seedOdd hpow
  have two_zero : 2*s=0 := Nat.add_left_cancel (es.trans (Nat.add_zero 5).symm)
  have sz : s=0 := (Nat.mul_eq_zero.mp two_zero).resolve_left (by decide)
  subst s
  rw [Nat.pow_zero,Nat.one_mul]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2^5) hpow

private theorem third_mod8 {l c : Nat} (g : ThirdK16.Branch l c) : c%8=1 := by
  obtain ⟨hl,d,rfl,_⟩ := g
  have dv : 8 ∣ 2*4^l*d := by
    have e : 4^l=4^2*4^(l-2) := by rw [←Nat.pow_add]; congr 1; omega
    rw [e]
    exact ⟨4*(4^(l-2)*d),by simp only [← Nat.mul_assoc]⟩
  have zero := Nat.mod_eq_zero_of_dvd dv
  omega

set_option maxHeartbeats 1500000 in
private theorem outside_k16 (v : Nat) : ¬K16Rest28Union.K16 (index v) := by
  have same (u : Nat) (e : index v=A.at u) : u=parameter v := by
    dsimp only [index,A,Prog.at] at e
    omega
  have c8 : seed v%8=5 := by unfold seed; omega
  have c14 : seed v%16384=5421 := by unfold seed; omega
  rintro ((⟨u,h,s,b,t,e,_,f,g,mask⟩|⟨u,h,s,b,t,l,e,_,_,f,g,mask⟩)|⟨u,h,s,b,t,e,_,f,g,mask⟩)
  · have hu := same u e
    subst u
    have r : (3^s*t)%8=1 := by rcases mask with m|m|m <;> omega
    have odd : (3^s*t)%2=1 := by rw [←Nat.mod_mod_of_dvd _ (show 2∣8 by decide),r]
    have eq := seed_unique f g odd
    rw [eq,c8] at r
    contradiction
  · have hu := same u e
    subst u
    have r := third_mod8 mask
    have odd : (3^s*t)%2=1 := by rw [←Nat.mod_mod_of_dvd _ (show 2∣8 by decide),r]
    have eq := seed_unique f g odd
    rw [eq,c8] at r
    contradiction
  · have hu := same u e
    subst u
    have odd : (3^s*t)%2=1 := by rcases mask with m|m <;> omega
    have eq := seed_unique f g odd
    rcases mask with m|m <;> rw [eq,c14] at m <;> contradiction

private theorem older_cases (i : Nat) :
    K16Rest28Q19PreRecUnion.Candidate i →
      K17FirstTwo.Candidate i ∨ K16Rest28Union.K16 i ∨ K16PivotUnion.Extra i ∨ i%2048=1021 := by
  rintro ((((((((((((((((((((((((old|kk|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨u,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|(⟨w,_,rfl⟩|⟨w,_,rfl⟩))|⟨w,_,rfl⟩)|⟨u,_,rfl⟩)|⟨t,_,rfl⟩)|pivot)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩) <;>
    first
    | exact .inl old
    | exact .inr (.inl kk)
    | exact .inr (.inr (.inl pivot))
    | exact .inr (.inr (.inr (show (a+ad*_)%2048=1021 by unfold a ad; omega)))

theorem outside_previous (v : Nat) : ¬K16Rest28Q19PreRecUnion.Candidate (index v) := by
  intro prev
  rcases older_cases _ prev with old|kk|⟨j,e⟩|other
  · exact (K16ExpandedFresh.fresh (parameter v)).2 old
  · exact outside_k16 v kk
  · have mul : A.d*parameter v=A.d*K16PivotUnion.parameter j := Nat.add_left_cancel e
    have eq := Nat.eq_of_mul_eq_mul_left (show 0<A.d by decide) mul
    have modeq := congrArg (fun u : Nat => u%32768) eq
    change parameter v%32768=K16PivotUnion.parameter j%32768 at modeq
    have thisPhase : parameter v%32768=4894 := by unfold parameter; omega
    have pivotPhase : K16PivotUnion.parameter j%32768=9062 := by unfold K16PivotUnion.parameter; omega
    rw [thisPhase,pivotPhase] at modeq
    contradiction
  · have h : index v%2048=167 := phase (parameter v)
    rw [h] at other
    contradiction

theorem family_exact_gain (v : Nat) :
    LiveNow (index v) ∧ ¬K16Rest28Q19PreRecUnion.Candidate (index v) ∧ Candidate (index v) := by
  obtain ⟨b,t,guard⟩ := Rec167.witness v
  exact (exact_delta_after_previous (index v)).mpr
    ⟨⟨parameter v,1,0,b,t,rfl,guard⟩,outside_previous v⟩

theorem witness_index : index 0=50670972611645849655495944612007 := by decide +kernel

theorem witness_delta :
    LiveNow 50670972611645849655495944612007 ∧
      ¬K16Rest28Q19PreRecUnion.Candidate 50670972611645849655495944612007 ∧
      Candidate 50670972611645849655495944612007 := by
  rw [←witness_index]
  exact family_exact_gain 0

end K16Q19RecUnion
