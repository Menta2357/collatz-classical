import Q19Low
import AnchorDecode
import K16Q19RecUnion

namespace K16Rest28Q19C1AllLowUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def Guard (t : Nat) : Prop := Q19C1.Guard t ∨ Q19All.Extra t ∨ Q19Low.Extra t
def Extra (i : Nat) : Prop := ∃ t, Guard t ∧ i=Q19Second.org t

def Candidate (i : Nat) : Prop := K16Q19RecUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,_,rfl⟩ := h
  exact K16Rest28Union.tripleFresh (Q19Mask.w (Q19Second.u t))

private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact K16Q19RecUnion.retained old off167 off1021 prev
  · exact off1021 (origin_phase _)

theorem retained_first (t : Nat)
    (old : ¬K17FirstTwo.Candidate (Q19Mask.firstP.at (Q19Second.u t))) :
    ¬Candidate (Q19Mask.firstP.at (Q19Second.u t)) := by
  apply retained old <;> dsimp only [Q19Mask.firstP,Prog.at] <;> omega

theorem retained_mid (t : Nat)
    (old : ¬K17FirstTwo.Candidate (Q19Mask.mid.at (Q19Second.u t))) :
    ¬Candidate (Q19Mask.mid.at (Q19Second.u t)) := by
  apply retained old <;> dsimp only [Q19Mask.mid,Prog.at] <;> omega

theorem retained_source (t : Nat) (old : ¬K17FirstTwo.Candidate (Q19Second.j.at t)) :
    ¬Candidate (Q19Second.j.at t) := by
  have hp := (Q19Second.phase t).1
  exact retained old (by omega) (by omega)

theorem retained_c1 (w : Nat) (old : ¬K17FirstTwo.Candidate (Q19Pre.aux.at w)) :
    ¬Candidate (Q19Pre.aux.at w) := by
  have hp : Q19Pre.aux.at w%2048=1415 := by dsimp only [Q19Pre.aux,Prog.at]; omega
  exact retained old (by omega) (by omega)

theorem retained_all (t : Nat) (g : Q19All.Extra t)
    (old : ¬K17FirstTwo.Candidate (Q19All.K.at t)) : ¬Candidate (Q19All.K.at t) := by
  obtain ⟨⟨h,d,hh,data⟩,_⟩ := g
  have leaf := (Q19All.admitPoint hh data).2.1
  have ne := Q19Exact.notPhase (p:=Q19Point.pt (Q19All.K.at t)) (n:=167) 0
    leaf.2.2.2.1.2.2.2.1
  have off : Q19All.K.at t%2048≠167 := by simpa [Q19Point.pt,Prog.at] using ne
  have hp : Q19All.K.at t%16=7 := by dsimp only [Q19All.K,Prog.at]; omega
  exact retained old off (by omega)

theorem disjoint (t : Nat) :
    (Q19All.Extra t → ¬Q19C1.Guard t) ∧
    (Q19Low.Extra t → ¬Q19C1.Guard t ∧ ¬Q19All.Extra t) := by
  refine ⟨fun g => (Q19All.separate t g).2,?_⟩
  intro g
  have sep := Q19Low.separate t g
  exact ⟨sep.2.1,fun ga => sep.2.2 ga.1⟩

private theorem guard_even_pre {t h d : Nat} (hh : 1≤h) (e : Q19Second.z.at t=2^h*d) :
    Q19Second.z.at t%2=0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [e]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hh) (Nat.dvd_mul_right _ _)

private theorem guard_even {t : Nat} (g : Guard t) : Q19Second.z.at t%2=0 := by
  rcases g with ⟨w,n,d,bs,rfl,_⟩|⟨⟨h,d,hh,e,_⟩,_⟩|⟨h,d,bs,⟨hh,e,_,_⟩,_⟩
  · dsimp only [Q19Second.z,Prog.at,Q19Pre.T]; omega
  · exact guard_even_pre hh e
  · exact guard_even_pre (by rcases hh with rfl|rfl <;> decide) e

private theorem no_pre {t : Nat} (g : Guard t) : ¬Q19Pre.Guard t := by
  rcases g with c1|all|low
  · exact Q19C1.separate t c1
  · exact (Q19All.separate t all).1
  · exact (Q19Low.separate t low).1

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
    by_cases returned : K16Q19RecUnion.Extra i
    · obtain ⟨u,h,s,b,t,rfl,g⟩ := returned
      exact Rec167.transfer u h s b t g
        (fun j lj oj _ down => lookup j lj oj down)
    by_cases combined : Extra i
    · obtain ⟨t,g,rfl⟩ := combined
      have get : Rest28Triple.Get (Q19Second.org t) :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      rcases g with c1|all|low
      · exact Q19C1.transfer t c1 get
      · exact Q19All.transfer t all.1 get
      · exact Q19Low.transfer t (Q19Low.extraGuard low) get
    apply rem i live
    rintro ((((((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ)|pr)|rt)|new) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Q19RecUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Q19RecUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Q19RecUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Q19RecUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Q19RecUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩



private theorem cycles : ∀ k : Nat, orbit 1 k ≠ orbit 2 k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add,orbit_add,
      show orbit 1 1=2 by decide,show orbit 2 1=1 by decide]
    exact Ne.symm ih

private theorem no_meeting {x clock : Nat}
    (hx : orbit x clock=1) (hy : orbit (3*x-2) clock=2) (k : Nat) :
    orbit x k ≠ orbit (3*x-2) k := by
  intro h
  by_cases hk : k≤clock
  · have h' := congrArg (fun y => orbit y (clock-k)) h
    change orbit (orbit x k) (clock-k) = orbit (orbit (3*x-2) k) (clock-k) at h'
    rw [←orbit_add,←orbit_add,show k+(clock-k)=clock by omega,hx,hy] at h'
    contradiction
  · rw [show k=clock+(k-clock) by omega,orbit_add,orbit_add,hx,hy] at h
    exact cycles _ h

private theorem no_meeting_reverse {x clock : Nat}
    (hx : orbit x clock=2) (hy : orbit (3*x-2) clock=1) (k : Nat) :
    orbit x k ≠ orbit (3*x-2) k := by
  intro h
  by_cases hk : k≤clock
  · have h' := congrArg (fun y => orbit y (clock-k)) h
    change orbit (orbit x k) (clock-k) = orbit (orbit (3*x-2) k) (clock-k) at h'
    rw [←orbit_add,←orbit_add,show k+(clock-k)=clock by omega,hx,hy] at h'
    contradiction
  · rw [show k=clock+(k-clock) by omega,orbit_add,orbit_add,hx,hy] at h
    exact cycles _ h.symm

private theorem height_zero {w H B : Nat} (hp : m w%2=0)
    (e : m w=1+4^H*B) : H=0 := by
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

private theorem outside_productive {w K : Nat} (hp : m w%2=0)
    (norm : AnchorDecode.norm w 0=m w) (cap : m w-1<9*2^K)
    (table : (List.range (K-36)).all (fun n => AnchorDecode.reject w 0 (36+n)) = true) :
    ¬Productive.Guard w := by
  rintro ⟨r,l,f,k,ps,H,B,t,c,ht,d⟩
  have hh := height_zero hp d.1
  subst H
  have bound : k<K := by
    apply Nat.lt_of_not_ge
    intro hk
    have le := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have hc := (AnchorDecode.decode c ht d).2.2.1
    rw [norm] at hc
    exact (Nat.not_lt_of_ge le) (Nat.lt_of_le_of_lt hc cap)
  have low := (AnchorDecode.limits c).2.2.1
  have row := List.all_eq_true.mp table (k-36) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le low,AnchorDecode.necessary c ht d] at row
  contradiction

private theorem outside_previous {t : Nat}
    (parity : m (Q19Mask.w (Q19Second.u t))%8=2)
    (entry : m (Q19Mask.w (Q19Second.u t))%8388608=6195882)
    (direct : ∀ k, orbit (m (Q19Mask.w (Q19Second.u t))) k ≠
      orbit (3*m (Q19Mask.w (Q19Second.u t))-2) k)
    (prod : ¬Productive.Guard (Q19Mask.w (Q19Second.u t)))
    (point : ¬Q19Point.Guard (Q19Second.u t))
    (g : Guard t) :
    ¬K16Q19RecUnion.Candidate (Q19Second.org t) := by
  have zEven := guard_even g
  let w := Q19Mask.w (Q19Second.u t)
  have hp : m w%2=0 := by change m w%8=2 at parity; omega
  have ws (v : Nat) (eq : Q19Second.org t=a+ad*v) : v=w := by
    change a+ad*w=a+ad*v at eq
    exact Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq.symm)
  have params (v : Nat) (eq : Q19Second.org t=Q19Second.org v) : v=t := by
    have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  rintro ((((((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)|⟨v,prerec,eq⟩)|⟨u,h,s,b,d,eq,_⟩)
  · exact K16Rest28DirectEntryHUnion.outside_change w parity change
  · have hv := ws v eq
    subst v
    have hz := height_zero hp e
    subst H
    have rootEq : 1+3^0*B=m w := by simpa only [Nat.pow_zero,Nat.one_mul] using e.symm
    rw [rootEq] at path
    have rel : QAutomaton.Rel ShadowDirect.start (m w) (3*m w-2) := by
      change ((3*m w-2:Nat):Int)=3*(m w:Int)-2
      have lo : 0<m w := by unfold m; omega
      omega
    exact direct _ (QAutomaton.meet rel path ok)
  · have hv := ws v eq
    subst v
    have hz := height_zero hp e
    subst H
    change m w%8388608=6195882 at entry
    simp only [Nat.pow_zero,Nat.one_mul] at e rem
    omega
  · have hv := ws v eq
    subst v
    exact prod pr
  · have h := ws (Q19Mask.w u) eq
    have eu : u=Q19Second.u t := by dsimp only [w,Q19Mask.w] at h; omega
    exact point (eu ▸ pt)
  · have h := ws (Q19Mask.w (Q19Alt.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u,Q19Alt.u] at h
    omega
  · have h := congrArg (fun i : Nat => i%2048) eq
    have hp' := origin_phase w
    change (a+ad*w)%2048=K16PivotUnion.index v%2048 at h
    dsimp only [K16PivotUnion.index,K16Q64.A,Prog.at] at h
    omega
  · obtain ⟨k,e,_⟩ := (params v eq) ▸ second
    omega
  · obtain ⟨k,e,_⟩ := (params v eq) ▸ evenCut
    omega
  · obtain ⟨k,e,_⟩ := (params v eq) ▸ z1
    omega
  · have old := (params v eq) ▸ prerec
    rcases old with pre|⟨tag,n,d⟩
    · exact no_pre g pre
    · generalize e : Q19Second.z.at t=value at d
      cases d with
      | step k _ => omega
  · have e := congrArg (fun i : Nat => i%2048) eq
    have hp' := origin_phase w
    change (a+ad*w)%2048=(K16Q64.A.at u)%2048 at e
    dsimp only [K16Q64.A,Prog.at] at e
    omega


private def traceOK (a : QAutomaton.State) (x y : Nat) : List Bool → Bool
  | [] => true
  | b::bs => decide (x%2=b.toNat) &&
    (if QAutomaton.swap a b then traceOK (QAutomaton.step a b) (QAutomaton.F y) (QAutomaton.F x) bs
     else traceOK (QAutomaton.step a b) (QAutomaton.F x) (QAutomaton.F y) bs)

private theorem trace_iff (bs : List Bool) (a : QAutomaton.State) (x y : Nat) :
    traceOK a x y bs=true ↔ QAutomaton.Tracks a x y bs := by
  induction bs generalizing a x y with
  | nil => simp [traceOK,QAutomaton.Tracks]
  | cons b bs ih =>
    by_cases sw : QAutomaton.swap a b <;>
      simp only [traceOK,QAutomaton.Tracks,sw,if_true,if_false,Bool.and_eq_true,decide_eq_true_eq,ih]

private def tail : List Bool := [false,false,true,true,false,true,false,false,true,true,false,true]

private theorem end_path1 (c : Nat) (pos : 0<c)
    (ok : traceOK Q19C1.start (c-1) (27*(c-1)+26) (Q19C1.word tail)=true) :
    Q19C1.End c tail :=
  ⟨c-1,by omega,(trace_iff _ _ _ _).mp ok,Q19C1.path1⟩

theorem c1_guard : Q19C1.Guard 4249418 := by
  refine ⟨33198,0,181742367004318579074509819209357870792499,tail,
    by decide +kernel,by decide +kernel,?_⟩
  exact end_path1 397470556638444732435952974610865663423195313 (by decide) (by decide +kernel)

theorem all_ladder_guard : Q19All.Extra 2464 := Q19All.firstPre 1

theorem all_c1_guard : Q19All.Extra 100946 := by
  refine ⟨⟨3,69077917540437722641609203593729028210467,by decide,by decide +kernel,
    Or.inr ⟨tail,?_⟩,fun _ => by decide⟩,by decide +kernel⟩
  exact end_path1 1865103773591818511323448497030683761682609 (by decide) (by decide +kernel)

private theorem delta_at {t K clock : Nat} (g : Guard t)
    (hx : orbit (m (Q19Mask.w (Q19Second.u t))) clock=2)
    (hy : orbit (3*m (Q19Mask.w (Q19Second.u t))-2) clock=1)
    (cap : m (Q19Mask.w (Q19Second.u t))-1<9*2^K)
    (table : (List.range (K-36)).all (fun n =>
      AnchorDecode.reject (Q19Mask.w (Q19Second.u t)) 0 (36+n)) = true)
    (point : ¬Q19Point.Guard (Q19Second.u t)) :
    LiveNow (Q19Second.org t) ∧ ¬K16Q19RecUnion.Candidate (Q19Second.org t) ∧
      Candidate (Q19Second.org t) := by
  let w := Q19Mask.w (Q19Second.u t)
  have parity : m w%8=2 := by dsimp [w,Q19Mask.w,m]; omega
  have entry : m w%8388608=6195882 := by dsimp [w,Q19Mask.w,m]; omega
  have hp : m w%2=0 := by omega
  have norm : AnchorDecode.norm w 0=m w := by
    have plus : 0<m w := by unfold m; omega
    unfold AnchorDecode.norm
    simp only [Nat.pow_zero,Nat.div_one,Nat.one_mul]
    omega
  exact (exact_delta_after_previous _).mpr ⟨⟨t,g,rfl⟩,
    outside_previous parity entry (no_meeting_reverse hx hy)
      (outside_productive hp norm cap table) point g⟩

theorem c1_witness_delta :
    LiveNow (Q19Second.org 4249418) ∧ ¬K16Q19RecUnion.Candidate (Q19Second.org 4249418) ∧
      Candidate (Q19Second.org 4249418) := by
  apply delta_at (K:=142) (clock:=780) (.inl c1_guard)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 67990701 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 67990701) by decide +kernel) point

theorem all_ladder_witness_delta :
    LiveNow (Q19Second.org 2464) ∧ ¬K16Q19RecUnion.Candidate (Q19Second.org 2464) ∧
      Candidate (Q19Second.org 2464) := by
  apply delta_at (K:=131) (clock:=766) (.inr (.inl all_ladder_guard))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 39437 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 39437) by decide +kernel) point

theorem all_c1_witness_delta :
    LiveNow (Q19Second.org 100946) ∧ ¬K16Q19RecUnion.Candidate (Q19Second.org 100946) ∧
      Candidate (Q19Second.org 100946) := by
  apply delta_at (K:=136) (clock:=708) (.inr (.inl all_c1_guard))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 1615149 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 1615149) by decide +kernel) point

theorem low_81892_witness_delta :
    LiveNow (Q19Second.org 81892) ∧ ¬K16Q19RecUnion.Candidate (Q19Second.org 81892) ∧
      Candidate (Q19Second.org 81892) := by
  apply delta_at (K:=136) (clock:=825) (.inr (.inr (Q19Low.family81892 0)))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 1310285 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 1310285) by decide +kernel) point

theorem low_27924_witness_delta :
    LiveNow (Q19Second.org 60692) ∧ ¬K16Q19RecUnion.Candidate (Q19Second.org 60692) ∧
      Candidate (Q19Second.org 60692) := by
  apply delta_at (K:=135) (clock:=720) (.inr (.inr (Q19Low.family27924 1)))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 971085 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 971085) by decide +kernel) point

end K16Rest28Q19C1AllLowUnion
