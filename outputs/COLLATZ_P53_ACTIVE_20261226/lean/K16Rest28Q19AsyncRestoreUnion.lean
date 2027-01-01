import Q19AsyncRestore
import AnchorDecode
import K16Rest28Q19PairHeightUnion

namespace K16Rest28Q19AsyncRestoreUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def Guard (t : Nat) : Prop := Q19AsyncRestore.Guard t

theorem transfer (t : Nat) (g : Guard t) (get : Rest28Triple.Get (Q19Second.org t)) :
    Transfer (Q19Second.org t) :=
  Q19AsyncRestore.transfer t g get

def Extra (i : Nat) : Prop := ∃ t, Guard t ∧ i=Q19Second.org t

def Candidate (i : Nat) : Prop := K16Rest28Q19PairHeightUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,_,rfl⟩ := h
  exact K16Rest28Union.tripleFresh (Q19Mask.w (Q19Second.u t))

private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact K16Rest28Q19PairHeightUnion.retained old off167 off1021 prev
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

theorem retained_rule {r : Q19Select.Rule} {t : Nat} (p : Q19Select.Pass r t)
    (old : ¬K17FirstTwo.Candidate (r.src.at t)) : ¬Candidate (r.src.at t) :=
  retained old p.2.2.1 p.2.2.2.1

theorem retained_pair (v : Nat)
    (left : ¬K17FirstTwo.Candidate (Q19PairHeight.left.at v))
    (right : ¬K17FirstTwo.Candidate (Q19PairHeight.right.at v)) :
    ¬Candidate (Q19PairHeight.left.at v) ∧ ¬Candidate (Q19PairHeight.right.at v) := by
  obtain ⟨p,q⟩ := Q19PairHeight.phase v
  exact ⟨retained left (by omega) (by omega),retained right (by omega) (by omega)⟩

theorem retained_restore (v : Nat)
    (l : ¬K17FirstTwo.Candidate (Q19AsyncRestore.L.at v))
    (m : ¬K17FirstTwo.Candidate (Q19AsyncRestore.M.at v)) :
    ¬Candidate (Q19AsyncRestore.L.at v) ∧ ¬Candidate (Q19AsyncRestore.M.at v) := by
  constructor
  · apply retained l <;> dsimp [Q19AsyncRestore.L,Prog.at] <;> omega
  · apply retained m <;> dsimp [Q19AsyncRestore.M,Prog.at] <;> omega

theorem retained_terminal (n : Nat)
    (j40 : ¬K17FirstTwo.Candidate (Q19AsyncRestore.J40.at n))
    (j11 : ¬K17FirstTwo.Candidate (Q19AsyncRestore.J11.at n))
    (j35 : ¬K17FirstTwo.Candidate (Q19AsyncRestore.J35.at n)) :
    ¬Candidate (Q19AsyncRestore.J40.at n) ∧ ¬Candidate (Q19AsyncRestore.J11.at n) ∧
      ¬Candidate (Q19AsyncRestore.J35.at n) := by
  refine ⟨retained j40 ?_ ?_,retained j11 ?_ ?_,retained j35 ?_ ?_⟩ <;>
    dsimp [Q19AsyncRestore.J40,Q19AsyncRestore.J11,Q19AsyncRestore.J35,Prog.at] <;> omega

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
    by_cases combined : K16Rest28Q19C1AllLowUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := combined
      have get : Rest28Triple.Get (Q19Second.org t) :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      rcases g with c1|all|low
      · exact Q19C1.transfer t c1 get
      · exact Q19All.transfer t all.1 get
      · exact Q19Low.transfer t (Q19Low.extraGuard low) get
    by_cases added : K16Rest28Q19LastC3Union.Extra i
    · obtain ⟨t,g,rfl⟩ := added
      have get : Rest28Triple.Get (Q19Second.org t) :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      exact g.elim (fun h => Q19Last.transfer_last t h get) (fun h => (C3Direct.transfer t h).2.2 get)
    by_cases trim : K16Rest28Q19LastTrimUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := trim
      exact (LastTrim.result t g.1).2.2
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases selectCut : K16Rest28Q19SelectUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := selectCut
      exact Q19Select.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases c3even : K16Rest28Q19C3EvenUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := c3even
      exact K16Rest28Q19C3EvenUnion.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases c3new : K16Rest28Q19C3Third497Union.Extra i
    · obtain ⟨t,g,rfl⟩ := c3new
      exact K16Rest28Q19C3Third497Union.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases pairHeight : K16Rest28Q19PairHeightUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := pairHeight
      exact K16Rest28Q19PairHeightUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases asyncCut : Extra i
    · obtain ⟨t,g,rfl⟩ := asyncCut
      exact transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro (((((((((((((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ)|pr)|rt)|new)|lc)|ltm)|sel)|evC3)|newC3)|pair)|asyncCut) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28Q19PairHeightUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28Q19PairHeightUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28Q19PairHeightUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19PairHeightUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28Q19PairHeightUnion.Candidate i := by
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

private theorem no_meeting_reverse {x y clock : Nat}
    (hx : orbit x clock=2) (hy : orbit y clock=1) (k : Nat) :
    orbit x k ≠ orbit y k := by
  intro h
  by_cases hk : k≤clock
  · have h' := congrArg (fun value => orbit value (clock-k)) h
    change orbit (orbit x k) (clock-k) = orbit (orbit y k) (clock-k) at h'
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
    (zEven : Q19Second.z.at t%2=0) (noPre : ¬Q19Pre.Guard t)
    (noAdded : ¬K16Rest28Q19C1AllLowUnion.Guard t) (noC3 : ¬C3Direct.Extra t)
    (noLast : ¬Q19Last.Last t) (noTrim : ¬LastTrim.Guard t) (noSelect : ¬Q19Select.Guard t) (noEven : ¬K16Rest28Q19C3EvenUnion.Guard t) (noThird : ¬K16Rest28Q19C3Third497Union.Guard t) (noPair : ¬K16Rest28Q19PairHeightUnion.Guard t) :
    ¬K16Rest28Q19PairHeightUnion.Candidate (Q19Second.org t) := by
  let w := Q19Mask.w (Q19Second.u t)
  have hp : m w%2=0 := by change m w%8=2 at parity; omega
  have ws (v : Nat) (eq : Q19Second.org t=a+ad*v) : v=w := by
    change a+ad*w=a+ad*v at eq
    exact Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq.symm)
  have params (v : Nat) (eq : Q19Second.org t=Q19Second.org v) : v=t := by
    have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  rintro (((((((((((((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)|⟨v,prerec,eq⟩)|⟨u,h,s,b,d,eq,_⟩)|⟨v,prev,eq⟩)|⟨v,lastc3,eq⟩)|⟨v,trim,eq⟩)|⟨v,sel,eq⟩)|⟨v,even,eq⟩)|⟨v,third,eq⟩)|⟨v,pair,eq⟩)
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
    · exact noPre pre
    · generalize e : Q19Second.z.at t=value at d
      cases d with
      | step k _ => omega
  · have e := congrArg (fun i : Nat => i%2048) eq
    have hp' := origin_phase w
    change (a+ad*w)%2048=(K16Q64.A.at u)%2048 at e
    dsimp only [K16Q64.A,Prog.at] at e
    omega
  · exact noAdded ((params v eq) ▸ prev)
  · exact ((params v eq) ▸ lastc3).elim noLast noC3
  · exact noTrim (((params v eq) ▸ trim).1)
  · exact noSelect ((params v eq) ▸ sel)
  · exact noEven ((params v eq) ▸ even)
  · exact noThird ((params v eq) ▸ third)
  · exact noPair ((params v eq) ▸ pair)


private theorem odd_part {l b : Nat} (h : (3^l*b)%2=1) : b%2=1 := by
  rwa [Nat.mul_mod,EntryHeights.odd3,Nat.one_mul,Nat.mod_mod] at h

private theorem same_height {t h d l b : Nat} (e : Q19Second.z.at t=2^h*d)
    (f : Q19Second.z.at t=2^l*b) (odd : d%2=1) (ob : b%2=1) : l=h ∧ b=d := by
  have eq := f.symm.trans e
  have le := Base0K1L15.uniqueOddPow l h b d ob odd eq
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq⟩

private theorem outside_high {t h d : Nat} (e : Q19Second.z.at t=2^h*d)
    (height : 3≤h) (odd : d%2=1)
    (res : (3^h*d)%4=3) (off3 : (3^h*d)%16≠3) (outside : t%128≠74) :
    ¬Q19Pre.Guard t ∧ ¬K16Rest28Q19C1AllLowUnion.Guard t ∧ ¬C3Direct.Extra t := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨w,_,_,eq,_⟩
    unfold Q19Pre.T at eq
    omega
  · rintro (⟨w,_,_,_,eq,_⟩|⟨⟨l,b,_,f,exit,_⟩,_⟩|⟨l,b,bs,⟨small,f,ob,_⟩,_⟩)
    · unfold Q19Pre.T at eq
      omega
    · have lOdd : (3^l*b)%2=1 := by
        rcases exit with ⟨r,_⟩|⟨_,p⟩
        · omega
        · have r := Q19C1.residue p
          omega
      obtain ⟨hl,hb⟩ := same_height e f odd (odd_part lOdd)
      subst l
      subst b
      rcases exit with ⟨r,_⟩|⟨_,p⟩
      · omega
      · have r := Q19C1.residue p
        omega
    · obtain ⟨hl,_⟩ := same_height e f odd ob
      omega
  · rintro ⟨l,b,bs,⟨small,f,ob,_⟩,_,_⟩
    obtain ⟨hl,_⟩ := same_height e f odd ob
    omega

private theorem same_low {w n d l b : Nat} (e : C3EvenCRT.lowPlus.at w=2^n*d)
    (f : C3EvenCRT.lowPlus.at w=2^l*b) (odd : d%2=1) (ob : b%2=1) : l=n ∧ b=d := by
  have eq := f.symm.trans e
  have le := Base0K1L15.uniqueOddPow l n b d ob odd eq
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq⟩

private theorem different_terminal {w n d : Nat} (e : C3EvenCRT.lowPlus.at w=2^n*d)
    (odd : d%2=1) (p79 : (3^n*d)%512≠79)
    (p13451 : (3^n*d)%16384≠13451) : ¬K16Rest28Q19C3EvenUnion.Guard (2*w) := by
  rintro ⟨v,l,b,eq,f,_,r⟩
  have hv : v=w := by omega
  subst v
  have ob : (3^l*b)%2=1 := by omega
  obtain ⟨hl,hb⟩ := same_low e f odd (odd_part ob)
  subst l
  subst b
  omega

private theorem outside_third {w n d : Nat} (e : C3EvenCRT.lowPlus.at w=2^n*d)
    (odd : d%2=1) (phase : (3^n*d)%4096≠3447) (no497 : ¬Q19Source497.Guard (2*w)) :
    ¬K16Rest28Q19C3Third497Union.Guard (2*w) := by
  rintro (⟨v,l,b,eq,_,f,r⟩|source)
  · have hv : v=w := by omega
    subst v
    have ob : (3^l*b)%2=1 := by omega
    obtain ⟨hl,hb⟩ := same_low e f odd (odd_part ob)
    subst l
    subst b
    exact phase r
  · exact no497 source

private theorem outside_pair {t h d : Nat} (e : Q19Second.z.at t=2^h*d)
    (odd : d%2=1) (miss : ¬Q19PairHeight.Hit (3^h*d)) : ¬K16Rest28Q19PairHeightUnion.Guard t := by
  rintro ⟨l,b,_,f,ob,hit⟩
  obtain ⟨hl,hb⟩ := same_height e f odd ob
  subst l
  subst b
  exact miss hit

private theorem delta_at {t K clock : Nat} (g : Guard t) (out : Q19Select.Outside t) (osel : ¬Q19Select.Guard t) (oeven : ¬K16Rest28Q19C3EvenUnion.Guard t) (othird : ¬K16Rest28Q19C3Third497Union.Guard t) (opair : ¬K16Rest28Q19PairHeightUnion.Guard t)
    (zEven : Q19Second.z.at t%2=0)
    (hx : orbit (m (Q19Mask.w (Q19Second.u t))) clock=2)
    (hy : orbit (3*m (Q19Mask.w (Q19Second.u t))-2) clock=1)
    (cap : m (Q19Mask.w (Q19Second.u t))-1<9*2^K)
    (table : (List.range (K-36)).all (fun n =>
      AnchorDecode.reject (Q19Mask.w (Q19Second.u t)) 0 (36+n)) = true)
    (point : ¬Q19Point.Guard (Q19Second.u t))
    (noPre : ¬Q19Pre.Guard t) (noActive : ¬K16Rest28Q19C1AllLowUnion.Guard t)
    (noC3 : ¬C3Direct.Extra t) :
    LiveNow (Q19Second.org t) ∧ ¬K16Rest28Q19PairHeightUnion.Candidate (Q19Second.org t) ∧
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
      (outside_productive hp norm cap table) point zEven noPre noActive noC3 out.1 out.2 osel oeven othird opair⟩

theorem family322_witness_delta :
    LiveNow (Q19Second.org 2370) ∧ ¬K16Rest28Q19PairHeightUnion.Candidate (Q19Second.org 2370) ∧
      Candidate (Q19Second.org 2370) := by
  have eq : Q19Second.z.at 2370=2^3*1622347316601779415654488180282546986781 := by decide +kernel
  have lowEq : C3EvenCRT.lowPlus.at 1185=2^2*4867041949805338246963464540847640960343 := by decide +kernel
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have guard : Guard 2370 := Or.inl ⟨1,by decide⟩
  have oeven : ¬K16Rest28Q19C3EvenUnion.Guard 2370 := different_terminal lowEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have othird : ¬K16Rest28Q19C3Third497Union.Guard 2370 := outside_third lowEq (by decide +kernel)
    (by decide +kernel) (by rintro ⟨v,e⟩; unfold Q19Source497.T at e; omega)
  have opair := outside_pair eq (by decide +kernel) (by decide +kernel)
  have out : Q19Select.Outside 2370 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  refine delta_at (K:=128) (clock:=644) guard out (by decide +kernel) oeven othird opair
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ pre prev c3
  rintro (affine|point)
  · exact (show ¬Q19Aff.Guard 37933 by
      unfold Q19Aff.Guard Q19Aff.allow
      decide +kernel) affine
  · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 37933) by decide +kernel) point

theorem family90_witness_delta :
    LiveNow (Q19Second.org 90) ∧ ¬K16Rest28Q19PairHeightUnion.Candidate (Q19Second.org 90) ∧
      Candidate (Q19Second.org 90) := by
  have eq : Q19Second.z.at 90=2^4*31071503058508445881249369607583867163 := by decide +kernel
  have lowEq : C3EvenCRT.lowPlus.at 45=2^3*93214509175525337643748108822751601489 := by decide +kernel
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have guard : Guard 90 := Or.inr (Or.inl ⟨0,by decide⟩)
  have oeven : ¬K16Rest28Q19C3EvenUnion.Guard 90 := different_terminal lowEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have othird : ¬K16Rest28Q19C3Third497Union.Guard 90 := outside_third lowEq (by decide +kernel)
    (by decide +kernel) (by rintro ⟨v,e⟩; unfold Q19Source497.T at e; omega)
  have opair := outside_pair eq (by decide +kernel) (by decide +kernel)
  have out : Q19Select.Outside 90 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  refine delta_at (K:=123) (clock:=728) guard out (by decide +kernel) oeven othird opair
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ pre prev c3
  rintro (affine|point)
  · exact (show ¬Q19Aff.Guard 1453 by
      unfold Q19Aff.Guard Q19Aff.allow
      decide +kernel) affine
  · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 1453) by decide +kernel) point

theorem family282_witness_delta :
    LiveNow (Q19Second.org 794) ∧ ¬K16Rest28Q19PairHeightUnion.Candidate (Q19Second.org 794) ∧
      Candidate (Q19Second.org 794) := by
  have eq : Q19Second.z.at 794=2^4*271945150992998098692644230684652944735 := by decide +kernel
  have lowEq : C3EvenCRT.lowPlus.at 397=2^3*815835452978994296077932692053958834205 := by decide +kernel
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have guard : Guard 794 := Or.inr (Or.inr ⟨1,by decide⟩)
  have oeven : ¬K16Rest28Q19C3EvenUnion.Guard 794 := different_terminal lowEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have othird : ¬K16Rest28Q19C3Third497Union.Guard 794 := outside_third lowEq (by decide +kernel)
    (by decide +kernel) (by rintro ⟨v,e⟩; unfold Q19Source497.T at e; omega)
  have opair := outside_pair eq (by decide +kernel) (by decide +kernel)
  have out : Q19Select.Outside 794 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  refine delta_at (K:=126) (clock:=736) guard out (by decide +kernel) oeven othird opair
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ pre prev c3
  rintro (affine|point)
  · exact (show ¬Q19Aff.Guard 12717 by
      unfold Q19Aff.Guard Q19Aff.allow
      decide +kernel) affine
  · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 12717) by decide +kernel) point

end K16Rest28Q19AsyncRestoreUnion
