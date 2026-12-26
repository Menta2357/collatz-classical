import C3EvenTotal
import AnchorDecode
import K16Rest28Q19SelectUnion

namespace K16Rest28Q19C3EvenUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def Guard (t : Nat) : Prop :=
  ∃ w n d : Nat, t = 2*w ∧ C3EvenCRT.lowPlus.at w = 2^n*d ∧
    C3Terminal.End (3^n*d) ∧ ((3^n*d)%512=79 ∨ (3^n*d)%16384=13451)

theorem transfer (t : Nat) (h : Guard t) (get : Rest28Triple.Get (Q19Second.org t)) :
    Transfer (Q19Second.org t) := by
  obtain ⟨w,n,d,rfl,eq,terminal,phase⟩ := h
  have eql : Q19All.low.at w+1=2^n*d := by
    simpa [C3EvenCRT.lowPlus,Prog.at,Nat.add_right_comm] using eq
  exact C3EvenBridge.transferEven w n d eql terminal (C3EvenPoint.seedPoint eq phase) get

theorem family79 (n : Nat) : ∃ w, ∀ v, Guard (2*(w+2^(n+9)*v)) := by
  obtain ⟨w,hw⟩ := C3EvenCRT.all79Terminal n
  exact ⟨w,fun v => let ⟨d,e,endWord,phase⟩ := hw v; ⟨_,n,d,rfl,e,endWord,Or.inl phase⟩⟩

theorem family13451 (n : Nat) : ∃ w, ∀ v, Guard (2*(w+2^(n+14)*v)) := by
  obtain ⟨w,hw⟩ := C3EvenCRT.all13451Terminal n
  exact ⟨w,fun v => let ⟨d,e,endWord,phase⟩ := hw v; ⟨_,n,d,rfl,e,endWord,Or.inr phase⟩⟩
def Extra (i : Nat) : Prop := ∃ t, Guard t ∧ i=Q19Second.org t

def Candidate (i : Nat) : Prop := K16Rest28Q19SelectUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,_,rfl⟩ := h
  exact K16Rest28Union.tripleFresh (Q19Mask.w (Q19Second.u t))

private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact K16Rest28Q19SelectUnion.retained old off167 off1021 prev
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

theorem retained_K {t : Nat} (h : Guard t)
    (out : ¬K17FirstTwo.Candidate (Q19All.K.at t)) :
    ¬Candidate (Q19All.K.at t) := by
  obtain ⟨w,n,d,rfl,eq,_,phase⟩ := h
  have ok := C3EvenPoint.seedPoint eq phase
  obtain ⟨leaf,_,_,_⟩ := ok
  have ne := Q19Exact.notPhase (p:=Q19Point.pt (Q19All.K.at (2*w))) (n:=167) 0
    leaf.2.2.2.1.2.2.2.1
  have tri : Q19All.K.at (2*w)%16=7 := by dsimp [Q19All.K,Prog.at]; omega
  apply retained out
  · simpa [Q19Point.pt,Prog.at] using ne
  · omega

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
    by_cases c3even : Extra i
    · obtain ⟨t,g,rfl⟩ := c3even
      exact transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro ((((((((((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ)|pr)|rt)|new)|lc)|ltm)|sel)|evC3) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28Q19SelectUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28Q19SelectUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28Q19SelectUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19SelectUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28Q19SelectUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩



theorem after_active : K16Rest28Q19LastTrimUnion.RemainingCandidate ↔ RemainingCandidate :=
  K16Rest28Q19SelectUnion.after_previous.trans after_previous

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19LastTrimUnion.Candidate i ∧ Candidate i) ↔
      (K16Rest28Q19SelectUnion.Extra i ∨ Extra i) ∧ ¬K16Rest28Q19LastTrimUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,(prev|sel)|added⟩
    · exact (out prev).elim
    · exact ⟨Or.inl sel,out⟩
    · exact ⟨Or.inr added,out⟩
  · rintro ⟨sel|added,out⟩
    · exact ⟨(K16Rest28Q19SelectUnion.fresh i sel).1,out,Or.inl (Or.inr sel)⟩
    · exact ⟨(fresh i added).1,out,Or.inr added⟩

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
    (noLast : ¬Q19Last.Last t) (noTrim : ¬LastTrim.Guard t) (noSelect : ¬Q19Select.Guard t) :
    ¬K16Rest28Q19SelectUnion.Candidate (Q19Second.org t) := by
  let w := Q19Mask.w (Q19Second.u t)
  have hp : m w%2=0 := by change m w%8=2 at parity; omega
  have ws (v : Nat) (eq : Q19Second.org t=a+ad*v) : v=w := by
    change a+ad*w=a+ad*v at eq
    exact Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq.symm)
  have params (v : Nat) (eq : Q19Second.org t=Q19Second.org v) : v=t := by
    have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  rintro ((((((((((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)|⟨v,prerec,eq⟩)|⟨u,h,s,b,d,eq,_⟩)|⟨v,prev,eq⟩)|⟨v,lastc3,eq⟩)|⟨v,trim,eq⟩)|⟨v,sel,eq⟩)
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


private theorem odd_part {l b : Nat} (h : (3^l*b)%2=1) : b%2=1 := by
  rwa [Nat.mul_mod,EntryHeights.odd3,Nat.one_mul,Nat.mod_mod] at h

private theorem same_height {t h d l b : Nat} (e : Q19Second.z.at t=2^h*d)
    (f : Q19Second.z.at t=2^l*b) (odd : d%2=1) (ob : b%2=1) : l=h ∧ b=d := by
  have eq := f.symm.trans e
  have le := Base0K1L15.uniqueOddPow l h b d ob odd eq
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq⟩

private theorem outside_high {t d : Nat} (e : Q19Second.z.at t=2^3*d)
    (odd : d%2=1) (res : (27*d)%16=15 ∨ (27*d)%16=11)
    (outside : t%128≠74) :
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
      · change (27*d)%16=3 at r
        omega
      · have r := Q19C1.residue p
        change (27*d)%4=1 at r
        omega
    · obtain ⟨hl,_⟩ := same_height e f odd ob
      omega
  · rintro ⟨l,b,bs,⟨small,f,ob,_⟩,_,_⟩
    obtain ⟨hl,_⟩ := same_height e f odd ob
    omega

private theorem delta_at {t K clock : Nat} (g : Guard t) (out : Q19Select.Outside t) (osel : ¬Q19Select.Guard t)
    (zEven : Q19Second.z.at t%2=0)
    (hx : orbit (m (Q19Mask.w (Q19Second.u t))) clock=2)
    (hy : orbit (3*m (Q19Mask.w (Q19Second.u t))-2) clock=1)
    (cap : m (Q19Mask.w (Q19Second.u t))-1<9*2^K)
    (table : (List.range (K-36)).all (fun n =>
      AnchorDecode.reject (Q19Mask.w (Q19Second.u t)) 0 (36+n)) = true)
    (point : ¬Q19Point.Guard (Q19Second.u t))
    (noPre : ¬Q19Pre.Guard t) (noActive : ¬K16Rest28Q19C1AllLowUnion.Guard t)
    (noC3 : ¬C3Direct.Extra t) :
    LiveNow (Q19Second.org t) ∧ ¬K16Rest28Q19SelectUnion.Candidate (Q19Second.org t) ∧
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
      (outside_productive hp norm cap table) point zEven noPre noActive noC3 out.1 out.2 osel⟩

theorem seed79_witness_delta :
    LiveNow (Q19Second.org 6978) ∧ ¬K16Rest28Q19SelectUnion.Candidate (Q19Second.org 6978) ∧
      Candidate (Q19Second.org 6978) := by
  have eq : Q19Second.z.at 6978=2^3*4775602344107825779730929998018724002269 := by decide +kernel
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have guard : Guard 6978 := by
    refine ⟨3489,2,14326807032323477339192789994056172006807,by decide,by decide +kernel,
      ⟨96705947468183472039551332459879161045947,true::ShadowQOdd.testTail,by decide +kernel,?_,by decide +kernel⟩,by decide +kernel⟩
    simp [QAutomaton.Tracks,QAutomaton.step,QAutomaton.swap,QAutomaton.other,QAutomaton.F,
      ShadowQOdd.testTail,ShadowQEven.testTail,TerrasClock.orbit,TerrasClock.shortcut]
  have out : Q19Select.Outside 6978 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  refine delta_at (K:=129) (clock:=747) guard out (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ pre prev c3
  rintro (affine|point)
  · exact (show ¬Q19Aff.Guard 111661 by
      unfold Q19Aff.Guard Q19Aff.allow
      decide +kernel) affine
  · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 111661) by decide +kernel) point

theorem seed13451_witness_delta :
    LiveNow (Q19Second.org 62754) ∧ ¬K16Rest28Q19SelectUnion.Candidate (Q19Second.org 62754) ∧
      Candidate (Q19Second.org 62754) := by
  have eq : Q19Second.z.at 62754=2^3*42943126739545595311572861166867033293905 := by decide +kernel
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have guard : Guard 62754 := by
    refine ⟨31377,2,128829380218636785934718583500601099881715,by decide,by decide +kernel,
      ⟨869598316475798305059350438629057424201576,false::ShadowQEven.testTail,by decide +kernel,?_,by decide +kernel⟩,by decide +kernel⟩
    simp [QAutomaton.Tracks,QAutomaton.step,QAutomaton.swap,QAutomaton.other,QAutomaton.F,
      ShadowQOdd.testTail,ShadowQEven.testTail,TerrasClock.orbit,TerrasClock.shortcut]
  have out : Q19Select.Outside 62754 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  refine delta_at (K:=132) (clock:=766) guard out (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ pre prev c3
  rintro (affine|point)
  · exact (show ¬Q19Aff.Guard 1004077 by
      unfold Q19Aff.Guard Q19Aff.allow
      decide +kernel) affine
  · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 1004077) by decide +kernel) point

end K16Rest28Q19C3EvenUnion
