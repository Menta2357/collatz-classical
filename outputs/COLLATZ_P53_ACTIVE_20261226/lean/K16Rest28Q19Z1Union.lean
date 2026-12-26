import Q19Z1
import AnchorDecode
import K16Rest28Q19EvenUnion

namespace K16Rest28Q19Z1Union
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def Extra (i : Nat) : Prop := ∃ t, Q19Z1.Guard t ∧ i=Q19Second.org t

def Candidate (i : Nat) : Prop := K16Rest28Q19EvenUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,g,rfl⟩ := h
  exact ⟨(Q19Z1.result t g).1,(Q19Z1.result t g).2.1⟩

private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact K16Rest28Q19EvenUnion.retained old off167 off1021 prev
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
    by_cases z1 : Extra i
    · obtain ⟨t,g,rfl⟩ := z1
      exact Q19Z1.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro (((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28Q19EvenUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28Q19EvenUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28Q19EvenUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19EvenUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28Q19EvenUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩

def witnessW : Nat := 446051681042451
def witness : Nat := a+ad*witnessW
private def root : Nat := m witnessW

theorem witness_index : witness=89454008159586444881677112633006460661754877 := by decide +kernel

theorem witness_guard : Q19Z1.Guard 12981 :=
  Q19Z1.admitDomain (Or.inl (by decide)) (Q19Z1.exampleDomain 0)

private theorem witness_extra : Extra witness :=
  ⟨12981,witness_guard,by decide +kernel⟩

theorem forbidden_old_point : ¬Q19Point.Guard 207709 := by
  rintro (affine|point)
  · exact (show ¬Q19Aff.Guard 207709 by
      unfold Q19Aff.Guard Q19Aff.allow
      decide +kernel) affine
  · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 207709) by decide +kernel) point

private theorem cycles : ∀ k : Nat, orbit 1 k ≠ orbit 2 k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add,orbit_add,
      show orbit 1 1=2 by decide,show orbit 2 1=1 by decide]
    exact Ne.symm ih

theorem noSynchronousMeeting (k : Nat) :
    orbit root k ≠ orbit (3*root-2) k := by
  intro h
  have first : orbit root 694=1 := by decide +kernel
  have second : orbit (3*root-2) 694=2 := by decide +kernel
  by_cases hk : k≤694
  · have h' := congrArg (fun x => orbit x (694-k)) h
    change orbit (orbit root k) (694-k) = orbit (orbit (3*root-2) k) (694-k) at h'
    rw [←orbit_add,←orbit_add,show k+(694-k)=694 by omega,first,second] at h'
    contradiction
  · rw [show k=694+(k-694) by omega,orbit_add,orbit_add,first,second] at h
    exact cycles _ h

private theorem height_zero {H B : Nat} (e : m witnessW=1+4^H*B) : H=0 := by
  have hp : m witnessW%2=0 := by decide +kernel
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

theorem witness_outside_productive : ¬Productive.Guard witnessW := by
  rintro ⟨r,l,f,k,ps,H,B,t,c,ht,d⟩
  have hh := height_zero d.1
  subst H
  have bound : k<133 := by
    apply Nat.lt_of_not_ge
    intro hk
    have le := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have cap := (AnchorDecode.decode c ht d).2.2.1
    have norm : AnchorDecode.norm witnessW 0=m witnessW := by decide +kernel
    rw [norm] at cap
    exact (Nat.not_lt_of_ge le)
      (Nat.lt_of_le_of_lt cap (by decide +kernel : m witnessW-1<9*2^133))
  have table : (List.range 97).all (fun n => AnchorDecode.reject witnessW 0 (36+n)) = true := by
    decide +kernel
  have low := (AnchorDecode.limits c).2.2.1
  have row := List.all_eq_true.mp table (k-36) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le low,AnchorDecode.necessary c ht d] at row
  contradiction

theorem witness_outside_baseline : ¬K16Rest28Q19EvenUnion.Candidate witness := by
  have ws (v : Nat) (eq : witness=a+ad*v) : v=witnessW := by
    unfold witness a ad at eq
    omega
  rintro (((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,prod,eq⟩)|⟨u,point,eq⟩)|⟨t,good,eq⟩)|⟨v,eq⟩)|⟨t,second,eq⟩)|⟨t,evenCut,eq⟩)
  · exact K16Rest28DirectEntryHUnion.outside_change witnessW (by decide +kernel) change
  · have hv := ws v eq
    subst v
    have hz := height_zero e
    subst H
    change root=1+4^0*B at e
    have rootEq : 1+3^0*B=root := by simpa only [Nat.pow_zero,Nat.one_mul] using e.symm
    rw [rootEq] at path
    have rel : QAutomaton.Rel ShadowDirect.start root (3*root-2) := by
      change ((3*root-2:Nat):Int)=3*(root:Int)-2
      have positive : 0<root := by decide +kernel
      omega
    exact noSynchronousMeeting _ (QAutomaton.meet rel path ok)
  · have hv := ws v eq
    subst v
    have hz := height_zero e
    subst H
    have residue : m witnessW%8388608=6195882 := by decide +kernel
    simp only [Nat.pow_zero,Nat.one_mul] at e rem
    omega

  · have hv := ws v eq
    subst v
    exact witness_outside_productive prod
  · have eqW := ws (Q19Mask.w u) eq
    have eu : u=207709 := by unfold Q19Mask.w witnessW at eqW; omega
    exact forbidden_old_point (eu ▸ point)

  · have eqW := ws (Q19Mask.w (Q19Alt.u t)) eq
    unfold Q19Alt.u Q19Mask.w witnessW at eqW
    omega
  · have h := congrArg (fun i : Nat => i%2048) eq
    dsimp only [witness,a,ad,K16PivotUnion.index,K16Q64.A,Prog.at] at h
    omega

  · have eqW := ws (Q19Mask.w (Q19Second.u t)) eq
    have et : t=12981 := by unfold Q19Second.u Q19Mask.w witnessW at eqW; omega
    exact (Q19Z1.disjoint 12981 witness_guard).1 (et ▸ second)
  · have eqW := ws (Q19Mask.w (Q19Second.u t)) eq
    have et : t=12981 := by unfold Q19Second.u Q19Mask.w witnessW at eqW; omega
    exact (Q19Z1.disjoint 12981 witness_guard).2 (et ▸ evenCut)

theorem witness_delta :
    LiveNow witness ∧ ¬K16Rest28Q19EvenUnion.Candidate witness ∧ Candidate witness :=
  (exact_delta_after_previous witness).mpr ⟨witness_extra,witness_outside_baseline⟩

end K16Rest28Q19Z1Union
