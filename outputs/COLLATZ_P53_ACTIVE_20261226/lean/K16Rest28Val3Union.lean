import ShadowVal3
import K16Rest28LowUnion

namespace K16Rest28Val3Union
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def Candidate (i : Nat) : Prop := K16Rest28LowUnion.Candidate i ∨ ShadowVal3.Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem val3Fresh (i : Nat) (h : ShadowVal3.Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨w,_,rfl⟩ := h
  exact K16Rest28Union.tripleFresh w

private theorem val3_phase {i : Nat} (h : ShadowVal3.Extra i) : i%2048=1021 := by
  obtain ⟨w,_,rfl⟩ := h
  unfold Rest28Shadow34.a Rest28Shadow34.ad
  omega

theorem retained (i : Nat) (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|heights)
  · exact K16Rest28LowUnion.retained i old off167 off1021 prev
  · exact off1021 (val3_phase heights)

private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega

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
    apply rem i live
    rintro ((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28LowUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28LowUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28LowUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28LowUnion.Candidate i ∧ Candidate i) ↔
      ShadowVal3.Extra i ∧ ¬K16Rest28LowUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|heights⟩
    · exact (out old).elim
    · exact ⟨heights,out⟩
  · rintro ⟨heights,out⟩
    exact ⟨(val3Fresh i heights).1,out,.inr heights⟩

private def witnessW : Nat := 47601229
private def witnessB : Nat := 922666332125075392014064013874231
def witness : Nat := Rest28Shadow34.a+Rest28Shadow34.ad*witnessW
def witnessRoot : Nat := 115333291515634424001758001734279

private theorem anchorsWitness {H B s : Nat}
    (e : Rest28Shadow34.m witnessW=1+4^H*B) (c : 3^H*B=8*s-1) :
    s=witnessRoot := by
  have b : Rest28Shadow34.m witnessW=1+4^0*witnessB := by decide +kernel
  have hs : 0<s := by
    by_cases hp : 0<s
    · exact hp
    have z : 3^H*B=0 := by omega
    have zero := (Nat.mul_eq_zero.mp z).resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    subst B
    simp only [Nat.mul_zero,Nat.add_zero] at e
    exact ((show Rest28Shadow34.m witnessW≠1 by decide +kernel) e).elim
  exact (Rest28Odd.anchors e c hs b (by decide +kernel) (by decide)).2.2

private theorem outsideAnchor {H B s : Nat} {b : MergeK16.Base} {xs : List MixedK16.Move}
    (e : Rest28Shadow34.m witnessW=1+4^H*B) (c : 3^H*B=8*s-1)
    (old : MergeK16.Derives b xs s) : False := by
  have hs := anchorsWitness e c
  have mod := Rest28Auto.root old
  rw [hs] at mod
  exact (show ¬(witnessRoot%256=219 ∨ witnessRoot%256=147) by decide) mod

private theorem cycles : ∀ k : Nat, orbit 1 k ≠ orbit 2 k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add,orbit_add,
      show orbit 1 1=2 by decide,show orbit 2 1=1 by decide]
    exact Ne.symm ih

theorem noSynchronousMeeting (k : Nat) :
    orbit witnessRoot k ≠ orbit (27*witnessRoot-1) k := by
  intro h
  have first : orbit witnessRoot 503=1 := by decide +kernel
  have second : orbit (27*witnessRoot-1) 503=2 := by decide +kernel
  by_cases hk : k≤503
  · have h' := congrArg (fun x => orbit x (503-k)) h
    change orbit (orbit witnessRoot k) (503-k) = orbit (orbit (27*witnessRoot-1) k) (503-k) at h'
    rw [←orbit_add,←orbit_add,show k+(503-k)=503 by omega,first,second] at h'
    contradiction
  · rw [show k=503+(k-503) by omega,orbit_add,orbit_add,first,second] at h
    exact cycles _ h

private def witnessParam : Nat := 1564307881885232530405788869

private theorem witnessDomain : ShadowVal3.Domain witnessW 0 witnessB witnessParam := by
  let k : Nat := 2164941002752525680185892818580
  let bs := ShadowQOdd.testTail
  obtain ⟨r,_,path⟩ :=
    QAutomaton.cylinder (true::bs) ShadowQOdd.start 59 1 533 9 (by decide) (by decide)
  have p0 : QAutomaton.Tracks ShadowQOdd.start (59+1*0) (533+9*0) (true::bs) :=
    ShadowQOdd.control.2
  obtain ⟨j,e⟩ := (path 0).mp p0
  have zr : r=0 := by omega
  subst r
  have pk := (path (128*k)).mpr ⟨k,by decide +kernel⟩
  have p : ShadowQOdd.Path bs (ShadowVal3.q.at witnessParam) := by
    unfold ShadowQOdd.Path
    rw [show ShadowVal3.q.at witnessParam=59+1*(128*k) by decide +kernel,
      show 9*(59+1*(128*k))+2=533+9*(128*k) by omega]
    exact pk
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,Or.inr (Or.inl ⟨bs,ShadowQOdd.control.1,p⟩)⟩

private theorem witnessExtra : ShadowVal3.Extra witness :=
  ⟨witnessW,⟨0,witnessB,witnessParam,witnessDomain⟩,rfl⟩

theorem witness_index : witness = 9546249871327029705815077393443154941 := by decide +kernel

private theorem outsideWitness : ¬K16Rest28LowUnion.Candidate witness := by
  have fresh := K16Rest28Union.tripleFresh witnessW
  have ph : witness%2048=1021 := by decide +kernel
  have ws (v : Nat) (e : witness=Rest28Shadow34.a+Rest28Shadow34.ad*v) : v=witnessW := by
    unfold witness Rest28Shadow34.a Rest28Shadow34.ad at e
    omega
  rintro (((((((((((((old|k|triple)|recursive)|varCut)|oddCut)|mixedCut)|mergeCut)|autoCut)|shadow)|heightCut)|sisterCut)|oddQ)|evenQ)|low)
  · exact fresh.2 old
  · have hk := k16_phase k
    omega
  · obtain ⟨v,⟨J,D,e,c⟩,eq⟩ := triple
    have hv := ws v eq
    subst v
    obtain ⟨_,p⟩ := Rest28Merge.embedVariable (VariableK16.Derives.base ((3^J*D)/16384))
    exact outsideAnchor e (by omega) (MergeK16.embed p)
  · obtain ⟨v,⟨J,n,D,t,_,e,c,d⟩,eq⟩ := recursive
    have hv := ws v eq
    subst v
    obtain ⟨_,p⟩ := Rest28Merge.embedVariable (Rest28Odd.embed d)
    exact outsideAnchor e c (MergeK16.embed p)
  · obtain ⟨v,⟨J,ls,D,t,_,e,c,d⟩,eq⟩ := varCut
    have hv := ws v eq
    subst v
    obtain ⟨_,p⟩ := Rest28Merge.embedVariable d
    exact outsideAnchor e c (MergeK16.embed p)
  · obtain ⟨v,⟨J,l,h,ls,D,t,e,c,d⟩,eq⟩ := oddCut
    have hv := ws v eq
    subst v
    obtain ⟨_,_,p⟩ := Rest28Merge.embedOdd d
    exact outsideAnchor e c (MergeK16.embed p)
  · obtain ⟨v,⟨J,b,ys,D,t,_,e,c,d⟩,eq⟩ := mixedCut
    have hv := ws v eq
    subst v
    exact outsideAnchor e c (MergeK16.embed d)
  · obtain ⟨v,⟨J,ys,D,t,e,c,d⟩,eq⟩ := mergeCut
    have hv := ws v eq
    subst v
    exact outsideAnchor e c d
  · obtain ⟨v,⟨J,bs,D,t,e,c,hp,_,_,_,_,track,hit⟩,eq⟩ := autoCut
    have hv := ws v eq
    subst v
    have s := anchorsWitness e c
    subst t
    exact noSynchronousMeeting _ (QAutomaton.meet (QAutomaton.initialRel hp) track hit)
  · exact (ShadowVal3.disjoint witnessExtra).2.2.2.2.2 shadow
  · exact (ShadowVal3.disjoint witnessExtra).2.2.2.2.1 heightCut
  · exact (ShadowVal3.disjoint witnessExtra).2.2.2.1 sisterCut
  · exact (ShadowVal3.disjoint witnessExtra).2.2.1 oddQ
  · exact (ShadowVal3.disjoint witnessExtra).2.1 evenQ
  · exact (ShadowVal3.disjoint witnessExtra).1 low

theorem witness_delta :
    LiveNow witness ∧ ¬K16Rest28LowUnion.Candidate witness ∧ Candidate witness :=
  (exact_delta_after_previous witness).mpr ⟨witnessExtra,outsideWitness⟩

end K16Rest28Val3Union
