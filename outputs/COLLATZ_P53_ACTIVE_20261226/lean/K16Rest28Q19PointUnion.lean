import Q19Point
import AnchorDecode
import K16Rest28ProductiveUnion

namespace K16Rest28Q19PointUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def Extra (i : Nat) : Prop := ∃ u, Q19Point.Guard u ∧ i=Q19Mask.org u

def Candidate (i : Nat) : Prop := K16Rest28ProductiveUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨u,g,rfl⟩ := h
  exact ⟨(Q19Point.result u g).1,(Q19Point.result u g).2.1⟩

private theorem residue (w : Nat) : (a+ad*w)%27=24 := by
  unfold a ad
  omega

private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega

theorem candidate_support (i : Nat) :
    Candidate i → K17FirstTwo.Candidate i ∨ i%2048=167 ∨ i%27=24 := by
  rintro ((((((((((((((((((old|kk|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨u,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|(⟨w,_,rfl⟩|⟨w,_,rfl⟩))|⟨w,_,rfl⟩)|⟨u,_,rfl⟩) <;>
    first
    | exact .inl old
    | exact .inr (.inl (k16_phase kk))
    | exact .inr (.inr (residue _))

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off27 : i%27≠24) : ¬Candidate i := by
  intro h
  rcases candidate_support i h with h|h|h
  · exact old h
  · exact off167 h
  · exact off27 h

theorem retained_first (u : Nat) (old : ¬K17FirstTwo.Candidate (Q19Mask.firstP.at u)) :
    ¬Candidate (Q19Mask.firstP.at u) := by
  apply retained old <;> dsimp only [Q19Mask.firstP,Prog.at] <;> omega

theorem retained_mid (u : Nat) (old : ¬K17FirstTwo.Candidate (Q19Mask.mid.at u)) :
    ¬Candidate (Q19Mask.mid.at u) := by
  apply retained old <;> dsimp only [Q19Mask.mid,Prog.at] <;> omega

set_option maxHeartbeats 1500000 in
private theorem last_off167 (u : Nat) (guard : Q19Point.Guard u) :
    Q19Mask.lastP.at u%2048≠167 := by
  rcases guard with old|point
  · have off : u%64≠49 := by
      intro h
      rcases old with exactRows|affine
      · rw [h] at exactRows
        exact (show 49 ∉ Q19Exact.classes by decide +kernel) exactRows
      · rw [h] at affine
        unfold Q19Aff.allow at affine
        omega
    intro phase
    have low : Q19Mask.lastP.at u%128=39 := by
      rw [← Nat.mod_mod_of_dvd _ (show 128∣2048 by decide),phase]
    dsimp only [Q19Mask.lastP,Prog.at] at low
    rw [Nat.add_mod, Nat.mul_mod] at low
    change (65 + (70*(u%128))%128)%128=39 at low
    have mod : (35*u+13)%64=0 := by omega
    obtain ⟨v,e⟩ := Nat.dvd_of_mod_eq_zero mod
    have form : u+143=64*(11*v-6*u) := by
      have le : 6*u≤11*v := by omega
      omega
    exact off (by omega)
  · have h := Q19Exact.notPhase (p:=Q19Point.pt (Q19Mask.lastP.at u)) (n:=167) 0
        point.1.2.2.2.1.2.2.2.1
    simpa [Q19Point.pt,Prog.at] using h

theorem retained_last (u : Nat) (guard : Q19Point.Guard u)
    (old : ¬K17FirstTwo.Candidate (Q19Mask.lastP.at u)) :
    ¬Candidate (Q19Mask.lastP.at u) := by
  apply retained old (last_off167 u guard)
  dsimp only [Q19Mask.lastP,Prog.at]
  omega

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
    by_cases q19 : Extra i
    · obtain ⟨u,g,rfl⟩ := q19
      exact Q19Point.transfer u g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro ((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28ProductiveUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28ProductiveUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28ProductiveUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28ProductiveUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28ProductiveUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩

def witnessW : Nat := 19
def witness : Nat := a+ad*witnessW
private def root : Nat := m witnessW

theorem witness_index :
    witness = 3979383104609771464951003966461 :=
  by decide +kernel

theorem witness_guard : Q19Point.Guard 0 :=
  Or.inl (Or.inl (by decide +kernel))

private theorem witness_extra : Extra witness :=
  ⟨0,witness_guard,by decide +kernel⟩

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
  have first : orbit root 518=2 := by decide +kernel
  have second : orbit (3*root-2) 518=1 := by decide +kernel
  by_cases hk : k≤518
  · have h' := congrArg (fun x => orbit x (518-k)) h
    change orbit (orbit root k) (518-k) = orbit (orbit (3*root-2) k) (518-k) at h'
    rw [←orbit_add,←orbit_add,show k+(518-k)=518 by omega,first,second] at h'
    contradiction
  · rw [show k=518+(k-518) by omega,orbit_add,orbit_add,first,second] at h
    exact cycles _ h.symm

private theorem height_zero {H B : Nat} (e : m witnessW=1+4^H*B) : H=0 := by
  have hp : m witnessW%2=0 := by decide +kernel
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

theorem witness_outside_baseline : ¬K16Rest28ProductiveUnion.Candidate witness := by
  have ws (v : Nat) (eq : witness=a+ad*v) : v=witnessW := by
    unfold witness a ad at eq
    omega
  rintro ((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,prod,eq⟩)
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
    exact (AnchorDecode.liveBlock witnessW (by decide)).2.2 prod

theorem witness_delta :
    LiveNow witness ∧ ¬K16Rest28ProductiveUnion.Candidate witness ∧ Candidate witness :=
  (exact_delta_after_previous witness).mpr ⟨witness_extra,witness_outside_baseline⟩

end K16Rest28Q19PointUnion
