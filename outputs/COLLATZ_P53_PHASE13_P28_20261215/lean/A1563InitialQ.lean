import CollatzResidualBase0Rank0A11797

namespace A1563InitialQ

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0A111431 (Outside)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Q (l : Nat) : Nat := 65807675665483609627 + 2^79*l
def Z (l : Nat) : Nat := 14873716466177667 + 2^13*3^34*l
def HitQ (i : Nat) : Prop := ∃ l, i=Q l
def OutsideQ : Prop :=
  Outside (fun i => (A11OrderedRestoration.JointHit i ∨ A797Prelude.Phase797 i) ∨ HitQ i)

theorem q_phase (l : Nat) : Q l%2048=1563 := by
  unfold Q
  simp only [Nat.reducePow]
  omega

theorem z_phase (l : Nat) : Z l%8192=5763 ∧ Z l%2048=1667 ∧ Z l%27=24 := by
  unfold Z
  simp only [Nat.reducePow]
  omega

theorem support {i : Nat} (hit : HitQ i) : i%2048=1563 := by
  obtain ⟨l,rfl⟩ := hit
  exact q_phase l

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) :
    ¬CollatzResidualBase0Rank0Cylinder45.Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

/-- A pointwise consumer for this source only. The new exterior never pays itself. -/
theorem payZ (rem : OutsideQ) (l : Nat) : Transfer (Z l) := by
  obtain ⟨h8192,h2048,h27⟩ := z_phase l
  have odd : Z l%2=1 := by omega
  have ternary : Z l%3≠2 := by omega
  have no54 : Z l%54≠9 := by omega
  have reserve : Z l%8192≠8191 := by omega
  have no15 : Z l%32≠15 := by omega
  have no17 : Z l%32≠17 := by omega
  have no45 : Z l%196608≠45 := by omega
  have no103 : Z l%128≠103 := by omega
  have no443 : Z l%2048≠443 := by omega
  have no205 : Z l%256≠205 := by omega
  have no343 : Z l%512≠343 := by omega
  have noR38 : ¬A1563R38.Hit (Z l) := by
    intro hit
    have h := A1563R38.support hit
    omega
  have noJoint : ¬A11OrderedRestoration.JointHit (Z l) := by
    intro hit
    rcases hit with hit | hit
    · have h := CollatzResidualBase0Rank0A111431.support hit
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at hit
      omega
  have no797 : ¬A797Prelude.Phase797 (Z l) := by
    unfold A797Prelude.Phase797
    omega
  have noQ : ¬HitQ (Z l) := by
    intro hit
    have h := support hit
    omega
  by_cases neighbor : Fusion701Pruned.NeighborGuard (Z l)
  · rcases neighbor with ⟨c,k,d,eq,book,phase⟩ | ⟨c,k,d,eq,book,phase⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable c k d book phase).mp
  by_cases direct : Base0Direct27.Direct (Z l)
  · exact Base0Direct27.transfer _ direct
  by_cases favorable : CollatzResidualBase0Rank0A11Favorable.Removed (Z l)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved favorable
  have eligible : Eligible0 (Z l) := by
    refine ⟨?_,?_,neighbor⟩
    · rintro ⟨k,eq⟩
      omega
    · rintro ⟨k,eq⟩
      omega
  have no58 : ¬Base0Corte58Q12.Removed58 (Z l) :=
    fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  have prior := A7971387.priorNo54 (Z l) odd eligible no15 direct
    no45 no103 no54 no58
  apply rem (Z l) prior favorable no443 no205 no343 noR38
  intro hit
  rcases hit with old | new
  · rcases old with joint | phase
    · exact noJoint joint
    · exact no797 phase
  · exact noQ new

theorem books (l : Nat) :
    Path (X (Q l)) 66 (X (Z l)) 34 15511645512457218965
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOEOEEEEOEE" ∧
    Path (Y (Q l)) 66 (Y (Z l)) 34 287145407838392050475
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOEEEOOOOEO" := by
  constructor
  · have book : Path 197423026996450828883 66 44621149398533003 34
        15511645512457218965
        "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOEOEEEEOEE" := by
      unfold Path
      decide +kernel
    rw [show X (Q l)=197423026996450828883+1813388729421943762059264*l by
      unfold X Q; simp only [Nat.reducePow]; omega]
    rw [show X (Z l)=44621149398533003+409858417451005599744*l by
      unfold X Z; simp only [Nat.reducePow]; omega]
    exact liftAffine (z:=24576) book (by decide) (by decide) l
  · have book : Path 1776807242968057459949 66 401590344586797029 34
        287145407838392050475
        "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOEEEOOOOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (Q l)=1776807242968057459949+16320498564797493858533376*l by
      unfold Y Q; simp only [Nat.reducePow]; omega]
    rw [show Y (Z l)=401590344586797029+3688725757059050397696*l by
      unfold Y Z; simp only [Nat.reducePow]; omega]
    exact liftAffine (z:=221184) book (by decide) (by decide) l

theorem transferFamily (rem : OutsideQ) (l : Nat) : Transfer (Q l) := by
  obtain ⟨bx,byBook⟩ := books l
  intro hx
  have left := converges_shift (X (Q l)) 66
  have right := converges_shift (Y (Q l)) 66
  rw [bx.1] at left
  rw [byBook.1] at right
  exact right.mp (payZ rem l (left.mpr hx))

theorem restore (rem : OutsideQ) : CollatzResidualBase0Rank0A11797.Remaining0 := by
  intro i prior favorable no443 no205 no343 noR38 notOld
  by_cases hit : HitQ i
  · obtain ⟨l,rfl⟩ := hit
    exact transferFamily rem l
  · exact rem i prior favorable no443 no205 no343 noR38
      (fun h => h.elim notOld hit)

theorem remaining_iff :
    CollatzResidualBase0Rank0A11797.Remaining0 ↔ OutsideQ := by
  constructor
  · exact A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h)
  · exact restore

private theorem bankAnchor {i s : Nat} (row : A11Favorable.Bank i s)
    (hi : i=Q 0) : s+1=70274114590045241337 := by
  change i=65807675665483609627 at hi
  cases row <;> unfold A11Favorable.a at hi <;> omega

private theorem prefixBad {i s : Nat} {b : Bool} (hr : i%2048=1563)
    (p : Base0Direct27.Prefix i s b) : False := by
  cases p <;> omega

theorem freshQ0 :
    A11OrderedRestoration.Admitted (Q 0) ∧
    ¬A11OrderedRestoration.JointHit (Q 0) ∧
    ¬A797Prelude.Phase797 (Q 0) ∧ HitQ (Q 0) := by
  have odd : Q 0%2=1 := by decide
  have el : Eligible0 (Q 0) := by
    refine ⟨?_,?_,?_⟩
    · have h : (Q 0+1)%3≠0 := by decide
      exact fun hit => h (Nat.dvd_iff_mod_eq_zero.mp hit)
    · have h : (Q 0+1)%8192≠0 := by decide
      exact fun hit => h (Nat.dvd_iff_mod_eq_zero.mp hit)
    · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> unfold Q at eq <;> omega
  have noDirect : ¬Base0Direct27.Direct (Q 0) := by
    rintro ⟨_,_,_,_,p,_,_,_⟩
    exact prefixBad (q_phase 0) p
  have no58 : ¬Base0Corte58Q12.Removed58 (Q 0) := by
    intro hit
    have h := Base0Corte58Q12.removed58Phase hit
    unfold Q at h
    omega
  have prior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted (Q 0) :=
    A7971387.priorNo54 (Q 0) odd el (by decide) noDirect
      (by decide) (by decide) (by decide) no58
  have noFavor : ¬CollatzResidualBase0Rank0A11Favorable.Removed (Q 0) := by
    rintro ⟨_,_,s,h,u,row,entry,oddU,phase⟩
    rw [bankAnchor row rfl] at entry
    have pe : 2^h*u=2^0*70274114590045241337 :=
      entry.symm.trans (by decide)
    have he := Base0K1L15.uniqueOddPow h 0 u 70274114590045241337
      oddU (by decide) pe
    subst h
    have ue : u=70274114590045241337 := by
      simpa only [Nat.pow_zero, Nat.one_mul] using pe
    subst u
    exact (by decide : (3^0*70274114590045241337:Nat)%4≠3) phase
  have noR38 : ¬A1563R38.Hit (Q 0) := by
    rintro ⟨t,eq,_⟩
    unfold A1563History.seed Q at eq
    omega
  have noJoint : ¬A11OrderedRestoration.JointHit (Q 0) := by
    intro hit
    rcases hit with hit | hit
    · have h := CollatzResidualBase0Rank0A111431.support hit
      have hq := q_phase 0
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at hit
      have hq := q_phase 0
      omega
  have admit : A11OrderedRestoration.Admitted (Q 0) :=
    ⟨prior,noFavor,by decide,by decide,by decide,noR38⟩
  exact ⟨admit,noJoint,by unfold A797Prelude.Phase797; decide,⟨0,rfl⟩⟩

end A1563InitialQ
