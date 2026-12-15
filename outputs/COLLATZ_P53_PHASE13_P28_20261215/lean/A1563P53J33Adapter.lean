import CollatzResidualBase0Rank0A1563Cut36
import P53J33

namespace A1563P53J33Adapter

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open A1563Clock (Reserve Hit)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def Family (i : Nat) : Prop := ∃ n, i=P53J33.a n

theorem support {i : Nat} (h : Family i) : i%2048=1563 := by
  obtain ⟨n,rfl⟩ := h
  unfold P53J33.a
  omega

theorem sourcePhases (n : Nat) :
    P53J33.s n%2048=1047 ∧ P53J33.s n%54=39 ∧
    P53J33.u n%2048=979 ∧ P53J33.u n%54=51 := by
  obtain ⟨hs,hs54,hu,hu54⟩ := P53J33.residues n
  omega

private theorem step_eq (x : Nat) :
    P53MixedReturns.step x = TerrasClock.shortcut x := by
  unfold P53MixedReturns.step TerrasClock.shortcut
  by_cases h : x%2=0
  · have hh : x%2≠1 := by omega
    rw [if_pos h,if_neg hh]
  · have hh : x%2=1 := by omega
    rw [if_neg h,if_pos hh]

theorem walk_orbit (k x : Nat) :
    P53MixedReturns.walk k x = orbit x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1=k+1 by rfl, P53MixedReturns.walk_add]
    change P53MixedReturns.step (P53MixedReturns.walk k x) = orbit x (k+1)
    rw [ih,step_eq,orbit_succ]

theorem conv_iff (x : Nat) : P53J33.Conv x ↔ Converges x := by
  change (∃ k, P53MixedReturns.walk k x=1) ↔ (∃ k, orbit x k=1)
  simp only [walk_orbit]

theorem first_iff (x t : Nat) :
    P53MixedReturns.First x t ↔ A1563Clock.First x t := by
  unfold P53MixedReturns.First A1563Clock.First
  simp only [walk_orbit]

theorem transfer_iff (i : Nat) :
    P53J33.Transfer i ↔ Transfer i := by
  unfold P53J33.Transfer CollatzCharacterBridge.CoberturaInverted.Transfer
  simp only [P53J33.X,P53J33.Y,
    CollatzCharacterBridge.CoberturaInverted.X,
    CollatzCharacterBridge.CoberturaInverted.Y,conv_iff]

def Old (i : Nat) : Prop :=
  (JointHit i ∨ Phase797 i) ∨
    (((Hit i ∨ A1563Cut47.Row i) ∨ A1563H4.Family i) ∨ A1563Cut36.Family i)

def LocalExterior : Prop := Outside (fun i => Old i ∨ Family i)

theorem reserve_of_local (rem : LocalExterior) : Reserve := by
  refine A11OrderedRestoration.restrictOutside ?_ rem
  intro i h
  rcases h with (old | (((hit | row) | h4) | h36)) | h53
  · exact Or.inl old
  · exact Or.inr (A1563Clock.support hit)
  · exact Or.inr (A1563Cut47.support row)
  · exact Or.inr (A1563H4.support h4)
  · exact Or.inr (A1563Cut36.support h36)
  · exact Or.inr (support h53)

private theorem source_admitted {i : Nat}
    (phase : i%2048=1047 ∨ i%2048=979)
    (phase54 : i%54=39 ∨ i%54=51) (direct : ¬Base0Direct27.Direct i) :
    A11OrderedRestoration.Admitted i := by
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨v,e⟩; omega
    · rintro ⟨v,e⟩; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;> omega
  have no58 : ¬Base0Corte58Q12.Removed58 i := by
    intro hit
    have hp := Base0Corte58Q12.removed58Phase hit
    omega
  have prior := A7971387.priorNo54 i (by omega) eligible (by omega)
    direct (by omega) (by omega) (by omega) no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
    rintro ⟨_,_,s,h,u,row,entry,odd,good⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega
  refine ⟨prior,notFav,by omega,by omega,by omega,?_⟩
  intro hit
  have hp := A1563R38.support hit
  omega

private theorem source_outside {i : Nat}
    (phase : i%2048=1047 ∨ i%2048=979) : ¬(Old i ∨ Family i) := by
  rintro (h | h53)
  · rcases h with (joint | p797) | (((hit | row) | h4) | h36)
    · rcases joint with h1431 | rows
      · have hp := CollatzResidualBase0Rank0A111431.support h1431
        omega
      · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
          A11OrderedRestoration.Row1387 at rows
        omega
    · unfold Phase797 at p797
      omega
    · have hp := A1563Clock.support hit
      omega
    · have hp := A1563Cut47.support row
      omega
    · have hp := A1563H4.support h4
      omega
    · have hp := A1563Cut36.support h36
      omega
  · have hp := support h53
    omega

theorem paySource (rem : LocalExterior) (i : Nat)
    (phase : i%2048=1047 ∨ i%2048=979)
    (phase54 : i%54=39 ∨ i%54=51)
    (direct : ¬Base0Direct27.Direct i) : Transfer i := by
  obtain ⟨prior,notFav,n443,n205,n343,n38⟩ :=
    source_admitted phase phase54 direct
  exact rem i prior notFav n443 n205 n343 n38 (source_outside phase)

private theorem noPrefixS {i v : Nat} {rev : Bool}
    (hp : i%2048=1047) (pre : Base0Direct27.Prefix i v rev) : False := by
  cases pre <;> omega

theorem noDirectS (n : Nat) : ¬Base0Direct27.Direct (P53J33.s n) := by
  rintro ⟨v,rev,h,c,pre,entry,odd,good⟩
  exact noPrefixS (sourcePhases n).1 pre

private theorem noDirectU_generic {i : Nat}
    (hp : i%2048=979) (hu : i%128=83) : ¬Base0Direct27.Direct i := by
  rintro ⟨v,rev,h,c,pre,entry,odd,good⟩
  cases pre <;> try omega
  case r05_19 q =>
    have hq : q%4=2 := by omega
    have hv : (50+81*q+1)%4=1 := by omega
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry good; omega
    | succ h =>
        rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
        omega

theorem noDirectU (n : Nat) : ¬Base0Direct27.Direct (P53J33.u n) := by
  exact noDirectU_generic (sourcePhases n).2.2.1
    (by unfold P53J33.u; omega)

theorem sourceS (rem : LocalExterior) (n : Nat) : Transfer (P53J33.s n) := by
  have hp := sourcePhases n
  exact paySource rem _ (Or.inl hp.1) (Or.inl hp.2.1) (noDirectS n)

theorem sourceU (rem : LocalExterior) (n : Nat) : Transfer (P53J33.u n) := by
  have hp := sourcePhases n
  exact paySource rem _ (Or.inr hp.2.2.1) (Or.inr hp.2.2.2) (noDirectU n)

theorem transferFamily (rem : LocalExterior) (n : Nat) :
    Transfer (P53J33.a n) := by
  apply (transfer_iff _).mp
  exact P53J33.conditional_transfer n
    ((transfer_iff _).mpr (sourceS rem n))
    ((transfer_iff _).mpr (sourceU rem n))

theorem debit80 (n t : Nat)
    (h : A1563Clock.First (X (P53J33.a n)) t) :
    ∃ r, A1563Clock.First (X (P53J33.s n)) r ∧ t=r+80 := by
  have hp : P53MixedReturns.First (P53J33.X (P53J33.a n)) t :=
    (first_iff _ _).mpr h
  obtain ⟨r,hr,eq⟩ := P53J33.debit80 n t hp
  exact ⟨r,(first_iff _ _).mp hr,eq⟩

theorem restore (rem : LocalExterior) : A1563Cut36.LocalExterior := by
  intro i prior notFav n443 n205 n343 n38 notOld
  by_cases hit : Family i
  · obtain ⟨n,rfl⟩ := hit
    exact transferFamily rem n
  · exact rem i prior notFav n443 n205 n343 n38 (by
      rintro (old | fresh)
      · exact notOld old
      · exact hit fresh)

theorem local_iff : A1563Cut36.LocalExterior ↔ LocalExterior :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h),restore⟩

theorem reserve_via_parent (rem : LocalExterior) : Reserve :=
  A1563Cut36.reserve_of_local (restore rem)

private theorem noPrefix1563 {i v : Nat} {rev : Bool}
    (phase : i%2048=1563) (pre : Base0Direct27.Prefix i v rev) : False := by
  cases pre <;> omega

private theorem bank_phase {i s : Nat} (hi : i%8192=5659)
    (row : A11Favorable.Bank i s) : (s+1)%4=1 := by
  cases row <;> unfold A11Favorable.a at hi <;> omega

def Gain (i : Nat) : Prop := A1563Clock.Live i ∧ ¬Old i ∧ Family i

theorem fresh0 : Gain (P53J33.a 0) := by
  have phase : P53J33.a 0%2048=1563 := by decide
  have hi : P53J33.a 0%8192=5659 := by decide
  have eligible : Eligible0 (P53J33.a 0) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨v,e⟩; unfold P53J33.a at e; omega
    · rintro ⟨v,e⟩; unfold P53J33.a at e; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;>
        (unfold P53J33.a at e; omega)
  have direct : ¬Base0Direct27.Direct (P53J33.a 0) := by
    rintro ⟨v,rev,h,c,pre,entry,odd,good⟩
    exact noPrefix1563 phase pre
  have no58 : ¬Base0Corte58Q12.Removed58 (P53J33.a 0) := by
    intro hit
    have hp := Base0Corte58Q12.removed58Phase hit
    unfold P53J33.a at hp
    omega
  have prior := A7971387.priorNo54 (P53J33.a 0) (by decide)
    eligible (by decide) direct (by decide) (by decide) (by decide) no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed (P53J33.a 0) := by
    rintro ⟨_,_,s,h,u,row,entry,odd,good⟩
    have residue := bank_phase hi row
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry good; omega
    | succ h =>
        rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
        omega
  have n38 : ¬A1563R38.Hit (P53J33.a 0) := by
    rintro ⟨t,eq,_⟩
    unfold A1563History.seed P53J33.a at eq
    omega
  have nj : ¬JointHit (P53J33.a 0) := by
    rintro (h|h)
    · have hp := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at h
      omega
  have live : A1563Clock.Live (P53J33.a 0) :=
    ⟨⟨prior,notFav,by omega,by omega,by omega,n38⟩,nj,
      by unfold Phase797; omega⟩
  have n36 : ¬A1563Cut36.Family (P53J33.a 0) := by
    rintro ⟨t,eq⟩
    unfold A1563Cut36.a P53J33.a at eq
    omega
  have n47 : ¬A1563Cut47.Row (P53J33.a 0) := by
    rintro ⟨t,eq⟩
    unfold A1563Cut47.a P53J33.a at eq
    omega
  have n4 : ¬A1563H4.Family (P53J33.a 0) :=
    fun h => n36 (A1563Cut36.includesFamily h)
  have nh : ¬Hit (P53J33.a 0) := fun h => n4 (A1563H4.includesHit h)
  refine ⟨live,?_,⟨0,rfl⟩⟩
  rintro (old | (((hit | row) | h4) | h36))
  · rcases old with joint | p797
    · exact nj joint
    · exact live.2.2 p797
  · exact nh hit
  · exact n47 row
  · exact n4 h4
  · exact n36 h36

end A1563P53J33Adapter
