import A1563Q37Retire

namespace CollatzResidualBase0Rank0A1563P28Q37

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open A1563Clock (Live Hit Reserve)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 1000000

def Old (i : Nat) : Prop := A1563J49.Old i ∨ A1563J49.Family i

def P28 (i : Nat) : Prop :=
  ∃ t h d : Nat, i = A1563P28Chain119.a t ∧ 3 ≤ h ∧
    A1563P28Chain119.B t = 2^h*d ∧ 2^112 ∣ d+1

def Added (i : Nat) : Prop := P28 i ∨ A1563Q37.Family i

def Remaining0 : Prop := Outside (fun i => Old i ∨ Added i)

theorem disjoint {i : Nat} (p28 : P28 i) : ¬A1563Q37.Family i := by
  intro q37
  obtain ⟨t,h,d,et,hh,hb,hd⟩ := p28
  obtain ⟨v,ev⟩ := q37
  have p : i % 8388608 = 4503067 := by
    rw [et]
    unfold A1563P28Chain119.a
    simp [Nat.add_mod, Nat.mul_mod]
  have q : i % 8388608 = 308763 := by
    rw [ev]
    unfold A1563Q37.a
    simp [Nat.add_mod, Nat.mul_mod]
  omega

theorem reserve_of_remaining (rem : Remaining0) : Reserve := by
  refine A11OrderedRestoration.restrictOutside ?_ rem
  intro i h
  rcases h with (((core | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49) | (p28 | q37)
  · exact Or.inl core
  · exact Or.inr (A1563Clock.support hit)
  · exact Or.inr (A1563Cut47.support row)
  · exact Or.inr (A1563H4.support h4)
  · exact Or.inr (A1563Cut36.support h36)
  · exact Or.inr (A1563Cut34.support p34)
  · exact Or.inr (A1563P53J33Adapter.support j33)
  · exact Or.inr (A1563J49.support j49)
  · obtain ⟨t,h,d,rfl,hh,hb,hd⟩ := p28
    exact Or.inr (A1563P28Chain119.support t)
  · exact Or.inr (A1563Q37.support q37)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0A1563J49.Remaining0 := by
  have reserve := reserve_of_remaining rem
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases added : Added i
  · rcases added with p28 | q37
    · obtain ⟨t,h,d,rfl,hh,hb,hd⟩ := p28
      exact A1563P28Chain112.transferFamily reserve t h d hh hb hd
    · obtain ⟨v,rfl⟩ := q37
      exact A1563Q37.transferFamily reserve v
  · exact rem i prior nf n443 n205 n343 n38 (fun h => h.elim notOld added)

theorem remaining_iff : CollatzResidualBase0Rank0A1563J49.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A1563J49.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬Old i ∧ (Old i ∨ Added i)) ↔ Live i ∧ ¬Old i ∧ Added i := by
  constructor
  · rintro ⟨hl, old, joint⟩
    exact ⟨hl, old, joint.resolve_left old⟩
  · rintro ⟨hl, old, added⟩
    exact ⟨hl, old, Or.inr added⟩

private theorem noPrefix1563 {i v : Nat} {rev : Bool}
    (phase : i%2048=1563) (pre : Base0Direct27.Prefix i v rev) : False := by
  cases pre <;> omega

private theorem bank_phase {i j : Nat} (hi : i%8192=5659)
    (row : A11Favorable.Bank i j) : (j+1)%4=1 := by
  cases row <;> unfold A11Favorable.a at hi <;> omega

private theorem priorQ37Witness : Live (A1563Q37.a 0) ∧ ¬Old (A1563Q37.a 0) := by
  have phase : A1563Q37.a 0%2048=1563 := by decide
  have hi : A1563Q37.a 0%8192=5659 := by decide
  have eligible : Eligible0 (A1563Q37.a 0) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨b,e⟩; unfold A1563Q37.a at e; omega
    · rintro ⟨b,e⟩; unfold A1563Q37.a at e; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;>
        (unfold A1563Q37.a at e; omega)
  have direct : ¬Base0Direct27.Direct (A1563Q37.a 0) := by
    rintro ⟨v,rev,h,c,pre,entry,odd,good⟩
    exact noPrefix1563 phase pre
  have no58 : ¬Base0Corte58Q12.Removed58 (A1563Q37.a 0) := by
    intro hit
    have hp := Base0Corte58Q12.removed58Phase hit
    unfold A1563Q37.a at hp
    omega
  have prior := A7971387.priorNo54 (A1563Q37.a 0) (by decide)
    eligible (by decide) direct (by decide) (by decide) (by decide) no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed (A1563Q37.a 0) := by
    rintro ⟨_,_,j,h,u,row,entry,odd,good⟩
    have residue := bank_phase hi row
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry good; omega
    | succ h =>
        rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
        omega
  have n38 : ¬A1563R38.Hit (A1563Q37.a 0) := by
    rintro ⟨u,eq,_⟩
    unfold A1563History.seed A1563Q37.a at eq
    omega
  have nj : ¬JointHit (A1563Q37.a 0) := by
    rintro (h|h)
    · have hp := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at h
      omega
  have live : Live (A1563Q37.a 0) :=
    ⟨⟨prior,notFav,by omega,by omega,by omega,n38⟩,nj,
      by unfold Phase797; omega⟩
  have n36 : ¬A1563Cut36.Family (A1563Q37.a 0) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut36.a A1563Q37.a at eq
    omega
  have n47 : ¬A1563Cut47.Row (A1563Q37.a 0) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut47.a A1563Q37.a at eq
    omega
  have n4 : ¬A1563H4.Family (A1563Q37.a 0) :=
    fun h => n36 (A1563Cut36.includesFamily h)
  have nh : ¬Hit (A1563Q37.a 0) := fun h => n4 (A1563H4.includesHit h)
  have n34 : ¬A1563Cut34.Family (A1563Q37.a 0) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut34.a A1563Q37.a at eq
    omega
  have n33 : ¬A1563P53J33Adapter.Family (A1563Q37.a 0) := by
    rintro ⟨u,eq⟩
    unfold P53J33.a A1563Q37.a at eq
    omega
  have n49 : ¬A1563J49.Family (A1563Q37.a 0) := by
    rintro ⟨v,eq⟩
    unfold A1563J49.a A1563Q37.a at eq
    omega
  refine ⟨live,?_⟩
  rintro (old49 | new49)
  case inr => exact n49 new49
  revert old49
  rintro ((old | (((hit | row) | h4) | h36)) | (p34 | j33))
  · rcases old with joint | p797
    · exact nj joint
    · exact live.2.2 p797
  · exact nh hit
  · exact n47 row
  · exact n4 h4
  · exact n36 h36
  · exact n34 p34
  · exact n33 j33

theorem freshQ37 : Live (A1563Q37.a 0) ∧ ¬Old (A1563Q37.a 0) ∧ Added (A1563Q37.a 0) :=
  ⟨priorQ37Witness.1, priorQ37Witness.2, Or.inr ⟨0,rfl⟩⟩

theorem freshP28 :
    Live (A1563P28Chain119.a A1563P28Chain112.testT) ∧
    ¬Old (A1563P28Chain119.a A1563P28Chain112.testT) ∧
    Added (A1563P28Chain119.a A1563P28Chain112.testT) :=
  ⟨A1563P28Chain112.pendingJ49.1, A1563P28Chain112.pendingJ49.2,
    Or.inl ⟨_,3,_,rfl,by decide,A1563P28Chain112.testGuard.1,A1563P28Chain112.testGuard.2.2.1⟩⟩

theorem pending3 : Live 3 ∧ ¬(Old 3 ∨ Added 3) := by
  obtain ⟨hl,noOld⟩ := CollatzResidualBase0Rank0A1563J49.pending3
  refine ⟨hl,?_⟩
  rintro (old | p28 | q37)
  · exact noOld old
  · obtain ⟨t,h,d,e,hh,hb,hd⟩ := p28
    have phase := A1563P28Chain119.support t
    omega
  · exact (by decide : (3 : Nat)%2048≠1563) (A1563Q37.support q37)

end CollatzResidualBase0Rank0A1563P28Q37
