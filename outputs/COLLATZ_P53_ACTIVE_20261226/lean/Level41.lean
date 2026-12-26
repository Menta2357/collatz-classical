import CollatzResidualBase0Rank0P53Level42

namespace Level41
open RankedUnion
open SixGate (Base guardedSource sep OldPhase)
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Base42 (i : Nat) := Blind2.Removed i ∨ Adapt2065.Level42 i


def a0 (t : Nat) := 1020031160299843366160401+4080124641199373464633344*t


theorem live_a0 (t : Nat) : LiveNow (a0 t) ∧ ¬Base (a0 t) := by
  unfold a0
  apply guardedSource 1020031160299843366160401 4080124641199373464633344 17 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 1020031160299843366160401+4080124641199373464633344*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 1020031160299843366160401+4080124641199373464633344*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def b0 (t : Nat) := 124354079842912513818873+497416319371650055274496*t


theorem live_b0 (t : Nat) : LiveNow (b0 t) ∧ ¬Base (b0 t) := by
  unfold b0
  apply guardedSource 124354079842912513818873 497416319371650055274496 249 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 124354079842912513818873+497416319371650055274496*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 124354079842912513818873+497416319371650055274496*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_b0 (t : Nat) : NewDown (a0 t) (b0 t) :=
  AutoRank.sound weights522 ⟨1020031160299843366160401,4080124641199373464633344,124354079842912513818873,497416319371650055274496⟩ (by decide +kernel) t

theorem available_b0 (t : Nat) : LiveNow (b0 t) ∧ ¬Base42 (b0 t) := by
  have hl := live_b0 t
  refine ⟨hl.1, ?_⟩
  rintro (old | lev)
  · exact hl.2 (Or.inl old)
  · obtain ⟨k,eq⟩ := lev
    unfold b0 at eq
    omega

def a1 (t : Nat) := 3060093480899530098477073+4080124641199373464633344*t


theorem live_a1 (t : Nat) : LiveNow (a1 t) ∧ ¬Base (a1 t) := by
  unfold a1
  apply guardedSource 3060093480899530098477073 4080124641199373464633344 17 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 3060093480899530098477073+4080124641199373464633344*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 3060093480899530098477073+4080124641199373464633344*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def b1 (t : Nat) := 163573759677758938546297+218098346237011918061568*t


theorem live_b1 (t : Nat) : LiveNow (b1 t) ∧ ¬Base (b1 t) := by
  unfold b1
  apply guardedSource 163573759677758938546297 218098346237011918061568 121 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 163573759677758938546297+218098346237011918061568*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 163573759677758938546297+218098346237011918061568*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_b1 (t : Nat) : NewDown (a1 t) (b1 t) :=
  AutoRank.sound weights522 ⟨3060093480899530098477073,4080124641199373464633344,163573759677758938546297,218098346237011918061568⟩ (by decide +kernel) t

theorem available_b1 (t : Nat) : LiveNow (b1 t) ∧ ¬Base42 (b1 t) := by
  have hl := live_b1 t
  refine ⟨hl.1, ?_⟩
  rintro (old | lev)
  · exact hl.2 (Or.inl old)
  · obtain ⟨k,eq⟩ := lev
    unfold b1 at eq
    omega

def c1 (t : Nat) := 255007790074960841539777+340010386766614455386112*t


theorem live_c1 (t : Nat) : LiveNow (c1 t) ∧ ¬Base (c1 t) := by
  unfold c1
  apply guardedSource 255007790074960841539777 340010386766614455386112 193 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 255007790074960841539777+340010386766614455386112*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 255007790074960841539777+340010386766614455386112*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_c1 (t : Nat) : NewDown (a1 t) (c1 t) :=
  AutoRank.sound weights522 ⟨3060093480899530098477073,4080124641199373464633344,255007790074960841539777,340010386766614455386112⟩ (by decide +kernel) t

theorem available_c1 (t : Nat) : LiveNow (c1 t) ∧ ¬Base42 (c1 t) := by
  have hl := live_c1 t
  refine ⟨hl.1, ?_⟩
  rintro (old | lev)
  · exact hl.2 (Or.inl old)
  · obtain ⟨k,eq⟩ := lev
    unfold c1 at eq
    omega

def d1 (t : Nat) := 112045044870668655830091+149393393160891541106688*t


theorem live_d1 (t : Nat) : LiveNow (d1 t) ∧ ¬Base (d1 t) := by
  unfold d1
  apply guardedSource 112045044870668655830091 149393393160891541106688 1099 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 112045044870668655830091+149393393160891541106688*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 112045044870668655830091+149393393160891541106688*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


theorem price_d1 (t : Nat) : NewDown (a1 t) (d1 t) :=
  AutoRank.sound weights522 ⟨3060093480899530098477073,4080124641199373464633344,112045044870668655830091,149393393160891541106688⟩ (by decide +kernel) t

theorem available_d1 (t : Nat) : LiveNow (d1 t) ∧ ¬Base42 (d1 t) := by
  have hl := live_d1 t
  refine ⟨hl.1, ?_⟩
  rintro (old | lev)
  · exact hl.2 (Or.inl old)
  · obtain ⟨k,eq⟩ := lev
    unfold d1 at eq
    omega


private theorem meet0_0 (t : Nat) :
    Converges (X (a0 t)) → Converges (X (b0 t)) := by
  have h := shift_meet (xp ⟨1020031160299843366160401,4080124641199373464633344⟩) 77 (xp ⟨124354079842912513818873,497416319371650055274496⟩) 28 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h


private theorem meet0_1 (t : Nat) :
    Converges (Y (b0 t)) → Converges (Y (a0 t)) := by
  have h := shift_meet (yp ⟨124354079842912513818873,497416319371650055274496⟩) 28 (yp ⟨1020031160299843366160401,4080124641199373464633344⟩) 77 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h


private theorem meet1_0 (t : Nat) :
    Converges (X (a1 t)) → Converges (X (b1 t)) := by
  have h := shift_meet (xp ⟨3060093480899530098477073,4080124641199373464633344⟩) 77 (xp ⟨163573759677758938546297,218098346237011918061568⟩) 49 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h


private theorem meet1_1 (t : Nat) :
    Converges (Y (b1 t)) → Converges (X (c1 t)) := by
  have h := shift_meet (yp ⟨163573759677758938546297,218098346237011918061568⟩) 49 (xp ⟨255007790074960841539777,340010386766614455386112⟩) 75 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h


private theorem meet1_2 (t : Nat) :
    Converges (Y (c1 t)) → Converges (X (d1 t)) := by
  have h := shift_meet (yp ⟨255007790074960841539777,340010386766614455386112⟩) 75 (xp ⟨112045044870668655830091,149393393160891541106688⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h


private theorem meet1_3 (t : Nat) :
    Converges (Y (d1 t)) → Converges (Y (a1 t)) := by
  have h := shift_meet (yp ⟨112045044870668655830091,149393393160891541106688⟩) 12 (yp ⟨3060093480899530098477073,4080124641199373464633344⟩) 77 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h


private theorem route0 (t : Nat) (pb : Transfer (b0 t)) : Transfer (a0 t) :=
  fun h => meet0_1 t (pb (meet0_0 t h))

private theorem route1 (t : Nat) (pb : Transfer (b1 t))
    (pc : Transfer (c1 t)) (pd : Transfer (d1 t)) : Transfer (a1 t) :=
  fun h => meet1_3 t (pd (meet1_2 t (pc (meet1_1 t (pb (meet1_0 t h))))))

theorem rule0 (t : Nat) (ih : Lower Base42 (a0 t)) : Transfer (a0 t) :=
  route0 t (ih (b0 t) (available_b0 t).1 (available_b0 t).2 (price_b0 t))

theorem rule1 (t : Nat) (ih : Lower Base42 (a1 t)) : Transfer (a1 t) :=
  route1 t
    (ih (b1 t) (available_b1 t).1 (available_b1 t).2 (price_b1 t))
    (ih (c1 t) (available_c1 t).1 (available_c1 t).2 (price_c1 t))
    (ih (d1 t) (available_d1 t).1 (available_d1 t).2 (price_d1 t))

theorem rule0_base (t : Nat) (ih : Lower Base (a0 t)) : Transfer (a0 t) :=
  route0 t (ih (b0 t) (live_b0 t).1 (live_b0 t).2 (price_b0 t))

theorem rule1_base (t : Nat) (ih : Lower Base (a1 t)) : Transfer (a1 t) :=
  route1 t
    (ih (b1 t) (live_b1 t).1 (live_b1 t).2 (price_b1 t))
    (ih (c1 t) (live_c1 t).1 (live_c1 t).2 (price_c1 t))
    (ih (d1 t) (live_d1 t).1 (live_d1 t).2 (price_d1 t))

def a (s : Nat) := 1020031160299843366160401+2040062320599686732316672*s
def Half41 (i : Nat) := ∃ s, i=a s

private theorem split_a (s : Nat) :
    (s%2=0 ∧ a s=a0 (s/2)) ∨ (s%2=1 ∧ a s=a1 (s/2)) := by
  by_cases h : s%2=0
  · left
    constructor
    · exact h
    · unfold a a0
      omega
  · right
    constructor
    · omega
    · unfold a a1
      omega

theorem solved : Solves Base42 Half41 := by
  rintro i ⟨s,rfl⟩ _ _ ih
  rcases split_a s with ⟨_,eq⟩ | ⟨_,eq⟩
  · rw [eq] at ih ⊢
    exact rule0 (s/2) ih
  · rw [eq] at ih ⊢
    exact rule1 (s/2) ih

theorem solved_base : Solves Base Half41 := by
  rintro i ⟨s,rfl⟩ _ _ ih
  rcases split_a s with ⟨_,eq⟩ | ⟨_,eq⟩
  · rw [eq] at ih ⊢
    exact rule0_base (s/2) ih
  · rw [eq] at ih ⊢
    exact rule1_base (s/2) ih

def Level41 (i : Nat) := ∃ k, i = 2065 + 1020031160299843366158336*k

theorem partition (i : Nat) : Level41 i ↔ Adapt2065.Level42 i ∨ Half41 i := by
  unfold Level41 Adapt2065.Level42 Half41 a
  constructor
  · rintro ⟨k,rfl⟩
    by_cases h : k%2=0
    · exact .inl ⟨k/2, by omega⟩
    · exact .inr ⟨k/2, by omega⟩
  · rintro (⟨k,rfl⟩|⟨s,rfl⟩)
    · exact ⟨2*k, by omega⟩
    · exact ⟨2*s+1, by omega⟩

theorem disjoint (i : Nat) (h : Half41 i) : ¬Adapt2065.Level42 i := by
  rcases h with ⟨s,rfl⟩
  rintro ⟨k,eq⟩
  unfold a at eq
  omega

theorem joint_base : Solves Base Level41 := by
  intro i hi
  rcases (partition i).mp hi with old | new
  · exact Adapt2065.joint i old
  · exact solved_base i new

theorem fresh (i : Nat) (h : Half41 i) : LiveNow i ∧ ¬Base42 i := by
  obtain ⟨s,rfl⟩ := h
  rcases split_a s with ⟨_,eq⟩ | ⟨_,eq⟩
  · rw [eq]
    have hl := live_a0 (s/2)
    refine ⟨hl.1, ?_⟩
    rintro (old | lev)
    · exact hl.2 (Or.inl old)
    · exact disjoint (a0 (s/2)) ⟨s,eq.symm⟩ lev
  · rw [eq]
    have hl := live_a1 (s/2)
    refine ⟨hl.1, ?_⟩
    rintro (old | lev)
    · exact hl.2 (Or.inl old)
    · exact disjoint (a1 (s/2)) ⟨s,eq.symm⟩ lev

def Candidate (i : Nat) := Base42 i ∨ Half41 i

theorem remaining_iff :
    CollatzResidualBase0Rank0P53Level42.Remaining0 ↔ Rest Candidate :=
  RankedUnion.cut solved

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Base42 i ∧ Candidate i) ↔ Half41 i := by
  constructor
  · rintro ⟨_,old,oldCut | newCut⟩
    · exact (old oldCut).elim
    · exact newCut
  · intro h
    exact ⟨(fresh i h).1,(fresh i h).2,Or.inr h⟩

#print axioms solved
#print axioms joint_base
#print axioms remaining_iff
#print axioms exact_delta
end Level41
