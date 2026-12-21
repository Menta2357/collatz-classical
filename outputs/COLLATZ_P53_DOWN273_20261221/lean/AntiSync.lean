import Every85Net
namespace AntiSync
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open GapSelector (F run)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def a (t : Nat) := 85+28311552*t
private theorem nodirect (t : Nat) : ¬ Base0Direct27.Direct (a t) := by
  rintro ⟨s,rev,h,c,p,_,_,_⟩
  have pm : (a t)%1024=85 := by unfold a; omega
  have bad : ∀ {i s rev}, Base0Direct27.Prefix i s rev → i%1024 ≠ 85 := by
    intro i s rev p
    cases p <;> omega
  exact bad p pm

private theorem nofav (t : Nat) : ¬ CollatzResidualBase0Rank0A11Favorable.Removed (a t) := by
  rintro ⟨_,_,s,h,u,bank,_,_,_⟩
  have phase : a t % 2048 = 85 := by unfold a; omega
  have bad : ∀ {i s}, A11Favorable.Bank i s → i%2048 ≠ 85 := by
    intro i s p
    cases p <;> unfold A11Favorable.a <;> omega
  exact bad bank phase

private theorem noneighbor (t : Nat) : ¬ Fusion701Pruned.NeighborGuard (a t) := by
  have p : a t%128=85 := by unfold a; omega
  rintro (⟨j,k,c,eq,_,_⟩ | ⟨j,k,c,eq,h,_⟩)
  · omega
  · rw [Nat.mul_assoc] at h
    omega

private theorem originLive (t : Nat) : Live (a t) := by
  have flex : P53Flex.FlexSafe (a t) :=
    P53Flex.affineFlex 85 28311552 t (by unfold P53Flex.AffineFlex; decide +kernel)
  have hu := P53Flex.uOfFlex flex (noneighbor t) (nodirect t) (nofav t)
  have n : ∀ m r, (m,r) ∈ Phase1107DoubleWide.masks → (a t)%m≠r := by
    intro m r mem
    have hh := List.all_eq_true.mp (show Phase1107DoubleWide.MaskOK 85 28311552 = true by decide +kernel) (m,r) mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
  refine ⟨(P53Local521.liveSpec (a t)).mpr ⟨hu.1,?_⟩,?_⟩
  · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
    · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
    · exact n 2048 7 (by decide) seven
    · exact n 256 199 (by decide) e199
    · exact n 2048 13 (by decide) h13
    · exact n 2048 21 (by decide) h21
    · exact n 2048 25 (by decide) h25
    · rcases prev with h|h|h
      · exact n 2048 1 (by decide) h
      · exact n 2048 27 (by decide) h
      · exact n 2048 31 (by decide) h
    · rcases mid with h|h
      · exact n 2048 33 (by decide) h
      · exact n 2048 37 (by decide) h
    · rcases last with h|h
      · exact n 2048 39 (by decide) h
      · exact n 2048 677 (by decide) h
    · exact n 2048 29 (by decide) ph29
    · rcases both with h|h
      · exact n 2048 217 (by decide) h
      · exact n 2048 1557 (by decide) h
    · exact n 2048 43 (by decide) ph43
    · exact n 2048 49 (by decide) ph49
  · rintro (h|h|h)
    · exact n 2048 55 (by decide) h
    · exact n 2048 57 (by decide) h
    · exact n 2048 69 (by decide) h


theorem origin85 (q : Nat) : Phase1107GuardedCandidate.Active (Phase85Physical.a q) := by
  have eq : Phase85Physical.a q=a (q+1) := by unfold Phase85Physical.a a; omega
  rw [eq]
  refine ⟨originLive _,?_,?_,?_,?_⟩
  · intro hx
    have p := Dual51.addedPhase hx
    unfold a at p
    omega
  · unfold a; omega
  · unfold a; omega
  · unfold Phase829.Removed MultiPhase523.Block a
    omega


theorem cycle (u : Nat) : run u 1 = if u%2=0 then 1 else 2 := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [GapSelector.run_add u 1,ih]
    by_cases h : u%2=0
    · have h' : (u+1)%2≠0 := by omega
      rw [if_pos h,if_neg h']
      rfl
    · have h' : (u+1)%2=0 := by omega
      rw [if_neg h,if_pos h']
      rfl

theorem obstruction {x y i j : Nat} (hx : run i x=1) (hy : run j y=1)
    (parity : i%2≠j%2) (k : Nat) : run k x≠run k y := by
  intro merge
  have e : run (k+(i+j)) x=run (k+(i+j)) y := by
    rw [GapSelector.run_add k (i+j) x,GapSelector.run_add k (i+j) y,merge]
  have e1 : k+(i+j)=i+(k+j) := by omega
  have e2 : k+(i+j)=j+(k+i) := by omega
  have L : run (k+(i+j)) x=run (k+j) 1 := by rw [e1,GapSelector.run_add,hx]
  have R : run (k+(i+j)) y=run (k+i) 1 := by rw [e2,GapSelector.run_add,hy]
  rw [L,R,cycle,cycle] at e
  by_cases z : (k+j)%2=0
  · have zz : (k+i)%2≠0 := by omega
    rw [if_pos z,if_neg zz] at e
    contradiction
  · have zz : (k+i)%2=0 := by omega
    rw [if_neg z,if_pos zz] at e
    contradiction

def q85 : Nat := 40554155878
def q1107 : Nat := 2595367172089633
def n85 : Nat := Phase85Physical.a q85
def n1107 : Nat := Phase1107Physical.a q1107

theorem m85 : ∃ s, s%2=1 ∧ Phase85Physical.W q85=2^34*s := by
  exact ⟨304843433,by decide,by decide +kernel⟩
theorem m1107 : ∃ s, s%2=1 ∧ Phase1107Physical.W q1107=2^48*s := by
  exact ⟨181489,by decide,by decide +kernel⟩
theorem active85 : Phase1107GuardedCandidate.Active n85 := origin85 q85
theorem active1107 : Phase1107GuardedCandidate.Active n1107 := by
  change Phase1107GuardedCandidate.Active (Phase1107AdaptiveNet.a q1107)
  have ex : Phase1107AdaptiveNet.a q1107=50259+147456*(q1107/3) := by decide +kernel
  apply Phase1107AdaptiveNet.active
  rw [ex]
  exact P53Flex.affineFlex _ _ _ (by unfold P53Flex.AffineFlex; decide +kernel)

theorem no85 (k : Nat) : run k (X n85) ≠ run k (Y n85) :=
  obstruction (i:=217) (j:=160) (by decide +kernel)
    (by decide +kernel) (by decide) k
theorem no1107 (k : Nat) : run k (X n1107) ≠ run k (Y n1107) :=
  obstruction (i:=514) (j:=121) (by decide +kernel)
    (by decide +kernel) (by decide) k

theorem notNew85 : ¬ Every85Net.Cut n85 := by
  rintro ⟨q,_,_,k,h⟩
  rw [← Every1107Transfer.same_orbit,← Every1107Transfer.same_orbit] at h
  exact no85 k h

theorem notNew1107 : ¬ Every1107Net.Cut n1107 := by
  rintro ⟨q,_,_,_,k,h⟩
  rw [← Every1107Transfer.same_orbit,← Every1107Transfer.same_orbit] at h
  exact no1107 k h

#print axioms no85
#print axioms no1107
#print axioms active85
#print axioms active1107
end AntiSync
