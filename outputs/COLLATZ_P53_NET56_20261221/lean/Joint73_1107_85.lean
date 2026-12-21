import Joint73_1107
import Phase85SignedHigh
namespace Joint73_1107_85
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Phase85Adaptive158 (Row)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def a (t : Nat) := 85+28311552*t
def rows : List Row := Phase85Adaptive158.rows ++ Phase85SignedHigh.rows
def Cut85 (i : Nat) : Prop := ∃ r : Row, r∈rows ∧ ∃ t : Nat, i=r.a+r.d*t

theorem count : rows.length=172 := by decide +kernel

theorem direct {i : Nat} (h : Cut85 i) : Transfer i := by
  obtain ⟨r, hr, t, rfl⟩ := h
  rcases List.mem_append.mp hr with h | h
  · exact Phase85Adaptive158.direct r t h
  · exact Phase85SignedHigh.direct r t h

private theorem residueChecks :
    rows.all (fun r => decide (r.a%28311552=85 ∧ r.d%28311552=0)) = true := by decide +kernel

private theorem inOrbit {i : Nat} (h : Cut85 i) : i=a (i/28311552) := by
  obtain ⟨r,hr,t,rfl⟩ := h
  obtain ⟨ha,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp residueChecks r hr) :
    r.a%28311552=85 ∧ r.d%28311552=0)
  have he : (r.a+r.d*t)%28311552=85 := by
    rw [Nat.add_mod, Nat.mul_mod, hd, ha]
    simp
  unfold a
  omega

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

theorem cut85_is_active {i : Nat} (h : Cut85 i) :
    Phase1107GuardedCandidate.Active i := by
  have eq := inOrbit h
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

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Cut85 j → Transfer j

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Joint73_1107.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 h1107
    by_cases h85 : Cut85 j
    · exact direct h85
    · exact h j hj ha h51 h1569 hr h73 h1107 h85

theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff

theorem restoreAllFormerCalls (h : Exterior) :
    CollatzResidualBase0Rank0P53Phase829.Remaining0 := remaining_iff.mpr h

#print axioms cut85_is_active
#print axioms remaining_iff
#print axioms count
end Joint73_1107_85
