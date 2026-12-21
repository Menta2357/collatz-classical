import Phase1107DoubleWide
import CollatzResidualBase0Rank0P53Phase829
namespace Phase1107GuardedCandidate
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live NewDown newRank)
def a (t : Nat) := 11239179347+17179869184*t
def Guard (t : Nat) : Prop := t%3 ≠ 0 ∧ t%27 ≠ 10
def Cut (j : Nat) : Prop := ∃ t : Nat, j = a t ∧ Guard t
def Exterior : Prop :=
  ∀ j : Nat, Live j → ¬R107Adaptive.Added135 j →
    j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → ¬Cut j → Transfer j

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _
    exact h j hj ha h51 h1569 hr
  · intro h
    suffices go : ∀ n : Nat, ∀ j : Nat, newRank j = n →
        Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
        ¬Phase829.Removed j → Transfer j by
      intro j hj ha h51 h1569 hr
      exact go (newRank j) j rfl hj ha h51 h1569 hr
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j eq hj ha h51 h1569 hr
      by_cases hc : Cut j
      · obtain ⟨t, rfl, _⟩ := hc
        apply Phase1107DoubleWide.transfer t
        intro k hk hka hk51 hk1569 hkr price
        unfold NewDown at price
        unfold a at eq
        exact ih (newRank k) (by omega) k rfl hk hka hk51 hk1569 hkr
      · exact h j hj ha h51 h1569 hr hc

theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff

theorem cut_phase (j : Nat) (h : Cut j) : j%2048=1107 := by
  obtain ⟨t, rfl, _⟩ := h
  unfold a
  omega
def Active (j : Nat) : Prop :=
  Live j ∧ ¬R107Adaptive.Added135 j ∧
  j%2048≠51 ∧ j%2048≠1569 ∧ ¬Phase829.Removed j

private theorem prefix19 {j s rev} (p : Base0Direct27.Prefix j s rev)
    (hj : j%1024=83) : s=50+81*(j/32) := by
  cases p <;> omega

private theorem nodirect (t : Nat) : ¬ Base0Direct27.Direct (a t) := by
  rintro ⟨s,rev,h,c,p,entry,odd,phase⟩
  have he := prefix19 p (by unfold a; omega)
  have he' : (s+1)%4=1 := by rw [he]; unfold a; omega
  cases h with
  | zero => simp at entry phase; omega
  | succ h =>
    change s+1 = (2^h*2)*c at entry
    rw [Nat.mul_comm (2^h) 2, Nat.mul_assoc] at entry
    omega

private theorem nofav (t : Nat) : ¬ CollatzResidualBase0Rank0A11Favorable.Removed (a t) := by
  rintro ⟨_,_,s,h,u,bank,_,_,_⟩
  have phase : a t % 2048 = 1107 := by unfold a; omega
  have bad : ∀ {i s}, A11Favorable.Bank i s → i%2048 ≠ 1107 := by
    intro i s p
    cases p <;> unfold A11Favorable.a <;> omega
  exact bad bank phase

private theorem originLive (t : Nat) (g : Guard t) : Live (a t) := by
  have flex : P53Flex.FlexSafe (a t) := by
    have hg : (t%27)%3 ≠ 0 ∧ t%27 ≠ 10 := by
      obtain ⟨h0,h1⟩ := g
      constructor
      · rwa [Nat.mod_mod_of_dvd t (by decide : 3 ∣ 27)]
      · exact h1
    have all : (List.range 27).all (fun r =>
        if r%3 ≠ 0 ∧ r%27 ≠ 10 then decide (P53Flex.AffineFlex (a r) 463856467968)
        else true) = true := by unfold a; decide +kernel
    have hd := List.all_eq_true.mp all (t%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hh : t%27%3 ≠ 0 ∧ t%27%27 ≠ 10 := ⟨hg.1, by simpa using hg.2⟩
    rw [if_pos hh] at hd
    have sp : a t=a (t%27)+463856467968*(t/27) := by unfold a; omega
    rw [sp]
    exact P53Flex.affineFlex _ _ _ (of_decide_eq_true hd)
  have ng : ¬ Fusion701Pruned.NeighborGuard (a t) := by
    have p : a t%4=3 := by unfold a; omega
    rintro (⟨j,k,c,eq,_,_⟩ | ⟨j,k,c,eq,_,_⟩) <;> omega
  have hu := P53Flex.uOfFlex flex ng (nodirect t) (nofav t)
  have n : ∀ m r, (m,r) ∈ Phase1107DoubleWide.masks → (a t)%m≠r := by
    intro m r mem
    have hh := List.all_eq_true.mp (show Phase1107DoubleWide.MaskOK 11239179347 17179869184 = true by decide +kernel) (m,r) mem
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

theorem cut_is_active (j : Nat) (h : Cut j) : Active j := by
  obtain ⟨t, rfl, g⟩ := h
  refine ⟨originLive t g,?_,?_,?_,?_⟩
  · intro h
    have p := Dual51.addedPhase h
    unfold a at p
    omega
  · unfold a; omega
  · unfold a; omega
  · unfold Phase829.Removed MultiPhase523.Block a
    omega

theorem guard_count : ((List.range 27).filter fun t => decide (t%3 ≠ 0 ∧ t%27 ≠ 10)).length = 17 := by
  decide +kernel

#print axioms cut_is_active
#print axioms remaining_iff
#print axioms collatz_iff_exterior
end Phase1107GuardedCandidate
