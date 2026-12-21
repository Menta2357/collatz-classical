import Phase1107AdaptiveDirect
import Joint73_1107_85
namespace Phase1107AdaptiveNet
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Phase85Adaptive158 (Row)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def a (t : Nat) := 1107+49152*t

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

private theorem originLive (t : Nat) (flex : P53Flex.FlexSafe (a t)) : Live (a t) := by
  have ng : ¬ Fusion701Pruned.NeighborGuard (a t) := by
    have p : a t%4=3 := by unfold a; omega
    rintro (⟨j,k,c,eq,_,_⟩ | ⟨j,k,c,eq,_,_⟩) <;> omega
  have hu := P53Flex.uOfFlex flex ng (nodirect t) (nofav t)
  have n : ∀ m r, (m,r) ∈ Phase1107DoubleWide.masks → (a t)%m≠r := by
    intro m r mem
    have hh := List.all_eq_true.mp (show Phase1107DoubleWide.MaskOK 1107 49152 = true by decide +kernel) (m,r) mem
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


theorem active (t : Nat) (flex : P53Flex.FlexSafe (a t)) : Phase1107GuardedCandidate.Active (a t) := by
  refine ⟨originLive t flex,?_,?_,?_,?_⟩
  · intro h
    have p := Dual51.addedPhase h
    unfold a at p
    omega
  · unfold a; omega
  · unfold a; omega
  · unfold Phase829.Removed MultiPhase523.Block a
    omega

def val (r : Row) (t : Nat) := r.a+r.d*t
def Cut (j : Nat) : Prop :=
  ∃ r : Row, r∈Phase1107AdaptiveDirect.rows ∧ ∃ t : Nat, j=val r t ∧ j%54≠9
private theorem facts : Phase1107AdaptiveDirect.rows.all (fun r =>
    decide (r.a%49152=1107 ∧ r.d%49152=0 ∧ r.d*9%54=0) &&
    (List.range 9).all (fun t => if val r t %54≠9 then decide (P53Flex.AffineFlex (val r t) (r.d*9)) else true)) = true := by
  decide +kernel
theorem cut_active {j : Nat} (h : Cut j) : Phase1107GuardedCandidate.Active j := by
  obtain ⟨r,hr,t,rfl,hg⟩ := h
  have hc := List.all_eq_true.mp facts r hr
  simp only [Bool.and_eq_true] at hc
  have hd := hc
  obtain ⟨hb,hs,hm⟩ := (of_decide_eq_true hd.1 :
    r.a%49152=1107 ∧ r.d%49152=0 ∧ r.d*9%54=0)
  have he : val r t = val r (t%9)+(r.d*9)*(t/9) := by
    calc
      val r t = val r (t%9+9*(t/9)) := congrArg (val r) (Nat.mod_add_div t 9).symm
      _ = _ := by simp only [val, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hres : val r (t%9)%54 ≠ 9 := by
    rw [he,Nat.add_mod,Nat.mul_mod,hm,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at hg
    exact hg
  have flag := List.all_eq_true.mp hd.2 (t%9) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [if_pos hres] at flag
  have flex : P53Flex.FlexSafe (val r t) := by
    rw [he]
    exact P53Flex.affineFlex _ _ _ (of_decide_eq_true flag)
  have hrm : val r t %49152=1107 := by
    unfold val
    rw [Nat.add_mod,Nat.mul_mod,hb,hs]
    simp
  have eq : val r t = a (val r t/49152) := by unfold a; omega
  rw [eq] at flex ⊢
  exact active _ flex

theorem direct {j : Nat} (h : Cut j) : Transfer j := by
  obtain ⟨r,hr,t,rfl,_⟩ := h
  exact Phase1107AdaptiveDirect.direct r t hr

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Cut j → Transfer j
theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Joint73_1107_85.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 h1107 h85
    by_cases hnew : Cut j
    · exact direct hnew
    · exact h j hj ha h51 h1569 hr h73 h1107 h85 hnew
theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff
theorem count : (Phase1107AdaptiveDirect.rows.map (fun r =>
    ((List.range 9).filter (fun t => decide (val r t % 54 ≠ 9))).length)).sum = 56 := by
  decide +kernel
#print axioms cut_active
#print axioms remaining_iff
#print axioms count
end Phase1107AdaptiveNet
