import Phase1107Bridge85Net
namespace Phase1107Reuse85Net
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Phase85Adaptive158 (Row OK sound)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def rows : List Row := [⟨1942741807842387,6755399441055744,51,3008225594,10460353203,19,1337017711109191,"OOEOOEOOOOEOOEEEEEEOOOOOOEEEEEEEEEEEEEEEEEEEEEOOOEE",17,1337017452828865,"OEEEEEEOEEOOOEEEEEEEEEEEEOOEOEEEOOEOOEEOOOOEEEEEEEO",9,81⟩,
⟨192633447118420443710547,453347182355485940514816,77,3240221152889,7625597484987,25,89724963183561522662959,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOOOEE",23,89724963183373236305305,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEOOEEEOOEEEEEEOOEEEEOEEOEEOOEEOOOEOEOOOEEEEEEEO",9,81⟩,
⟨46737274911326448698451,56668397794435742564352,74,169808761444403,205891132094649,28,11215620641950183767797,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOOOEE",26,11215620636866452111139,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEOEOOEOOEEOOOOOOEEEOOEOEOOEEOEOOOEEEEEEEO",9,81⟩,
⟨210792955458617236882397381715,237684487542793012780631851008,96,1198016870593512575,1350851717672992089,36,46480024335515347087828059413,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEEOOOOEOOEEOOEEOEE",34,46480024335481992724428726275,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEOOOOEOEEOEEEEEEOEEEEEOEOOEEEEEO",9,81⟩,
⟨6373832914553299178236724307,59421121885698253195157962752,94,198765029945999,1853020188851841,30,11760430373213321143811487389,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOOOEE",28,11760430373213275390226577467,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEOEOEEEEEOEOEEEOOOOOEEEEOEOEOOEEEEEOOEEEEEOEOOOEOOOEEEEEEEO",9,81⟩,
⟨80625524825061071253646394451,118842243771396506390315925504,95,3771404523251822,5559060566555523,31,23520860746428852675318653911,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOOOEE",29,23520860746428715414563924145,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEOOEOOEOEEOEEOOEEOEOEOEEEOEOEEEOEEEOOEEEEEOEOOOEOOOEEEEEEEO",9,81⟩,
⟨60741684700862322298111059,464227514732017603087171584,87,2182119931182683,16677181699666569,32,91878362310597884835294085,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOOOEE",30,91878362310186102571104787,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEOEOOOOOEOEEOOOEOOOEOEEEEEEEOOOEOOEEOOOEOOEEEEEEEO",9,81⟩]
theorem checked : rows.all (fun r => decide (OK r))=true := by decide +kernel
theorem directRow (r : Row) (t : Nat) (h : r∈rows) : Transfer (r.a+r.d*t) :=
  sound r t (of_decide_eq_true (List.all_eq_true.mp checked r h))

def val (r : Row) (t : Nat) := r.a+r.d*t
def Cut (j : Nat) : Prop :=
  ∃ r : Row, r∈rows ∧ ∃ t : Nat, j=val r t ∧ j%54≠9
private theorem facts : rows.all (fun r =>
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
  have eq : val r t = Phase1107AdaptiveNet.a (val r t/49152) := by unfold Phase1107AdaptiveNet.a; omega
  rw [eq] at flex ⊢
  exact Phase1107AdaptiveNet.active _ flex

theorem direct {j : Nat} (h : Cut j) : Transfer j := by
  obtain ⟨r,hr,t,rfl,_⟩ := h
  exact directRow r t hr

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j → ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j → ¬Cut j → Transfer j
theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _ _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Phase1107Bridge85Net.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow hovertake hbridge
    by_cases hnew : Cut j
    · exact direct hnew
    · exact h j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow hovertake hbridge hnew
theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff
theorem count : (rows.map (fun r =>
    ((List.range 9).filter (fun t => decide (val r t % 54 ≠ 9))).length)).sum = 56 := by
  decide +kernel
#print axioms cut_active
#print axioms remaining_iff
#print axioms count
end Phase1107Reuse85Net
