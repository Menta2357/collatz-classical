import Phase1107OvertakeNet
namespace Phase1107Bridge85Net
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Phase85Adaptive158 (Row OK sound)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def rows : List Row := [⟨12052907091,12884901888,32,4474127,4782969,12,2150043317,"OOEOOEOOOOEOOEEEEEEOEEEEEEEEEEEO",10,2149925219,"OEEEEEEOEEOOOEEEEEEEOEOEEEOEOOEE",9,81⟩,
⟨19473679443,25769803776,33,10843157,14348907,13,4305792031,"OOEOOEOOOOEOOEEEEEEOOEEEEEEEEEEEO",11,4305437737,"OEEEEEEOEEOOOEEEEEEEEOOEOOEEEOOEE",9,81⟩,
⟨118910141523,206158430208,36,24828923,43046721,14,34398504029,"OOEOOEOOOOEOOEEEEEEOOOEEEEEEEEEEEEEO",12,34397441147,"OEEEEEEOEEOOOEEEEEEEEEOEOOOOEEEEOOEE",9,81⟩,
⟨4780816122963,6597069766656,41,93586304,129140163,15,1099640507671,"OOEOOEOOOOEOOEEEEEEOOOOEEEEEEEEEEEEEEEEEO",13,1099637319025,"OEEEEEEOEEOOOEEEEEEEEEEOOEEEEOEOEOOOEEOEE",9,81⟩,
⟨3834304316499,13194139533312,42,112586960,387420489,16,2199435061061,"OOEOOEOOOOEOOEEEEEEOOOOOEEEEEEEEEEEEEEEEEO",14,2199425495123,"OEEEEEEOEEOOOEEEEEEEEEEEOEOEOOOEEEOOOEEOEE",9,81⟩,
⟨240277136131155,844424930131968,48,992148077,3486784401,18,140741446263149,"OOEOOEOOOOEOOEEEEEEOOOOOOOEEEEEEEEEEEEEEEEEEEEEO",16,140741360169707,"OEEEEEEOEEOOOEEEEEEEEEEEEEOEOOEEOEEOOOOEOEOEEOEE",9,81⟩,
⟨96214167653499987,1729382256910270464,59,581961665,10460353203,19,288230388226761799,"OOEOOEOOOOEOOEEEEEEOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEO",17,288230387968481473,"OEEEEEEOEEOOOEEEEEEEEEEEEEEOOEEOEEOEEEEEOEOEEOEEOEOEOEEOOEE",9,81⟩,
⟨2234385864712569939,3458764513820540928,60,20272382156,31381059609,20,576460788931226837,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEO",18,576460788156385859,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEOEOEEOEEOEOOEEEOEEOEEOEOEOEEOOEE",9,81⟩,
⟨1065760277386544211,1729382256910270464,59,58017283328,94143178827,21,288230486840428159,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEO",19,288230484515905225,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEOOEOOOEOOOEEEEOEEOEEOEEEOEOOEE",9,81⟩,
⟨863137304805950547,1729382256910270464,59,140961009599,282429536481,22,288230709828473725,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEO",20,288230702854904923,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEOEOOOEEEEOOOOEEEOOOEOOOEOEEEE",9,81⟩,
⟨98540251768136713299,885443715538058477568,68,282882010781,2541865828329,24,147573955608873398117,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEO",22,147573955546111278899,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEOEOEOEEOEOOEOOEEOOOEEOOOEEEEEEOEOOEE",9,81⟩,
⟨1164292095146146186323,1770887431076116955136,69,5013544461797,7625597484987,25,295147914249828683311,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEO",23,295147914061542325657,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEOOEOEOOOEEOEOOEEOOOEEOOOEEEEEEOEOOEE",9,81⟩]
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
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j → ¬Phase1107OvertakeNet.Cut j → ¬Cut j → Transfer j
theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Phase1107OvertakeNet.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow hovertake
    by_cases hnew : Cut j
    · exact direct hnew
    · exact h j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow hovertake hnew
theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff
theorem count : (rows.map (fun r =>
    ((List.range 9).filter (fun t => decide (val r t % 54 ≠ 9))).length)).sum = 96 := by
  decide +kernel
#print axioms cut_active
#print axioms remaining_iff
#print axioms count
end Phase1107Bridge85Net
