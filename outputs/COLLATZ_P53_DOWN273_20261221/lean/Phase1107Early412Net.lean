import Phase1107Reuse85Net
namespace Phase1107Early412Net
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Phase85Adaptive158 (Row OK sound)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def rows : List Row := [⟨170825100125412036549477895629398054178178131,267608942382367477698428619271780338071764992,146,111357653717163685639125797,174449211009120179071170507,53,61376049956795828986054859740133929802778623,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEOEEO",51,61376049956795828981747471813982814270157129,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOOEEOEEEEEOOOEOOOOEEEEEEOEEOOOEEOOEOEEOEOOEOOEOEOOEOOOEOOOEOOEOOOOOOOOOEOOEOEEEEOEEEEEE",9,81⟩,
⟨98483728857756872116166004353356944436151379,535217884764734955396857238543560676143529984,147,96299521851874086277142426,523347633027360537213511521,54,122752099913591658180202643591588932836874237,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEOEEO",52,122752099913591658167280479813135586239009755,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEOEEOEOOEEOOEOOOOEEEEEEOEEOOOEEOOEOEEOEOOEOOEOEOOEOOOEOOOEOOEOOOOOOOOOEOOEOEEEEOEEEEEE",9,81⟩,
⟨942285955953878354822053474408597331514016851,1070435769529469910793714477087121352287059968,148,1382081406622341030267946172,1570042899082081611640534563,55,245504199827183316984684059517141085367699447,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEEEEEEEEEOEEO",53,245504199827183316945917568181781045574106001,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOOEOOOEEOEEOOEOOOOEEEEEEOEEOOOEEOOEOEEOEOOEOOEOEOOEOOOEOOOEOOEOOOOOOOOOEOOEOEEEEOEEEEEE",9,81⟩]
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
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j → ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j → ¬Phase1107Reuse85Net.Cut j → ¬Cut j → Transfer j
theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _ _ _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Phase1107Reuse85Net.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow hovertake hbridge hreuse
    by_cases hnew : Cut j
    · exact direct hnew
    · exact h j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow hovertake hbridge hreuse hnew
theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff
theorem count : (rows.map (fun r =>
    ((List.range 9).filter (fun t => decide (val r t % 54 ≠ 9))).length)).sum = 24 := by
  decide +kernel
#print axioms cut_active
#print axioms remaining_iff
#print axioms count
end Phase1107Early412Net
